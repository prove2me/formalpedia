-- Prove2me | solution 1 for FocusSetRB.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:34:54.115539+00:00
-- url     : https://prove2.me/submissions/a549cf71-af82-47c4-9972-0b0082e3857d

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_bb.hex_9c.Def_FocusSetRB_HRPolicy

open FocusSetRB Finset

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma rmax_nonneg [Nonempty S] (M : SingleArmMDP S) : 0 ≤ rmax M := by
  unfold rmax
  obtain ⟨s0⟩ := ‹Nonempty S›
  exact le_trans (abs_nonneg (M.r s0 false))
    (le_ciSup (f := fun p : S × Bool => |M.r p.1 p.2|) (Set.finite_range _).bddAbove (s0, false))

private lemma abs_r_le_rmax (M : SingleArmMDP S) (s : S) (a : Bool) :
    |M.r s a| ≤ rmax M := by
  unfold rmax
  exact le_ciSup (f := fun p : S × Bool => |M.r p.1 p.2|) (Set.finite_range _).bddAbove (s, a)

private lemma stepProb_nonneg {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S)
    (a : Fin N → Bool) (x' : Fin N → S) : 0 ≤ stepProb M x a x' :=
  Finset.prod_nonneg fun i _ => M.P_nonneg (x i) (a i) (x' i)

private lemma stepProb_sum_one {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S)
    (a : Fin N → Bool) : ∑ x' : Fin N → S, stepProb M x a x' = 1 := by
  unfold stepProb
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => M.P_sum_one (x i) (a i)

private lemma stepProb_marginal {N : ℕ} (M : SingleArmMDP S) (x : Fin N → S)
    (a : Fin N → Bool) (i : Fin N) (s : S) :
    ∑ x' : Fin N → S, stepProb M x a x' * (if x' i = s then (1 : ℝ) else 0) =
      M.P (x i) (a i) s := by
  have hrewrite : ∀ x' : Fin N → S,
      stepProb M x a x' * (if x' i = s then (1 : ℝ) else 0) =
        ∏ j : Fin N, M.P (x j) (a j) (x' j) *
          (if j = i then (if x' j = s then (1 : ℝ) else 0) else 1) := by
    intro x'
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq']
    simp
  simp_rw [hrewrite]
  rw [← Fintype.prod_sum (fun (j : Fin N) (s' : S) =>
    M.P (x j) (a j) s' * (if j = i then (if s' = s then (1 : ℝ) else 0) else 1))]
  rw [Finset.prod_eq_single i]
  · simp [Finset.sum_ite_eq']
  · intro j _ hji
    simp [hji, M.P_sum_one]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private def finSnocEquiv (n : ℕ) (α : Type*) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

private lemma histLaw_snoc {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S)
    (t : ℕ) (xs : Fin (t + 1) → Fin N → S) (x' : Fin N → S)
    (as : Fin t → Fin N → Bool) (a : Fin N → Bool) :
    histLaw M π S0 (t + 1) (Fin.snoc xs x') (Fin.snoc as a) =
      histLaw M π S0 t xs as * π.rule t xs as a * stepProb M (xs (Fin.last t)) a x' := by
  simp only [histLaw, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]

private lemma histLaw_nonneg {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S) :
    ∀ t xs as, 0 ≤ histLaw M π S0 t xs as
  | 0, xs, _ => by
      dsimp [histLaw]
      split_ifs <;> norm_num
  | t + 1, xs, as => by
      dsimp [histLaw]
      exact mul_nonneg (mul_nonneg (histLaw_nonneg M π S0 t _ _) (π.nonneg _ _ _ _))
        (stepProb_nonneg M _ _ _)

private lemma sum_histLaw_succ {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S)
    (t : ℕ) (f : (Fin N → S) → ℝ) :
    ∑ xs : Fin (t + 2) → Fin N → S, ∑ as : Fin (t + 1) → Fin N → Bool,
        histLaw M π S0 (t + 1) xs as * f (xs (Fin.last (t + 1))) =
      ∑ xs : Fin (t + 1) → Fin N → S, ∑ as : Fin t → Fin N → Bool,
        histLaw M π S0 t xs as *
          ∑ a : Fin N → Bool, π.rule t xs as a *
            ∑ x' : Fin N → S, stepProb M (xs (Fin.last t)) a x' * f x' := by
  rw [← (finSnocEquiv (t + 1) (Fin N → S)).sum_comp]
  simp_rw [← (finSnocEquiv t (Fin N → Bool)).sum_comp]
  simp only [finSnocEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, histLaw_snoc, Fin.snoc_last]
  calc ∑ xs, ∑ x', ∑ as, ∑ a,
          histLaw M π S0 t xs as * π.rule t xs as a * stepProb M (xs (Fin.last t)) a x' * f x'
      = ∑ xs, ∑ as, ∑ a, ∑ x',
          histLaw M π S0 t xs as * π.rule t xs as a * stepProb M (xs (Fin.last t)) a x' * f x' := by
            refine Finset.sum_congr rfl fun xs _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun as _ => ?_
            rw [Finset.sum_comm]
    _ = ∑ xs, ∑ as, histLaw M π S0 t xs as *
          ∑ a, π.rule t xs as a *
            ∑ x', stepProb M (xs (Fin.last t)) a x' * f x' := by
            refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun as _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            ring

private lemma histLaw_sum_one {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S) :
    ∀ t : ℕ, ∑ xs, ∑ as, histLaw M π S0 t xs as = 1
  | 0 => by
      have h1 : ∀ xs : Fin 1 → Fin N → S,
          ∑ as : Fin 0 → Fin N → Bool, histLaw M π S0 0 xs as =
            if xs 0 = S0 then 1 else 0 := by
        intro xs
        simp [histLaw]
      simp_rw [h1]
      rw [← (Equiv.funUnique (Fin 1) (Fin N → S)).symm.sum_comp]
      simp [Finset.sum_ite_eq']
  | t + 1 => by
      have h := sum_histLaw_succ M π S0 t (fun _ => (1 : ℝ))
      simp only [mul_one, stepProb_sum_one, π.sum_one] at h
      rw [h]
      exact histLaw_sum_one M π S0 t

private noncomputable def occ {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S)
    (t : ℕ) (s : S) (a : Bool) : ℝ :=
  ∑ xs, ∑ as, histLaw M π S0 t xs as *
    ∑ aVec, π.rule t xs as aVec *
      ((1 / (N : ℝ)) * ∑ i : Fin N, if xs (Fin.last t) i = s ∧ aVec i = a then (1 : ℝ) else 0)

private lemma occ_nonneg {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S)
    (t : ℕ) (s : S) (a : Bool) : 0 ≤ occ M π S0 t s a := by
  unfold occ
  refine Finset.sum_nonneg fun xs _ => Finset.sum_nonneg fun as _ =>
    mul_nonneg (histLaw_nonneg M π S0 t xs as) (Finset.sum_nonneg fun aVec _ =>
      mul_nonneg (π.nonneg t xs as aVec) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)))

private lemma sum_occ_mul {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S)
    (t : ℕ) (g : S → Bool → ℝ) :
    ∑ s : S, ∑ a : Bool, g s a * occ M π S0 t s a =
      ∑ xs, ∑ as, histLaw M π S0 t xs as *
        ∑ aVec, π.rule t xs as aVec *
          ((1 / (N : ℝ)) * ∑ i : Fin N, g (xs (Fin.last t) i) (aVec i)) := by
  rw [← Fintype.sum_prod_type']
  unfold occ
  trans ∑ p : S × Bool, ∑ xs, ∑ as, g p.1 p.2 * (histLaw M π S0 t xs as *
      ∑ aVec, π.rule t xs as aVec *
        ((1 / (N : ℝ)) * ∑ i : Fin N, if xs (Fin.last t) i = p.1 ∧ aVec i = p.2 then (1 : ℝ) else 0))
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun as _ => ?_
  have h1 : ∀ p : S × Bool,
      g p.1 p.2 * (histLaw M π S0 t xs as *
        ∑ aVec, π.rule t xs as aVec *
          ((1 / (N : ℝ)) * ∑ i : Fin N, if xs (Fin.last t) i = p.1 ∧ aVec i = p.2 then (1 : ℝ) else 0)) =
      histLaw M π S0 t xs as *
        ∑ aVec, π.rule t xs as aVec *
          ((1 / (N : ℝ)) * ∑ i : Fin N,
            g p.1 p.2 * (if xs (Fin.last t) i = p.1 ∧ aVec i = p.2 then (1 : ℝ) else 0)) := by
    intro p
    rw [← mul_assoc, mul_comm (g p.1 p.2), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun aVec _ => ?_
    rw [← mul_assoc, mul_comm (g p.1 p.2), mul_assoc]
    congr 1
    rw [← mul_assoc, mul_comm (g p.1 p.2), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun aVec _ => ?_
  simp_rw [← Finset.mul_sum]
  congr 2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (xs (Fin.last t) i)]
  · rw [Finset.sum_eq_single (aVec i)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hs.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hrReward_eq_lpObjective_occ {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k)
    (S0 : Fin N → S) (t : ℕ) :
    hrReward M π S0 t = lpObjective M (occ M π S0 t) :=
  (sum_occ_mul M π S0 t M.r).symm

private lemma occ_sum_one {N k : ℕ} (hN : 1 ≤ N) (M : SingleArmMDP S) (π : HRPolicy S N k)
    (S0 : Fin N → S) (t : ℕ) :
    ∑ s : S, ∑ a : Bool, occ M π S0 t s a = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h := sum_occ_mul M π S0 t (fun _ _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_div_mul_cancel hNpos.ne', π.sum_one] at h
  rw [h, histLaw_sum_one M π S0 t]

private lemma occ_sum_true {N k : ℕ} (hN : 1 ≤ N) {α : ℝ} (hk : (k : ℝ) = α * N)
    (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S) (t : ℕ) :
    ∑ s : S, occ M π S0 t s true = α := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h := sum_occ_mul M π S0 t (fun _ a => if a = true then (1 : ℝ) else 0)
  have hLHS : ∑ s : S, ∑ a : Bool, (if a = true then (1 : ℝ) else 0) * occ M π S0 t s a =
      ∑ s : S, occ M π S0 t s true := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_bool]
    simp
  rw [hLHS] at h
  rw [h]
  have hRHS : ∀ xs as,
      ∑ aVec, π.rule t xs as aVec *
          ((1 / (N : ℝ)) * ∑ i : Fin N, if aVec i = true then (1 : ℝ) else 0) = α := by
    intro xs as
    trans ∑ aVec, π.rule t xs as aVec * α
    · refine Finset.sum_congr rfl fun aVec _ => ?_
      by_cases hr : 0 < π.rule t xs as aVec
      · have hb : (Finset.univ.filter fun i : Fin N => aVec i = true).card = k :=
          π.budget t xs as aVec hr
        rw [Finset.sum_boole, hb, hk]
        congr 1
        field_simp [hNpos.ne']
      · have hr0 : π.rule t xs as aVec = 0 := le_antisymm (not_lt.mp hr) (π.nonneg t xs as aVec)
        simp [hr0]
    · rw [← Finset.sum_mul, π.sum_one, one_mul]
  simp_rw [hRHS, ← Finset.sum_mul]
  rw [histLaw_sum_one M π S0 t, one_mul]

private lemma occ_flow {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S)
    (t : ℕ) (s : S) :
    ∑ s' : S, ∑ a : Bool, occ M π S0 t s' a * M.P s' a s =
      ∑ a : Bool, occ M π S0 (t + 1) s a := by
  have hLHS : ∑ s' : S, ∑ a : Bool, occ M π S0 t s' a * M.P s' a s =
      ∑ xs, ∑ as, histLaw M π S0 t xs as *
        ∑ aVec, π.rule t xs as aVec *
          ((1 / (N : ℝ)) * ∑ i : Fin N, M.P (xs (Fin.last t) i) (aVec i) s) := by
    simpa [mul_comm] using sum_occ_mul M π S0 t (fun s' a => M.P s' a s)
  have hRHS1 : ∑ a : Bool, occ M π S0 (t + 1) s a =
      ∑ xs, ∑ as, histLaw M π S0 (t + 1) xs as *
        ((1 / (N : ℝ)) * ∑ i : Fin N, if xs (Fin.last (t + 1)) i = s then (1 : ℝ) else 0) := by
    have h := sum_occ_mul M π S0 (t + 1) (fun s' _ => if s' = s then (1 : ℝ) else 0)
    have hL : ∑ s' : S, ∑ a : Bool, (if s' = s then (1 : ℝ) else 0) * occ M π S0 (t + 1) s' a =
        ∑ a : Bool, occ M π S0 (t + 1) s a := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'; simp [hs']
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hL] at h
    rw [h]
    refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun as _ => ?_
    congr 1
    rw [← Finset.sum_mul, π.sum_one, one_mul]
  rw [hLHS, hRHS1, sum_histLaw_succ M π S0 t (fun x' =>
    (1 / (N : ℝ)) * ∑ i : Fin N, if x' i = s then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun as _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun aVec _ => ?_
  congr 1
  calc (1 / (N : ℝ)) * ∑ i : Fin N, M.P (xs (Fin.last t) i) (aVec i) s
      = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ x' : Fin N → S,
          stepProb M (xs (Fin.last t)) aVec x' * (if x' i = s then (1 : ℝ) else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => (stepProb_marginal M _ _ i s).symm
    _ = ∑ x' : Fin N → S, stepProb M (xs (Fin.last t)) aVec x' *
          ((1 / (N : ℝ)) * ∑ i : Fin N, if x' i = s then (1 : ℝ) else 0) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring

private noncomputable def avgOcc {N k : ℕ} (M : SingleArmMDP S) (π : HRPolicy S N k)
    (S0 : Fin N → S) (T : ℕ) (s : S) (a : Bool) : ℝ :=
  (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1), occ M π S0 t s a

private lemma avgOcc_mem_Icc {N k : ℕ} (hN : 1 ≤ N) (M : SingleArmMDP S) (π : HRPolicy S N k)
    (S0 : Fin N → S) (T : ℕ) (s : S) (a : Bool) :
    avgOcc M π S0 T s a ∈ Set.Icc (0 : ℝ) 1 := by
  have hTpos : (0 : ℝ) < (T + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  constructor
  · unfold avgOcc
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => occ_nonneg M π S0 t s a)
  · unfold avgOcc
    have hle1 : ∀ t, occ M π S0 t s a ≤ 1 := by
      intro t
      have h1 : occ M π S0 t s a ≤ ∑ a' : Bool, occ M π S0 t s a' :=
        Finset.single_le_sum (fun a' _ => occ_nonneg M π S0 t s a') (Finset.mem_univ a)
      have h2 : ∑ a' : Bool, occ M π S0 t s a' ≤ ∑ s' : S, ∑ a' : Bool, occ M π S0 t s' a' :=
        Finset.single_le_sum (fun s' _ => Finset.sum_nonneg fun a' _ => occ_nonneg M π S0 t s' a')
          (Finset.mem_univ s)
      linarith [occ_sum_one hN M π S0 t]
    calc (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1), occ M π S0 t s a
        ≤ (1 / ((T + 1 : ℕ) : ℝ)) * ∑ _t ∈ Finset.range (T + 1), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hle1 t) (by positivity)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          exact one_div_mul_cancel hTpos.ne'

private lemma lpObjective_le_rmax [Nonempty S] {M : SingleArmMDP S} {α : ℝ}
    {y : S → Bool → ℝ} (hF : LPFeasible M α y) :
    lpObjective M y ≤ rmax M := by
  unfold lpObjective
  calc ∑ s : S, ∑ a : Bool, M.r s a * y s a
      ≤ ∑ s : S, ∑ a : Bool, rmax M * y s a := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_r_le_rmax M s a)) (hF.2.2.2 s a)
    _ = rmax M * ∑ s : S, ∑ a : Bool, y s a := by
        simp_rw [← Finset.mul_sum]
    _ = rmax M := by rw [hF.2.2.1, mul_one]

private lemma abs_hrReward_le_rmax [Nonempty S] {N k : ℕ} (hN : 1 ≤ N) (M : SingleArmMDP S)
    (π : HRPolicy S N k) (S0 : Fin N → S) (t : ℕ) :
    |hrReward M π S0 t| ≤ rmax M := by
  rw [hrReward_eq_lpObjective_occ]
  unfold lpObjective
  calc |∑ s : S, ∑ a : Bool, M.r s a * occ M π S0 t s a|
      ≤ ∑ s : S, |∑ a : Bool, M.r s a * occ M π S0 t s a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : S, ∑ a : Bool, |M.r s a * occ M π S0 t s a| :=
        Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : S, ∑ a : Bool, rmax M * occ M π S0 t s a := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (occ_nonneg M π S0 t s a)]
        exact mul_le_mul_of_nonneg_right (abs_r_le_rmax M s a) (occ_nonneg M π S0 t s a)
    _ = rmax M * ∑ s : S, ∑ a : Bool, occ M π S0 t s a := by simp_rw [← Finset.mul_sum]
    _ = rmax M := by rw [occ_sum_one hN M π S0 t, mul_one]

private lemma Rminus_le_Rrel [Nonempty S] {N k : ℕ} (hN : 1 ≤ N) {α : ℝ} (hk : (k : ℝ) = α * N)
    (M : SingleArmMDP S) (π : HRPolicy S N k) (S0 : Fin N → S) :
    Rminus M π S0 ≤ Rrel M α := by
  let K : Set (S → Bool → ℝ) :=
    Set.univ.pi fun _ : S => Set.univ.pi fun _ : Bool => Set.Icc (0 : ℝ) 1
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ T : ℕ, avgOcc M π S0 T ∈ K := fun T s _ a _ =>
    avgOcc_mem_Icc hN M π S0 T s a
  obtain ⟨y, hyK, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hmem
  have hcoord : ∀ s a, Filter.Tendsto (fun n => avgOcc M π S0 (φ n) s a) Filter.atTop (nhds (y s a)) := by
    intro s a
    exact ((continuous_apply a).comp (continuous_apply s)).continuousAt.tendsto.comp hφ_tend
  have hyF : LPFeasible M α y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsum_tend : Filter.Tendsto (fun n => ∑ s : S, avgOcc M π S0 (φ n) s true)
          Filter.atTop (nhds (∑ s : S, y s true)) :=
        tendsto_finsetSum Finset.univ fun s _ => hcoord s true
      have hconst : ∀ n, ∑ s : S, avgOcc M π S0 (φ n) s true = α := by
        intro n
        have hTpos : (0 : ℝ) < (φ n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        unfold avgOcc
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [occ_sum_true hN hk M π S0]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hTpos.ne']
      simp_rw [hconst] at hsum_tend
      exact tendsto_nhds_unique hsum_tend tendsto_const_nhds
    · intro s
      have hL : Filter.Tendsto
          (fun n => ∑ s' : S, ∑ a : Bool, avgOcc M π S0 (φ n) s' a * M.P s' a s)
          Filter.atTop (nhds (∑ s' : S, ∑ a : Bool, y s' a * M.P s' a s)) :=
        tendsto_finsetSum Finset.univ fun s' _ =>
          tendsto_finsetSum Finset.univ fun a _ => (hcoord s' a).mul_const (M.P s' a s)
      have hR : Filter.Tendsto (fun n => ∑ a : Bool, avgOcc M π S0 (φ n) s a)
          Filter.atTop (nhds (∑ a : Bool, y s a)) :=
        tendsto_finsetSum Finset.univ fun a _ => hcoord s a
      have hdiff_tend := hL.sub hR
      have hdiff_zero : Filter.Tendsto
          (fun n => (∑ s' : S, ∑ a : Bool, avgOcc M π S0 (φ n) s' a * M.P s' a s) -
            (∑ a : Bool, avgOcc M π S0 (φ n) s a))
          Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun n => 1 / ((φ n + 1 : ℕ) : ℝ)) ?_ ?_
        · intro n
          have hTpos : (0 : ℝ) < (φ n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
          have htele :
              (∑ s' : S, ∑ a : Bool, avgOcc M π S0 (φ n) s' a * M.P s' a s) -
                (∑ a : Bool, avgOcc M π S0 (φ n) s a) =
              (1 / ((φ n + 1 : ℕ) : ℝ)) *
                ((∑ a : Bool, occ M π S0 (φ n + 1) s a) - (∑ a : Bool, occ M π S0 0 s a)) := by
            unfold avgOcc
            have h1 : ∑ s' : S, ∑ a : Bool,
                ((1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1), occ M π S0 t s' a) *
                  M.P s' a s =
                (1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1),
                  ∑ a : Bool, occ M π S0 (t + 1) s a := by
              calc ∑ s' : S, ∑ a : Bool,
                      ((1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1), occ M π S0 t s' a) *
                        M.P s' a s
                  = (1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ s' : S, ∑ a : Bool,
                      ∑ t ∈ Finset.range (φ n + 1), occ M π S0 t s' a * M.P s' a s := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun s' _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun a _ => ?_
                        rw [mul_assoc, Finset.sum_mul]
                _ = (1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1),
                      ∑ s' : S, ∑ a : Bool, occ M π S0 t s' a * M.P s' a s := by
                        congr 1
                        trans ∑ s' : S, ∑ t ∈ Finset.range (φ n + 1), ∑ a : Bool,
                            occ M π S0 t s' a * M.P s' a s
                        · refine Finset.sum_congr rfl fun s' _ => Finset.sum_comm
                        · exact Finset.sum_comm
                _ = (1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1),
                      ∑ a : Bool, occ M π S0 (t + 1) s a := by
                        congr 1
                        refine Finset.sum_congr rfl fun t _ => occ_flow M π S0 t s
            have h2 : ∑ a : Bool, (1 / ((φ n + 1 : ℕ) : ℝ)) *
                  ∑ t ∈ Finset.range (φ n + 1), occ M π S0 t s a =
                (1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1),
                  ∑ a : Bool, occ M π S0 t s a := by
              rw [← Finset.mul_sum, Finset.sum_comm]
            rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun t => ∑ a : Bool, occ M π S0 t s a)]
          rw [htele, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((φ n + 1 : ℕ) : ℝ))]
          have hbd : ∀ t, 0 ≤ ∑ a : Bool, occ M π S0 t s a ∧ ∑ a : Bool, occ M π S0 t s a ≤ 1 := by
            intro t
            refine ⟨Finset.sum_nonneg fun a _ => occ_nonneg M π S0 t s a, ?_⟩
            have hle : ∑ a : Bool, occ M π S0 t s a ≤ ∑ s' : S, ∑ a : Bool, occ M π S0 t s' a :=
              Finset.single_le_sum (fun s' _ => Finset.sum_nonneg fun a _ => occ_nonneg M π S0 t s' a)
                (Finset.mem_univ s)
            linarith [occ_sum_one hN M π S0 t]
          have habs : |(∑ a : Bool, occ M π S0 (φ n + 1) s a) - (∑ a : Bool, occ M π S0 0 s a)| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [hbd (φ n + 1), hbd 0]
          calc (1 / ((φ n + 1 : ℕ) : ℝ)) *
                |(∑ a : Bool, occ M π S0 (φ n + 1) s a) - (∑ a : Bool, occ M π S0 0 s a)|
              ≤ (1 / ((φ n + 1 : ℕ) : ℝ)) * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
            _ = 1 / ((φ n + 1 : ℕ) : ℝ) := mul_one _
        · have hsucc : Filter.Tendsto (fun n : ℕ => φ n + 1) Filter.atTop Filter.atTop :=
            (Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
          have hinv : Filter.Tendsto (fun n : ℕ => ((((φ n + 1 : ℕ) : ℝ))⁻¹)) Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsucc)
          simpa [one_div] using hinv
      have heq0 := tendsto_nhds_unique hdiff_tend hdiff_zero
      linarith
    · have hsum_tend : Filter.Tendsto (fun n => ∑ s : S, ∑ a : Bool, avgOcc M π S0 (φ n) s a)
          Filter.atTop (nhds (∑ s : S, ∑ a : Bool, y s a)) :=
        tendsto_finsetSum Finset.univ fun s _ =>
          tendsto_finsetSum Finset.univ fun a _ => hcoord s a
      have hconst : ∀ n, ∑ s : S, ∑ a : Bool, avgOcc M π S0 (φ n) s a = 1 := by
        intro n
        have hTpos : (0 : ℝ) < (φ n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        unfold avgOcc
        simp_rw [← Finset.mul_sum]
        have h1 : ∑ s : S, ∑ a : Bool, ∑ t ∈ Finset.range (φ n + 1), occ M π S0 t s a =
            ∑ t ∈ Finset.range (φ n + 1), ∑ s : S, ∑ a : Bool, occ M π S0 t s a := by
          trans ∑ s : S, ∑ t ∈ Finset.range (φ n + 1), ∑ a : Bool, occ M π S0 t s a
          · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [h1]
        simp_rw [occ_sum_one hN M π S0]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact one_div_mul_cancel hTpos.ne'
      simp_rw [hconst] at hsum_tend
      exact tendsto_nhds_unique hsum_tend tendsto_const_nhds
    · intro s a
      exact (hyK s (Set.mem_univ s) a (Set.mem_univ a)).1
  have hobj_le : lpObjective M y ≤ Rrel M α := by
    unfold Rrel
    refine le_csSup ?_ ⟨y, hyF, rfl⟩
    refine ⟨rmax M, ?_⟩
    rintro v ⟨y', hy'F, rfl⟩
    exact lpObjective_le_rmax hy'F
  have hobj_tend : Filter.Tendsto (fun n => lpObjective M (avgOcc M π S0 (φ n)))
      Filter.atTop (nhds (lpObjective M y)) :=
    tendsto_finsetSum Finset.univ fun s _ =>
      tendsto_finsetSum Finset.univ fun a _ => (hcoord s a).const_mul (M.r s a)
  have hobj_eq : ∀ n, lpObjective M (avgOcc M π S0 (φ n)) =
      (1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1), hrReward M π S0 t := by
    intro n
    unfold lpObjective avgOcc
    simp_rw [hrReward_eq_lpObjective_occ, lpObjective]
    calc ∑ s : S, ∑ a : Bool, M.r s a *
            ((1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1), occ M π S0 t s a)
        = (1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ s : S, ∑ a : Bool,
            ∑ t ∈ Finset.range (φ n + 1), M.r s a * occ M π S0 t s a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← mul_assoc, mul_comm (M.r s a), mul_assoc, Finset.mul_sum]
      _ = (1 / ((φ n + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (φ n + 1),
            ∑ s : S, ∑ a : Bool, M.r s a * occ M π S0 t s a := by
              congr 1
              trans ∑ s : S, ∑ t ∈ Finset.range (φ n + 1), ∑ a : Bool, M.r s a * occ M π S0 t s a
              · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
              · exact Finset.sum_comm
  simp_rw [hobj_eq] at hobj_tend
  let u : ℕ → ℝ := fun T => (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, hrReward M π S0 t
  have hu_bdd : ∀ T, -rmax M ≤ u T ∧ u T ≤ rmax M := by
    intro T
    by_cases hT : T = 0
    · subst hT
      have h0 := rmax_nonneg M
      simp [u, h0]
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      have habs : |u T| ≤ rmax M := by
        unfold u
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T : ℝ))]
        calc (1 / (T : ℝ)) * |∑ t ∈ Finset.range T, hrReward M π S0 t|
            ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |hrReward M π S0 t| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, rmax M :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => abs_hrReward_le_rmax hN M π S0 t)
                (by positivity)
          _ = rmax M := by simp [hTpos.ne']
      exact abs_le.mp habs
  have hliminf_le : Rminus M π S0 ≤ lpObjective M y := by
    unfold Rminus cesaroLiminf
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ n in Filter.atTop, u (φ n + 1) ≤ lpObjective M y + ε := by
      have hlt : ∀ᶠ n in Filter.atTop, u (φ n + 1) < lpObjective M y + ε :=
        hobj_tend.eventually (gt_mem_nhds (by linarith))
      exact hlt.mono fun n hn => hn.le
    have hfreq : ∃ᶠ T in Filter.atTop, u T ≤ lpObjective M y + ε := by
      rw [Filter.frequently_atTop]
      intro M0
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
      let n := max N0 M0
      have hle : M0 ≤ φ n + 1 := by
        have h1 : n ≤ φ n := hφ_mono.id_le n
        omega
      exact ⟨φ n + 1, hle, hN0 n (le_max_left _ _)⟩
    have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
      Filter.isBoundedUnder_of ⟨-rmax M, fun T => (hu_bdd T).1⟩
    exact Filter.liminf_le_of_frequently_le hfreq hbdd_below
  exact hliminf_le.trans hobj_le

private lemma hrPolicy_nonempty {N k : ℕ} (hkN : k ≤ N) : Nonempty (HRPolicy S N k) := by
  let a0 : Fin N → Bool := fun i => decide (i.val < k)
  have ha0 : IsBudgetFeasible k a0 := by
    unfold IsBudgetFeasible
    have hfilt : (Finset.univ.filter fun i : Fin N => a0 i = true) =
        (Finset.univ.filter fun i : Fin N => i.val < k) := by
      ext i
      simp [a0]
    rw [hfilt]
    have hbij : (Finset.univ.filter fun i : Fin N => i.val < k).card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hkN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  exact ⟨{
    rule := fun _ _ _ a => if a = a0 then 1 else 0
    nonneg := fun _ _ _ a => by split_ifs <;> norm_num
    sum_one := fun _ _ _ => by simp [Finset.sum_ite_eq']
    budget := fun _ _ _ a ha => by
      split_ifs at ha with h
      · subst h; exact ha0
      · linarith
  }⟩

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {N k : ℕ} (hN : 1 ≤ N) (hk : (k : ℝ) = α * N) (S0 : Fin N → S) :
    Rstar M N k S0 ≤ Rrel M α := by
  have hkN : k ≤ N := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hlt : (k : ℝ) ≤ N := by nlinarith
    exact_mod_cast hlt
  haveI : Nonempty (HRPolicy S N k) := hrPolicy_nonempty hkN
  unfold Rstar
  exact ciSup_le fun π => Rminus_le_Rrel hN hk M π S0
