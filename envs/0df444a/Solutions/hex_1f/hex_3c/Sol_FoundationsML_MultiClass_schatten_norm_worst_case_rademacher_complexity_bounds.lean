-- Prove2me | solution 1 for FoundationsML.MultiClass.schatten_norm_worst_case_rademacher_complexity_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:58.501103+00:00
-- url     : https://prove2.me/submissions/70025b9b-9081-44a7-94b0-53c15a49b465

import Mathlib
import Theorems.hex_96.hex_c2.Thm_FoundationsML_MultiClass_rademacher_equal_coefficient_khintchine_lower_bound

open Finset Matrix

namespace P8Aux

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma rad_cov {I : Type} [Fintype I] [DecidableEq I] (a b : I) :
    ∑ ε : I → Bool, sgn (ε a) * sgn (ε b) = if a = b then (2 : ℝ) ^ Fintype.card I else 0 := by
  split_ifs with hab
  · subst hab
    simp [sgn_sq, Fintype.card_fun, Fintype.card_bool]
  · let fl : (I → Bool) ≃ (I → Bool) :=
      { toFun := fun ε => Function.update ε a (!(ε a))
        invFun := fun ε => Function.update ε a (!(ε a))
        left_inv := fun ε => by funext k; by_cases hk : k = a <;> simp [Function.update, hk]
        right_inv := fun ε => by funext k; by_cases hk : k = a <;> simp [Function.update, hk] }
    have h := fl.sum_comp (fun ε => sgn (ε a) * sgn (ε b))
    have hneg : ∀ ε : I → Bool, sgn ((fl ε) a) * sgn ((fl ε) b) = -(sgn (ε a) * sgn (ε b)) := by
      intro ε
      have hb : (fl ε) b = ε b := by simp [fl, Function.update, Ne.symm hab]
      have ha : (fl ε) a = !(ε a) := by simp [fl]
      rw [ha, hb]; cases ε a <;> cases ε b <;> simp [sgn]
    simp only [hneg, sum_neg_distrib] at h
    linarith

lemma sum_sqrt_le {α : Type} (s : Finset α) (Y : α → ℝ) (hY : ∀ a, 0 ≤ Y a) :
    ∑ a ∈ s, Real.sqrt (Y a) ≤ Real.sqrt (s.card * ∑ a ∈ s, Y a) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := s) (f := fun a => Real.sqrt (Y a))
  simpa [Real.sq_sqrt (hY _)] using this
lemma sum_rpow_le {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (r : ℝ) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : (∑ a ∈ s, f a) ^ r ≤ ∑ a ∈ s, f a ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a) (sum_nonneg fun b _ => hf b) hr0.le hr1).trans
      (by linarith)

lemma l2_le_lp {c : ℕ} (a : Fin c → ℝ) (ha : ∀ j, 0 ≤ a j) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Real.sqrt (∑ j, a j ^ 2) ≤ (∑ j, a j ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h := sum_rpow_le univ (fun j => a j ^ 2) (fun j => sq_nonneg _) (p / 2) (by positivity)
    (by linarith)
  have e : ∀ j, (a j ^ 2) ^ (p / 2) = a j ^ p := by
    intro j
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha j)]; norm_num; ring_nf
  simp only [e] at h
  have hS : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have := Real.rpow_le_rpow (Real.rpow_nonneg hS _) h (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul hS, show p / 2 * (1 / p) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow] at this
  exact this

lemma transport1 (n c : ℕ) :
    ∑ ε : Fin n × Fin c → Bool, |∑ a, sgn (ε a)| = ∑ ε : Fin (n * c) → Bool, |∑ k, sgn (ε k)| := by
  let e := (finProdFinEquiv : Fin n × Fin c ≃ Fin (n * c))
  rw [← (e.arrowCongr (Equiv.refl Bool)).sum_comp]
  refine sum_congr rfl fun ε _ => ?_
  congr 1
  rw [← e.sum_comp]
  simp [Equiv.arrowCongr_apply]

lemma rad_sq {I : Type} [Fintype I] [DecidableEq I] (y : I → ℝ) :
    ∑ ε : I → Bool, (∑ a, sgn (ε a) * y a) ^ 2 = (2 : ℝ) ^ Fintype.card I * ∑ a, y a ^ 2 := by
  have e : ∀ ε : I → Bool, (∑ a, sgn (ε a) * y a) ^ 2 =
      ∑ a, ∑ b, (sgn (ε a) * sgn (ε b)) * (y a * y b) := by
    intro ε; rw [sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (I → Bool))) (t := (univ : Finset I))]
  simp_rw [← sum_mul, rad_cov, ite_mul, zero_mul]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq univ a, if_pos (mem_univ _)]; ring

lemma eig_nonneg {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) (k : Fin c) :
    0 ≤ (isHermitian_conjTranspose_mul_self W).eigenvalues k :=
  (posSemidef_conjTranspose_mul_self W).eigenvalues_nonneg k

lemma eig_sum {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) :
    ∑ k, (isHermitian_conjTranspose_mul_self W).eigenvalues k = ∑ r, ∑ j, W r j ^ 2 := by
  have h := (isHermitian_conjTranspose_mul_self W).trace_eq_sum_eigenvalues
  have h' : ∑ k, (isHermitian_conjTranspose_mul_self W).eigenvalues k = (Wᴴ * W).trace := by
    rw [h]; simp
  rw [h', trace]
  simp only [Matrix.diag, mul_apply, conjTranspose_apply, star_trivial]
  rw [sum_comm]; simp [sq]

lemma eig_dichotomy {c : ℕ} (A : Matrix (Fin c) (Fin c) ℝ) (hA : A.IsHermitian) (t : ℝ)
    (h : A * A = t • A) (k : Fin c) : hA.eigenvalues k = 0 ∨ hA.eigenvalues k = t := by
  have hv := hA.mulVec_eigenvectorBasis k
  have hv0 : (⇑(hA.eigenvectorBasis k) : Fin c → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| hA.eigenvectorBasis.orthonormal.ne_zero k
  set v : Fin c → ℝ := ⇑(hA.eigenvectorBasis k)
  set l := hA.eigenvalues k
  have h2 : (A * A) *ᵥ v = (l * l) • v := by
    rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul]
  rw [h, smul_mulVec, hv, smul_smul] at h2
  have h3 : (t * l - l * l) • v = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · have : l * (t - l) = 0 := by linarith
    rcases mul_eq_zero.1 this with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (by linarith)
  · exact absurd h4 hv0

lemma sch_of_sq {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) (t : ℝ) (ht : 0 ≤ t) (q : ℝ) (hq : 0 < q)
    (h : (Wᴴ * W) * (Wᴴ * W) = t • (Wᴴ * W)) :
    ∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ q =
      t ^ (q - 1) * ∑ r, ∑ j, W r j ^ 2 := by
  rw [← eig_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rcases eig_dichotomy _ _ t h k with h0 | ht'
  · rw [h0, Real.zero_rpow hq.ne', mul_zero]
  · rw [ht']
    rcases ht.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hq.ne', mul_zero]
    · rw [Real.rpow_sub_one hpos.ne']; field_simp

lemma frob_le {d c : ℕ} (W : Matrix (Fin d) (Fin c) ℝ) (p : ℝ) (hp : 1 ≤ p) :
    Real.sqrt (∑ r, ∑ j, W r j ^ 2) ≤ (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p) := by
  set l := (isHermitian_conjTranspose_mul_self W).eigenvalues with hl
  have hl0 : ∀ k, 0 ≤ l k := eig_nonneg W
  have hp0 : 0 < p := by linarith
  rw [← eig_sum]
  split_ifs with hp2
  · rw [one_mul]
    have h := l2_le_lp (fun k => Real.sqrt (l k)) (fun k => Real.sqrt_nonneg _) p hp hp2
    have e1 : ∀ k, Real.sqrt (l k) ^ 2 = l k := fun k => Real.sq_sqrt (hl0 k)
    have e2 : ∀ k, Real.sqrt (l k) ^ p = l k ^ (p / 2) := fun k => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hl0 k)]; congr 1; ring
    simp only [e1, e2] at h
    exact h
  · push Not at hp2
    set S := univ.filter (fun k => l k ≠ 0) with hS
    have hsum1 : ∑ k, l k = ∑ k ∈ S, l k := (sum_filter_ne_zero _).symm
    have hsum2 : ∑ k, l k ^ (p / 2) = ∑ k ∈ S, l k ^ (p / 2) := by
      rw [hS, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · push Not at hk; rw [hk, Real.zero_rpow (by positivity)]
    have hcard : (S.card : ℝ) ≤ (min c d : ℕ) := by
      have h1 := (isHermitian_conjTranspose_mul_self W).rank_eq_card_non_zero_eigs
      rw [rank_conjTranspose_mul_self] at h1
      have h2 : S.card = W.rank := by rw [h1, Fintype.card_subtype]
      have h3 : W.rank ≤ min c d := le_min (by simpa using W.rank_le_card_width)
        (by simpa using W.rank_le_card_height)
      exact_mod_cast h2 ▸ h3
    have hq : 1 ≤ p / 2 := by linarith
    have hpm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := S) (f := l) hq
      (fun k _ => hl0 k)
    rw [hsum1, hsum2]
    have hA0 : 0 ≤ ∑ k ∈ S, l k := sum_nonneg fun k _ => hl0 k
    have hB0 : 0 ≤ ∑ k ∈ S, l k ^ (p / 2) := sum_nonneg fun k _ => Real.rpow_nonneg (hl0 k) _
    rw [Real.sqrt_eq_rpow]
    calc (∑ k ∈ S, l k) ^ (1 / 2 : ℝ) = ((∑ k ∈ S, l k) ^ (p / 2)) ^ (1 / p) := by
          rw [← Real.rpow_mul hA0]; congr 1; field_simp
      _ ≤ ((S.card : ℝ) ^ (p / 2 - 1) * ∑ k ∈ S, l k ^ (p / 2)) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) hpm (by positivity)
      _ = (S.card : ℝ) ^ (1 / 2 - 1 / p) * (∑ k ∈ S, l k ^ (p / 2)) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB0, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 2; field_simp
      _ ≤ ((min c d : ℕ) : ℝ) ^ (1 / 2 - 1 / p) * (∑ k ∈ S, l k ^ (p / 2)) ^ (1 / p) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB0 _)
          apply Real.rpow_le_rpow (Nat.cast_nonneg _) hcard
          rw [sub_nonneg]; exact one_div_le_one_div_of_le (by norm_num) hp2.le
      _ = _ := by push_cast; rfl

end P8Aux

open P8Aux

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (x : Fin n → Fin d → ℝ)
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 ≤ Λ) :
    let B : ℝ := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => Real.sqrt (∑ r, x i r ^ 2))
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let rad : (Fin n × Fin c → Fin n × Fin c) → ℝ := fun V =>
      (∑ ε : Fin n × Fin c → Bool,
        ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
          ∑ a, (if ε a then (1 : ℝ) else -1) * ∑ r, W.1 r (V a).2 * x (V a).1 r) /
        2 ^ (n * c) / (n * c)
    (∀ V, rad V ≤ Λ * B / Real.sqrt (n * c) *
        (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p))) ∧
    (∃ V, Λ * B / Real.sqrt (2 * n * c) ≤ rad V) := by
  intro B sch rad
  have hp0 : 0 < p := by linarith
  have hsg : ∀ b : Bool, (if b then (1 : ℝ) else -1) = sgn b := fun _ => rfl
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup'
    (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty) (fun i => Real.sqrt (∑ r, x i r ^ 2))
  have hB : ∀ i, Real.sqrt (∑ r, x i r ^ 2) ≤ B :=
    fun i => le_sup' (fun i => Real.sqrt (∑ r, x i r ^ 2)) (mem_univ i)
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans (hB i0)
  have hBsq : ∀ i, ∑ r, x i r ^ 2 ≤ B ^ 2 := fun i => (Real.sqrt_le_left hB0).1 (hB i)
  have hx0 : ∑ r, x i0 r ^ 2 = B ^ 2 := by
    have h : B = Real.sqrt (∑ r, x i0 r ^ 2) := hi0
    rw [h, Real.sq_sqrt (sum_nonneg fun r _ => sq_nonneg _)]
  set κ : ℝ := if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p) with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; split_ifs <;> positivity
  have hrpow : ∀ t : ℝ, 0 ≤ t → t ^ (p / 2 - 1) * t = t ^ (p / 2) := by
    intro t ht
    rcases ht.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (by positivity)]
    · rw [Real.rpow_sub_one hpos.ne']; field_simp
  have hsch0 : sch 0 = 0 := by
    have h0 : ∑ k, ((isHermitian_conjTranspose_mul_self (0 : Matrix (Fin d) (Fin c) ℝ)).eigenvalues k)
        ^ (p / 2) = 0 := by
      rw [sch_of_sq (0 : Matrix (Fin d) (Fin c) ℝ) 0 le_rfl (p / 2) (by positivity) (by simp)]; simp
    show (∑ k, ((isHermitian_conjTranspose_mul_self (0 : Matrix (Fin d) (Fin c) ℝ)).eigenvalues k)
        ^ (p / 2)) ^ (1 / p) = 0
    rw [h0, Real.zero_rpow (one_div_pos.2 hp0).ne']
  haveI : Nonempty {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ} := ⟨⟨0, by rw [hsch0]; exact hΛ⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : (Fin n × Fin c → Bool) → (Fin n × Fin c → Fin n × Fin c) →
      Matrix (Fin d) (Fin c) ℝ, ∀ ε V r j,
        M ε V r j = ∑ a, sgn (ε a) * (if (V a).2 = j then x (V a).1 r else 0) :=
    ⟨fun ε V r j => ∑ a, sgn (ε a) * (if (V a).2 = j then x (V a).1 r else 0), fun _ _ _ _ => rfl⟩
  have hval : ∀ (ε : Fin n × Fin c → Bool) (V : Fin n × Fin c → Fin n × Fin c) (W : Matrix (Fin d) (Fin c) ℝ),
      ∑ a, sgn (ε a) * ∑ r, W r (V a).2 * x (V a).1 r = ∑ r, ∑ j, W r j * M ε V r j := by
    intro ε V W
    simp only [hM, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [mul_ite, mul_zero]
    rw [sum_ite_eq, if_pos (mem_univ _)]; ring
  have hcs : ∀ (W N : Fin d → Fin c → ℝ), ∑ r, ∑ j, W r j * N r j ≤
      Real.sqrt (∑ r, ∑ j, W r j ^ 2) * Real.sqrt (∑ r, ∑ j, N r j ^ 2) := by
    intro W N
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun q : Fin d × Fin c => W q.1 q.2)
      (fun q => N q.1 q.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simpa using h
  have hup : ∀ (ε : Fin n × Fin c → Bool) (V : Fin n × Fin c → Fin n × Fin c) (W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ}),
      ∑ a, sgn (ε a) * ∑ r, W.1 r (V a).2 * x (V a).1 r ≤
        κ * Λ * Real.sqrt (∑ r, ∑ j, M ε V r j ^ 2) := by
    intro ε V W
    rw [hval]
    refine (hcs _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact (frob_le W.1 p hp).trans (mul_le_mul_of_nonneg_left W.2 hκ0)
  have hbdd : ∀ (ε : Fin n × Fin c → Bool) (V : Fin n × Fin c → Fin n × Fin c), BddAbove (Set.range fun W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ} =>
      ∑ a, sgn (ε a) * ∑ r, W.1 r (V a).2 * x (V a).1 r) :=
    fun ε V => ⟨_, Set.forall_mem_range.2 fun W => hup ε V W⟩
  have hNpos : (0 : ℝ) < (n : ℝ) * c := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have h2N : (0 : ℝ) < 2 ^ (n * c) := by positivity
  have hcardE : ((univ : Finset (Fin n × Fin c → Bool)).card : ℝ) = 2 ^ (n * c) := by
    simp [Fintype.card_bool]
  refine ⟨fun V => ?_, ?_⟩
  · -- upper bound
    simp only [rad, hsg]
    have hMsq : ∑ ε : Fin n × Fin c → Bool, ∑ r, ∑ j, M ε V r j ^ 2 ≤
        2 ^ (n * c) * ((n : ℝ) * c * B ^ 2) := by
      rw [sum_comm]
      simp_rw [sum_comm (s := (univ : Finset (Fin n × Fin c → Bool))) (t := (univ : Finset (Fin c)))]
      simp only [hM]
      simp_rw [rad_sq]
      simp only [Fintype.card_prod, Fintype.card_fin]
      simp_rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ h2N.le
      calc ∑ r, ∑ j, ∑ a : Fin n × Fin c, (if (V a).2 = j then x (V a).1 r else 0) ^ 2
          = ∑ r, ∑ a : Fin n × Fin c, ∑ j, (if (V a).2 = j then x (V a).1 r else 0) ^ 2 :=
            sum_congr rfl fun r _ => sum_comm
        _ = ∑ a : Fin n × Fin c, ∑ r, ∑ j, (if (V a).2 = j then x (V a).1 r else 0) ^ 2 := sum_comm
        _ = ∑ a : Fin n × Fin c, ∑ r, x (V a).1 r ^ 2 := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun r _ => ?_
            simp_rw [ite_pow, zero_pow two_ne_zero]
            rw [sum_ite_eq, if_pos (mem_univ _)]
        _ ≤ ∑ _a : Fin n × Fin c, B ^ 2 := sum_le_sum fun a _ => hBsq _
        _ = (n : ℝ) * c * B ^ 2 := by simp
    have hsup : ∑ ε : Fin n × Fin c → Bool, (⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
        ∑ a, sgn (ε a) * ∑ r, W.1 r (V a).2 * x (V a).1 r) ≤
        κ * Λ * ∑ ε : Fin n × Fin c → Bool, Real.sqrt (∑ r, ∑ j, M ε V r j ^ 2) := by
      rw [mul_sum]; exact sum_le_sum fun ε _ => ciSup_le fun W => hup ε V W
    set N : ℝ := (n : ℝ) * c with hNdef
    set sN := Real.sqrt N with hsN
    have hsN0 : 0 < sN := Real.sqrt_pos.2 hNpos
    have hNs : N = sN * sN := (Real.mul_self_sqrt hNpos.le).symm
    have hsq : ∑ ε : Fin n × Fin c → Bool, Real.sqrt (∑ r, ∑ j, M ε V r j ^ 2) ≤
        2 ^ (n * c) * (sN * B) := by
      refine (sum_sqrt_le univ _ (fun ε => sum_nonneg fun r _ =>
        sum_nonneg fun j _ => sq_nonneg _)).trans ?_
      rw [hcardE]
      calc Real.sqrt (2 ^ (n * c) * ∑ ε, ∑ r, ∑ j, M ε V r j ^ 2)
          ≤ Real.sqrt (2 ^ (n * c) * (2 ^ (n * c) * (N * B ^ 2))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hMsq h2N.le)
        _ = 2 ^ (n * c) * (sN * B) := by
            rw [show (2 : ℝ) ^ (n * c) * (2 ^ (n * c) * (N * B ^ 2)) =
              (2 ^ (n * c) * B) ^ 2 * N by ring]
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    rw [div_div, div_le_iff₀ (by positivity)]
    calc _ ≤ κ * Λ * (2 ^ (n * c) * (sN * B)) :=
          hsup.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg hκ0 hΛ))
      _ = Λ * B / sN * κ * (2 ^ (n * c) * N) := by
          rw [hNs]; field_simp
  · -- lower bound
    set j0 : Fin c := ⟨0, hc⟩
    refine ⟨fun _ => (i0, j0), ?_⟩
    simp only [rad, hsg]
    have hpt : ∀ ε : Fin n × Fin c → Bool, Λ * B * |∑ a, sgn (ε a)| ≤
        ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
          ∑ a, sgn (ε a) * ∑ r, W.1 r j0 * x i0 r := by
      intro ε
      set S := ∑ a, sgn (ε a) with hS
      rcases hB0.eq_or_lt with hB00 | hBpos
      · rw [← hB00, mul_zero, zero_mul]
        refine le_trans ?_ (le_ciSup (hbdd ε (fun _ => (i0, j0))) ⟨0, by rw [hsch0]; exact hΛ⟩)
        simp
      · set s : ℝ := if 0 ≤ S then 1 else -1 with hsdef
        have hs2 : s * s = 1 := by rw [hsdef]; split_ifs <;> norm_num
        have hsS : S * s = |S| := by
          rw [hsdef]; split_ifs with h
          · rw [mul_one, abs_of_nonneg h]
          · push Not at h; rw [abs_of_neg h]; ring
        set W0 : Matrix (Fin d) (Fin c) ℝ := fun r j => if j = j0 then s * (Λ / B) * x i0 r else 0
          with hW0
        have hsum2 : ∑ r, s * (Λ / B) * x i0 r * (s * (Λ / B) * x i0 r) = Λ ^ 2 := by
          have : ∀ r, s * (Λ / B) * x i0 r * (s * (Λ / B) * x i0 r) =
              (s * s) * (Λ / B) ^ 2 * x i0 r ^ 2 := fun r => by ring
          simp_rw [this]; rw [← mul_sum, hx0, hs2]; field_simp
        have hW0sq : ∑ r, ∑ j, W0 r j ^ 2 = Λ ^ 2 := by
          rw [← hsum2]
          refine sum_congr rfl fun r _ => ?_
          simp only [hW0]
          simp_rw [ite_pow, zero_pow two_ne_zero]
          rw [sum_ite_eq', if_pos (mem_univ _)]; ring
        have hA : W0ᴴ * W0 = Λ ^ 2 • single j0 j0 (1 : ℝ) := by
          ext j k
          rw [mul_apply]
          simp only [conjTranspose_apply, star_trivial]
          simp only [Matrix.smul_apply, single_apply, hW0, smul_eq_mul]
          by_cases hj : j = j0 <;> by_cases hk : k = j0
          · simp only [hj, hk, if_true, and_self, mul_one]; exact hsum2
          · simp [hj, hk, Ne.symm hk]
          · simp [hj, hk, Ne.symm hj]
          · simp [hj, hk, Ne.symm hj]
        have hAA : (W0ᴴ * W0) * (W0ᴴ * W0) = Λ ^ 2 • (W0ᴴ * W0) := by
          simp only [hA, Matrix.smul_mul, Matrix.mul_smul, single_mul_single_same, mul_one, smul_smul]
        have hsch : sch W0 = Λ := by
          have h1 := sch_of_sq W0 (Λ ^ 2) (sq_nonneg _) (p / 2) (by positivity) hAA
          rw [hW0sq, hrpow _ (sq_nonneg _)] at h1
          show (∑ k, ((isHermitian_conjTranspose_mul_self W0).eigenvalues k) ^ (p / 2)) ^ (1 / p) = Λ
          rw [h1, ← Real.rpow_mul (sq_nonneg _), show p / 2 * (1 / p) = (1 / 2 : ℝ) by field_simp,
            ← Real.sqrt_eq_rpow, Real.sqrt_sq hΛ]
        refine le_trans ?_ (le_ciSup (hbdd ε (fun _ => (i0, j0))) ⟨W0, le_of_eq hsch⟩)
        show Λ * B * |S| ≤ ∑ a, sgn (ε a) * ∑ r, W0 r j0 * x i0 r
        have hv : ∑ r, W0 r j0 * x i0 r = s * (Λ / B) * B ^ 2 := by
          simp only [hW0, if_true]
          have : ∀ r, s * (Λ / B) * x i0 r * x i0 r = s * (Λ / B) * x i0 r ^ 2 := fun r => by ring
          simp_rw [this]; rw [← mul_sum, hx0]
        rw [hv, ← sum_mul, ← hS, ← hsS]
        apply le_of_eq; field_simp
    have hsum : Λ * B * (∑ δ : Fin (n * c) → Bool, |∑ k, sgn (δ k)|) ≤
        ∑ ε : Fin n × Fin c → Bool, ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
          ∑ a, sgn (ε a) * ∑ r, W.1 r j0 * x i0 r := by
      rw [← transport1, mul_sum]; exact sum_le_sum fun ε _ => hpt ε
    have hK := FoundationsML.MultiClass.rademacher_equal_coefficient_khintchine_lower_bound (n * c)
    simp only [hsg] at hK
    rw [le_div_iff₀ h2N] at hK
    push_cast at hK
    rw [div_div, le_div_iff₀ (by positivity)]
    have hh : Real.sqrt ((n : ℝ) * c / 2) * Real.sqrt (2 * n * c) = (n : ℝ) * c := by
      rw [← Real.sqrt_mul (by positivity), show (n : ℝ) * c / 2 * (2 * n * c) = ((n : ℝ) * c) ^ 2 by ring,
        Real.sqrt_sq hNpos.le]
    have h2s : 0 < Real.sqrt (2 * n * c) := Real.sqrt_pos.2 (by nlinarith)
    set a := Real.sqrt ((n : ℝ) * c / 2) with ha
    set b := Real.sqrt (2 * (n : ℝ) * c) with hb
    have hab : (n : ℝ) * c = a * b := hh.symm
    calc Λ * B / b * (2 ^ (n * c) * (n * c))
        = Λ * B * (a * 2 ^ (n * c)) := by
          rw [hab]; field_simp
      _ ≤ Λ * B * (∑ δ : Fin (n * c) → Bool, |∑ k, sgn (δ k)|) :=
          mul_le_mul_of_nonneg_left hK (mul_nonneg hΛ hB0)
      _ ≤ _ := hsum
