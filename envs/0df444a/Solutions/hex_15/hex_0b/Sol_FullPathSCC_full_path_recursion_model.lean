-- Prove2me | solution 1 for FullPathSCC.full_path_recursion_model
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T16:30:53.597774+00:00
-- url     : https://prove2.me/submissions/cd2d7219-3d2a-4763-9d51-eee47356d92b

import Mathlib
import Definitions.hex_72.hex_ea.Def_FullPathSCC_Model
import Definitions.hex_0d.hex_62.Def_FullPathSCC_Model_obj
import Definitions.hex_b0.hex_54.Def_FullPathSCC_Model_fullPathUtility

open FullPathSCC Model

private lemma inBox_next {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} (ht : t < M.N) {x : State S} (hx : M.InBox x) {a : ℝ × ℝ}
    (ha : AdmissibleAction x a) (j : S) : M.InBox (M.next t x a j) :=
  ⟨hM.gK_mem t ht x.1 x.2.1 x.2.2 a.1 a.2 hx.1 hx.2 ha.1 ha.2,
   hM.gT_mem t ht x.1 x.2.1 a.2 hx.1 hx.2 ha.2⟩

private lemma trajectory_inBox {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} {x : State S} (hx : M.InBox x) {π : Plan S} (hπ : M.PlanAdmissible t x π) :
    ∀ (n : ℕ), n ≤ M.N - t → ∀ ω : Fin n → S, M.InBox (M.trajectory t x π n ω) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    exact hx
  | succ n ih =>
    intro hn ω
    have hn' : n < M.N - t := Nat.lt_of_succ_le hn
    have htn : t + n < M.N := by omega
    have hbox : M.InBox (M.trajectory t x π n (Fin.init ω)) := ih hn'.le (Fin.init ω)
    have hadm : AdmissibleAction (M.trajectory t x π n (Fin.init ω)) (π n (Fin.init ω)) :=
      hπ n hn' (Fin.init ω)
    exact inBox_next M hM htn hbox hadm (ω (Fin.last n))

private lemma trajectory_cons {S : Type*} (M : Model S) (t : ℕ) (x : State S) (π : Plan S)
    (j : S) :
    ∀ (n : ℕ) (ω : Fin n → S),
      M.trajectory t x π (n + 1) (Fin.cons j ω) =
        M.trajectory (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) n ω := by
  intro n
  induction n with
  | zero =>
    intro ω
    have hinit : Fin.init (Fin.cons (α := fun _ => S) j ω) = Fin.elim0 :=
      Subsingleton.elim _ _
    simp [trajectory, hinit]
  | succ n ih =>
    intro ω
    have hinit : Fin.init (Fin.cons (α := fun _ => S) j ω) = Fin.cons j (Fin.init ω) := by
      ext i
      cases i using Fin.cases <;> simp [Fin.init]
    have hlast : (Fin.cons (α := fun _ => S) j ω) (Fin.last (n + 1)) = ω (Fin.last n) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have htime : t + (n + 1) = (t + 1) + n := by omega
    conv_lhs => unfold trajectory
    rw [hinit, hlast, ih (Fin.init ω), htime]
    rfl

private lemma planAdmissible_shift {S : Type*} (M : Model S) {t : ℕ} (ht : t < M.N)
    {x : State S} {π : Plan S} (hπ : M.PlanAdmissible t x π) (j : S) :
    M.PlanAdmissible (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) := by
  intro n hn ω
  have hn' : n + 1 < M.N - t := by omega
  have h := hπ (n + 1) hn' (Fin.cons j ω)
  rwa [trajectory_cons] at h

private def splitPathEquiv {S : Type*} {m d : ℕ} (h : m = d + 1) :
    (S × (Fin d → S)) ≃ (Fin m → S) where
  toFun p i := Fin.cons (α := fun _ => S) p.1 p.2 (i.cast h)
  invFun ω := (ω ⟨0, by omega⟩, fun i => ω ⟨i.1 + 1, by omega⟩)
  left_inv p := by
    rcases p with ⟨j, ω'⟩
    ext
    · change Fin.cons (α := fun _ => S) j ω' 0 = j
      simp
    · rename_i i
      change Fin.cons (α := fun _ => S) j ω' i.succ = ω' i
      simp
  right_inv ω := by
    ext i
    rcases i with ⟨k, hk⟩
    cases k with
    | zero =>
      change Fin.cons (α := fun _ => S) (ω ⟨0, by omega⟩) (fun r => ω ⟨r.1 + 1, by omega⟩) 0 = _
      simp
    | succ k =>
      change Fin.cons (α := fun _ => S) (ω ⟨0, by omega⟩) (fun r => ω ⟨r.1 + 1, by omega⟩)
        (Fin.succ ⟨k, by omega⟩) = _
      exact Fin.cons_succ _ _ _

private lemma pathPrefix_splitPathEquiv_succ {S : Type*} {m d : ℕ} (h : m = d + 1)
    (j : S) (ω' : Fin d → S) (k : ℕ) (hk : k + 1 ≤ m) :
    pathPrefix (splitPathEquiv h (j, ω')) (k + 1) hk =
      Fin.cons j (pathPrefix ω' k (by omega)) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change Fin.cons (α := fun _ => S) j ω' 0 = j
    exact Fin.cons_zero _ _
  | succ r =>
    change Fin.cons (α := fun _ => S) j ω' (Fin.succ ⟨r.1, by omega⟩) = ω' ⟨r.1, by omega⟩
    exact Fin.cons_succ _ _ _

private lemma pathProb_split {S : Type*} (M : Model S) {t : ℕ} (ht : t < M.N)
    (x : State S) (π : Plan S) (j : S) (ω' : Fin (M.N - (t + 1)) → S) :
    M.pathProb t x π (splitPathEquiv (by omega : M.N - t = M.N - (t + 1) + 1) (j, ω')) =
      M.p x.2.2 j x.2.1 *
        M.pathProb (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) ω' := by
  have hm : M.N - t = M.N - (t + 1) + 1 := by omega
  unfold pathProb
  rw [← (finCongr hm).symm.prod_comp]
  rw [Fin.prod_univ_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  have hval : ((finCongr hm).symm k.succ : ℕ) = k.1 + 1 := rfl
  have heval : splitPathEquiv hm (j, ω') ((finCongr hm).symm k.succ) = ω' k := by
    change Fin.cons (α := fun _ => S) j ω' k.succ = ω' k
    simp
  have hpref :
      pathPrefix (splitPathEquiv hm (j, ω')) ((finCongr hm).symm k.succ)
        ((finCongr hm).symm k.succ).isLt.le =
      Fin.cons j (pathPrefix ω' k k.isLt.le) := by
    simpa [hval] using pathPrefix_splitPathEquiv_succ hm j ω' k (by omega)
  have htraj :
      M.trajectory t x π ((finCongr hm).symm k.succ)
        (pathPrefix (splitPathEquiv hm (j, ω')) ((finCongr hm).symm k.succ)
          ((finCongr hm).symm k.succ).isLt.le) =
      M.trajectory (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) k
        (pathPrefix ω' k k.isLt.le) := by
    rw [hpref]
    exact trajectory_cons M t x π j k (pathPrefix ω' k k.isLt.le)
  rw [htraj, heval]

private lemma pathUtility_split {S : Type*} (M : Model S) {t : ℕ} (ht : t < M.N)
    (x : State S) (π : Plan S) (j : S) (ω' : Fin (M.N - (t + 1)) → S) :
    M.pathUtility t x π (splitPathEquiv (by omega : M.N - t = M.N - (t + 1) + 1) (j, ω')) =
      M.U t (π 0 Fin.elim0).1 +
        M.β * M.pathUtility (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) ω' := by
  have hm : M.N - t = M.N - (t + 1) + 1 := by omega
  unfold pathUtility
  rw [← (finCongr hm).symm.sum_comp]
  rw [Fin.sum_univ_succ]
  have hfirst :
      M.β ^ (((finCongr hm).symm 0 : Fin (M.N - t)) : ℕ) *
        M.U (t + ((finCongr hm).symm 0 : Fin (M.N - t)))
          (π ((finCongr hm).symm 0)
            (pathPrefix (splitPathEquiv hm (j, ω')) ((finCongr hm).symm 0)
              ((finCongr hm).symm 0).isLt.le)).1 =
      M.U t (π 0 Fin.elim0).1 := by
    have hpref :
        pathPrefix (splitPathEquiv hm (j, ω')) 0 (by omega) = Fin.elim0 :=
      Subsingleton.elim _ _
    simp [hpref]
  have hrest :
      ∑ k : Fin (M.N - (t + 1)),
        M.β ^ (((finCongr hm).symm k.succ : Fin (M.N - t)) : ℕ) *
          M.U (t + ((finCongr hm).symm k.succ : Fin (M.N - t)))
            (π ((finCongr hm).symm k.succ)
              (pathPrefix (splitPathEquiv hm (j, ω')) ((finCongr hm).symm k.succ)
                ((finCongr hm).symm k.succ).isLt.le)).1 =
      M.β * ∑ k : Fin (M.N - (t + 1)),
        M.β ^ (k : ℕ) * M.U (t + 1 + k) (shiftPlan π j k (pathPrefix ω' k k.isLt.le)).1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hpref :
        pathPrefix (splitPathEquiv hm (j, ω')) (k.1 + 1) (by omega) =
          Fin.cons j (pathPrefix ω' k k.isLt.le) :=
      pathPrefix_splitPathEquiv_succ hm j ω' k (by omega)
    have hact :
        π ((finCongr hm).symm k.succ)
          (pathPrefix (splitPathEquiv hm (j, ω')) ((finCongr hm).symm k.succ)
            ((finCongr hm).symm k.succ).isLt.le) =
        shiftPlan π j k (pathPrefix ω' k k.isLt.le) := by
      change π (k.1 + 1) (pathPrefix (splitPathEquiv hm (j, ω')) (k.1 + 1) (by omega)) = _
      rw [hpref]
      rfl
    have hval : ((finCongr hm).symm k.succ : ℕ) = k.1 + 1 := rfl
    have htime : t + (k.1 + 1) = t + 1 + k.1 := by omega
    rw [hact]
    simp only [hval, htime, pow_succ', mul_assoc]
  have hterm_traj :
      M.trajectory t x π (M.N - t) (splitPathEquiv hm (j, ω')) =
        M.trajectory (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) (M.N - (t + 1)) ω' := by
    have h_eq : ∀ {m : ℕ} (h : m = M.N - (t + 1) + 1),
        M.trajectory t x π m (splitPathEquiv h (j, ω')) =
          M.trajectory t x π (M.N - (t + 1) + 1) (Fin.cons j ω') := by
      intro m h
      subst h
      rfl
    rw [h_eq hm, trajectory_cons]
  rw [hfirst, hrest, hterm_traj, hm, pow_succ']
  ring

private lemma pathProb_nonneg {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} (_ht : t ≤ M.N) {x : State S} (hx : M.InBox x) {π : Plan S}
    (hπ : M.PlanAdmissible t x π) (ω : Fin (M.N - t) → S) :
    0 ≤ M.pathProb t x π ω := by
  unfold pathProb
  apply Finset.prod_nonneg
  intro n _
  have hbox := trajectory_inBox M hM hx hπ n n.isLt.le (pathPrefix ω n n.isLt.le)
  exact hM.p_nonneg _ _ _ hbox.2

private lemma sum_pathProb_eq_one {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing) :
    ∀ (d : ℕ) (t : ℕ), M.N - t = d → t ≤ M.N →
      ∀ (x : State S), M.InBox x → ∀ (π : Plan S), M.PlanAdmissible t x π →
        ∑ ω : Fin (M.N - t) → S, M.pathProb t x π ω = 1 := by
  intro d
  induction d with
  | zero =>
    intro t hd _ x _ π _
    letI : Unique (Fin (M.N - t) → S) :=
      ⟨⟨fun n => absurd n.isLt (by omega)⟩, fun ω => funext fun n => absurd n.isLt (by omega)⟩
    rw [Fintype.sum_unique]
    unfold pathProb
    exact Finset.prod_eq_one (fun n _ => absurd n.isLt (by omega))
  | succ d ih =>
    intro t hd ht x hx π hπ
    have hlt : t < M.N := by omega
    have hd' : M.N - (t + 1) = d := by omega
    have hm : M.N - t = M.N - (t + 1) + 1 := by omega
    rw [← (splitPathEquiv hm).sum_comp]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : S,
        ∑ ω' : Fin (M.N - (t + 1)) → S, M.pathProb t x π (splitPathEquiv hm (j, ω')) =
          M.p x.2.2 j x.2.1 := by
      intro j
      simp_rw [pathProb_split M hlt x π j]
      rw [← Finset.mul_sum]
      have hbox' : M.InBox (M.next t x (π 0 Fin.elim0) j) :=
        inBox_next M hM hlt hx (hπ 0 (by omega) Fin.elim0) j
      have hadm' : M.PlanAdmissible (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) :=
        planAdmissible_shift M hlt hπ j
      rw [ih (t + 1) hd' hlt (M.next t x (π 0 Fin.elim0) j) hbox' (shiftPlan π j) hadm', mul_one]
    simp_rw [hinner]
    exact hM.p_sum x.2.2 x.2.1 hx.2

private lemma sum_pathProb_mul_exp_pos {S : Type*} [Fintype S] (M : Model S) (hM : M.Standing)
    {t : ℕ} (ht : t ≤ M.N) {x : State S} (hx : M.InBox x) {π : Plan S}
    (hπ : M.PlanAdmissible t x π) :
    0 < ∑ ω : Fin (M.N - t) → S,
      M.pathProb t x π ω * Real.exp (-(M.kt t) * M.pathUtility t x π ω) := by
  have hsum1 : ∑ ω : Fin (M.N - t) → S, M.pathProb t x π ω = 1 :=
    sum_pathProb_eq_one M hM (M.N - t) t rfl ht x hx π hπ
  have hex : ∃ ω : Fin (M.N - t) → S, M.pathProb t x π ω ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ ω : Fin (M.N - t) → S, M.pathProb t x π ω = 0 :=
      Finset.sum_eq_zero (fun ω _ => h ω)
    linarith
  rcases hex with ⟨ω₀, hω₀⟩
  have hω₀_pos : 0 < M.pathProb t x π ω₀ :=
    lt_of_le_of_ne (pathProb_nonneg M hM ht hx hπ ω₀) (Ne.symm hω₀)
  exact Finset.sum_pos'
    (fun ω _ => mul_nonneg (pathProb_nonneg M hM ht hx hπ ω) (Real.exp_pos _).le)
    ⟨ω₀, Finset.mem_univ _, mul_pos hω₀_pos (Real.exp_pos _)⟩

theorem solution {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S] (M : Model S)
    (hM : M.Standing) (t : ℕ) (ht : t < M.N) (x : State S) (hx : M.InBox x) (π : Plan S)
    (hπ : M.PlanAdmissible t x π) :
    M.fullPathUtility t x π =
      M.U t (π 0 Fin.elim0).1 - 1 / M.kt t * Real.log (∑ j : S, M.p x.2.2 j x.2.1 *
        Real.exp (-(M.kt t) * M.β *
          M.fullPathUtility (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j))) := by
  have hkt_pos : 0 < M.kt t := mul_pos hM.k_pos (pow_pos hM.β_pos t)
  have hkt_ne : M.kt t ≠ 0 := hkt_pos.ne'
  have hkt_succ : M.kt (t + 1) = M.kt t * M.β := by
    unfold kt
    rw [pow_succ]
    ring
  set A : S → ℝ := fun j =>
    ∑ ω' : Fin (M.N - (t + 1)) → S,
      M.pathProb (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) ω' *
        Real.exp (-(M.kt (t + 1)) *
          M.pathUtility (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) ω')
  have hA_pos : ∀ j : S, 0 < A j := fun j =>
    sum_pathProb_mul_exp_pos M hM ht
      (inBox_next M hM ht hx (hπ 0 (by omega) Fin.elim0) j)
      (planAdmissible_shift M ht hπ j)
  have hexp_eq : ∀ j : S,
      Real.exp (-(M.kt t) * M.β *
        M.fullPathUtility (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j)) = A j := by
    intro j
    unfold fullPathUtility
    have h_alg :
        -(M.kt t) * M.β * (-(1 / M.kt (t + 1)) * Real.log (A j)) = Real.log (A j) := by
      rw [hkt_succ]
      field_simp [hkt_ne, hM.β_pos.ne']
    change Real.exp (-(M.kt t) * M.β * (-(1 / M.kt (t + 1)) * Real.log (A j))) = A j
    rw [h_alg, Real.exp_log (hA_pos j)]
  have h_outer_pos : 0 < ∑ j : S, M.p x.2.2 j x.2.1 * A j := by
    have hex : ∃ j : S, M.p x.2.2 j x.2.1 ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : ∑ j : S, M.p x.2.2 j x.2.1 = 0 := Finset.sum_eq_zero (fun j _ => h j)
      linarith [hM.p_sum x.2.2 x.2.1 hx.2]
    rcases hex with ⟨j₀, hj₀⟩
    have hj₀_pos : 0 < M.p x.2.2 j₀ x.2.1 :=
      lt_of_le_of_ne (hM.p_nonneg x.2.2 j₀ x.2.1 hx.2) (Ne.symm hj₀)
    exact Finset.sum_pos'
      (fun j _ => mul_nonneg (hM.p_nonneg x.2.2 j x.2.1 hx.2) (hA_pos j).le)
      ⟨j₀, Finset.mem_univ _, mul_pos hj₀_pos (hA_pos j₀)⟩
  have hm : M.N - t = M.N - (t + 1) + 1 := by omega
  have hsum_eq :
      ∑ ω : Fin (M.N - t) → S,
        M.pathProb t x π ω * Real.exp (-(M.kt t) * M.pathUtility t x π ω) =
      Real.exp (-(M.kt t) * M.U t (π 0 Fin.elim0).1) * ∑ j : S, M.p x.2.2 j x.2.1 * A j := by
    rw [← (splitPathEquiv hm).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω' _
    rw [pathProb_split M ht x π j ω', pathUtility_split M ht x π j ω']
    have harg :
        -(M.kt t) * (M.U t (π 0 Fin.elim0).1 +
          M.β * M.pathUtility (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) ω') =
        -(M.kt t) * M.U t (π 0 Fin.elim0).1 +
          -(M.kt (t + 1)) *
            M.pathUtility (t + 1) (M.next t x (π 0 Fin.elim0) j) (shiftPlan π j) ω' := by
      rw [hkt_succ]
      ring
    rw [harg, Real.exp_add]
    ring
  simp_rw [hexp_eq]
  unfold fullPathUtility
  rw [hsum_eq, Real.log_mul (Real.exp_pos _).ne' h_outer_pos.ne', Real.log_exp]
  field_simp [hkt_ne]
  ring
