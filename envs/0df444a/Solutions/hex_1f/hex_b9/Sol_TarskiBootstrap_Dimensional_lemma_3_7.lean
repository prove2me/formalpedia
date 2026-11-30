-- Prove2me | solution 1 for TarskiBootstrap.Dimensional.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:27:30.468137+00:00
-- url     : https://prove2.me/submissions/71564246-1d4b-46df-bcc3-77b871aa081d

import Theorems.hex_4b.hex_87.Thm_TarskiBootstrap_Dimensional_lemma_3_6
import Theorems.hex_71.hex_ff.Thm_TarskiBootstrap_Dimensional_piKron_norm_le
import Theorems.hex_89.hex_01.Thm_TarskiBootstrap_Dimensional_norm_submatrix_equiv
import Definitions.hex_e5.hex_26.Def_TarskiBootstrap_Dimensional_PerronProjection
import Definitions.hex_da.hex_83.Def_TarskiBootstrap_Dimensional_ImageAdversary


open scoped Matrix
open scoped RealInnerProductSpace

open TarskiBootstrap.Dimensional

/-- Finite tensor product of matrices. -/
noncomputable def TBD2_kron {T S : Type*} [Fintype T] (M : T → Matrix S S ℝ) :
    Matrix (T → S) (T → S) ℝ :=
  fun f g => ∏ j, M j (f j) (g j)

lemma TBD2_kron_mul {T S : Type*} [Fintype T] [DecidableEq T] [Fintype S]
    (M N : T → Matrix S S ℝ) :
    TBD2_kron M * TBD2_kron N = TBD2_kron (fun j => M j * N j) := by
  ext f g
  simp only [TBD2_kron, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma TBD2_kron_symm {T S : Type*} [Fintype T] (M : T → Matrix S S ℝ)
    (h : ∀ j, (M j).IsSymm) : (TBD2_kron M).IsSymm := by
  ext f g
  simp only [Matrix.transpose_apply, TBD2_kron]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (h j).apply (f j) (g j)

lemma TBD2_kron_norm {T S : Type*} [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    (M : T → Matrix S S ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (TBD2_kron M)‖ ≤
      ∏ j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M j)‖ :=
  piKron_norm_le M

lemma TBD2_selfadj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (h : A.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, y⟫ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]

lemma TBD2_norm_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
  rw [map_mul]; exact norm_mul_le _ _

lemma TBD2_norm_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [map_one]; exact ContinuousLinearMap.norm_id_le

lemma TBD2_proj_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hs : A.IsSymm)
    (hi : A * A = A) (y : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A y‖ ^ 2 = ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫ := by
  rw [← real_inner_self_eq_norm_sq, TBD2_selfadj A hs, ← ContinuousLinearMap.mul_apply,
    ← map_mul, hi]

lemma TBD2_proj_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hs : A.IsSymm)
    (hi : A * A = A) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  have h1 := TBD2_proj_sq A hs hi y
  have h2 := real_inner_le_norm y (Matrix.toEuclideanCLM (𝕜 := ℝ) A y)
  have h3 := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) A y)
  have h4 := norm_nonneg y
  nlinarith

lemma TBD2_norm_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
  have h := Matrix.l2_opNorm_conjTranspose (𝕜 := ℝ) M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

lemma TBD2_J_apply {S : Type*} [Fintype S] [DecidableEq S] (v z : EuclideanSpace ℝ S) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (perronProjection v) z = ⟪v, z⟫ • v := by
  ext f
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, perronProjection,
    PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul, Finset.mul_sum, WithLp.ofLp_smul, Pi.smul_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

lemma TBD2_JA {S : Type*} [Fintype S] [DecidableEq S] (v : EuclideanSpace ℝ S) (hv : ‖v‖ = 1)
    (A : Matrix S S ℝ) (hA : A.IsSymm) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (perronProjection v * A)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  rw [map_mul, ContinuousLinearMap.mul_apply, TBD2_J_apply, norm_smul, hv, mul_one,
    ← TBD2_selfadj A hA, Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

lemma TBD2_J_symm {S : Type*} (v : S → ℝ) : (perronProjection v).IsSymm := by
  ext f g
  simp only [Matrix.transpose_apply, perronProjection]
  ring

lemma TBD2_J_idem {S : Type*} [Fintype S] [DecidableEq S] (v : EuclideanSpace ℝ S)
    (hv : ‖v‖ = 1) : perronProjection v * perronProjection v = perronProjection v := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := S) (𝕜 := ℝ))
  rw [map_mul]
  ext1 z
  rw [ContinuousLinearMap.mul_apply, TBD2_J_apply, TBD2_J_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one]

lemma TBD2_sandwich {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]
    (E Q : T → Matrix ι ι ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hEs : ∀ i, (E i).IsSymm) (hEi : ∀ i, E i * E i = E i)
    (hQ : ∀ i, Q i = E i * Q i * E i)
    (hQn : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i)‖ ≤ δ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, Q i)‖ ≤
      δ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, E i)‖ := by
  set EE := Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, E i) with hEE
  have hEEn : 0 ≤ ‖EE‖ := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  set w := Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, Q i) z with hw
  have hsumsq : ∀ y, ∑ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) y‖ ^ 2 ≤ ‖EE‖ * ‖y‖ ^ 2 := by
    intro y
    simp_rw [TBD2_proj_sq _ (hEs _) (hEi _)]
    rw [← inner_sum, ← ContinuousLinearMap.sum_apply, ← map_sum, ← hEE]
    calc ⟪y, EE y⟫ ≤ ‖y‖ * ‖EE y‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖EE‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (EE.le_opNorm y) (norm_nonneg _)
      _ = ‖EE‖ * ‖y‖ ^ 2 := by ring
  have hterm : ∀ i, ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i) z⟫ ≤
      δ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) w‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) z‖) := by
    intro i
    have hqi : Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i) z =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (E i)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) z)) := by
      conv_lhs => rw [hQ i]
      rw [map_mul, map_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    rw [hqi, ← TBD2_selfadj _ (hEs i)]
    calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) w‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) z)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) w‖ *
          (δ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) z‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hQn i) (norm_nonneg _))
      _ = _ := by ring
  set a : T → ℝ := fun i => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) w‖
  set b : T → ℝ := fun i => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i) z‖
  have h1 : ‖w‖ ^ 2 ≤ δ * ∑ i, a i * b i := by
    have hw' : w = ∑ i, Matrix.toEuclideanCLM (𝕜 := ℝ) (Q i) z := by
      rw [hw, map_sum, ContinuousLinearMap.sum_apply]
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hw']
    rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm i
  have h2 : ∑ i, a i * b i ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have ha : √(∑ i, a i ^ 2) ≤ √‖EE‖ * ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul hEEn]
    exact Real.sqrt_le_sqrt (hsumsq w)
  have hb : √(∑ i, b i ^ 2) ≤ √‖EE‖ * ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul hEEn]
    exact Real.sqrt_le_sqrt (hsumsq z)
  have h3 : ‖w‖ ^ 2 ≤ δ * ‖EE‖ * ‖z‖ * ‖w‖ := by
    have hs := Real.mul_self_sqrt hEEn
    calc ‖w‖ ^ 2 ≤ δ * (√(∑ i, a i ^ 2) * √(∑ i, b i ^ 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hδ)
      _ ≤ δ * ((√‖EE‖ * ‖w‖) * (√‖EE‖ * ‖z‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hδ
          exact mul_le_mul ha hb (Real.sqrt_nonneg _) (by positivity)
      _ = δ * ‖EE‖ * ‖z‖ * ‖w‖ := by
          rw [show δ * ((√‖EE‖ * ‖w‖) * (√‖EE‖ * ‖z‖)) =
            δ * (√‖EE‖ * √‖EE‖) * ‖z‖ * ‖w‖ by ring, hs]
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

lemma TBD2_overlap_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (E : Fin m → Matrix ι ι ℝ)
    (hsymm : ∀ i, (E i).IsSymm) (hidem : ∀ i, E i * E i = E i)
    (a : ℕ → ℝ) (hpositive : ∀ i, 0 < a i) (hsummable : Summable a)
    (hoverlap : ∀ i j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (E i * E j)‖ ≤ a (Nat.dist i.val j.val)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, E i)‖ ≤ a 0 + 2 * ∑' i : ℕ, a (i + 1) := by
  let e := Fintype.equivFin ι
  let A : Fin m → Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ :=
    fun i => (E i).submatrix e.symm e.symm
  have hAmul : ∀ i j, A i * A j = (E i * E j).submatrix e.symm e.symm := fun i j =>
    Matrix.submatrix_mul_equiv _ _ _ _ _
  have h := lemma_3_6 _ m A (fun i => (hsymm i).submatrix _)
    (fun i => by rw [hAmul, hidem]) a hpositive hsummable
    (fun i j => by rw [hAmul, norm_submatrix_equiv]; exact hoverlap i j)
  have hs : (∑ i, A i) = (∑ i, E i).submatrix e.symm e.symm := by
    ext p q; simp [A, Matrix.sum_apply]
  rw [hs, norm_submatrix_equiv] at h
  exact h

lemma TBD2_const : (1 : ℝ) + 2 * (1 - 1 / √2)⁻¹ = 5 + 2 * √2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 1 < √2 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : 1 - 1 / √2 = (√2 - 1) / √2 := by field_simp
  have hne : √2 - 1 ≠ 0 := by linarith
  rw [h1, inv_div, mul_div_assoc', show 2 * √2 / (√2 - 1) = 4 + 2 * √2 by
    rw [div_eq_iff hne]; nlinarith]
  ring

theorem TBD_analytic {S : Type*} [Fintype S] [DecidableEq S] (t : ℕ+)
    (P G : Fin (t : ℕ) → Matrix S S ℝ) (v : EuclideanSpace ℝ S) (δ : ℝ) (hδ : 0 ≤ δ)
    (hPsymm : ∀ j, (P j).IsSymm) (hPidem : ∀ j, P j * P j = P j)
    (hG : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (G i)‖ ≤ δ)
    (hv : ‖v‖ = 1)
    (hPv : ∀ j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (P j) v‖ ≤ 1 / Real.sqrt 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (∑ i : Fin (t : ℕ), ((fun f g => ∏ j : Fin (t : ℕ),
        if j < i then P j (f j) (g j)
        else if j = i then G j (f j) (g j)
        else perronProjection v (f j) (g j)) : Matrix (Fin (t : ℕ) → S) (Fin (t : ℕ) → S) ℝ))‖ ≤
      (5 + 2 * Real.sqrt 2) * δ := by
  set J : Matrix S S ℝ := perronProjection v with hJ
  have hJs : J.IsSymm := TBD2_J_symm _
  have hJi : J * J = J := TBD2_J_idem v hv
  have hJn : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J‖ ≤ 1 := by
    have := TBD2_JA v hv 1 Matrix.isSymm_one
    rw [mul_one, map_one, ContinuousLinearMap.one_apply, hv] at this
    exact this
  have hJP : ∀ j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J * P j)‖ ≤ 1 / √2 :=
    fun j => (TBD2_JA v hv (P j) (hPsymm j)).trans (hPv j)
  have hPn : ∀ j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (P j)‖ ≤ 1 :=
    fun j => TBD2_proj_norm _ (hPsymm j) (hPidem j)
  let qf : Fin (t : ℕ) → Fin (t : ℕ) → Matrix S S ℝ :=
    fun i j => if j < i then P j else if j = i then G j else J
  let ef : Fin (t : ℕ) → Fin (t : ℕ) → Matrix S S ℝ :=
    fun i j => if j < i then P j else if j = i then 1 else J
  have hefn : ∀ i l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ef i l)‖ ≤ 1 := by
    intro i l
    simp only [ef]
    split_ifs
    exacts [hPn l, TBD2_norm_one, hJn]
  have hEs : ∀ i, (TBD2_kron (ef i)).IsSymm := fun i => TBD2_kron_symm _ fun j => by
    simp only [ef]; split_ifs
    exacts [hPsymm j, Matrix.isSymm_one, hJs]
  have hEi : ∀ i, TBD2_kron (ef i) * TBD2_kron (ef i) = TBD2_kron (ef i) := by
    intro i
    rw [TBD2_kron_mul]
    congr 1; funext j
    simp only [ef]; split_ifs
    exacts [hPidem j, mul_one 1, hJi]
  have hQ : ∀ i, TBD2_kron (qf i) = TBD2_kron (ef i) * TBD2_kron (qf i) * TBD2_kron (ef i) := by
    intro i
    rw [TBD2_kron_mul, TBD2_kron_mul]
    congr 1; funext j
    simp only [ef, qf]; split_ifs
    · rw [hPidem, hPidem]
    · rw [one_mul, mul_one]
    · rw [hJi, hJi]
  have hQn : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (TBD2_kron (qf i))‖ ≤ δ := by
    intro i
    refine (TBD2_kron_norm _).trans ?_
    calc ∏ j, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (qf i j)‖ ≤ ∏ j, (if j = i then δ else 1) := by
          refine Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => ?_)
          rcases lt_trichotomy j i with h | h | h
          · simp only [qf, if_pos h, if_neg (ne_of_lt h)]; exact hPn j
          · subst h; simp only [qf, lt_irrefl, if_false, if_true]; exact hG j
          · simp only [qf, if_neg (not_lt.2 h.le), if_neg (ne_of_gt h)]; exact hJn
      _ = δ := by simp
  -- the overlap envelope
  let a : ℕ → ℝ := fun d => if d = 0 then 1 else (1 / √2) ^ (d - 1)
  have hlt : 1 / √2 < 1 := by
    rw [div_lt_one (by positivity)]
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hapos : ∀ d, 0 < a d := fun d => by simp only [a]; split_ifs <;> positivity
  have hg : Summable (fun i : ℕ => (1 / √2) ^ i) :=
    summable_geometric_of_lt_one (by positivity) hlt
  have hasucc : ∀ i : ℕ, a (i + 1) = (1 / √2) ^ i := fun i => by simp [a]
  have hasum : Summable a := (summable_nat_add_iff 1).mp (by simp only [hasucc]; exact hg)
  have hle : ∀ r s : Fin (t : ℕ), r ≤ s →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (TBD2_kron (ef r) * TBD2_kron (ef s))‖ ≤
        a (Nat.dist r.val s.val) := by
    intro r s hrs
    rw [TBD2_kron_mul]
    refine (TBD2_kron_norm _).trans ?_
    calc ∏ l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ef r l * ef s l)‖ ≤
          ∏ l, (if r < l ∧ l < s then 1 / √2 else 1) := by
          refine Finset.prod_le_prod (fun l _ => norm_nonneg _) (fun l _ => ?_)
          by_cases hl : r < l ∧ l < s
          · rw [if_pos hl]
            have e1 : ef r l = J := by
              simp only [ef, if_neg (not_lt.2 hl.1.le), if_neg (ne_of_gt hl.1)]
            have e2 : ef s l = P l := by simp only [ef, if_pos hl.2]
            rw [e1, e2]; exact hJP l
          · rw [if_neg hl]
            exact (TBD2_norm_mul_le _ _).trans
              (mul_le_one₀ (hefn r l) (norm_nonneg _) (hefn s l))
      _ = (1 / √2) ^ (Finset.Ioo r s).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2
          ext l; simp
      _ ≤ a (Nat.dist r.val s.val) := by
          rw [Fin.card_Ioo, Nat.dist_eq_sub_of_le (Fin.le_def.mp hrs)]
          simp only [a]
          split_ifs with h0
          · rw [show (s : ℕ) - r - 1 = 0 by omega]; simp
          · exact le_refl _
  have hov : ∀ i j : Fin (t : ℕ),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (TBD2_kron (ef i) * TBD2_kron (ef j))‖ ≤
        a (Nat.dist i.val j.val) := by
    intro i j
    rcases le_total i j with h | h
    · exact hle i j h
    · have ht : TBD2_kron (ef i) * TBD2_kron (ef j) =
          (TBD2_kron (ef j) * TBD2_kron (ef i))ᵀ := by
        rw [Matrix.transpose_mul, (hEs i).eq, (hEs j).eq]
      rw [ht, TBD2_norm_transpose, Nat.dist_comm]
      exact hle j i h
  have hEn : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, TBD2_kron (ef i))‖ ≤ 5 + 2 * √2 := by
    have h := TBD2_overlap_sum (t : ℕ) (fun i => TBD2_kron (ef i)) hEs hEi a hapos hasum hov
    have h0 : a 0 = 1 := by simp [a]
    rw [h0] at h
    simp only [hasucc] at h
    rw [tsum_geometric_of_lt_one (by positivity) hlt, TBD2_const] at h
    exact h
  have key := TBD2_sandwich (fun i => TBD2_kron (ef i)) (fun i => TBD2_kron (qf i)) δ hδ
    hEs hEi hQ hQn
  have hfin : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, TBD2_kron (qf i))‖ ≤ (5 + 2 * √2) * δ := by
    have := mul_le_mul_of_nonneg_left hEn hδ
    linarith
  have hsum : (∑ i : Fin (t : ℕ), ((fun f g => ∏ j : Fin (t : ℕ),
        if j < i then P j (f j) (g j)
        else if j = i then G j (f j) (g j)
        else perronProjection v (f j) (g j)) : Matrix (Fin (t : ℕ) → S) (Fin (t : ℕ) → S) ℝ)) =
      ∑ i, TBD2_kron (qf i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    funext f g
    simp only [TBD2_kron, qf]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  calc _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (∑ i, TBD2_kron (qf i))‖ := by
        rw [← hsum]; rfl
    _ ≤ _ := hfin



open scoped Matrix

open TarskiBootstrap.Dimensional

open scoped Classical

section D1Chain

variable {n k t : ℕ+}

lemma D1_fn_spec (f : Fin (t : ℕ) → (Grid n k → Grid n k)) (x : Blocks n k t) :
    firstNonfixed f x ≤ (t : ℕ) ∧
    (∀ j : Fin (t : ℕ), j.val < firstNonfixed f x → f j (x j) = x j) ∧
    (∀ j : Fin (t : ℕ), f j (x j) ≠ x j → firstNonfixed f x ≤ j.val) ∧
    (∀ h : firstNonfixed f x < (t : ℕ),
      f ⟨_, h⟩ (x ⟨_, h⟩) ≠ x ⟨_, h⟩) := by
  unfold firstNonfixed
  dsimp only
  split_ifs with h
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_of_lt (Finset.min' _ h).isLt
    · intro j hj
      by_contra hne
      have hmem : j ∈ Finset.univ.filter (fun i => f i (x i) ≠ x i) := by simp [hne]
      have := Finset.min'_le _ _ hmem
      exact absurd hj (not_lt.mpr (by exact_mod_cast this))
    · intro j hne
      have hmem : j ∈ Finset.univ.filter (fun i => f i (x i) ≠ x i) := by simp [hne]
      exact_mod_cast Finset.min'_le _ _ hmem
    · intro _
      have hm := Finset.min'_mem _ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simpa using hm
  · refine ⟨le_rfl, ?_, ?_, ?_⟩
    · intro j _
      by_contra hne
      exact h ⟨j, by simp [hne]⟩
    · intro j hne
      exact absurd ⟨j, by simp [hne]⟩ h
    · intro hlt
      exact absurd hlt (lt_irrefl _)

lemma D1_fn_eq (f : Fin (t : ℕ) → (Grid n k → Grid n k)) (x : Blocks n k t) (s : ℕ)
    (hs : s ≤ (t : ℕ)) (hfix : ∀ j : Fin (t : ℕ), j.val < s → f j (x j) = x j)
    (hnon : ∀ j : Fin (t : ℕ), j.val = s → f j (x j) ≠ x j) :
    firstNonfixed f x = s := by
  obtain ⟨h1, h2, h3, h4⟩ := D1_fn_spec f x
  rcases lt_trichotomy (firstNonfixed f x) s with hlt | heq | hgt
  · have hlt' : firstNonfixed f x < (t : ℕ) := lt_of_lt_of_le hlt hs
    exact absurd (hfix ⟨_, hlt'⟩ hlt) (h4 hlt')
  · exact heq
  · have hst : s < (t : ℕ) := lt_of_lt_of_le hgt h1
    have := h3 ⟨s, hst⟩ (hnon ⟨s, hst⟩ rfl)
    simp at this
    omega

lemma D1_chain_block (A : Set (Grid n k)) (f : Fin (t : ℕ) → (Grid n k → Grid n k))
    (x : Blocks n k t) (i : Fin (t : ℕ))
    (hfix : ∀ j : Fin (t : ℕ), j < i → f j (x j) = x j) :
    chain A f x i = f i (x i) := by
  obtain ⟨h1, h2, h3, h4⟩ := D1_fn_spec f x
  have hs : i.val ≤ firstNonfixed f x := by
    by_contra hlt
    push Not at hlt
    have hlt' : firstNonfixed f x < (t : ℕ) := lt_trans hlt i.isLt
    exact h4 hlt' (hfix ⟨_, hlt'⟩ (by exact_mod_cast hlt))
  unfold chain
  dsimp only
  split_ifs with ha hb
  · exact (h2 i ha).symm
  · rfl
  all_goals omega

lemma D1_chain_congr (A : Set (Grid n k)) (f g : Fin (t : ℕ) → (Grid n k → Grid n k))
    (x : Blocks n k t)
    (hagree : ∀ j : Fin (t : ℕ), j.val ≤ firstNonfixed f x → f j (x j) = g j (x j)) :
    chain A f x = chain A g x := by
  obtain ⟨h1, h2, h3, h4⟩ := D1_fn_spec f x
  have hg : firstNonfixed g x = firstNonfixed f x := by
    apply D1_fn_eq g x _ h1
    · intro j hj
      rw [← hagree j hj.le]
      exact h2 j hj
    · intro j hj
      rw [← hagree j hj.le]
      have hlt : firstNonfixed f x < (t : ℕ) := hj ▸ j.isLt
      have := h4 hlt
      have hjeq : j = ⟨_, hlt⟩ := Fin.ext hj
      subst hjeq
      exact this
  funext i
  unfold chain
  dsimp only
  rw [hg]
  split_ifs with ha hb
  · rfl
  · exact hagree i hb.le
  · rfl
  · rfl

end D1Chain

lemma D1_fixedPoint_spec {X : Type*} [Nonempty X] (f : X → X) (h : ∃ x, f x = x) :
    f (fixedPoint f) = fixedPoint f := by
  unfold fixedPoint
  rw [dif_pos h]
  exact h.choose_spec

lemma D1_fixedPoint_eq {X : Type*} [Nonempty X] (f : X → X) (h : ∃! x, f x = x) (y : X)
    (hy : f y = y) : fixedPoint f = y :=
  h.unique (D1_fixedPoint_spec f h.exists) hy

lemma D1_norm_inst {ι : Type*} [Fintype ι] (i1 i2 : DecidableEq ι) (M : Matrix ι ι ℝ) :
    ‖@Matrix.toEuclideanCLM ℝ ι _ _ i1 M‖ = ‖@Matrix.toEuclideanCLM ℝ ι _ _ i2 M‖ := by
  cases Subsingleton.elim i1 i2; rfl

lemma D1_tt {S : Type*} [DecidableEq S] (t : ℕ+) (Γ₀ : Matrix S S ℝ) (v : S → ℝ) (i : Fin (t : ℕ))
    (f g : Fin (t : ℕ) → S) :
    tensorTerm t Γ₀ v i f g = ∏ j : Fin (t : ℕ),
      (if j < i then (if f j = g j then (1 : ℝ) else 0)
      else if j = i then Γ₀ (f j) (g j)
      else perronProjection v (f j) (g j)) := by
  unfold tensorTerm
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> rfl

/-- The diagonal projection onto instances fixing the query block `x j`. -/
noncomputable def D1P {n k t : ℕ+} {F : Set (Grid n k → Grid n k)} (x : Blocks n k t)
    (j : Fin (t : ℕ)) : Matrix F F ℝ :=
  Matrix.diagonal (fun a : F => if a.val (x j) = x j then 1 else 0)

section D1Mask

variable {n k : ℕ+} (t : ℕ+) (F : Set (Grid n k → Grid n k))

lemma D1_mask (A : Set (Grid n k))
    (hF : ∀ f : F, Monotone f.val ∧ ∃! x, f.val x = x)
    (Γ₀ : Matrix F F ℝ)
    (hΓ₀ : NonnegativeAdversary (fun f : F => fixedPoint f.val) Γ₀)
    (v : F → ℝ) (x : Blocks n k t) (i : Fin (t : ℕ)) (f g : Fin (t : ℕ) → F) :
    tensorTerm t Γ₀ v i f g * queryMask (chainOnFamily t A F) x f g =
      ∏ j : Fin (t : ℕ), (if j < i then D1P x j (f j) (g j)
        else if j = i then (Γ₀ ⊙ queryMask (fun f : F => f.val) (x j)) (f j) (g j)
        else perronProjection v (f j) (g j)) := by
  rw [D1_tt]
  by_cases h1 : ∃ j, j < i ∧ f j ≠ g j
  · obtain ⟨j, hji, hne⟩ := h1
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hne]), zero_mul]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, D1P, Matrix.diagonal_apply_ne _ hne]
  push Not at h1
  by_cases h2 : ∃ j, j < i ∧ (f j).val (x j) ≠ x j
  · obtain ⟨m, hmi, hne⟩ := h2
    have hrhs : (∏ j : Fin (t : ℕ), (if j < i then D1P x j (f j) (g j)
        else if j = i then (Γ₀ ⊙ queryMask (fun f : F => f.val) (x j)) (f j) (g j)
        else perronProjection v (f j) (g j))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ m)
      have hne' : (g m).val (x m) ≠ x m := h1 m hmi ▸ hne
      simp [hmi, D1P, h1 m hmi, hne, hne']
    rw [hrhs]
    have hch : chainOnFamily t A F f x = chainOnFamily t A F g x := by
      unfold chainOnFamily
      apply D1_chain_congr
      intro j hj
      have hs := (D1_fn_spec (fun i => (f i).val) x).2.2.1 m hne
      have hjm : j < i := by
        have : j.val < i.val := by omega
        exact this
      rw [h1 j hjm]
    simp [queryMask, hch]
  push Not at h2
  have hg2 : ∀ j, j < i → (g j).val (x j) = x j := fun j hj => by
    rw [← h1 j hj]; exact h2 j hj
  -- rewrite the right side as tensorTerm times the local mask
  have hrhs : (∏ j : Fin (t : ℕ), (if j < i then D1P x j (f j) (g j)
        else if j = i then (Γ₀ ⊙ queryMask (fun f : F => f.val) (x j)) (f j) (g j)
        else perronProjection v (f j) (g j))) =
      (∏ j : Fin (t : ℕ), (if j < i then (if f j = g j then (1 : ℝ) else 0)
        else if j = i then Γ₀ (f j) (g j)
        else perronProjection v (f j) (g j))) *
        queryMask (fun f : F => f.val) (x i) (f i) (g i) := by
    rw [show queryMask (fun f : F => f.val) (x i) (f i) (g i) =
        ∏ j : Fin (t : ℕ), (if j = i then queryMask (fun f : F => f.val) (x i) (f i) (g i)
          else 1) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hji : j < i
    · have hne : j ≠ i := ne_of_lt hji
      simp [hji, hne, D1P, h1 j hji, h2 j hji, hg2 j hji]
    · by_cases hje : j = i
      · subst hje
        simp [Matrix.hadamard_apply]
      · simp [hji, hje]
  rw [hrhs]
  by_cases hb : (f i).val (x i) = x i ∧ (g i).val (x i) = x i
  · have hz : Γ₀ (f i) (g i) = 0 := by
      apply hΓ₀.2.2
      simp only
      rw [D1_fixedPoint_eq _ (hF (f i)).2 _ hb.1, D1_fixedPoint_eq _ (hF (g i)).2 _ hb.2]
    have : (∏ j : Fin (t : ℕ), (if j < i then (if f j = g j then (1 : ℝ) else 0)
        else if j = i then Γ₀ (f j) (g j)
        else perronProjection v (f j) (g j))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hz]
    rw [this, zero_mul, zero_mul]
  · congr 1
    by_cases he : (f i).val (x i) = (g i).val (x i)
    · have hch : chainOnFamily t A F f x = chainOnFamily t A F g x := by
        unfold chainOnFamily
        apply D1_chain_congr
        intro j hj
        rcases lt_trichotomy j i with hlt | heq | hgt
        · rw [h1 j hlt]
        · subst heq; exact he
        · exfalso
          have hi : i.val < firstNonfixed (fun i => (f i).val) x := by
            have : i.val < j.val := hgt
            omega
          have hfi := (D1_fn_spec (fun i => (f i).val) x).2.1 i hi
          exact hb ⟨hfi, by rw [← he]; exact hfi⟩
      simp [queryMask, hch, he]
    · have hch : chainOnFamily t A F f x ≠ chainOnFamily t A F g x := by
        intro hc
        apply he
        have e1 := D1_chain_block A (fun i => (f i).val) x i h2
        have e2 := D1_chain_block A (fun i => (g i).val) x i hg2
        unfold chainOnFamily at hc
        rw [← e1, ← e2, hc]
      simp [queryMask, hch, he]

end D1Mask

section D1Proj

variable {n k t : ℕ+} {F : Set (Grid n k → Grid n k)}

lemma D1P_symm (x : Blocks n k t) (j : Fin (t : ℕ)) : (D1P (F := F) x j).IsSymm := by
  unfold D1P Matrix.IsSymm
  rw [Matrix.diagonal_transpose]

lemma D1P_idem (x : Blocks n k t) (j : Fin (t : ℕ)) :
    D1P (F := F) x j * D1P x j = D1P x j := by
  unfold D1P
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  split_ifs <;> norm_num

lemma D1_Pv (hF : ∀ f : F, Monotone f.val ∧ ∃! x, f.val x = x)
    (Γ₀ : Matrix F F ℝ)
    (hΓ₀ : NonnegativeAdversary (fun f : F => fixedPoint f.val) Γ₀)
    (v : EuclideanSpace ℝ F) (hvunit : ‖v‖ = 1)
    (hveigen : Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀ v = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀‖ • v)
    (hpos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀‖)
    (x : Blocks n k t) (j : Fin (t : ℕ)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D1P (F := F) x j) v‖ ≤ 1 / Real.sqrt 2 := by
  set d : F → ℝ := fun a => if a.val (x j) = x j then 1 else 0 with hd
  set R : Matrix F F ℝ := Matrix.diagonal (fun a => 1 - d a) with hR
  have hPdef : D1P (F := F) x j = Matrix.diagonal d := rfl
  have hPGP : D1P (F := F) x j * Γ₀ * D1P x j = 0 := by
    ext a b
    rw [hPdef, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [hd, Matrix.zero_apply]
    split_ifs with ha hb
    · have hz : Γ₀ a b = 0 := by
        apply hΓ₀.2.2
        simp only
        rw [D1_fixedPoint_eq _ (hF a).2 _ ha, D1_fixedPoint_eq _ (hF b).2 _ hb]
      rw [hz]; ring
    all_goals ring
  have hPR : D1P (F := F) x j + R = 1 := by
    rw [hPdef, hR, Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1
    funext a
    ring
  have hPG : D1P (F := F) x j * Γ₀ = D1P x j * Γ₀ * R := by
    calc D1P (F := F) x j * Γ₀ = D1P x j * Γ₀ * (D1P x j + R) := by rw [hPR, mul_one]
      _ = D1P x j * Γ₀ * D1P x j + D1P x j * Γ₀ * R := by rw [mul_add]
      _ = _ := by rw [hPGP, zero_add]
  set μ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀‖ with hμ
  set Pc := Matrix.toEuclideanCLM (𝕜 := ℝ) (D1P (F := F) x j) with hPc
  set Rc := Matrix.toEuclideanCLM (𝕜 := ℝ) R with hRc
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀ with hT
  have key : μ • Pc v = Pc (T (Rc v)) := by
    have h := congrArg (fun M => Matrix.toEuclideanCLM (𝕜 := ℝ) M v) hPG
    simp only [map_mul, ContinuousLinearMap.mul_apply] at h
    rw [← map_smul, ← hveigen]
    exact h
  have hP1 : ∀ w : EuclideanSpace ℝ F, ‖Pc w‖ ≤ ‖w‖ := by
    intro w
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro a _
    simp only [hPc, hPdef, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, norm_mul, mul_pow]
    simp only [hd]
    split_ifs <;> simp <;> positivity
  have hsplit : ‖Pc v‖ ^ 2 + ‖Rc v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [hPc, hRc, hPdef, hR, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
      norm_mul, mul_pow]
    simp only [hd]
    split_ifs <;> simp
  have hle : ‖Pc v‖ ≤ ‖Rc v‖ := by
    have h1 : μ * ‖Pc v‖ ≤ μ * ‖Rc v‖ := by
      calc μ * ‖Pc v‖ = ‖μ • Pc v‖ := by rw [norm_smul, Real.norm_of_nonneg hpos.le]
        _ = ‖Pc (T (Rc v))‖ := by rw [key]
        _ ≤ ‖T (Rc v)‖ := hP1 _
        _ ≤ μ * ‖Rc v‖ := T.le_opNorm _
    exact le_of_mul_le_mul_left h1 hpos
  rw [hvunit] at hsplit
  have ha := norm_nonneg (Pc v)
  have hs2 : (0:ℝ) < Real.sqrt 2 := by positivity
  rw [le_div_iff₀ hs2]
  have hsq : (‖Pc v‖ * Real.sqrt 2) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  nlinarith [mul_nonneg ha hs2.le]

end D1Proj

section D1Final

variable {n k : ℕ+} (t : ℕ+) (F : Set (Grid n k → Grid n k))

lemma D1_sum (A : Set (Grid n k))
    (hF : ∀ f : F, Monotone f.val ∧ ∃! x, f.val x = x)
    (Γ₀ : Matrix F F ℝ)
    (hΓ₀ : NonnegativeAdversary (fun f : F => fixedPoint f.val) Γ₀)
    (v : F → ℝ) (x : Blocks n k t) :
    tensorAdversary t Γ₀ v ⊙ queryMask (chainOnFamily t A F) x =
      ∑ i : Fin (t : ℕ), ((fun f g => ∏ j : Fin (t : ℕ),
        if j < i then D1P x j (f j) (g j)
        else if j = i then (Γ₀ ⊙ queryMask (fun f : F => f.val) (x j)) (f j) (g j)
        else perronProjection v (f j) (g j)) : Matrix (Fin (t : ℕ) → F) (Fin (t : ℕ) → F) ℝ) := by
  ext f g
  simp only [Matrix.hadamard_apply, tensorAdversary, Matrix.sum_apply, Finset.sum_mul,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact D1_mask t F A hF Γ₀ hΓ₀ v x i f g

lemma D1_zero (v : F → ℝ) : tensorAdversary t (0 : Matrix F F ℝ) v = 0 := by
  ext f g
  simp only [tensorAdversary, Matrix.sum_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [D1_tt]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

end D1Final

/-- Lemma 3.7, PDF/printed pp. 14–15, with the common Section 3.2 context. -/
theorem solution {n k : ℕ+} (t : ℕ+) (F : Set (Grid n k → Grid n k))
    (hF : ∀ f : F, Monotone f.val ∧ ∃! x, f.val x = x)
    (hA : IsAntichain (· ≤ ·) (possibleAnswers F))
    (Γ₀ : Matrix F F ℝ) (lam δ : ℝ) (hδ : 0 < δ)
    (hΓ₀ : NonnegativeAdversary (fun f : F => fixedPoint f.val) Γ₀)
    (hw : SpectralWitness (fun f : F => f.val) Γ₀ lam δ)
    (v : EuclideanSpace ℝ F) (hvnonneg : ∀ f, 0 ≤ v f) (hvunit : ‖v‖ = 1)
    (hveigen : Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀ v = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀‖ • v) :
    ∀ x : Blocks n k t,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (tensorAdversary t Γ₀ v ⊙
        queryMask (chainOnFamily t (possibleAnswers F) F) x)‖ ≤
        (5 + 2 * Real.sqrt 2) * δ := by
  intro x
  by_cases h0 : Γ₀ = 0
  · subst h0
    rw [D1_zero t F, Matrix.zero_hadamard, map_zero, norm_zero]
    positivity
  · have hpos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ₀‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff _ (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective).mpr h0)
    rw [D1_sum t F (possibleAnswers F) hF Γ₀ hΓ₀ v x]
    exact TBD_analytic t (fun j => D1P x j) (fun j => Γ₀ ⊙ queryMask (fun f : F => f.val) (x j))
      v δ hδ.le (fun j => D1P_symm x j) (fun j => D1P_idem x j)
      (fun i => by
        rw [D1_norm_inst _ (fun a b => Classical.propDecidable (a = b))]
        exact hw.2 (x i))
      hvunit (fun j => D1_Pv hF Γ₀ hΓ₀ v hvunit hveigen hpos x j)
