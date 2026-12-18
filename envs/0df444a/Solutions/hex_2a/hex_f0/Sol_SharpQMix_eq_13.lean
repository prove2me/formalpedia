-- Prove2me | solution 1 for SharpQMix.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:04:24.925304+00:00
-- url     : https://prove2.me/submissions/03ca60c9-adb4-47fb-9452-3eceb24ea4af

import Mathlib
import Definitions.hex_17.hex_18.Def_PrettyGoodShadow_divS
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Theorems.hex_a6.hex_72.Thm_PrettyGoodShadow_eq_11_derivative_log

open scoped Matrix ComplexOrder MatrixOrder

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The functional calculus of a Hermitian matrix in its eigenbasis. -/
lemma cfc_diag (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    cfc g X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => ((g (hX.eigenvalues k) : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hX.cfc_eq g]
  simp [Matrix.IsHermitian.cfc, Function.comp_def]

lemma spec_diag (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k => ((hX.eigenvalues k : ℝ) : ℂ)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hX.spectral_theorem]
  simp [Function.comp_def]

lemma trace_conj (U D : Matrix n n ℂ) (hU : star U * U = 1) :
    (U * D * star U).trace = D.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma trace_cfc (X : Matrix n n ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ) :
    (cfc g X).trace = ∑ i, ((g (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_diag X hX g, trace_conj _ _ (Unitary.star_mul_self_of_mem (hX.eigenvectorUnitary).prop),
    Matrix.trace_diagonal]


end LC


open scoped Matrix ComplexOrder

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real quadratic form `v ↦ Re ⟨v, X v⟩`. -/
noncomputable def qf (X : Matrix n n ℂ) (v : n → ℂ) : ℝ := (star v ⬝ᵥ (X *ᵥ v)).re

lemma qf_congr (W : Matrix n n ℂ) (d : n → ℝ) (v : n → ℂ) :
    qf (W * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * Wᴴ) v =
      ∑ k, d k * Complex.normSq ((Wᴴ *ᵥ v) k) := by
  unfold qf
  set w := Wᴴ *ᵥ v with hw
  have e : star v ⬝ᵥ ((W * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * Wᴴ) *ᵥ v) =
      star w ⬝ᵥ (Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hw,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [e]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.star_def, mul_left_comm, mul_comm ((starRingEnd ℂ) (w k)), Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `V` is a positive subspace for `X`. -/
def PosSub (X : Matrix n n ℂ) (V : Submodule ℂ (n → ℂ)) : Prop :=
  ∀ v ∈ V, v ≠ 0 → 0 < qf X v

/-- The coordinate-kernel subspace `{v | ∀ k ∈ K, (A v)_k = 0}` has finrank at least `|n| - |K|`. -/
lemma finrank_coordKer (A : Matrix n n ℂ) (K : Finset n) :
    Fintype.card n ≤ Module.finrank ℂ
        (LinearMap.ker ((LinearMap.pi (fun k : K => LinearMap.proj (R := ℂ) (φ := fun _ : n => ℂ)
          (k : n))).comp (Matrix.mulVecLin A))) + K.card := by
  set L := (LinearMap.pi (fun k : K => LinearMap.proj (R := ℂ) (φ := fun _ : n => ℂ)
          (k : n))).comp (Matrix.mulVecLin A) with hL
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 : Module.finrank ℂ (LinearMap.range L) ≤ K.card := by
    have := Submodule.finrank_le (LinearMap.range L)
    simpa [Module.finrank_fintype_fun_eq_card] using this
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

lemma mem_coordKer (A : Matrix n n ℂ) (K : Finset n) (v : n → ℂ) :
    v ∈ LinearMap.ker ((LinearMap.pi (fun k : K => LinearMap.proj (R := ℂ) (φ := fun _ : n => ℂ)
          (k : n))).comp (Matrix.mulVecLin A)) ↔ ∀ k ∈ K, (A *ᵥ v) k = 0 := by
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  constructor
  · intro h k hk
    have := congrFun h ⟨k, hk⟩
    simpa using this
  · intro h
    funext k
    simpa using h k k.2

/-- Upper bound: a positive subspace has dimension at most the number of positive weights. -/
lemma finrank_le_card_pos (W : Matrix n n ℂ) (d : n → ℝ) (V : Submodule ℂ (n → ℂ))
    (hV : PosSub (W * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * Wᴴ) V) :
    Module.finrank ℂ V ≤ (Finset.univ.filter fun k => 0 < d k).card := by
  set K := Finset.univ.filter fun k => 0 < d k with hK
  set N := LinearMap.ker ((LinearMap.pi (fun k : K => LinearMap.proj (R := ℂ)
      (φ := fun _ : n => ℂ) (k : n))).comp (Matrix.mulVecLin Wᴴ)) with hN
  have hNdim := finrank_coordKer Wᴴ K
  rw [← hN] at hNdim
  have hinf : V ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hne
    have hpos := hV v hv.1 hne
    have hv2 := (mem_coordKer Wᴴ K v).mp hv.2
    rw [qf_congr] at hpos
    have hle : ∑ k, d k * Complex.normSq ((Wᴴ *ᵥ v) k) ≤ 0 := by
      refine Finset.sum_nonpos (fun k _ => ?_)
      by_cases hk : 0 < d k
      · rw [hv2 k (by simp [hK, hk]), map_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hk) (Complex.normSq_nonneg _)
    linarith
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V N
  rw [hinf, finrank_bot] at h1
  have h2 := Submodule.finrank_le (V ⊔ N)
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- Lower bound: there is a positive subspace of dimension at least the number of positive
weights, when `W` is invertible. -/
lemma exists_posSub (W : Matrix n n ℂ) (hW : IsUnit W) (d : n → ℝ) :
    ∃ V : Submodule ℂ (n → ℂ), PosSub (W * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * Wᴴ) V ∧
      (Finset.univ.filter fun k => 0 < d k).card ≤ Module.finrank ℂ V := by
  set K := Finset.univ.filter fun k => 0 < d k with hK
  set Kc : Finset n := Kᶜ with hKc
  set V := LinearMap.ker ((LinearMap.pi (fun k : Kc => LinearMap.proj (R := ℂ)
      (φ := fun _ : n => ℂ) (k : n))).comp (Matrix.mulVecLin Wᴴ)) with hV
  refine ⟨V, ?_, ?_⟩
  · intro v hv hne
    have hv2 := (mem_coordKer Wᴴ Kc v).mp hv
    rw [qf_congr]
    have hWinj : Wᴴ *ᵥ v ≠ 0 := by
      intro h0
      apply hne
      have hu : IsUnit Wᴴ := by
        rw [Matrix.isUnit_iff_isUnit_det] at hW ⊢
        rw [Matrix.det_conjTranspose]
        exact hW.star
      obtain ⟨u, hu'⟩ := hu
      have : (↑u⁻¹ : Matrix n n ℂ) *ᵥ (Wᴴ *ᵥ v) = v := by
        rw [← hu', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rw [← this, h0, Matrix.mulVec_zero]
    obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hWinj
    have hk0K : k0 ∈ K := by
      by_contra h
      exact hk0 (hv2 k0 (Finset.mem_compl.mpr h))
    have hd0 : 0 < d k0 := by simpa [hK] using hk0K
    have hterm : 0 < d k0 * Complex.normSq ((Wᴴ *ᵥ v) k0) :=
      mul_pos hd0 (Complex.normSq_pos.mpr hk0)
    have hnn : ∀ k, 0 ≤ d k * Complex.normSq ((Wᴴ *ᵥ v) k) := by
      intro k
      by_cases hk : k ∈ K
      · exact mul_nonneg (by simpa [hK] using hk : 0 < d k).le (Complex.normSq_nonneg _)
      · rw [hv2 k (Finset.mem_compl.mpr hk), map_zero, mul_zero]
    calc 0 < d k0 * Complex.normSq ((Wᴴ *ᵥ v) k0) := hterm
      _ ≤ ∑ k, d k * Complex.normSq ((Wᴴ *ᵥ v) k) :=
        Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k0)
  · have h := finrank_coordKer Wᴴ Kc
    rw [← hV, hKc, Finset.card_compl] at h
    have : K.card ≤ Fintype.card n := Finset.card_le_univ K
    omega

/-- Sylvester: the number of positive weights of a congruence diagonalization is an invariant. -/
lemma card_pos_eq (W₁ W₂ : Matrix n n ℂ) (hW₁ : IsUnit W₁) (hW₂ : IsUnit W₂) (d₁ d₂ : n → ℝ)
    (h : W₁ * Matrix.diagonal (fun k => ((d₁ k : ℝ) : ℂ)) * W₁ᴴ =
      W₂ * Matrix.diagonal (fun k => ((d₂ k : ℝ) : ℂ)) * W₂ᴴ) :
    (Finset.univ.filter fun k => 0 < d₁ k).card = (Finset.univ.filter fun k => 0 < d₂ k).card := by
  apply le_antisymm
  · obtain ⟨V, hV, hc⟩ := exists_posSub W₁ hW₁ d₁
    rw [h] at hV
    exact hc.trans (finrank_le_card_pos W₂ d₂ V hV)
  · obtain ⟨V, hV, hc⟩ := exists_posSub W₂ hW₂ d₂
    rw [← h] at hV
    exact hc.trans (finrank_le_card_pos W₁ d₁ V hV)

end LC


open scoped Matrix ComplexOrder MatrixOrder

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- the positive part function -/
noncomputable def pos : ℝ → ℝ := fun x => max x 0

/-- the indicator of `(0,∞)`, as in `SharpQMix.gtProj` -/
noncomputable def ind : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))

lemma contOn (X : Matrix n n ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ X) :=
  (Matrix.finite_real_spectrum (A := X)).continuousOn f

/-- `Re Tr(AB) ≥ 0` for positive semidefinite `A, B`. -/
lemma re_trace_mul_nonneg (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, hC⟩ : ∃ C : Matrix n n ℂ, B = Cᴴ * C := by
    open scoped Matrix.Norms.L2Operator in
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
    exact ⟨C, by rw [hC, Matrix.star_eq_conjTranspose]⟩
  have h := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  have e : (A * B).trace = (C * A * Cᴴ).trace := by
    rw [hC, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

lemma cfc_psd (X : Matrix n n ℂ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) : (cfc f X).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg (fun x _ => hf x)

/-- `Tr(P M) ≤ Tr M₊` for `0 ≤ P ≤ 1`. -/
lemma trace_mul_le_pos (P M : Matrix n n ℂ) (hM : M.IsHermitian) (hP : P.PosSemidef)
    (hP1 : (1 - P).PosSemidef) : (P * M).trace.re ≤ (cfc pos M).trace.re := by
  have hsa : IsSelfAdjoint M := hM
  set negf : ℝ → ℝ := fun x => max (-x) 0 with hnegf
  have hdec : M = cfc pos M - cfc negf M := by
    rw [← cfc_sub pos negf M (contOn M _) (contOn M _)]
    conv_lhs => rw [← cfc_id' ℝ M hsa]
    refine cfc_congr (fun x _ => ?_)
    simp only [pos, hnegf]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have h1 := re_trace_mul_nonneg P (cfc negf M) hP (cfc_psd M negf (fun x => le_max_right _ _))
  have h2 := re_trace_mul_nonneg (1 - P) (cfc pos M) hP1 (cfc_psd M pos (fun x => le_max_right _ _))
  have e : (P * M).trace.re = (cfc pos M).trace.re - ((1 - P) * cfc pos M).trace.re -
      (P * cfc negf M).trace.re := by
    conv_lhs => rw [hdec]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
    ring
  linarith

/-- **Variational lower bound** `Tr(K + εY)₊ ≥ Tr K₊ + ε Tr(Y {K > 0})`. -/
lemma var_bound (K Y : Matrix n n ℂ) (hK : K.IsHermitian) (hY : Y.IsHermitian) (ε : ℝ) :
    (cfc pos K).trace.re + ε * (Y * cfc ind K).trace.re ≤
      (cfc pos (K + ((ε : ℝ) : ℂ) • Y)).trace.re := by
  have hsa : IsSelfAdjoint K := hK
  set P := cfc ind K with hP
  have hPpsd : P.PosSemidef := cfc_psd K ind (fun x => by
    simp only [ind, Set.indicator]; split_ifs <;> norm_num)
  have hP1 : (1 - P).PosSemidef := by
    have e : 1 - P = cfc (fun x => 1 - ind x) K := by
      rw [cfc_sub (fun _ => (1 : ℝ)) ind K (contOn K _) (contOn K _), cfc_const_one ℝ K]
    rw [e]
    exact cfc_psd K _ (fun x => by simp only [ind, Set.indicator]; split_ifs <;> norm_num)
  have hMh : (K + ((ε : ℝ) : ℂ) • Y).IsHermitian := by
    refine hK.add ?_
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, hY.eq, Complex.star_def,
      Complex.conj_ofReal]
  have h := trace_mul_le_pos P (K + ((ε : ℝ) : ℂ) • Y) hMh hPpsd hP1
  have hPK : P * K = cfc pos K := by
    rw [hP]
    conv_lhs => arg 2; rw [← cfc_id' ℝ K hsa]
    rw [← cfc_mul ind (fun x => x) K (contOn K _) (contOn K _)]
    refine cfc_congr (fun x _ => ?_)
    simp only [ind, pos, Set.indicator, Set.mem_Ioi]
    split_ifs with hx
    · rw [max_eq_left hx.le]; ring
    · rw [max_eq_right (not_lt.mp hx)]; ring
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, hPK, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_mul_comm P Y] at h
  exact h

end LC


open scoped Matrix ComplexOrder MatrixOrder

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The number of positive eigenvalues of a Hermitian matrix. -/
noncomputable def cnt (X : Matrix n n ℂ) : ℕ :=
  if hX : X.IsHermitian then (Finset.univ.filter fun k => 0 < hX.eigenvalues k).card else 0

lemma unitary_isUnit (U : Matrix n n ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) :
    IsUnit U :=
  ⟨⟨U, star U, hU', hU⟩, rfl⟩

lemma cnt_eq (X W : Matrix n n ℂ) (hX : X.IsHermitian) (hW : IsUnit W) (d : n → ℝ)
    (h : X = W * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * Wᴴ) :
    cnt X = (Finset.univ.filter fun k => 0 < d k).card := by
  unfold cnt
  rw [dif_pos hX]
  have hU1 : star (hX.eigenvectorUnitary : Matrix n n ℂ) * (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (hX.eigenvectorUnitary).prop
  have hU2 : (hX.eigenvectorUnitary : Matrix n n ℂ) * star (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.mul_star_self_of_mem (hX.eigenvectorUnitary).prop
  apply card_pos_eq _ W (unitary_isUnit _ hU1 hU2) hW
  rw [← h, ← Matrix.star_eq_conjTranspose]
  exact (spec_diag X hX).symm

/-- `X - c = U (λ - c) U⋆`. -/
lemma sub_smul_one_diag (X : Matrix n n ℂ) (hX : X.IsHermitian) (c : ℝ) :
    X - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      (hX.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun k => ((hX.eigenvalues k - c : ℝ) : ℂ)) *
          (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have hU2 : (hX.eigenvectorUnitary : Matrix n n ℂ) * star (hX.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.mul_star_self_of_mem (hX.eigenvectorUnitary).prop
  have e : Matrix.diagonal (fun k => ((hX.eigenvalues k - c : ℝ) : ℂ)) =
      Matrix.diagonal (fun k => ((hX.eigenvalues k : ℝ) : ℂ)) - ((c : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ← Matrix.star_eq_conjTranspose, hU2, ← spec_diag X hX]

/-- the clamp approximations of the indicator of `(0,∞)` -/
noncomputable def clampN (N : ℕ) : ℝ → ℝ := fun x => min 1 (max 0 ((N : ℝ) * x))

lemma continuous_clampN (N : ℕ) : Continuous (clampN N) := by
  unfold clampN; fun_prop

lemma tendsto_clampN (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => clampN N x) Filter.atTop
      (nhds (if 0 < x then (1 : ℝ) else 0)) := by
  by_cases hx : 0 < x
  · rw [if_pos hx]
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N0] with N hN
    have h1 : 1 ≤ (N : ℝ) * x := by
      have : (1 / x) < N := lt_of_lt_of_le hN0 (by exact_mod_cast hN)
      rw [div_lt_iff₀ hx] at this
      linarith
    simp only [clampN]
    rw [max_eq_right (by linarith), min_eq_left h1]
  · rw [if_neg hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with N _
    simp only [clampN]
    have : (N : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (not_lt.mp hx)
    rw [max_eq_left this, min_eq_right zero_le_one]

/-- Measurability of the positive-eigenvalue count along a continuous family. -/
lemma measurable_cnt {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (M : X → Matrix n n ℂ) (hM : Continuous M) (hH : ∀ x, (M x).IsHermitian) :
    Measurable (fun x => (cnt (M x) : ℝ)) := by
  have hcont : ∀ N : ℕ, Continuous (fun x => (cfc (clampN N) (M x)).trace.re) := by
    intro N
    open scoped Matrix.Norms.L2Operator in
    have h : Continuous (fun x => cfc (clampN N) (M x)) :=
      Continuous.cfc_of_mem_nhdsSet (s := Set.univ) (clampN N) (by simp) hM
        (fun x => (hH x).isSelfAdjoint) (continuous_clampN N).continuousOn
    exact Complex.continuous_re.comp (h.matrix_trace)
  refine measurable_of_tendsto_metrizable (fun N => (hcont N).measurable) ?_
  rw [tendsto_pi_nhds]
  intro x
  have e : ∀ N : ℕ, (cfc (clampN N) (M x)).trace.re = ∑ k, clampN N ((hH x).eigenvalues k) := by
    intro N
    rw [trace_cfc (M x) (hH x)]
    simp [Complex.re_sum]
  simp_rw [e]
  have hc : (cnt (M x) : ℝ) = ∑ k, (if 0 < (hH x).eigenvalues k then (1 : ℝ) else 0) := by
    unfold cnt
    rw [dif_pos (hH x)]
    rw [Finset.sum_boole]
  rw [hc]
  exact tendsto_finsetSum _ (fun k _ => tendsto_clampN _)

end LC


open scoped Matrix ComplexOrder MatrixOrder

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `V D V⋆` for a real diagonal. -/
noncomputable def conjD (V : Matrix n n ℂ) (d : n → ℝ) : Matrix n n ℂ :=
  V * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * star V

lemma conjD_mul (V : Matrix n n ℂ) (hV1 : star V * V = 1) (d e : n → ℝ) :
    conjD V d * conjD V e = conjD V (fun k => d k * e k) := by
  unfold conjD
  have : V * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * star V *
      (V * Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) * star V) =
      V * (Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) * Matrix.diagonal (fun k => ((e k : ℝ) : ℂ))) *
        star V := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star V) V, hV1, Matrix.one_mul]
  rw [this, Matrix.diagonal_mul_diagonal]
  congr 2
  funext k
  push_cast
  ring

lemma conjD_one (V : Matrix n n ℂ) (hV2 : V * star V = 1) : conjD V (fun _ => 1) = 1 := by
  unfold conjD
  simp only [Complex.ofReal_one]
  rw [show (Matrix.diagonal fun _ : n => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, hV2]

lemma conjD_add (V : Matrix n n ℂ) (d e : n → ℝ) :
    conjD V (fun k => d k + e k) = conjD V d + conjD V e := by
  unfold conjD
  rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  congr 3
  funext k
  push_cast; ring

lemma conjD_smul (V : Matrix n n ℂ) (c : ℝ) (d : n → ℝ) :
    conjD V (fun k => c * d k) = ((c : ℝ) : ℂ) • conjD V d := by
  unfold conjD
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 3
  funext k
  simp

lemma conjD_herm (V : Matrix n n ℂ) (d : n → ℝ) : (conjD V d)ᴴ = conjD V d := by
  unfold conjD
  have hD : (Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)))ᴴ =
      Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! ### The family `G(r) = (S+r)^{-1/2} T (S+r)^{-1/2}` -/

section Fam

variable (V : Matrix n n ℂ) (s : n → ℝ)

/-- `√(s_k + r⁺)` -/
noncomputable def sq (r : ℝ) (k : n) : ℝ := Real.sqrt (s k + max r 0)

noncomputable def Sh (r : ℝ) : Matrix n n ℂ := conjD V (sq s r)
noncomputable def Shi (r : ℝ) : Matrix n n ℂ := conjD V (fun k => (sq s r k)⁻¹)
noncomputable def Ri (r : ℝ) : Matrix n n ℂ := conjD V (fun k => (s k + max r 0)⁻¹)
noncomputable def G (T : Matrix n n ℂ) (r : ℝ) : Matrix n n ℂ := Shi V s r * T * Shi V s r

variable {V s}

lemma sq_pos (hs : ∀ k, 0 < s k) (r : ℝ) (k : n) : 0 < sq s r k := by
  unfold sq
  apply Real.sqrt_pos.mpr
  have := hs k
  have : 0 ≤ max r 0 := le_max_right _ _
  linarith

lemma Sh_Shi (hV1 : star V * V = 1) (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (r : ℝ) :
    Sh V s r * Shi V s r = 1 := by
  unfold Sh Shi
  rw [conjD_mul V hV1, ← conjD_one V hV2]
  congr 1
  funext k
  exact mul_inv_cancel₀ (sq_pos hs r k).ne'

lemma Shi_Sh (hV1 : star V * V = 1) (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (r : ℝ) :
    Shi V s r * Sh V s r = 1 := by
  unfold Sh Shi
  rw [conjD_mul V hV1, ← conjD_one V hV2]
  congr 1
  funext k
  exact inv_mul_cancel₀ (sq_pos hs r k).ne'

lemma Sh_Sh (hV1 : star V * V = 1) (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (r : ℝ) (hr : 0 ≤ r) :
    Sh V s r * Sh V s r = conjD V s + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  unfold Sh
  rw [conjD_mul V hV1, ← conjD_one V hV2, ← conjD_smul, ← conjD_add]
  congr 1
  funext k
  unfold sq
  rw [Real.mul_self_sqrt (by have := hs k; have := le_max_right r 0; linarith), max_eq_left hr]
  ring

lemma Shi_Shi (hV1 : star V * V = 1) (hs : ∀ k, 0 < s k) (r : ℝ) :
    Shi V s r * Shi V s r = Ri V s r := by
  unfold Shi Ri
  rw [conjD_mul V hV1]
  congr 1
  funext k
  unfold sq
  rw [← mul_inv, Real.mul_self_sqrt (by have := hs k; have := le_max_right r 0; linarith)]

lemma G_herm (T : Matrix n n ℂ) (hT : T.IsHermitian) (r : ℝ) : (G V s T r).IsHermitian := by
  unfold G Shi
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjD_herm, hT.eq,
    Matrix.mul_assoc]

/-- `T - u(S + r) = (S+r)^{1/2} (G(r) - u) (S+r)^{1/2}`. -/
lemma key_decomp (hV1 : star V * V = 1) (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k)
    (T : Matrix n n ℂ) (r u : ℝ) (hr : 0 ≤ r) :
    T - ((u : ℝ) : ℂ) • (conjD V s + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
      Sh V s r * (G V s T r - ((u : ℝ) : ℂ) • (1 : Matrix n n ℂ)) * Sh V s r := by
  rw [← Sh_Sh hV1 hV2 hs r hr]
  unfold G
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Sh_Shi hV1 hV2 hs, Matrix.one_mul, Matrix.mul_assoc,
    Shi_Sh hV1 hV2 hs, Matrix.mul_one]

lemma Sh_isUnit (hV1 : star V * V = 1) (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (r : ℝ) :
    IsUnit (Sh V s r) :=
  ⟨⟨Sh V s r, Shi V s r, Sh_Shi hV1 hV2 hs r, Shi_Sh hV1 hV2 hs r⟩, rfl⟩

/-- The positive count of `T - u(S + r)` is the number of eigenvalues of `G(r)` above `u`. -/
lemma cnt_pencil (hV1 : star V * V = 1) (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k)
    (T : Matrix n n ℂ) (hT : T.IsHermitian) (r u : ℝ) (hr : 0 ≤ r)
    (hH : (T - ((u : ℝ) : ℂ) • (conjD V s + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))).IsHermitian) :
    cnt (T - ((u : ℝ) : ℂ) • (conjD V s + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))) =
      (Finset.univ.filter fun k => u < (G_herm (V := V) (s := s) T hT r).eigenvalues k).card := by
  set hG := G_herm (V := V) (s := s) T hT r
  set Ur := (hG.eigenvectorUnitary : Matrix n n ℂ)
  have hU1 : star Ur * Ur = 1 := Unitary.star_mul_self_of_mem (hG.eigenvectorUnitary).prop
  have hU2 : Ur * star Ur = 1 := Unitary.mul_star_self_of_mem (hG.eigenvectorUnitary).prop
  have h := cnt_eq _ (Sh V s r * Ur) hH ((Sh_isUnit hV1 hV2 hs r).mul (unitary_isUnit Ur hU1 hU2))
    (fun k => hG.eigenvalues k - u) (by
      rw [key_decomp hV1 hV2 hs T r u hr, sub_smul_one_diag _ hG u, Matrix.conjTranspose_mul]
      unfold Sh
      rw [conjD_herm]
      simp only [Matrix.mul_assoc]
      rfl)
  rw [h]
  congr 1
  ext k
  simp

end Fam

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma herm_sub_smul (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ) :
    (A - ((c : ℝ) : ℂ) • B).IsHermitian := by
  refine hA.sub ?_
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.eq, Complex.star_def,
    Complex.conj_ofReal]

lemma herm_add_smul (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ) :
    (A + ((c : ℝ) : ℂ) • B).IsHermitian := by
  refine hA.add ?_
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.eq, Complex.star_def,
    Complex.conj_ofReal]

/-- the count as a sum of indicators -/
lemma card_filter_lt_eq_sum (d : n → ℝ) (x : ℝ) :
    (((Finset.univ.filter fun k => x < d k).card : ℕ) : ℝ≥0∞) =
      ∑ k, (Set.Iio (d k)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Set.indicator, Set.mem_Iio]
  split_ifs <;> simp

/-- (C1) `Tr M₊ = ∫₀^∞ #{eigenvalues of M above λ} dλ`. -/
lemma pos_trace_lintegral (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    ENNReal.ofReal ((cfc pos M).trace.re) =
      ∫⁻ x in Set.Ioi 0, ((cnt (M - ((x : ℝ) : ℂ) • (1 : Matrix n n ℂ)) : ℕ) : ℝ≥0∞) := by
  set μ := hM.eigenvalues with hμ
  have hc : ∀ x : ℝ, ((cnt (M - ((x : ℝ) : ℂ) • (1 : Matrix n n ℂ)) : ℕ) : ℝ≥0∞) =
      ∑ k, (Set.Iio (μ k)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    have hH := herm_sub_smul M 1 hM Matrix.isHermitian_one x
    have hU1 : star (hM.eigenvectorUnitary : Matrix n n ℂ) * (hM.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.star_mul_self_of_mem (hM.eigenvectorUnitary).prop
    have hU2 : (hM.eigenvectorUnitary : Matrix n n ℂ) * star (hM.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.mul_star_self_of_mem (hM.eigenvectorUnitary).prop
    rw [cnt_eq _ _ hH (unitary_isUnit _ hU1 hU2) _ (sub_smul_one_diag M hM x),
      ← card_filter_lt_eq_sum]
    congr 2
    ext k
    simp [sub_pos, hμ]
  simp_rw [hc]
  rw [lintegral_finsetSum _ (fun k _ => (measurable_const.indicator measurableSet_Iio))]
  have hk : ∀ k, ∫⁻ x in Set.Ioi 0, (Set.Iio (μ k)).indicator (fun _ => (1 : ℝ≥0∞)) x =
      ENNReal.ofReal (pos (μ k)) := by
    intro k
    rw [lintegral_indicator_const measurableSet_Iio, one_mul,
      Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
    unfold pos
    rcases le_total (μ k) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  simp_rw [hk]
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun k => pos (μ k))
    (fun k _ => by unfold pos; exact le_max_right _ _)]
  congr 1
  rw [trace_cfc M hM pos]
  simp [Complex.re_sum]
  rfl

/-- (C2) linear substitution in a set lintegral over `(0,∞)`. -/
lemma lint_subst (f : ℝ → ℝ≥0∞) (u : ℝ) (hu : 0 < u) :
    ∫⁻ x in Set.Ioi 0, f x = ENNReal.ofReal u * ∫⁻ r in Set.Ioi 0, f (u * r) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have e : (fun r => (Set.Ioi (0 : ℝ)).indicator (fun r => f (u * r)) r) =
      fun r => (Set.Ioi (0 : ℝ)).indicator f (u * r) := by
    funext r
    simp only [Set.indicator, Set.mem_Ioi]
    by_cases hr : 0 < r
    · rw [if_pos hr, if_pos (mul_pos hu hr)]
    · rw [if_neg hr, if_neg]
      intro h
      exact hr (pos_of_mul_pos_right h hu.le)
  rw [e]
  have hmap := Real.map_volume_mul_left hu.ne'
  have h2 : ∫⁻ r, (Set.Ioi (0 : ℝ)).indicator f (u * r) =
      ∫⁻ y, (Set.Ioi (0 : ℝ)).indicator f y ∂(Measure.map (fun x => u * x) volume) := by
    have := lintegral_map_equiv (μ := volume) ((Set.Ioi (0 : ℝ)).indicator f)
      (Homeomorph.mulLeft₀ u hu.ne').toMeasurableEquiv
    exact this.symm
  rw [h2, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hu.le,
    abs_of_pos (inv_pos.mpr hu), mul_inv_cancel₀ hu.ne', ENNReal.ofReal_one, one_mul]

/-- (C5) `∫₀^∞ u #{k : u < g_k} du = Σ (g_k)₊² / 2`. -/
lemma inner_u (g : n → ℝ) :
    ∫⁻ u in Set.Ioi 0, ENNReal.ofReal u * (((Finset.univ.filter fun k => u < g k).card : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (∑ k, pos (g k) ^ 2 / 2) := by
  simp_rw [card_filter_lt_eq_sum, Finset.mul_sum]
  rw [lintegral_finsetSum (s := Finset.univ)
    (f := fun k u => ENNReal.ofReal u * (Set.Iio (g k)).indicator (fun _ => (1 : ℝ≥0∞)) u)
    (fun k _ => ENNReal.measurable_ofReal.mul (measurable_const.indicator measurableSet_Iio))]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have e : (fun u => ENNReal.ofReal u * (Set.Iio (g k)).indicator (fun _ => (1 : ℝ≥0∞)) u) =
      (Set.Iio (g k)).indicator (fun u => ENNReal.ofReal u) := by
    funext u
    simp only [Set.indicator]
    split_ifs <;> simp
  rw [e, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi]
  rcases le_or_gt (g k) 0 with h | h
  · rw [Set.Ioo_eq_empty (not_lt.mpr h), Measure.restrict_empty, lintegral_zero_measure]
    unfold pos
    rw [max_eq_right h]
    simp
  · rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le h.le, integral_id]
      unfold pos
      rw [max_eq_left h.le]
      ring
    · exact (continuous_id.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hu.1.le

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma measurable_cnt_pencil (S T : Matrix n n ℂ) (hS : S.IsHermitian) (hT : T.IsHermitian) :
    Measurable (fun p : ℝ × ℝ =>
      ((cnt (T - ((p.1 : ℝ) : ℂ) • (S + ((p.2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))) : ℕ) : ℝ≥0∞)) := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      T - ((p.1 : ℝ) : ℂ) • (S + ((p.2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))) := by
    fun_prop
  have hH : ∀ p : ℝ × ℝ,
      (T - ((p.1 : ℝ) : ℂ) • (S + ((p.2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))).IsHermitian :=
    fun p => herm_sub_smul _ _ hT (herm_add_smul _ _ hS Matrix.isHermitian_one _) _
  have h := measurable_cnt _ hcont hH
  have e : (fun p : ℝ × ℝ =>
      ((cnt (T - ((p.1 : ℝ) : ℂ) • (S + ((p.2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))) : ℕ) : ℝ≥0∞)) =
      fun p => ENNReal.ofReal ((cnt (T - ((p.1 : ℝ) : ℂ) •
        (S + ((p.2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))) : ℕ) : ℝ) := by
    funext p
    rw [ENNReal.ofReal_natCast]
  rw [e]
  exact ENNReal.measurable_ofReal.comp h

/-- **Coarea identity** `∫₀^∞ Tr(T − uS)₊ du = ∫₀^∞ Σₖ (gₖ(r))₊²/2 dr`. -/
lemma coarea {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1) (hV2 : V * star V = 1)
    (hs : ∀ k, 0 < s k) (T : Matrix n n ℂ) (hT : T.IsHermitian) :
    ∫⁻ u in Set.Ioi 0, ENNReal.ofReal ((cfc pos (T - ((u : ℝ) : ℂ) • conjD V s)).trace.re) =
      ∫⁻ r in Set.Ioi 0, ENNReal.ofReal
        (∑ k, pos ((G_herm (V := V) (s := s) T hT r).eigenvalues k) ^ 2 / 2) := by
  have hS : (conjD V s).IsHermitian := conjD_herm V s
  set F : ℝ → ℝ → ℝ≥0∞ := fun u r => ENNReal.ofReal u *
    ((cnt (T - ((u : ℝ) : ℂ) • (conjD V s + ((r : ℝ) : ℂ) • (1 : Matrix n n ℂ))) : ℕ) : ℝ≥0∞)
    with hF
  have step1 : ∀ u ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((cfc pos (T - ((u : ℝ) : ℂ) • conjD V s)).trace.re) =
        ∫⁻ r in Set.Ioi 0, F u r := by
    intro u hu
    have hu0 : 0 < u := hu
    rw [pos_trace_lintegral _ (herm_sub_smul _ _ hT hS u),
      lint_subst (fun x => ((cnt (T - ((u : ℝ) : ℂ) • conjD V s - ((x : ℝ) : ℂ) •
        (1 : Matrix n n ℂ)) : ℕ) : ℝ≥0∞)) u hu0]
    rw [hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    congr 3
    rw [smul_add, smul_smul, sub_sub]
    push_cast
    rfl
  rw [setLIntegral_congr_fun measurableSet_Ioi step1]
  have hmeas : AEMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1) :=
      ENNReal.measurable_ofReal.comp measurable_fst
    exact (h1.mul (measurable_cnt_pencil _ T hS hT)).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr0 : 0 ≤ r := le_of_lt hr
  have e : ∀ u : ℝ, F u r = ENNReal.ofReal u *
      (((Finset.univ.filter fun k => u < (G_herm (V := V) (s := s) T hT r).eigenvalues k).card : ℕ)
        : ℝ≥0∞) := by
    intro u
    rw [hF]
    simp only
    rw [cnt_pencil hV1 hV2 hs T hT r u hr0
      (herm_sub_smul _ _ hT (herm_add_smul _ _ hS Matrix.isHermitian_one _) _)]
  simp_rw [e]
  exact inner_u _

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma continuous_conjD (V : Matrix n n ℂ) (d : n → ℝ → ℝ) (hd : ∀ k, Continuous (d k)) :
    Continuous (fun r => conjD V (fun k => d k r)) := by
  unfold conjD
  have h : Continuous (fun r => Matrix.diagonal (fun k => ((d k r : ℝ) : ℂ))) := by
    refine Continuous.matrix_diagonal ?_
    exact continuous_pi (fun k => Complex.continuous_ofReal.comp (hd k))
  exact (continuous_const.matrix_mul h).matrix_mul continuous_const

lemma continuous_sq_inv (s : n → ℝ) (hs : ∀ k, 0 < s k) (k : n) :
    Continuous (fun r => (sq s r k)⁻¹) := by
  unfold sq
  refine Continuous.inv₀ (by fun_prop) (fun r => ?_)
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  have := hs k
  have := le_max_right r 0
  linarith

lemma continuous_G (V : Matrix n n ℂ) (s : n → ℝ) (hs : ∀ k, 0 < s k) (T : Matrix n n ℂ) :
    Continuous (fun r => G V s T r) := by
  unfold G Shi
  have h := continuous_conjD V (fun k r => (sq s r k)⁻¹) (fun k => continuous_sq_inv s hs k)
  exact (h.matrix_mul continuous_const).matrix_mul h

lemma pos_trace_nonneg (X : Matrix n n ℂ) : 0 ≤ (cfc pos X).trace.re :=
  (Complex.nonneg_iff.mp (cfc_psd X pos (fun x => le_max_right _ _)).trace_nonneg).1

lemma continuous_pos_trace (S T : Matrix n n ℂ) (hS : S.IsHermitian) (hT : T.IsHermitian) :
    Continuous (fun u : ℝ => (cfc pos (T - ((u : ℝ) : ℂ) • S)).trace.re) := by
  open scoped Matrix.Norms.L2Operator in
  have h : Continuous (fun u : ℝ => cfc pos (T - ((u : ℝ) : ℂ) • S)) :=
    Continuous.cfc_of_mem_nhdsSet (s := Set.univ) pos (by simp) (by fun_prop)
      (fun u => (herm_sub_smul _ _ hT hS u).isSelfAdjoint)
      (by unfold pos; exact (continuous_id.max continuous_const).continuousOn)
  exact Complex.continuous_re.comp h.matrix_trace

/-- `Tr(R X R Y)` in the eigenbasis of `S`. -/
lemma trace_RiRi (V : Matrix n n ℂ) (s : n → ℝ) (hV1 : star V * V = 1) (X Y : Matrix n n ℂ) (r : ℝ) :
    (Ri V s r * X * Ri V s r * Y).trace =
      ∑ k, ∑ l, (((s k + max r 0)⁻¹ * (s l + max r 0)⁻¹ : ℝ) : ℂ) *
        ((star V * X * V) k l * (star V * Y * V) l k) := by
  unfold Ri conjD
  set D := Matrix.diagonal (fun k => (((s k + max r 0)⁻¹ : ℝ) : ℂ)) with hD
  have e : (V * D * star V * X * (V * D * star V) * Y).trace =
      (D * (star V * X * V) * D * (star V * Y * V)).trace := by
    rw [show V * D * star V * X * (V * D * star V) * Y =
        V * (D * star V * X * V * D * star V * Y) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm V]
    congr 1
    simp only [Matrix.mul_assoc]
  rw [e]
  have e2 : D * (star V * X * V) * D = Matrix.of (fun k l => (((s k + max r 0)⁻¹ : ℝ) : ℂ) *
      (star V * X * V) k l * (((s l + max r 0)⁻¹ : ℝ) : ℂ)) := by
    ext k l
    simp [hD, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [e2]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Matrix.of_apply]
  push_cast
  ring

lemma integrableOn_inv_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => (a + max r 0)⁻¹ * (b + max r 0)⁻¹) (Set.Ioi 0) := by
  set m := min a b with hm
  have hm0 : 0 < m := lt_min ha hb
  have hg : IntegrableOn (fun r : ℝ => ((m + r) ^ 2)⁻¹) (Set.Ioi 0) := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun r : ℝ => -(m + r)⁻¹) (((m + x) ^ 2)⁻¹) x := by
      intro x hx
      have hx0 : (0 : ℝ) ≤ x := hx
      have hne : m + x ≠ 0 := by positivity
      have h := (((hasDerivAt_id x).const_add m).inv hne).neg
      refine h.congr_deriv ?_
      simp only [id]
      field_simp
    refine integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ => by positivity) (l := 0) ?_
    have : Tendsto (fun r : ℝ => m + r) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp this).neg
  refine hg.mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by
      refine Continuous.mul ?_ ?_
      · exact Continuous.inv₀ (by fun_prop) (fun r => by have := le_max_right r 0; positivity)
      · exact Continuous.inv₀ (by fun_prop) (fun r => by have := le_max_right r 0; positivity)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [max_eq_left hr0.le, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [pow_two, mul_inv]
    have h1 : (a + r)⁻¹ ≤ (m + r)⁻¹ := by
      apply inv_anti₀ (by positivity); have := min_le_left a b; linarith
    have h2 : (b + r)⁻¹ ≤ (m + r)⁻¹ := by
      apply inv_anti₀ (by positivity); have := min_le_right a b; linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma integrable_trRiRi (V : Matrix n n ℂ) (s : n → ℝ) (hV1 : star V * V = 1) (hs : ∀ k, 0 < s k)
    (X Y : Matrix n n ℂ) :
    IntegrableOn (fun r => (Ri V s r * X * Ri V s r * Y).trace.re) (Set.Ioi 0) := by
  have e : (fun r => (Ri V s r * X * Ri V s r * Y).trace.re) = fun r => ∑ k, ∑ l,
      ((s k + max r 0)⁻¹ * (s l + max r 0)⁻¹) * ((star V * X * V) k l * (star V * Y * V) l k).re := by
    funext r
    rw [trace_RiRi V s hV1 X Y r, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Complex.re_ofReal_mul]
  rw [e]
  refine integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => ?_))
  exact (integrableOn_inv_mul (s k) (s l) (hs k) (hs l)).mul_const _

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `F(X) = ∫₀^∞ Tr(X − uS)₊ du` -/
noncomputable def Fv (S X : Matrix n n ℂ) : ℝ :=
  ∫ u in Set.Ioi 0, (cfc pos (X - ((u : ℝ) : ℂ) • S)).trace.re

/-- `R(X) = ½ ∫₀^∞ Tr((S+r)⁻¹X(S+r)⁻¹X) dr` -/
noncomputable def Rv (V : Matrix n n ℂ) (s : n → ℝ) (X : Matrix n n ℂ) : ℝ :=
  ∫ r in Set.Ioi 0, (1 / 2) * (Ri V s r * X * Ri V s r * X).trace.re

/-- `B(X,Y) = ∫₀^∞ Tr((S+r)⁻¹X(S+r)⁻¹Y) dr` -/
noncomputable def Bv (V : Matrix n n ℂ) (s : n → ℝ) (X Y : Matrix n n ℂ) : ℝ :=
  ∫ r in Set.Ioi 0, (Ri V s r * X * Ri V s r * Y).trace.re

lemma sum_pos_sq (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    ∑ k, pos (hX.eigenvalues k) ^ 2 / 2 = (1 / 2) * (cfc (fun x => pos x ^ 2) X).trace.re := by
  rw [trace_cfc X hX, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.ofReal_re]
  ring

lemma G_neg (V : Matrix n n ℂ) (s : n → ℝ) (T : Matrix n n ℂ) (r : ℝ) :
    G V s (-T) r = -G V s T r := by
  unfold G
  rw [Matrix.mul_neg, Matrix.neg_mul]

lemma sqpos_add (G0 : Matrix n n ℂ) (hG : G0.IsHermitian) :
    (1 / 2) * (cfc (fun x => pos x ^ 2) G0).trace.re +
      (1 / 2) * (cfc (fun x => pos x ^ 2) (-G0)).trace.re = (1 / 2) * (G0 * G0).trace.re := by
  have hsa : IsSelfAdjoint G0 := hG
  have hc : Continuous (fun x : ℝ => pos x ^ 2) := by unfold pos; fun_prop
  have h1 : cfc (fun x : ℝ => pos x ^ 2) (-G0) = cfc (fun x : ℝ => pos (-x) ^ 2) G0 :=
    (cfc_comp_neg (fun x : ℝ => pos x ^ 2) G0 hc.continuousOn hsa).symm
  have h2 : cfc (fun x : ℝ => pos x ^ 2) G0 + cfc (fun x : ℝ => pos (-x) ^ 2) G0 = G0 * G0 := by
    rw [← cfc_add (a := G0) (f := fun x : ℝ => pos x ^ 2) (g := fun x : ℝ => pos (-x) ^ 2)
      (contOn _ _) (contOn _ _)]
    have hf : (fun x : ℝ => pos x ^ 2 + pos (-x) ^ 2) = fun x => x * x := by
      funext x
      unfold pos
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    rw [hf, cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) G0 (contOn _ _) (contOn _ _), cfc_id' ℝ G0 hsa]
  rw [h1, ← mul_add, ← Complex.add_re, ← Matrix.trace_add, h2]

lemma trace_GG (V : Matrix n n ℂ) (s : n → ℝ) (hV1 : star V * V = 1) (hs : ∀ k, 0 < s k)
    (T : Matrix n n ℂ) (r : ℝ) :
    (G V s T r * G V s T r).trace = (Ri V s r * T * Ri V s r * T).trace := by
  unfold G
  rw [show Shi V s r * T * Shi V s r * (Shi V s r * T * Shi V s r) =
      Shi V s r * (T * (Shi V s r * Shi V s r) * T * Shi V s r) by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm (Shi V s r), Shi_Shi hV1 hs]
  rw [show T * Ri V s r * T * Shi V s r * Shi V s r = T * Ri V s r * T * (Shi V s r * Shi V s r) by
    simp only [Matrix.mul_assoc], Shi_Shi hV1 hs, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma continuous_trace_cfc_G (V : Matrix n n ℂ) (s : n → ℝ) (hs : ∀ k, 0 < s k) (T : Matrix n n ℂ)
    (hT : T.IsHermitian) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun r => (cfc f (G V s T r)).trace.re) := by
  open scoped Matrix.Norms.L2Operator in
  have h : Continuous (fun r => cfc f (G V s T r)) :=
    Continuous.cfc_of_mem_nhdsSet (s := Set.univ) f (by simp) (continuous_G V s hs T)
      (fun r => (G_herm (V := V) (s := s) T hT r).isSelfAdjoint) hf.continuousOn
  exact Complex.continuous_re.comp h.matrix_trace

lemma GG_nonneg (G0 : Matrix n n ℂ) (hG : G0.IsHermitian) : 0 ≤ (G0 * G0).trace.re := by
  have h : (G0 * G0).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self G0
    rwa [hG.eq] at this
  exact (Complex.nonneg_iff.mp h.trace_nonneg).1

/-- **Scalar identity** `F(T) + F(−T) = R(T)`. -/
lemma scalar_identity {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1)
    (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (T : Matrix n n ℂ) (hT : T.IsHermitian) :
    Fv (conjD V s) T + Fv (conjD V s) (-T) = Rv V s T := by
  have hS : (conjD V s).IsHermitian := conjD_herm V s
  have c1 := coarea hV1 hV2 hs T hT
  have c2 := coarea hV1 hV2 hs (-T) hT.neg
  simp_rw [sum_pos_sq] at c1 c2
  simp_rw [G_neg] at c2
  -- the sum of the two lintegrals
  have hmeas : Measurable (fun r => ENNReal.ofReal
      ((1 / 2) * (cfc (fun x => pos x ^ 2) (G V s T r)).trace.re)) :=
    ENNReal.measurable_ofReal.comp ((continuous_const.mul
      (continuous_trace_cfc_G V s hs T hT _ (by unfold pos; fun_prop))).measurable)
  have hsum : (∫⁻ u in Set.Ioi 0, ENNReal.ofReal ((cfc pos (T - ((u : ℝ) : ℂ) • conjD V s)).trace.re)) +
      (∫⁻ u in Set.Ioi 0, ENNReal.ofReal ((cfc pos (-T - ((u : ℝ) : ℂ) • conjD V s)).trace.re)) =
      ∫⁻ r in Set.Ioi 0, ENNReal.ofReal ((1 / 2) * (Ri V s r * T * Ri V s r * T).trace.re) := by
    rw [c1, c2, ← lintegral_add_left hmeas]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    have hG := G_herm (V := V) (s := s) T hT r
    have h1 : 0 ≤ (1 / 2) * (cfc (fun x => pos x ^ 2) (G V s T r)).trace.re := by
      have := (Complex.nonneg_iff.mp (cfc_psd (G V s T r) (fun x => pos x ^ 2)
        (fun x => sq_nonneg _)).trace_nonneg).1
      linarith
    have h2 : 0 ≤ (1 / 2) * (cfc (fun x => pos x ^ 2) (-G V s T r)).trace.re := by
      have := (Complex.nonneg_iff.mp (cfc_psd (-G V s T r) (fun x => pos x ^ 2)
        (fun x => sq_nonneg _)).trace_nonneg).1
      linarith
    rw [← ENNReal.ofReal_add h1 h2, sqpos_add _ hG, trace_GG V s hV1 hs T r]
  -- finiteness
  have hint := (integrable_trRiRi V s hV1 hs T T).const_mul (1 / 2)
  have hfin : ∫⁻ r in Set.Ioi 0, ENNReal.ofReal ((1 / 2) * (Ri V s r * T * Ri V s r * T).trace.re) ≠ ⊤ :=
    (hint.lintegral_lt_top).ne
  have hnnR : ∀ r, 0 ≤ (1 / 2) * (Ri V s r * T * Ri V s r * T).trace.re := by
    intro r
    have := GG_nonneg _ (G_herm (V := V) (s := s) T hT r)
    rw [trace_GG V s hV1 hs T r] at this
    linarith
  -- convert to real integrals
  have hF : ∀ X : Matrix n n ℂ, X.IsHermitian → Fv (conjD V s) X =
      (∫⁻ u in Set.Ioi 0, ENNReal.ofReal ((cfc pos (X - ((u : ℝ) : ℂ) • conjD V s)).trace.re)).toReal := by
    intro X hX
    unfold Fv
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun u => pos_trace_nonneg _))
      ((continuous_pos_trace _ X hS hX).aestronglyMeasurable)]
  have hR : Rv V s T = (∫⁻ r in Set.Ioi 0,
      ENNReal.ofReal ((1 / 2) * (Ri V s r * T * Ri V s r * T).trace.re)).toReal := by
    unfold Rv
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnnR) hint.aestronglyMeasurable]
  rw [hF T hT, hF (-T) hT.neg, hR, ← hsum, ENNReal.toReal_add]
  · exact ne_top_of_le_ne_top hfin (by rw [← hsum]; exact le_self_add)
  · exact ne_top_of_le_ne_top hfin (by rw [← hsum]; exact le_add_self)

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma cfc_eq_zero_of_nonpos (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x, x ≤ 0 → f x = 0) (h : ∀ k, hM.eigenvalues k ≤ 0) : cfc f M = 0 := by
  rw [cfc_diag M hM f]
  have : (fun k => ((f (hM.eigenvalues k) : ℝ) : ℂ)) = 0 := by
    funext k; simp [hf _ (h k)]
  rw [this]
  simp

lemma eig_nonpos_of_cnt_zero (M : Matrix n n ℂ) (hM : M.IsHermitian) (h : cnt M = 0) :
    ∀ k, hM.eigenvalues k ≤ 0 := by
  intro k
  unfold cnt at h
  rw [dif_pos hM, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact not_lt.mp (h (Finset.mem_univ k))

/-- For `u` beyond the top eigenvalue of `G(0)`, `X − uS` has no positive eigenvalue. -/
lemma eig_nonpos_large {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1)
    (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (X : Matrix n n ℂ) (hX : X.IsHermitian) (u : ℝ)
    (hu : ∀ k, (G_herm (V := V) (s := s) X hX 0).eigenvalues k ≤ u) :
    ∀ k, (herm_sub_smul X (conjD V s) hX (conjD_herm V s) u).eigenvalues k ≤ 0 := by
  apply eig_nonpos_of_cnt_zero
  have e : X - ((u : ℝ) : ℂ) • conjD V s =
      X - ((u : ℝ) : ℂ) • (conjD V s + (((0 : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) := by simp
  have h := cnt_pencil hV1 hV2 hs X hX 0 u le_rfl
    (herm_sub_smul _ _ hX (herm_add_smul _ _ (conjD_herm V s) Matrix.isHermitian_one _) _)
  rw [← e] at h
  rw [h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  exact not_lt.mpr (hu k)

/-- A cutoff beyond which `X − uS` has no positive eigenvalue. -/
noncomputable def cutoff {V : Matrix n n ℂ} {s : n → ℝ} (X : Matrix n n ℂ) (hX : X.IsHermitian) : ℝ :=
  ∑ k, |(G_herm (V := V) (s := s) X hX 0).eigenvalues k|

lemma cutoff_nonneg {V : Matrix n n ℂ} {s : n → ℝ} (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    0 ≤ cutoff (V := V) (s := s) X hX :=
  Finset.sum_nonneg (fun k _ => abs_nonneg _)

lemma le_cutoff {V : Matrix n n ℂ} {s : n → ℝ} (X : Matrix n n ℂ) (hX : X.IsHermitian) (k : n) :
    (G_herm (V := V) (s := s) X hX 0).eigenvalues k ≤ cutoff (V := V) (s := s) X hX :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun k =>
    |(G_herm (V := V) (s := s) X hX 0).eigenvalues k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))

lemma cfc_zero_large {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1)
    (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (X : Matrix n n ℂ) (hX : X.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x, x ≤ 0 → f x = 0) (u : ℝ) (hu : cutoff (V := V) (s := s) X hX ≤ u) :
    cfc f (X - ((u : ℝ) : ℂ) • conjD V s) = 0 :=
  cfc_eq_zero_of_nonpos _ (herm_sub_smul X (conjD V s) hX (conjD_herm V s) u) f hf
    (eig_nonpos_large hV1 hV2 hs X hX u (fun k => (le_cutoff X hX k).trans hu))

lemma pos_zero : ∀ x : ℝ, x ≤ 0 → pos x = 0 := fun x hx => max_eq_right hx
lemma ind_zero : ∀ x : ℝ, x ≤ 0 → ind x = 0 := fun x hx => by
  simp [ind, Set.indicator, not_lt.mpr hx]

/-- Integrability of `u ↦ Tr(X − uS)₊` on `(0,∞)`. -/
lemma integrable_pos_trace {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1)
    (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    IntegrableOn (fun u : ℝ => (cfc pos (X - ((u : ℝ) : ℂ) • conjD V s)).trace.re) (Set.Ioi 0) := by
  set U := cutoff (V := V) (s := s) X hX with hU
  have hU0 : 0 ≤ U := cutoff_nonneg X hX
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 U ∪ Set.Ioi U := (Set.Ioc_union_Ioi_eq_Ioi hU0).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · exact ((continuous_pos_trace _ X (conjD_herm V s) hX).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · refine (integrableOn_zero).congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only
    rw [cfc_zero_large hV1 hV2 hs X hX pos pos_zero u (le_of_lt hu)]
    simp

/-- The positive spectral projection along the pencil. -/
noncomputable def Pp (S X : Matrix n n ℂ) (u : ℝ) : Matrix n n ℂ := cfc ind (X - ((u : ℝ) : ℂ) • S)

lemma tendsto_cfc_clampN (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    Tendsto (fun N : ℕ => cfc (clampN N) M) atTop (𝓝 (cfc ind M)) := by
  simp_rw [cfc_diag M hM]
  refine ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
  have : Tendsto (fun N : ℕ => (fun k => ((clampN N (hM.eigenvalues k) : ℝ) : ℂ))) atTop
      (𝓝 (fun k => ((ind (hM.eigenvalues k) : ℝ) : ℂ))) := by
    rw [tendsto_pi_nhds]
    intro k
    have h := tendsto_clampN (hM.eigenvalues k)
    have hi : (if 0 < hM.eigenvalues k then (1 : ℝ) else 0) = ind (hM.eigenvalues k) := by
      simp [ind, Set.indicator]
    rw [hi] at h
    exact (Complex.continuous_ofReal.tendsto _).comp h
  exact ((continuous_id.matrix_diagonal).tendsto _).comp this

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `J(X, Y) = ∫₀^∞ Tr(Y {X > uS}) du` -/
noncomputable def Jv (S X Y : Matrix n n ℂ) : ℝ := ∫ u in Set.Ioi 0, (Y * Pp S X u).trace.re

lemma measurable_trace_Pp (S X Y : Matrix n n ℂ) (hS : S.IsHermitian) (hX : X.IsHermitian) :
    Measurable (fun u : ℝ => (Y * Pp S X u).trace.re) := by
  have hcont : ∀ N : ℕ, Continuous (fun u : ℝ =>
      (Y * cfc (clampN N) (X - ((u : ℝ) : ℂ) • S)).trace.re) := by
    intro N
    open scoped Matrix.Norms.L2Operator in
    have h : Continuous (fun u : ℝ => cfc (clampN N) (X - ((u : ℝ) : ℂ) • S)) :=
      Continuous.cfc_of_mem_nhdsSet (s := Set.univ) (clampN N) (by simp) (by fun_prop)
        (fun u => (herm_sub_smul _ _ hX hS u).isSelfAdjoint) (continuous_clampN N).continuousOn
    exact Complex.continuous_re.comp ((continuous_const.matrix_mul h).matrix_trace)
  refine measurable_of_tendsto_metrizable (fun N => (hcont N).measurable) ?_
  rw [tendsto_pi_nhds]
  intro u
  have h := tendsto_cfc_clampN _ (herm_sub_smul _ _ hX hS u)
  have hc : Continuous (fun M : Matrix n n ℂ => (Y * M).trace.re) :=
    Complex.continuous_re.comp ((continuous_const.matrix_mul continuous_id).matrix_trace)
  exact (hc.tendsto _).comp h

lemma herm_add_real_smul (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ) :
    (A + ((c : ℝ) : ℂ) • B).IsHermitian := herm_add_smul A B hA hB c

lemma integrable_trace_Pp {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1)
    (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (X Y : Matrix n n ℂ) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    IntegrableOn (fun u : ℝ => (Y * Pp (conjD V s) X u).trace.re) (Set.Ioi 0) := by
  have hS := conjD_herm V s
  have h1 := integrable_pos_trace hV1 hV2 hs (X + ((1 : ℝ) : ℂ) • Y) (herm_add_smul _ _ hX hY 1)
  have h2 := integrable_pos_trace hV1 hV2 hs (X + ((-1 : ℝ) : ℂ) • Y) (herm_add_smul _ _ hX hY (-1))
  have h3 := integrable_pos_trace hV1 hV2 hs X hX
  refine ((h1.add h2).add (h3.const_mul 2)).mono' (measurable_trace_Pp _ X Y hS hX).aestronglyMeasurable
    (Eventually.of_forall (fun u => ?_))
  have v1 := var_bound (X - ((u : ℝ) : ℂ) • conjD V s) Y (herm_sub_smul _ _ hX hS u) hY 1
  have v2 := var_bound (X - ((u : ℝ) : ℂ) • conjD V s) Y (herm_sub_smul _ _ hX hS u) hY (-1)
  have e1 : X - ((u : ℝ) : ℂ) • conjD V s + ((1 : ℝ) : ℂ) • Y =
      X + ((1 : ℝ) : ℂ) • Y - ((u : ℝ) : ℂ) • conjD V s := by abel
  have e2 : X - ((u : ℝ) : ℂ) • conjD V s + ((-1 : ℝ) : ℂ) • Y =
      X + ((-1 : ℝ) : ℂ) • Y - ((u : ℝ) : ℂ) • conjD V s := by abel
  rw [e1] at v1
  rw [e2] at v2
  have p1 := pos_trace_nonneg (X + ((1 : ℝ) : ℂ) • Y - ((u : ℝ) : ℂ) • conjD V s)
  have p2 := pos_trace_nonneg (X + ((-1 : ℝ) : ℂ) • Y - ((u : ℝ) : ℂ) • conjD V s)
  have p3 := pos_trace_nonneg (X - ((u : ℝ) : ℂ) • conjD V s)
  unfold Pp
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.add_apply]
  constructor <;> nlinarith

/-- **Integrated variational inequality** `F(X) + ε J(X,Y) ≤ F(X + εY)`. -/
lemma var_integrated {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1)
    (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (X Y : Matrix n n ℂ) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) (ε : ℝ) :
    Fv (conjD V s) X + ε * Jv (conjD V s) X Y ≤ Fv (conjD V s) (X + ((ε : ℝ) : ℂ) • Y) := by
  have hS := conjD_herm V s
  unfold Fv Jv
  rw [← integral_const_mul, ← integral_add (integrable_pos_trace hV1 hV2 hs X hX)
    ((integrable_trace_Pp hV1 hV2 hs X Y hX hY).const_mul ε)]
  refine setIntegral_mono_on ((integrable_pos_trace hV1 hV2 hs X hX).add
    ((integrable_trace_Pp hV1 hV2 hs X Y hX hY).const_mul ε))
    (integrable_pos_trace hV1 hV2 hs _ (herm_add_smul _ _ hX hY ε)) measurableSet_Ioi
    (fun u _ => ?_)
  have v := var_bound (X - ((u : ℝ) : ℂ) • conjD V s) Y (herm_sub_smul _ _ hX hS u) hY ε
  have e : X - ((u : ℝ) : ℂ) • conjD V s + ((ε : ℝ) : ℂ) • Y =
      X + ((ε : ℝ) : ℂ) • Y - ((u : ℝ) : ℂ) • conjD V s := by abel
  rw [e] at v
  exact v

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma Rv_expand {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1) (hs : ∀ k, 0 < s k)
    (T Y : Matrix n n ℂ) (ε : ℝ) :
    Rv V s (T + ((ε : ℝ) : ℂ) • Y) = Rv V s T + ε * Bv V s T Y + ε ^ 2 * Rv V s Y := by
  unfold Rv Bv
  have hpt : ∀ r, (1 / 2) * (Ri V s r * (T + ((ε : ℝ) : ℂ) • Y) * Ri V s r *
      (T + ((ε : ℝ) : ℂ) • Y)).trace.re =
      (1 / 2) * (Ri V s r * T * Ri V s r * T).trace.re +
        ε * (Ri V s r * T * Ri V s r * Y).trace.re +
          ε ^ 2 * ((1 / 2) * (Ri V s r * Y * Ri V s r * Y).trace.re) := by
    intro r
    set R := Ri V s r
    have hcomm : (R * Y * R * T).trace = (R * T * R * Y).trace := by
      rw [show R * Y * R * T = (R * Y) * (R * T) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show R * T * (R * Y) = R * T * R * Y by simp only [Matrix.mul_assoc]]
    have e : R * (T + ((ε : ℝ) : ℂ) • Y) * R * (T + ((ε : ℝ) : ℂ) • Y) =
        R * T * R * T + ((ε : ℝ) : ℂ) • (R * T * R * Y) + ((ε : ℝ) : ℂ) • (R * Y * R * T) +
          ((ε : ℝ) : ℂ) • (((ε : ℝ) : ℂ) • (R * Y * R * Y)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
      abel
    rw [e]
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, hcomm]
    ring
  simp_rw [hpt]
  have i1 := (integrable_trRiRi V s hV1 hs T T).const_mul (1 / 2)
  have i2 := (integrable_trRiRi V s hV1 hs T Y).const_mul ε
  have i3 := ((integrable_trRiRi V s hV1 hs Y Y).const_mul (1 / 2)).const_mul (ε ^ 2)
  have h12 := integral_add i1 i2
  have h123 := integral_add (i1.add i2) i3
  simp only [Pi.add_apply] at h123
  rw [h123, h12, integral_const_mul ε (fun a => (Ri V s a * T * Ri V s a * Y).trace.re),
    integral_const_mul (ε ^ 2) (fun a => 1 / 2 * (Ri V s a * Y * Ri V s a * Y).trace.re)]

lemma Jv_neg (S X Y : Matrix n n ℂ) : Jv S X (-Y) = -Jv S X Y := by
  unfold Jv
  rw [← integral_neg]
  congr 1
  funext u
  rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]

lemma eq_zero_of_forall_mul_le (c R : ℝ) (h : ∀ ε : ℝ, ε * c ≤ ε ^ 2 * R) : c = 0 := by
  set t := |R| + 1 with ht
  have ht0 : 0 < t := by positivity
  have hR : R ≤ |R| := le_abs_self R
  have h1 := h (c / (2 * t))
  have h2 : (c / (2 * t)) * c * (4 * t ^ 2) ≤ (c / (2 * t)) ^ 2 * R * (4 * t ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have e1 : (c / (2 * t)) * c * (4 * t ^ 2) = 2 * t * c ^ 2 := by field_simp; ring
  have e2 : (c / (2 * t)) ^ 2 * R * (4 * t ^ 2) = c ^ 2 * R := by field_simp; ring
  rw [e1, e2] at h2
  have h3 : c ^ 2 * R ≤ c ^ 2 * (t - 1) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    linarith
  have h4 : c ^ 2 * (t + 1) ≤ 0 := by nlinarith
  have h5 : c ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < c ^ 2 * (t + 1) := mul_pos hc (by linarith)
    linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h5 (sq_nonneg c))

/-- **Operator layer cake, trace form**: `J(T,Y) − J(−T,Y) = B(T,Y)` for Hermitian `T, Y`. -/
lemma layer_cake_trace {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1)
    (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (T Y : Matrix n n ℂ) (hT : T.IsHermitian)
    (hY : Y.IsHermitian) :
    Jv (conjD V s) T Y - Jv (conjD V s) (-T) Y = Bv V s T Y := by
  set c := Jv (conjD V s) T Y - Jv (conjD V s) (-T) Y - Bv V s T Y with hc
  suffices c = 0 by linarith
  apply eq_zero_of_forall_mul_le c (Rv V s Y)
  intro ε
  have hTe : (T + ((ε : ℝ) : ℂ) • Y).IsHermitian := herm_add_smul _ _ hT hY ε
  have a1 := var_integrated hV1 hV2 hs T Y hT hY ε
  have a2 := var_integrated hV1 hV2 hs (-T) (-Y) hT.neg hY.neg ε
  rw [Jv_neg] at a2
  have e : -T + ((ε : ℝ) : ℂ) • -Y = -(T + ((ε : ℝ) : ℂ) • Y) := by
    rw [smul_neg, neg_add]
  rw [e] at a2
  have s1 := scalar_identity hV1 hV2 hs T hT
  have s2 := scalar_identity hV1 hV2 hs _ hTe
  have q := Rv_expand hV1 hs T Y ε
  rw [hc]
  nlinarith [a1, a2, s1, s2, q]

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For `ρ ≥ 0`, `{−ρ > uS} = 0` for `u ≥ 0`. -/
lemma Pp_neg_zero {V : Matrix n n ℂ} {s : n → ℝ} (hs : ∀ k, 0 < s k) (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (u : ℝ) (hu : 0 ≤ u) : Pp (conjD V s) (-ρ) u = 0 := by
  have hS := conjD_herm V s
  have hM := herm_sub_smul (-ρ) (conjD V s) hρ.1.neg hS u
  unfold Pp
  apply cfc_eq_zero_of_nonpos _ hM ind ind_zero
  intro k
  rw [hM.eigenvalues_eq k]
  set v := ⇑(hM.eigenvectorBasis k)
  have h1 : 0 ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re :=
    (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).1
  have h2 : 0 ≤ (star v ⬝ᵥ (conjD V s *ᵥ v)).re := by
    have := qf_congr V s v
    unfold qf at this
    unfold conjD
    rw [Matrix.star_eq_conjTranspose, this]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hs k).le (Complex.normSq_nonneg _))
  have e : (star v ⬝ᵥ ((-ρ - ((u : ℝ) : ℂ) • conjD V s) *ᵥ v)).re =
      -(star v ⬝ᵥ (ρ *ᵥ v)).re - u * (star v ⬝ᵥ (conjD V s *ᵥ v)).re := by
    rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_neg,
      dotProduct_smul, Complex.sub_re, Complex.neg_re, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [RCLike.re_to_complex]
  rw [e]
  nlinarith

lemma Jv_neg_zero {V : Matrix n n ℂ} {s : n → ℝ} (hs : ∀ k, 0 < s k) (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (Y : Matrix n n ℂ) : Jv (conjD V s) (-ρ) Y = 0 := by
  unfold Jv
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun u hu => by
    simp only
    rw [Pp_neg_zero hs ρ hρ u (le_of_lt hu)]
    simp)]
  simp

/-- Entries from traces against Hermitian test matrices. -/
lemma entry_of_trace (M K : ℝ → Matrix n n ℂ) (hMh : ∀ u, (M u)ᴴ = M u) (hKh : ∀ r, (K r)ᴴ = K r)
    (hMi : ∀ Y : Matrix n n ℂ, Y.IsHermitian →
      IntegrableOn (fun u => (Y * M u).trace.re) (Set.Ioi 0))
    (hKi : ∀ Y : Matrix n n ℂ, Y.IsHermitian →
      IntegrableOn (fun r => (Y * K r).trace.re) (Set.Ioi 0))
    (heq : ∀ Y : Matrix n n ℂ, Y.IsHermitian →
      ∫ u in Set.Ioi 0, (Y * M u).trace.re = ∫ r in Set.Ioi 0, (Y * K r).trace.re) (a b : n) :
    IntegrableOn (fun u => M u a b) (Set.Ioi 0) ∧
      IntegrableOn (fun r => K r a b) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi 0, M u a b = ∫ r in Set.Ioi 0, K r a b := by
  set Y1 : Matrix n n ℂ := Matrix.single a b 1 + Matrix.single b a 1 with hY1
  set Y2 : Matrix n n ℂ := Complex.I • Matrix.single a b 1 - Complex.I • Matrix.single b a 1
    with hY2
  have hY1h : Y1.IsHermitian := by
    rw [hY1, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, star_one, add_comm]
  have hY2h : Y2.IsHermitian := by
    rw [hY2, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one,
      Complex.star_def, Complex.conj_I, neg_smul, neg_smul]
    abel
  have hre : ∀ X : Matrix n n ℂ, Xᴴ = X → (Y1 * X).trace.re = 2 * (X a b).re := by
    intro X hX
    have hba : X b a = star (X a b) := by
      conv_lhs => rw [← hX]
      rfl
    rw [hY1, Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, Matrix.trace_single_mul,
      one_smul, one_smul, hba, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have him : ∀ X : Matrix n n ℂ, Xᴴ = X → (Y2 * X).trace.re = 2 * (X a b).im := by
    intro X hX
    have hba : X b a = star (X a b) := by
      conv_lhs => rw [← hX]
      rfl
    rw [hY2, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_single_mul, Matrix.trace_single_mul, one_smul, one_smul, hba,
      smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    simp
    ring
  have intRe : ∀ F : ℝ → Matrix n n ℂ, (∀ u, (F u)ᴴ = F u) →
      (∀ Y : Matrix n n ℂ, Y.IsHermitian → IntegrableOn (fun u => (Y * F u).trace.re) (Set.Ioi 0)) →
      IntegrableOn (fun u => F u a b) (Set.Ioi 0) := by
    intro F hF hFi
    rw [IntegrableOn, ← Integrable.re_im_iff]
    constructor
    · have := (hFi Y1 hY1h).const_mul (1 / 2)
      refine this.congr (Eventually.of_forall (fun u => ?_))
      simp only [RCLike.re_to_complex]
      rw [hre _ (hF u)]
      ring
    · have := (hFi Y2 hY2h).const_mul (1 / 2)
      refine this.congr (Eventually.of_forall (fun u => ?_))
      simp only [RCLike.im_to_complex]
      rw [him _ (hF u)]
      ring
  have iM := intRe M hMh hMi
  have iK := intRe K hKh hKi
  refine ⟨iM, iK, ?_⟩
  apply Complex.ext
  · have h1 := integral_re iM
    have h2 := integral_re iK
    simp only [RCLike.re_to_complex] at h1 h2
    rw [← h1, ← h2]
    have e1 : ∀ u, (M u a b).re = (1 / 2) * (Y1 * M u).trace.re := fun u => by
      rw [hre _ (hMh u)]; ring
    have e2 : ∀ r, (K r a b).re = (1 / 2) * (Y1 * K r).trace.re := fun r => by
      rw [hre _ (hKh r)]; ring
    simp_rw [e1, e2]
    rw [integral_const_mul, integral_const_mul, heq Y1 hY1h]
  · have h1 := integral_im iM
    have h2 := integral_im iK
    simp only [RCLike.im_to_complex] at h1 h2
    rw [← h1, ← h2]
    have e1 : ∀ u, (M u a b).im = (1 / 2) * (Y2 * M u).trace.re := fun u => by
      rw [him _ (hMh u)]; ring
    have e2 : ∀ r, (K r a b).im = (1 / 2) * (Y2 * K r).trace.re := fun r => by
      rw [him _ (hKh r)]; ring
    simp_rw [e1, e2]
    rw [integral_const_mul, integral_const_mul, heq Y2 hY2h]

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Operator layer cake theorem**, entrywise: for `S > 0` and `ρ ≥ 0`,
`∫₀^∞ {ρ > uS} du = ∫₀^∞ (S+r)⁻¹ ρ (S+r)⁻¹ dr`. -/
lemma layer_cake_entry {V : Matrix n n ℂ} {s : n → ℝ} (hV1 : star V * V = 1)
    (hV2 : V * star V = 1) (hs : ∀ k, 0 < s k) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (a b : n) :
    IntegrableOn (fun u => Pp (conjD V s) ρ u a b) (Set.Ioi 0) ∧
      IntegrableOn (fun r => (Ri V s r * ρ * Ri V s r) a b) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi 0, Pp (conjD V s) ρ u a b = ∫ r in Set.Ioi 0, (Ri V s r * ρ * Ri V s r) a b := by
  have hρh : ρ.IsHermitian := hρ.1
  apply entry_of_trace (fun u => Pp (conjD V s) ρ u) (fun r => Ri V s r * ρ * Ri V s r)
  · intro u
    have h : IsSelfAdjoint (Pp (conjD V s) ρ u) := cfc_predicate ind _
    rw [← Matrix.star_eq_conjTranspose]
    exact h.star_eq
  · intro r
    unfold Ri
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjD_herm, hρh.eq, Matrix.mul_assoc]
  · intro Y hY
    exact integrable_trace_Pp hV1 hV2 hs ρ Y hρh hY
  · intro Y hY
    have e : (fun r => (Y * (Ri V s r * ρ * Ri V s r)).trace.re) =
        fun r => (Ri V s r * ρ * Ri V s r * Y).trace.re := by
      funext r; rw [Matrix.trace_mul_comm]
    rw [e]
    exact integrable_trRiRi V s hV1 hs ρ Y
  · intro Y hY
    have h := layer_cake_trace hV1 hV2 hs ρ Y hρh hY
    rw [Jv_neg_zero hs ρ hρ Y, sub_zero] at h
    unfold Jv Bv at h
    rw [h]
    congr 1
    funext r
    rw [Matrix.trace_mul_comm]

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

/-- reindexing as a star algebra equivalence -/
def reindexStar {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m) :
    Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix m m ℂ :=
  { (Matrix.reindexAlgEquiv ℂ ℂ e : Matrix n n ℂ ≃ₐ[ℂ] Matrix m m ℂ) with
    map_star' := fun X => by
      simp [Matrix.star_eq_conjTranspose]
    map_smul' := fun c X => by
      ext i j
      simp }

lemma reindexStar_apply {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (X : Matrix n n ℂ) : reindexStar e X = Matrix.reindex e e X := rfl

lemma continuous_reindexStar {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) : Continuous (reindexStar e) := by
  show Continuous (fun X : Matrix n n ℂ => Matrix.reindex e e X)
  exact continuous_id.matrix_reindex e e

lemma cfc_reindex {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (e : n ≃ m) (f : ℝ → ℝ) (X : Matrix n n ℂ) (hX : X.IsHermitian) :
    cfc f (Matrix.reindex e e X) = Matrix.reindex e e (cfc f X) := by
  have h := StarAlgHomClass.map_cfc (reindexStar e) f X
    ((Matrix.finite_real_spectrum (A := X)).continuousOn f) (continuous_reindexStar e) hX.isSelfAdjoint
  rw [reindexStar_apply, reindexStar_apply] at h
  exact h.symm

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma spec_pos (S : Matrix n n ℂ) (hS : S.PosDef) : ∀ x ∈ spectrum ℝ S, 0 < x := by
  intro x hx
  rw [hS.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hS.eigenvalues_pos i

/-- The derivative of the matrix logarithm, entrywise, in the integral form. -/
lemma hasDerivAt_log_entry (S H : Matrix n n ℂ) (hS : S.PosDef) (hH : H.IsHermitian) (i j : n) :
    HasDerivAt (fun u : ℝ => (cfc Real.log (S + (u : ℝ) • H)) i j)
      (∫ r in Set.Ioi 0, (Ri (hS.1.eigenvectorUnitary : Matrix n n ℂ) hS.1.eigenvalues r * H *
        Ri (hS.1.eigenvectorUnitary : Matrix n n ℂ) hS.1.eigenvalues r) i j) 0 := by
  set e := Fintype.equivFin n with he
  set S' := Matrix.reindex e e S with hS'
  set H' := Matrix.reindex e e H with hH'
  have hS'psd : S'.PosSemidef := hS.posSemidef.submatrix _
  have hH'h : H'.IsHermitian := hH.submatrix _
  have hsupp : PrettyGoodShadow.suppProj S' * H' * PrettyGoodShadow.suppProj S' = H' := by
    have h1 : PrettyGoodShadow.suppProj S' = 1 := by
      unfold PrettyGoodShadow.suppProj
      rw [hS', cfc_reindex e _ S hS.1]
      have : cfc (fun u : ℝ => if u = 0 then (0 : ℝ) else 1) S = 1 := by
        rw [cfc_congr (g := fun _ => (1 : ℝ)) (fun x hx => by
          simp [(spec_pos S hS x hx).ne'])]
        exact cfc_const_one ℝ S hS.1.isSelfAdjoint
      rw [this]
      simp
    rw [h1, Matrix.one_mul, Matrix.mul_one]
  have h := PrettyGoodShadow.eq_11_derivative_log S' H' hS'psd hH'h hsupp (e i) (e j)
  have hfun : (fun u : ℝ => (cfc Real.log (S' + u • H')) (e i) (e j)) =
      fun u : ℝ => (cfc Real.log (S + (u : ℝ) • H)) i j := by
    funext u
    have hSH : (S + (u : ℝ) • H).IsHermitian := by
      rw [← Complex.coe_smul]
      exact herm_add_smul S H hS.1 hH u
    have : S' + u • H' = Matrix.reindex e e (S + (u : ℝ) • H) := by
      rw [hS', hH']
      ext a b
      simp
    rw [this, cfc_reindex e _ _ hSH]
    simp
  rw [hfun] at h
  convert h using 1
  unfold PrettyGoodShadow.divS
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr0 : (0 : ℝ) < r := hr
  have hdiag : (fun k => (((fun u : ℝ => if u = 0 then (0 : ℝ) else (u + r)⁻¹)
      (hS.1.eigenvalues k) : ℝ) : ℂ)) = fun k => (((hS.1.eigenvalues k + max r 0)⁻¹ : ℝ) : ℂ) := by
    funext k
    have hk := hS.eigenvalues_pos k
    simp only [hk.ne', if_false, max_eq_left hr0.le]
  have hsh : PrettyGoodShadow.shiftInv S' r =
      Matrix.reindex e e (Ri (hS.1.eigenvectorUnitary : Matrix n n ℂ) hS.1.eigenvalues r) := by
    unfold PrettyGoodShadow.shiftInv
    rw [hS', cfc_reindex e _ S hS.1, cfc_diag S hS.1, hdiag]
    rfl
  rw [hsh, hH', ← reindexStar_apply, ← reindexStar_apply, ← map_mul, ← map_mul,
    reindexStar_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma cfc_ind_smul (X : Matrix n n ℂ) (hX : X.IsHermitian) (c : ℝ) (hc : 0 < c) :
    cfc ind (((c : ℝ) : ℂ) • X) = cfc ind X := by
  rw [Complex.coe_smul, ← cfc_comp_smul c ind X ((Set.Finite.image _
    (Matrix.finite_real_spectrum (A := X))).continuousOn _) hX.isSelfAdjoint]
  refine cfc_congr (fun x _ => ?_)
  simp only [ind, Set.indicator, Set.mem_Ioi, smul_eq_mul]
  by_cases hx : 0 < x
  · rw [if_pos (mul_pos hc hx), if_pos hx]
  · rw [if_neg hx, if_neg]
    intro h
    exact hx (pos_of_mul_pos_right h hc.le)

/-- `cfc f M = 0` when `M ≤ 0` (as a quadratic form) and `f` vanishes on `(-∞, 0]`. -/
lemma cfc_zero_of_qf_nonpos (M : Matrix n n ℂ) (hM : M.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x, x ≤ 0 → f x = 0) (hq : ∀ v : n → ℂ, (star v ⬝ᵥ (M *ᵥ v)).re ≤ 0) : cfc f M = 0 := by
  apply cfc_eq_zero_of_nonpos M hM f hf
  intro k
  rw [hM.eigenvalues_eq k]
  exact hq _

lemma qf_nonneg_of_psd (A : Matrix n n ℂ) (hA : A.PosSemidef) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1

/-- Entries of `cfc ind X` are bounded by `1`. -/
lemma norm_cfc_ind_entry_le (X : Matrix n n ℂ) (hX : X.IsHermitian) (i j : n) :
    ‖(cfc ind X) i j‖ ≤ 1 := by
  set P := cfc ind X with hP
  have hP2 : P * P = P := by
    rw [hP, ← cfc_mul ind ind X (contOn _ _) (contOn _ _)]
    refine cfc_congr (fun x _ => ?_)
    simp only [ind, Set.indicator, Set.mem_Ioi]
    split_ifs <;> simp
  have hPh : Pᴴ = P := by
    have h : IsSelfAdjoint P := cfc_predicate ind X
    rw [← Matrix.star_eq_conjTranspose]
    exact h.star_eq
  have hsym : ∀ a b, P b a = star (P a b) := by
    intro a b
    conv_lhs => rw [← hPh]
    rfl
  have hdiag : ∀ a, P a a = ∑ k, ((Complex.normSq (P a k) : ℝ) : ℂ) := by
    intro a
    have : (P * P) a a = P a a := by rw [hP2]
    rw [← this, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsym k a, Complex.star_def, Complex.normSq_conj, mul_comm, Complex.mul_conj]
  have hre : ∀ a, (P a a).re = ∑ k, Complex.normSq (P a k) := by
    intro a
    rw [hdiag a, Complex.re_sum]
    simp
  have him : ∀ a, (P a a).im = 0 := by
    intro a
    rw [hdiag a, Complex.im_sum]
    simp
  -- `P i i ≤ 1`
  have hii : (P i i).re ≤ 1 := by
    have h1 : Complex.normSq (P i i) ≤ (P i i).re := by
      rw [hre i]
      exact Finset.single_le_sum (f := fun k => Complex.normSq (P i k))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [Complex.normSq_apply, him i, mul_zero, add_zero] at h1
    nlinarith
  have hij : Complex.normSq (P i j) ≤ 1 := by
    have : Complex.normSq (P i j) ≤ (P i i).re := by
      rw [hre i]
      exact Finset.single_le_sum (f := fun k => Complex.normSq (P i k))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    linarith
  rw [Complex.normSq_eq_norm_sq] at hij
  nlinarith [norm_nonneg (P i j)]

/-- measurability of an entry of `cfc ind` along a continuous Hermitian family -/
lemma measurable_cfc_ind_entry {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (M : X → Matrix n n ℂ) (hM : Continuous M)
    (hH : ∀ x, (M x).IsHermitian) (i j : n) :
    Measurable (fun x => (cfc ind (M x)) i j) := by
  have hcont : ∀ N : ℕ, Continuous (fun x => (cfc (clampN N) (M x)) i j) := by
    intro N
    open scoped Matrix.Norms.L2Operator in
    have h : Continuous (fun x => cfc (clampN N) (M x)) :=
      Continuous.cfc_of_mem_nhdsSet (s := Set.univ) (clampN N) (by simp) hM
        (fun x => (hH x).isSelfAdjoint) (continuous_clampN N).continuousOn
    exact (continuous_apply j).comp ((continuous_apply i).comp h)
  refine measurable_of_tendsto_metrizable (fun N => (hcont N).measurable) ?_
  rw [tendsto_pi_nhds]
  intro x
  have h := tendsto_cfc_clampN _ (hH x)
  exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp h

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- the segment `S(s) = qσ + sρ` -/
noncomputable def Sfam (ρ σ : Matrix n n ℂ) (q s : ℝ) : Matrix n n ℂ :=
  ((q : ℝ) : ℂ) • σ + ((s : ℝ) : ℂ) • ρ

lemma Sfam_posDef (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (q s : ℝ) (hq : 0 < q)
    (hs : 0 ≤ s) : (Sfam ρ σ q s).PosDef := by
  unfold Sfam
  refine Matrix.PosDef.add_posSemidef (hσ.smul (by exact_mod_cast hq)) ?_
  exact hρ.smul (by exact_mod_cast hs)

lemma qf_expand (ρ σ : Matrix n n ℂ) (q s u : ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ ((ρ - ((u : ℝ) : ℂ) • Sfam ρ σ q s) *ᵥ v)).re =
      (1 - u * s) * (star v ⬝ᵥ (ρ *ᵥ v)).re - u * q * (star v ⬝ᵥ (σ *ᵥ v)).re := by
  unfold Sfam
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_add, smul_eq_mul, Complex.sub_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **Change of variables** `u = t/(q+st)`. -/
lemma cov (ρ σ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (q s : ℝ) (hq : 0 < q)
    (hs : 0 ≤ s) (i j : n) :
    ∫ u in Set.Ioi 0, (cfc ind (ρ - ((u : ℝ) : ℂ) • Sfam ρ σ q s)) i j =
      ∫ t in Set.Ioi 0, ((q / (q + s * t) ^ 2 : ℝ) : ℂ) * (cfc ind (ρ - ((t : ℝ) : ℂ) • σ)) i j := by
  set ψ : ℝ → ℝ := fun t => t / (q + s * t) with hψ
  set g : ℝ → ℂ := fun u => (cfc ind (ρ - ((u : ℝ) : ℂ) • Sfam ρ σ q s)) i j with hg
  have hden : ∀ t : ℝ, 0 < t → 0 < q + s * t := fun t ht => by positivity
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (q / (q + s * t) ^ 2) (Set.Ioi 0) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h := (hasDerivAt_id t).div ((hasDerivAt_id t).const_mul s |>.const_add q) (hden t ht0).ne'
    refine (h.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    field_simp
    ring
  have hinj : Set.InjOn ψ (Set.Ioi 0) := by
    intro t1 ht1 t2 ht2 h
    have h1 := hden t1 ht1
    have h2 := hden t2 ht2
    simp only [hψ] at h
    rw [div_eq_div_iff h1.ne' h2.ne'] at h
    have : q * t1 = q * t2 := by linarith
    exact mul_left_cancel₀ hq.ne' this
  have himg : ψ '' Set.Ioi 0 ⊆ Set.Ioi 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : (0 : ℝ) < t := ht
    exact div_pos ht0 (hden t ht0)
  -- off the image, the projection vanishes
  have hoff : ∀ u ∈ Set.Ioi (0 : ℝ) \ ψ '' Set.Ioi 0, g u = 0 := by
    rintro u ⟨hu, hnot⟩
    have hu0 : (0 : ℝ) < u := hu
    have hus : 1 ≤ u * s := by
      by_contra hlt
      push Not at hlt
      apply hnot
      refine ⟨u * q / (1 - u * s), div_pos (mul_pos hu0 hq) (by linarith), ?_⟩
      simp only [hψ]
      have h1 : (0 : ℝ) < 1 - u * s := by linarith
      field_simp
      ring
    simp only [hg]
    have hS := (Sfam_posDef ρ σ hρ hσ q s hq hs).1
    rw [cfc_zero_of_qf_nonpos _ (herm_sub_smul _ _ hρ.1 hS u) ind ind_zero (fun v => by
      rw [qf_expand]
      have a1 := qf_nonneg_of_psd ρ hρ v
      have a2 := qf_nonneg_of_psd σ hσ.posSemidef v
      have a3 : 0 ≤ u * q := (mul_pos hu0 hq).le
      nlinarith)]
    simp
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi himg hoff,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  have hd := hden t ht0
  simp only [hg]
  rw [abs_of_pos (by positivity), Complex.real_smul]
  congr 1
  -- `ρ − ψ(t) S(s) = c (ρ − tσ)` with `c = q/(q+st)`
  set c : ℝ := q / (q + s * t) with hc
  have hc0 : 0 < c := div_pos hq hd
  have e : ρ - ((ψ t : ℝ) : ℂ) • Sfam ρ σ q s = ((c : ℝ) : ℂ) • (ρ - ((t : ℝ) : ℂ) • σ) := by
    have e1 : ((ψ t : ℝ) : ℂ) * ((q : ℝ) : ℂ) = ((c : ℝ) : ℂ) * ((t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      simp only [hψ, hc]
      field_simp
    have e2 : 1 - ((ψ t : ℝ) : ℂ) * ((s : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      simp only [hψ, hc]
      field_simp
      ring
    unfold Sfam
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination (ρ a b) * e2 - (σ a b) * e1
  rw [e, cfc_ind_smul _ (herm_sub_smul _ _ hρ.1 hσ.1 t) c hc0]

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- the kernel `q/(q+st)²`, clamped to stay bounded off the quadrant -/
noncomputable def kern (q s t : ℝ) : ℝ := q / (q + max s 0 * max t 0) ^ 2

lemma kern_eq (q s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : kern q s t = q / (q + s * t) ^ 2 := by
  unfold kern; rw [max_eq_left hs, max_eq_left ht]

lemma kern_nonneg (q s t : ℝ) (hq : 0 < q) : 0 ≤ kern q s t := by
  unfold kern; positivity

lemma kern_le (q s t : ℝ) (hq : 0 < q) : kern q s t ≤ 1 / q := by
  unfold kern
  have h0 : 0 ≤ max s 0 * max t 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  rw [div_le_div_iff₀ (by positivity) hq]
  nlinarith

lemma measurable_kern (q : ℝ) : Measurable (fun z : ℝ × ℝ => kern q z.1 z.2) := by
  unfold kern
  fun_prop

/-- `∫₀^p q/(q+st)² ds = p/(q+pt)` -/
lemma kern_integral (q p t : ℝ) (hq : 0 < q) (hp : 0 < p) (ht : 0 < t) :
    ∫ s in Set.Ioc 0 p, kern q s t = p / (q + p * t) := by
  rw [← intervalIntegral.integral_of_le hp.le]
  have hden : ∀ s ∈ Set.uIcc 0 p, 0 < q + s * t := by
    intro s hs
    rw [Set.uIcc_of_le hp.le] at hs
    have := hs.1
    positivity
  have hcongr : ∀ s ∈ Set.uIcc 0 p, kern q s t = q / (q + s * t) ^ 2 := by
    intro s hs
    rw [Set.uIcc_of_le hp.le] at hs
    exact kern_eq q s t hs.1 ht.le
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ Set.uIcc 0 p, HasDerivAt (fun s => s / (q + s * t)) (q / (q + s * t) ^ 2) s := by
    intro s hs
    have hd := hden s hs
    have h := (hasDerivAt_id s).div (((hasDerivAt_id s).mul_const t).const_add q) hd.ne'
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const ?_ (fun s hs => (pow_pos (hden s hs) 2).ne')
    fun_prop

/-- the support cutoff for `t ↦ {ρ > tσ}` -/
lemma layer_support (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.PosDef) :
    ∃ T0 : ℝ, 0 ≤ T0 ∧ ∀ t : ℝ, T0 ≤ t → cfc ind (ρ - ((t : ℝ) : ℂ) • σ) = 0 := by
  set V := (hσ.1.eigenvectorUnitary : Matrix n n ℂ)
  have hV1 : star V * V = 1 := Unitary.star_mul_self_of_mem (hσ.1.eigenvectorUnitary).prop
  have hV2 : V * star V = 1 := Unitary.mul_star_self_of_mem (hσ.1.eigenvectorUnitary).prop
  have hσd : conjD V hσ.1.eigenvalues = σ := (spec_diag σ hσ.1).symm
  refine ⟨cutoff (V := V) (s := hσ.1.eigenvalues) ρ hρ, cutoff_nonneg _ _, fun t ht => ?_⟩
  have h := cfc_zero_large hV1 hV2 hσ.eigenvalues_pos ρ hρ ind ind_zero t ht
  rwa [hσd] at h

end LC


open scoped Matrix ComplexOrder MatrixOrder ENNReal
open MeasureTheory Filter Topology

namespace LC

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma Sfam_shift (ρ σ : Matrix n n ℂ) (q x y : ℝ) :
    Sfam ρ σ q x + (y - x) • ρ = Sfam ρ σ q y := by
  unfold Sfam
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-- **Eq. (13)**, core statement. -/
lemma eq13_core (ρ σ : Matrix n n ℂ) (p : ℝ) (hρ : ρ.PosSemidef) (hσ : σ.PosDef) (hp0 : 0 < p)
    (hp1 : p < 1) (i j : n) :
    IntegrableOn (fun t : ℝ => ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ *
        (cfc ind (ρ - ((t : ℝ) : ℂ) • σ)) i j) (Set.Ioi 0) ∧
      (cfc Real.log ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) -
          cfc Real.log (((1 - p : ℝ) : ℂ) • σ)) i j =
        (p : ℂ) * ∫ t in Set.Ioi (0 : ℝ), ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ *
          (cfc ind (ρ - ((t : ℝ) : ℂ) • σ)) i j := by
  set q := 1 - p with hqdef
  have hq : 0 < q := by linarith
  set P : ℝ → ℂ := fun t => (cfc ind (ρ - ((t : ℝ) : ℂ) • σ)) i j with hP
  obtain ⟨T0, hT0, hsupp⟩ := layer_support ρ σ hρ.1 hσ
  have hPm : Measurable P := measurable_cfc_ind_entry (fun t : ℝ => ρ - ((t : ℝ) : ℂ) • σ)
    (by fun_prop) (fun t => herm_sub_smul _ _ hρ.1 hσ.1 t) i j
  have hPb : ∀ t, ‖P t‖ ≤ 1 := fun t => norm_cfc_ind_entry_le _ (herm_sub_smul _ _ hρ.1 hσ.1 t) i j
  have hP0 : ∀ t, T0 ≤ t → P t = 0 := fun t ht => by
    simp only [hP]
    rw [hsupp t ht]
    simp
  set F : ℝ × ℝ → ℂ := fun z => ((kern q z.1 z.2 : ℝ) : ℂ) * P z.2 with hF
  -- integrability on the product
  have hFint : Integrable F ((volume.restrict (Set.Ioc (0 : ℝ) p)).prod
      (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    set g : ℝ → ℝ := (Set.Iio T0).indicator (fun _ => 1 / q) with hg
    have hg_int : Integrable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
      rw [hg, integrable_indicator_iff measurableSet_Iio]
      refine integrableOn_const ?_
      rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) p)) := by
      refine integrableOn_const ?_
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    refine (h1.mul_prod hg_int).mono' ?_ (Eventually.of_forall (fun z => ?_))
    · exact ((Complex.measurable_ofReal.comp (measurable_kern q)).mul
        (hPm.comp measurable_snd)).aestronglyMeasurable
    · simp only [hF, one_mul, hg]
      by_cases hz : z.2 < T0
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hz), norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (kern_nonneg q _ _ hq)]
        have := kern_le q z.1 z.2 hq
        have := kern_nonneg q z.1 z.2 hq
        have := hPb z.2
        have := norm_nonneg (P z.2)
        nlinarith
      · rw [Set.indicator_of_notMem (fun h => hz (Set.mem_Iio.mp h)), hP0 z.2 (not_lt.mp hz)]
        simp
  -- the derivative of `log S(s)` in the layer form
  have hDs : ∀ s : ℝ, 0 ≤ s → ∀ hS : (Sfam ρ σ q s).PosDef,
      (∫ r in Set.Ioi 0, (Ri (hS.1.eigenvectorUnitary : Matrix n n ℂ) hS.1.eigenvalues r * ρ *
        Ri (hS.1.eigenvectorUnitary : Matrix n n ℂ) hS.1.eigenvalues r) i j) =
        ∫ t in Set.Ioi 0, F (s, t) := by
    intro s hs hS
    have hV1 : star (hS.1.eigenvectorUnitary : Matrix n n ℂ) *
        (hS.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.star_mul_self_of_mem (hS.1.eigenvectorUnitary).prop
    have hV2 : (hS.1.eigenvectorUnitary : Matrix n n ℂ) *
        star (hS.1.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.mul_star_self_of_mem (hS.1.eigenvectorUnitary).prop
    have hsd : conjD (hS.1.eigenvectorUnitary : Matrix n n ℂ) hS.1.eigenvalues = Sfam ρ σ q s :=
      (spec_diag _ hS.1).symm
    have hlc := (layer_cake_entry hV1 hV2 hS.eigenvalues_pos ρ hρ i j).2.2
    rw [← hlc]
    unfold Pp
    rw [hsd, cov ρ σ hρ hσ q s hq hs i j]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [hF, hP]
    rw [kern_eq q s t hs (le_of_lt ht)]
  -- FTC on `[0, p]`
  have hderiv : ∀ x ∈ Set.uIcc 0 p, HasDerivAt (fun y => (cfc Real.log (Sfam ρ σ q y)) i j)
      (∫ t in Set.Ioi 0, F (x, t)) x := by
    intro x hx
    rw [Set.uIcc_of_le hp0.le] at hx
    have hx0 : 0 ≤ x := hx.1
    have hSx := Sfam_posDef ρ σ hρ hσ q x hq hx0
    have h := hasDerivAt_log_entry (Sfam ρ σ q x) ρ hSx hρ.1 i j
    rw [hDs x hx0 hSx] at h
    have h' : HasDerivAt (fun u : ℝ => (cfc Real.log (Sfam ρ σ q x + (u : ℝ) • ρ)) i j)
        (∫ t in Set.Ioi 0, F (x, t)) (x - x) := by
      rw [sub_self]; exact h
    have h2 := h'.comp_sub_const x x
    refine h2.congr_of_eventuallyEq (Eventually.of_forall (fun y => ?_))
    simp only
    rw [Sfam_shift]
  have hint : IntervalIntegrable (fun s => ∫ t in Set.Ioi 0, F (s, t)) volume 0 p := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp0.le]
    exact hFint.integral_prod_left
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  -- Fubini and the inner integral
  have hswap : ∫ s in Set.Ioc 0 p, ∫ t in Set.Ioi 0, F (s, t) =
      ∫ t in Set.Ioi 0, ∫ s in Set.Ioc 0 p, F (s, t) :=
    integral_integral_swap (f := fun s t => F (s, t)) hFint
  have hinner : ∀ t ∈ Set.Ioi (0 : ℝ), ∫ s in Set.Ioc 0 p, F (s, t) =
      ((p / (q + p * t) : ℝ) : ℂ) * P t := by
    intro t ht
    simp only [hF]
    rw [integral_mul_const]
    congr 1
    rw [integral_complex_ofReal, kern_integral q p t hq hp0 ht]
  have hform : ∀ t : ℝ, ((p / (q + p * t) : ℝ) : ℂ) * P t =
      (p : ℂ) * (((q + p * t : ℝ) : ℂ)⁻¹ * P t) := by
    intro t
    push_cast
    rw [div_eq_mul_inv]
    ring
  constructor
  · -- integrability
    have hI := (hFint.integral_prod_right).const_mul ((p : ℂ)⁻¹)
    refine hI.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hinner t ht, hform t, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hp0.ne'), one_mul]
  · -- the identity
    have hSp : Sfam ρ σ q p = (p : ℂ) • ρ + ((q : ℝ) : ℂ) • σ := by
      unfold Sfam; rw [add_comm]
    have hS0 : Sfam ρ σ q 0 = ((q : ℝ) : ℂ) • σ := by
      unfold Sfam; simp
    rw [Matrix.sub_apply, ← hSp, ← hS0, ← hftc, intervalIntegral.integral_of_le hp0.le, hswap,
      setIntegral_congr_fun measurableSet_Ioi hinner]
    simp_rw [hform]
    rw [integral_const_mul]

end LC


open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Eq. (13)** of arXiv:2609.39814: `log B − log(qσ) = p ∫₀^∞ (q + pt)⁻¹ P_t dt`, entrywise,
together with the integrability of the integrand. Proved via the operator layer cake theorem
(`LC.layer_cake_entry`), the derivative of the matrix logarithm (`LC.hasDerivAt_log_entry`, from
`PrettyGoodShadow.eq_11_derivative_log`), a change of variables and Fubini (`LC.eq13_core`). -/
theorem solution {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) (p : ℝ)
    (hρ : SharpQMix.IsDensity ρ) (hσ : SharpQMix.IsDensity σ) (hσpos : σ.PosDef) (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∀ i j : n,
      IntegrableOn (fun t : ℝ => ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ * SharpQMix.layerProj ρ σ t i j)
          (Set.Ioi 0) ∧
        (SharpQMix.matLog ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) -
            SharpQMix.matLog (((1 - p : ℝ) : ℂ) • σ)) i j =
          (p : ℂ) * ∫ t in Set.Ioi (0 : ℝ), ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ *
            SharpQMix.layerProj ρ σ t i j := by
  intro i j
  exact LC.eq13_core ρ σ p hρ.1 hσpos hp0 hp1 i j
