-- Prove2me | solution 1 for WSSRobust.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:04:30.710184+00:00
-- url     : https://prove2.me/submissions/6ce56ecb-165a-4c5f-9881-ea1ce78060b9

import Mathlib
import Definitions.hex_85.hex_21.Def_WSSRobust_Estimation
import Theorems.hex_34.hex_84.Thm_WSSRobust_lemma_10

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory

open WSSRobust
open QAlgorithms QAlgorithms.Schur QAlgorithms.Measurements

open scoped ComplexOrder

namespace L19Aux

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues;
in particular it is nonnegative. -/
lemma traceNorm_nonneg_herm (A : Matrix I I ℂ) (hA : A.IsHermitian) : 0 ≤ traceNorm A := by
  have key : traceNorm A = ∑ i, |hA.eigenvalues i| := by
    unfold traceNorm
    have hsa : IsSelfAdjoint A := hA
    have h1 : Aᴴ * A = A ^ 2 := by rw [hA.eq, sq]
    rw [h1, ← cfc_comp_pow (R := ℝ) Real.sqrt 2 A (ha := hsa)]
    have h2 : (fun x : ℝ => Real.sqrt (x ^ 2)) = fun x => |x| := by
      funext x; exact Real.sqrt_sq_eq_abs x
    rw [h2, hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    simp
  rw [key]
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

/-- An effect `0 ≤ E ≤ 1` has spread at most `1`. -/
lemma spread_le_one (E : Matrix I I ℂ) (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    spread E ≤ 1 := by
  rw [spread, dif_pos hE.1]
  have hup : ∀ i, hE.1.eigenvalues i ≤ 1 := by
    intro i
    have h1 := hE1.re_dotProduct_nonneg (hE.1.eigenvectorBasis i)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub] at h1
    have h2 := hE.1.eigenvalues_eq i
    have h3 : star ⇑(hE.1.eigenvectorBasis i) ⬝ᵥ ⇑(hE.1.eigenvectorBasis i) = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hE.1.eigenvectorBasis.orthonormal.1 i]
      simp
    rw [h3, RCLike.one_re] at h1
    linarith
  have hlow : ∀ i, 0 ≤ hE.1.eigenvalues i := hE.eigenvalues_nonneg
  have hsup : (⨆ i, hE.1.eigenvalues i) ≤ 1 := Real.iSup_le hup zero_le_one
  have hinf : 0 ≤ ⨅ i, hE.1.eigenvalues i := Real.iInf_nonneg hlow
  linarith

/-- The operators of a POVM on complementary measurable sets add up to the identity. -/
lemma povm_compl {O : Type*} [MeasurableSpace O] (M : OperatorPOVM I O) (u : Set O)
    (hu : MeasurableSet u) : M.operator u + M.operator uᶜ = 1 := by
  set B : ℕ → Set O := fun i => if i = 0 then u else if i = 1 then uᶜ else ∅ with hB
  have hBm : ∀ i, MeasurableSet (B i) := by
    intro i
    simp only [hB]
    split_ifs
    · exact hu
    · exact hu.compl
    · exact MeasurableSet.empty
  have hBd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    simp only [hB]
    split_ifs <;> first
      | omega
      | exact disjoint_compl_right
      | exact disjoint_compl_left
      | exact Set.disjoint_empty _
      | exact Set.empty_disjoint _
  have hU : (⋃ i, B i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rw [Set.mem_iUnion]
    by_cases hx : x ∈ u
    · exact ⟨0, by simp [hB, hx]⟩
    · exact ⟨1, by simp [hB, hx]⟩
  have hs := M.additive B hBm hBd
  rw [hU, M.total] at hs
  have hs2 : HasSum (fun i => M.operator (B i)) (∑ i ∈ ({0, 1} : Finset ℕ), M.operator (B i)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hB, hi.1, hi.2, M.empty]
  have := hs.unique hs2
  rw [Finset.sum_pair (by norm_num)] at this
  simpa [hB] using this.symm

end L19Aux

open L19Aux in
/-- Lemma 19 (Two-point bound), arXiv:2610.03582v3, p. 13, eq. (28). Let `ϑ₁, ϑ₂` be two
candidate values of an estimand in a metric space, at distance `s = dist ϑ₁ ϑ₂`, and `ω₁, ω₂`
two states on the same finite-dimensional space. Then for every measurement (a POVM on any
measurable outcome space) and every measurable estimator `ϑ̂`,
`max_{i ∈ {1,2}} E^{ω_i}_meas[d(ϑ̂, ϑ_i)] ≥ (s/2)(1 − T(ω₁, ω₂))` (expectations in `[0, ∞]`). -/
theorem solution {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {I : Type*} [Fintype I] [DecidableEq I] {O : Type*} [MeasurableSpace O]
    (M : OperatorPOVM I O) (θhat : O → Θ) (hθ : Measurable θhat) (ϑ₁ ϑ₂ : Θ)
    (ω₁ ω₂ : Matrix I I ℂ) (h₁ : IsDensityMatrix ω₁) (h₂ : IsDensityMatrix ω₂) :
    ENNReal.ofReal (dist ϑ₁ ϑ₂ / 2 * (1 - traceDist ω₁ ω₂)) ≤
      max (∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₁) ∂(bornLaw M ω₁ h₁))
        (∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₂) ∂(bornLaw M ω₂ h₂)) := by
  set P₁ := bornLaw M ω₁ h₁ with hP₁
  set P₂ := bornLaw M ω₂ h₂ with hP₂
  set T := traceDist ω₁ ω₂ with hT
  set s := dist ϑ₁ ϑ₂ with hs
  -- Step 1: Born probabilities of an event differ by at most `T`.
  have hherm : (ω₁ - ω₂).IsHermitian := h₁.1.1.sub h₂.1.1
  have htr : (ω₁ - ω₂).trace = 0 := by rw [Matrix.trace_sub, h₁.2, h₂.2, sub_self]
  have hTnn : 0 ≤ T := by
    rw [hT, traceDist]
    exact div_nonneg (traceNorm_nonneg_herm _ hherm) (by norm_num)
  have hdiff : ∀ u, MeasurableSet u →
      effectProb (M.operator u) ω₂ - effectProb (M.operator u) ω₁ ≤ T := by
    intro u hu
    have hpos := M.positive u hu
    have hcompl : (1 - M.operator u).PosSemidef := by
      have h := povm_compl M u hu
      rw [← h, add_sub_cancel_left]
      exact M.positive _ hu.compl
    have h10 := WSSRobust.lemma_10 (ω₁ - ω₂) (M.operator u) hherm htr hpos.1
    have hsp := spread_le_one _ hpos hcompl
    have htn := traceNorm_nonneg_herm _ hherm
    have e : effectProb (M.operator u) ω₂ - effectProb (M.operator u) ω₁ =
        -((ω₁ - ω₂) * M.operator u).trace.re := by
      simp only [effectProb]
      rw [Matrix.trace_mul_comm (ω₁ - ω₂), Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      ring
    rw [e]
    calc -((ω₁ - ω₂) * M.operator u).trace.re ≤ |((ω₁ - ω₂) * M.operator u).trace.re| :=
          neg_le_abs _
      _ ≤ ‖((ω₁ - ω₂) * M.operator u).trace‖ := Complex.abs_re_le_norm _
      _ ≤ 1 / 2 * traceNorm (ω₁ - ω₂) * spread (M.operator u) := h10
      _ ≤ 1 / 2 * traceNorm (ω₁ - ω₂) * 1 := by
          apply mul_le_mul_of_nonneg_left hsp
          positivity
      _ = T := by rw [hT, traceDist]; ring
  -- Step 2: the overlap measure `P₁ ⊓ P₂` has mass at least `1 - T`.
  have hP₂univ : P₂ Set.univ = 1 := by
    rw [hP₂, bornLaw_apply M ω₂ h₂ _ MeasurableSet.univ]
    simp [M.total, effectProb, h₂.2]
  haveI : IsFiniteMeasure P₂ := ⟨by rw [hP₂univ]; exact ENNReal.one_lt_top⟩
  have hinf : ENNReal.ofReal (1 - T) ≤ (P₁ ⊓ P₂) Set.univ := by
    rw [Measure.inf_apply MeasurableSet.univ]
    apply le_sInf
    rintro m ⟨t, rfl⟩
    simp only [Set.inter_univ]
    have hu : MeasurableSet (toMeasurable P₁ t) := measurableSet_toMeasurable _ _
    have htu : t ⊆ toMeasurable P₁ t := subset_toMeasurable _ _
    rw [← measure_toMeasurable t]
    have h2 : P₂ (toMeasurable P₁ t)ᶜ ≤ P₂ tᶜ := measure_mono (Set.compl_subset_compl.mpr htu)
    refine le_trans ?_ (add_le_add le_rfl h2)
    have ha : 0 ≤ effectProb (M.operator (toMeasurable P₁ t)) ω₁ :=
      born_nonnegative (M.positive _ hu) h₁.1
    have hb : 0 ≤ effectProb (M.operator (toMeasurable P₁ t)) ω₂ :=
      born_nonnegative (M.positive _ hu) h₂.1
    rw [measure_compl hu (measure_ne_top _ _), hP₂univ, hP₁, hP₂,
      bornLaw_apply M ω₁ h₁ _ hu, bornLaw_apply M ω₂ h₂ _ hu]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hb]
    refine le_trans ?_ ENNReal.ofReal_add_le
    apply ENNReal.ofReal_le_ofReal
    have := hdiff _ hu
    linarith
  -- Step 3: the sum of the two risks is at least `s · (P₁ ⊓ P₂)(O)`.
  have hm₁ : Measurable fun o => ENNReal.ofReal (dist (θhat o) ϑ₁) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.dist continuous_const).measurable.comp hθ)
  have hsum : ENNReal.ofReal s * (P₁ ⊓ P₂) Set.univ ≤
      (∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₁) ∂P₁) +
        ∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₂) ∂P₂ := by
    calc ENNReal.ofReal s * (P₁ ⊓ P₂) Set.univ = ∫⁻ _o, ENNReal.ofReal s ∂(P₁ ⊓ P₂) :=
          (lintegral_const _).symm
      _ ≤ ∫⁻ o, (ENNReal.ofReal (dist (θhat o) ϑ₁) + ENNReal.ofReal (dist (θhat o) ϑ₂))
            ∂(P₁ ⊓ P₂) := by
          apply lintegral_mono
          intro o
          dsimp only
          rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          apply ENNReal.ofReal_le_ofReal
          rw [hs, dist_comm (θhat o) ϑ₁]
          exact dist_triangle _ _ _
      _ = (∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₁) ∂(P₁ ⊓ P₂)) +
            ∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₂) ∂(P₁ ⊓ P₂) := lintegral_add_left hm₁ _
      _ ≤ _ := add_le_add (lintegral_mono' inf_le_left le_rfl) (lintegral_mono' inf_le_right le_rfl)
  -- Step 4: conclude.
  set E₁ := ∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₁) ∂P₁
  set E₂ := ∫⁻ o, ENNReal.ofReal (dist (θhat o) ϑ₂) ∂P₂
  have hs0 : 0 ≤ s := dist_nonneg
  by_cases h1T : 0 ≤ 1 - T
  · have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (s / 2 * (1 - T)) ≤ 2 * max E₁ E₂ := by
      calc (2 : ℝ≥0∞) * ENNReal.ofReal (s / 2 * (1 - T)) = ENNReal.ofReal (s * (1 - T)) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
        _ = ENNReal.ofReal s * ENNReal.ofReal (1 - T) := ENNReal.ofReal_mul hs0
        _ ≤ ENNReal.ofReal s * (P₁ ⊓ P₂) Set.univ := mul_le_mul' le_rfl hinf
        _ ≤ E₁ + E₂ := hsum
        _ ≤ max E₁ E₂ + max E₁ E₂ := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max E₁ E₂ := (two_mul _).symm
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2
  · have : s / 2 * (1 - T) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt (not_le.mp h1T))
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le
