-- Prove2me | solution 1 for LownerHeinzCore.operatorConcaveOn_rpow_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:01.4587+00:00
-- url     : https://prove2.me/submissions/498634cc-5714-4657-8f51-f27b970ac6b3

import Definitions.hex_a4.hex_84.Def_Quantum_TraceInequality_LownerHeinz_Reciprocal
import Definitions.hex_3f.hex_98.Def_Quantum_TraceInequality_LownerHeinz_RpowZeroOne
import Theorems.hex_b1.hex_c8.Thm_LownerHeinzCore_cfcR_ratio_add_le_cfcR_ratio_add_of_le
import Theorems.hex_ce.hex_07.Thm_LownerHeinzCore_operatorConcaveOn_ratio_add_t_Ici
import Theorems.hex_66.hex_5c.Thm_LownerHeinzCore_cfcR_rpow_le_cfcR_rpow_of_le
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
import Theorems.hex_ec.hex_32.Thm_LownerHeinzCore_isSelfAdjoint_convexCombo
import Theorems.hex_84.hex_fe.Thm_LownerHeinzCore_nonneg_of_spectrum_subset_Ici

attribute [local gcongr] LownerHeinzCore.cfcR_ratio_add_le_cfcR_ratio_add_of_le
attribute [local gcongr] LownerHeinzCore.cfcR_rpow_le_cfcR_rpow_of_le
section
namespace LownerHeinzCore
universe u
open CFC
section Spectrum
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial (𝓐)] in
omit [StarOrderedRing 𝓐] in
private lemma cfcₙ_rpowIntegrand₀₁_eq_smul_cfcR_ratio {q : NNReal} (hq : q ∈ Set.Ioo (0 : NNReal) 1)
    {t : ℝ} (htpos : 0 < t) (X : 𝓐) (hX0 : 0 ≤ X) :
    cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) X =
      (t ^ ((q : ℝ) - 1)) • cfcR (fun x : ℝ => x / (x + t)) X := by
  have hq_real : ((q : ℝ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(NNReal.coe_pos).2 hq.1, (NNReal.coe_lt_coe).2 hq.2⟩
  let ratio : ℝ → ℝ := fun x => x / (x + t)
  let r : ℝ := t ^ ((q : ℝ) - 1)
  have hcont_ratio : ContinuousOn ratio (spectrum ℝ X) :=
    continuousOn_id.div (continuousOn_id.add continuousOn_const) fun x hx ↦
      ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hX0 hx) htpos)
  have hcfcₙ : cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) X =
      cfcR (Real.rpowIntegrand₀₁ (q : ℝ) t) X := by
    simpa using
      (cfcₙ_eq_cfc (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint)
        (f := Real.rpowIntegrand₀₁ (q : ℝ) t) (a := X)
        (hf := (Real.continuousOn_rpowIntegrand₀₁_Ici hq_real htpos).mono fun x hx ↦
          Set.mem_Ici.mpr (quasispectrum_nonneg_of_nonneg X hX0 x hx)) (hf0 := by simp))
  have hEq :
      (spectrum ℝ X).EqOn (Real.rpowIntegrand₀₁ (q : ℝ) t) (fun x : ℝ ↦ r * ratio x) := by
    intro x hx
    simp [r, ratio, add_comm, mul_div_assoc,
      Real.rpowIntegrand₀₁_eq_pow_div hq_real htpos.le (spectrum_nonneg_of_nonneg hX0 hx)]
  calc
    cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) X =
        cfcR (Real.rpowIntegrand₀₁ (q : ℝ) t) X := hcfcₙ
    _ = cfcR (fun x : ℝ ↦ r * ratio x) X := cfc_congr hEq
    _ = r • cfcR ratio X := by
      simpa using
        (cfc_const_mul (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (r := r) (f := ratio)
          (a := X) (hf := hcont_ratio))
    _ = (t ^ ((q : ℝ) - 1)) • cfcR (fun x : ℝ => x / (x + t)) X := by
      rfl
private lemma cfcR_ratio_weighted_le {t : ℝ} (htpos : 0 < t) {A B : 𝓐} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cfcR (fun x : ℝ => x / (x + t)) A + b • cfcR (fun x : ℝ => x / (x + t)) B
      ≤ cfcR (fun x : ℝ => x / (x + t)) (a • A + b • B) := by
  have ha1 : a = 1 - b := by linarith [hab]
  have hb1 : b ≤ 1 := by linarith [ha, hab]
  have hspec (X : 𝓐) (hX0 : 0 ≤ X) : spectrum ℝ X ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦
    Set.mem_Ici.mpr (spectrum_nonneg_of_nonneg hX0 hx)
  have hOp := operatorConcaveOn_ratio_add_t_Ici (𝓐 := 𝓐) t htpos
  have hneg' :
      cfcR (fun x : ℝ ↦ - (x / (x + t))) ((1 - b) • A + b • B)
        ≤ (1 - b) • cfcR (fun x : ℝ ↦ - (x / (x + t))) A
          + b • cfcR (fun x : ℝ ↦ - (x / (x + t))) B := by
    dsimp [OperatorConcaveOn, OperatorConvexOn] at hOp
    exact hOp (A := A) (B := B) (t := b) (IsSelfAdjoint.of_nonneg hA0)
      (IsSelfAdjoint.of_nonneg hB0) hb hb1 (hspec A hA0) (hspec B hB0)
  have hneg'' :
      -cfcR (fun x : ℝ => x / (x + t)) ((1 - b) • A + b • B)
        ≤ -((1 - b) • cfcR (fun x : ℝ => x / (x + t)) A
            + b • cfcR (fun x : ℝ => x / (x + t)) B) := by
    have h' :
        -cfcR (fun x : ℝ => x / (x + t)) ((1 - b) • A + b • B)
          ≤ -(b • cfcR (fun x : ℝ => x / (x + t)) B
              + (1 - b) • cfcR (fun x : ℝ => x / (x + t)) A) := by
      simpa [cfcR, cfc_neg, smul_neg, neg_add] using hneg'
    simpa [add_comm, add_left_comm, add_assoc] using h'
  simpa [ha1, add_comm, add_left_comm, add_assoc] using neg_le_neg_iff.mp hneg''
private lemma concaveOn_cfcₙ_rpowIntegrand₀₁ {q : NNReal} (hq : q ∈ Set.Ioo (0 : NNReal) 1)
    {t : ℝ} (htpos : 0 < t) :
    ConcaveOn ℝ (Set.Ici (0 : 𝓐)) (fun A : 𝓐 => cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) A) := by
  have hq_real : ((q : ℝ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(NNReal.coe_pos).2 hq.1, (NNReal.coe_lt_coe).2 hq.2⟩
  refine ⟨convex_Ici (𝕜 := ℝ) (0 : 𝓐), ?_⟩
  intro A hA B hB a b ha hb hab
  have hA0 : 0 ≤ A := by simpa [Set.Ici] using hA
  have hB0 : 0 ≤ B := by simpa [Set.Ici] using hB
  have hAB0 : 0 ≤ a • A + b • B := add_nonneg (smul_nonneg ha hA0) (smul_nonneg hb hB0)
  let ratio : ℝ → ℝ := fun x => x / (x + t)
  let r : ℝ := t ^ ((q : ℝ) - 1)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (le_of_lt htpos) _
  have hrepr (X : 𝓐) (hX0 : 0 ≤ X) :
      cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) X = r • cfcR ratio X := by
    simpa [r, ratio] using cfcₙ_rpowIntegrand₀₁_eq_smul_cfcR_ratio  (q := q) hq htpos X hX0
  have hratio :
      a • cfcR ratio A + b • cfcR ratio B ≤ cfcR ratio (a • A + b • B) := by
    -- use the separate lemma to keep heartbeats per-declaration small
    -- (`ratio` is a local abbreviation here)
    simpa [ratio] using cfcR_ratio_weighted_le  (t := t) htpos (A := A) (B := B) hA0 hB0 ha hb hab
  have hscaled : r • (a • cfcR ratio A + b • cfcR ratio B) ≤ r • cfcR ratio (a • A + b • B) :=
    smul_le_smul_of_nonneg_left hratio hr_nonneg
  have hL :
      a • cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) A + b • cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) B =
        r • (a • cfcR ratio A + b • cfcR ratio B) := by
    simp [hrepr A hA0, hrepr B hB0, smul_add, smul_smul, mul_comm]
  have hR :
      cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) (a • A + b • B) = r • cfcR ratio (a • A + b • B) := by
    simp [hrepr (a • A + b • B) hAB0]
  calc
    a • cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) A + b • cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) B
        = r • (a • cfcR ratio A + b • cfcR ratio B) := hL
    _ ≤ r • cfcR ratio (a • A + b • B) := hscaled
    _ = cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) (a • A + b • B) := hR.symm
private lemma concaveOn_nnrpow_Ioo {q : NNReal} (hq : q ∈ Set.Ioo (0 : NNReal) 1) :
    ConcaveOn ℝ (Set.Ici (0 : 𝓐)) (fun A : 𝓐 ↦ A ^ q) := by
  -- integral representation for `a ↦ a ^ q`
  obtain ⟨μ, hμ⟩ :=
    CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ (A := 𝓐) hq
  let ν : MeasureTheory.Measure ℝ := μ.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → 𝓐 → 𝓐 := fun t A => cfcₙ (Real.rpowIntegrand₀₁ (q : ℝ) t) A
  have hF_int : ∀ A ∈ Set.Ici (0 : 𝓐), MeasureTheory.Integrable (fun t => F t A) ν := by
    intro A hA
    simpa [F, ν, MeasureTheory.IntegrableOn] using (hμ A hA).1
  have hF_conc :
      ∀ᵐ t ∂ν, ConcaveOn ℝ (Set.Ici (0 : 𝓐)) (fun A : 𝓐 => F t A) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [F] using (concaveOn_cfcₙ_rpowIntegrand₀₁  (q := q) hq ht)
  have hconc_int :
      ConcaveOn ℝ (Set.Ici (0 : 𝓐)) (fun A : 𝓐 ↦ ∫ t, F t A ∂ν) :=
    MeasureTheory.integral_concaveOn_of_integrand_ae
      (μ := ν) (s := Set.Ici (0 : 𝓐)) (f := fun t A => F t A)
      (convex_Ici (𝕜 := ℝ) (0 : 𝓐)) hF_conc hF_int
  -- identify the integral with `A ^ q` on `Ici 0`
  refine hconc_int.congr ?_
  intro A hA
  -- `A ^ q` is the set integral of the integrand on `Ioi 0`
  have hEq : A ^ q = ∫ t, F t A ∂ν := by
    simpa [F, ν] using (hμ A hA).2
  simp [hEq]
private lemma concaveOn_rpow_Ioo {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ici (0 : 𝓐)) (fun A : 𝓐 ↦ A ^ p) := by
  -- reduce to the `ℝ≥0` exponent case
  let q : NNReal := ⟨p, le_of_lt hp.1⟩
  have hq0 : (0 : NNReal) < q := by
    have : (0 : ℝ) < (q : ℝ) := hp.1
    exact (NNReal.coe_pos).1 this
  have hq1 : q < (1 : NNReal) := by
    have : (q : ℝ) < (1 : ℝ) := hp.2
    exact (NNReal.coe_lt_coe).1 (by simpa using this)
  have hq : q ∈ Set.Ioo (0 : NNReal) 1 := ⟨hq0, hq1⟩
  -- main lemma: concavity for `a ↦ a ^ q`
  have hconc : ConcaveOn ℝ (Set.Ici (0 : 𝓐)) (fun A : 𝓐 ↦ A ^ q) :=
    concaveOn_nnrpow_Ioo  hq
  -- transport concavity from `A ^ q` to `A ^ p`
  refine hconc.congr ?_
  intro A hA
  -- `A ^ q = A ^ (q : ℝ)`, and `(q : ℝ) = p`
  exact CFC.nnrpow_eq_rpow (A := 𝓐) (a := A) (x := q) hq0
end Spectrum
end LownerHeinzCore
end

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by
  intro p hp
  by_cases hp0 : p = 0
  · subst hp0
    dsimp [OperatorConcaveOn, OperatorConvexOn]
    intro A B u hA hB hu0 hu1 As Bs
    have hC : IsSelfAdjoint ((1 - u) • A + u • B) := isSelfAdjoint_convexCombo u hA hB
    have hfun : (fun x : ℝ ↦ - (x ^ (0 : ℝ))) = (fun _ : ℝ ↦ (-1 : ℝ)) := by
      funext x
      simp
    have hconst (T : 𝓐) (hT : IsSelfAdjoint T) :
        cfcR (fun _ : ℝ ↦ (-1 : ℝ)) T = (-1 : 𝓐) := by
      simpa [cfcR] using
        (cfc_const (R := ℝ) (A := 𝓐) (p := IsSelfAdjoint) (-1 : ℝ) T hT)
    rw [hfun]
    rw [hconst _ hC, hconst _ hA, hconst _ hB]
    simp
  by_cases hp1 : p = 1
  · subst hp1
    dsimp [OperatorConcaveOn, OperatorConvexOn]
    intro A B u hA hB hu0 hu1 As Bs
    have hC : IsSelfAdjoint ((1 - u) • A + u • B) := isSelfAdjoint_convexCombo u hA hB
    have hfun : (fun x : ℝ ↦ - (x ^ (1 : ℝ))) = (fun x : ℝ ↦ -x) := by
      funext x
      simp
    have hneg (T : 𝓐) (hT : IsSelfAdjoint T) :
        cfcR (fun x : ℝ ↦ -x) T = -T := by
      simpa [cfcR] using (cfc_neg_id (R := ℝ) (p := IsSelfAdjoint) (a := T) hT)
    rw [hfun]
    rw [hneg _ hC, hneg _ hA, hneg _ hB]
    -- both sides are `-((1-u)•A + u•B)`
    simp [add_comm, sub_eq_add_neg]
  have hp01 : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.lt_of_ne' hp0, hp.2.lt_of_ne hp1⟩
  dsimp [OperatorConcaveOn, OperatorConvexOn]
  intro A B u hA hB hu0 hu1 As Bs
  have hA0 : 0 ≤ A := nonneg_of_spectrum_subset_Ici hA As
  have hB0 : 0 ≤ B := nonneg_of_spectrum_subset_Ici hB Bs
  have hu0' : 0 ≤ (1 - u) := sub_nonneg.mpr hu1
  have hC0 : 0 ≤ (1 - u) • A + u • B :=
    add_nonneg (smul_nonneg hu0' hA0) (smul_nonneg hu0 hB0)
  set C : 𝓐 := (1 - u) • A + u • B
  have hC_mem : C ∈ Set.Ici (0 : 𝓐) := by
    simpa [C, Set.Ici] using hC0
  have hA_mem : A ∈ Set.Ici (0 : 𝓐) := by simpa [Set.Ici] using hA0
  have hB_mem : B ∈ Set.Ici (0 : 𝓐) := by simpa [Set.Ici] using hB0
  have hconcC : (1 - u) • (A ^ p) + u • (B ^ p) ≤ C ^ p := by
    have hab : (1 - u) + u = (1 : ℝ) := by ring
    simpa [C] using (concaveOn_rpow_Ioo  hp01).2 hA_mem hB_mem hu0' hu0 hab
  have hcalc (T : 𝓐) (hT0 : 0 ≤ T) :
      cfcR (fun x : ℝ ↦ x ^ p) T = T ^ p := by
    simpa [cfcR] using
      (CFC.rpow_eq_cfc_real (A := 𝓐) (a := T) (y := p) (ha := hT0)).symm
  have hconcC' :
      (1 - u) • cfcR (fun x : ℝ ↦ x ^ p) A + u • cfcR (fun x : ℝ ↦ x ^ p) B
        ≤ cfcR (fun x : ℝ ↦ x ^ p) C := by
    simpa [hcalc A hA0, hcalc B hB0, hcalc C hC0, C] using hconcC
  -- convert concavity into convexity of `x ↦ -x^p`
  simpa [cfcR, cfc_neg, smul_neg, neg_add, add_assoc, add_left_comm, add_comm] using
    neg_le_neg hconcC'
end LownerHeinzCore
