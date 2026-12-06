-- Prove2me | solution 2 for GlobalTheory.CodiffValPrimeW.valuation_le_one_of_mem_codiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:49.373309+00:00
-- url     : https://prove2.me/submissions/77bcb060-e1a4-4b76-bce8-efe583cb0486

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_35.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlaces
import Definitions.hex_4d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemInverseDifferentIdealPowRealIffUnramifiedCm
import Definitions.hex_ac.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfIntegralTrace
import Theorems.hex_5e.hex_00.Thm_Formalism_L2_DIV_LiftTest_mem_one_iff
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_c1.hex_d5.Thm_GlobalTheory_DiffCoprimeP_not_le_differentIdeal_of_psiUnr
import Theorems.hex_17.hex_29.Thm_GlobalTheory_Mem_FieldsLaws_unram
import Theorems.hex_9e.hex_5c.Thm_GlobalTheory_SnMass_SkewVol_differentIdeal_eq_map_of_unramified
import Theorems.hex_97.hex_d6.Thm_GlobalTheory_WittLow_mem_dual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CodiffValPrimeW
namespace GlobalTheory.CodiffValPrimeW
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) ∈ B.P →
    ∀ c : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * c))) → w.valuation E c ≤ 1 := by
  intro F E _ _ _ _ _ σ B hB w hw c hc

  have hF : ¬ differentIdeal ℤ (𝓞 F) ≤ (w.under (𝓞 F)).asIdeal :=
    GlobalTheory.DiffCoprimeP.not_le_differentIdeal_of_psiUnr hB.std _ (hB.psiP _ hw)

  have hu : Algebra.FormallyUnramified (𝓞 F) (𝓞 E) := by
    haveI := hB.unram
    infer_instance
  have hE : ¬ differentIdeal ℤ (𝓞 E) ≤ w.asIdeal := by
    rw [GlobalTheory.SnMass.SkewVol.differentIdeal_eq_map_of_unramified hu]
    intro h
    exact hF (Ideal.map_le_iff_le_comap.1 h)
  obtain ⟨d, hdD, hdw⟩ := Set.not_subset.1 hE

  have hcd : c ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [FractionalIdeal.mem_dual (one_ne_zero (α := FractionalIdeal (𝓞 E)⁰ E))]
    intro a ha
    obtain ⟨o, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hc o)
    refine ⟨n, ?_⟩
    rw [hn, Algebra.traceForm_apply, mul_comm]

  have h1 : c * (d : E) ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    have hne : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
      FractionalIdeal.dual_ne_zero ℤ ℚ (one_ne_zero (α := FractionalIdeal (𝓞 E)⁰ E))
    have hmul := FractionalIdeal.mul_mem_mul hcd
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨d, hdD, rfl⟩ :
        (d : E) ∈ ((differentIdeal ℤ (𝓞 E) : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E))
    rwa [coeIdeal_differentIdeal ℤ ℚ E (𝓞 E), mul_inv_cancel₀ hne] at hmul
  obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff _).1 h1
  have hvx : w.valuation E (c * (d : E)) ≤ 1 := by
    rw [← hx]
    exact w.valuation_le_one x
  have hvd : w.valuation E (d : E) = 1 :=
    le_antisymm (w.valuation_le_one d) (not_lt.1 fun h => hdw ((w.valuation_lt_one_iff_mem d).1 h))
  rw [map_mul, hvd, mul_one] at hvx
  exact hvx
end GlobalTheory.CodiffValPrimeW
