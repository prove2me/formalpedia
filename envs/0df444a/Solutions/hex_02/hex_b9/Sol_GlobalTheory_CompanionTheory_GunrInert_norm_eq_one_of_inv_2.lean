-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GunrInert.norm_eq_one_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:11.00015+00:00
-- url     : https://prove2.me/submissions/64e339cb-ccda-453e-a797-6d4d79b6400d

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_ab.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFive
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CompanionTheory_GunrInert_mem_integers_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInert
open PositivityTheory.PfSWUS.Loc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.GunrInert
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {y : Fv F v} (hy : y ≠ 0)
    (h1 : y ∈ v.adicCompletionIntegers F) (h2 : y⁻¹ ∈ v.adicCompletionIntegers F) : ‖y‖ = 1 := by
  rw [mem_integers_iff] at h1 h2
  have e : ‖y‖ * ‖y⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hy, norm_one]
  nlinarith [norm_nonneg y, norm_nonneg y⁻¹]
end GlobalTheory.CompanionTheory.GunrInert
