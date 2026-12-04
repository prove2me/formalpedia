-- Prove2me | solution 1 for GlobalTheory.ConstTermSmooth.contDiffOn_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:10:47.729763+00:00
-- url     : https://prove2.me/submissions/5f8f14dd-22bd-4d32-a17d-d0a81a941114

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Theorems.hex_a7.hex_e6.Thm_GlobalTheory_ConstTermSmooth_contDiffOn_invM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ConstTermSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.ConstTermSmooth
theorem _root_.solution (i : Fin (Module.finrank ℝ (Lie E a))) : ContDiffOn ℝ ∞ (coef i) (invSet E a) := by
  refine contDiffOn_clm_apply.2 fun Y => ?_
  exact (Complex.ofRealCLM ∘L LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Lie E a)).coord i) ∘L
    rmul Y).contDiff.comp_contDiffOn contDiffOn_invM
end GlobalTheory.ConstTermSmooth
