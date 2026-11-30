-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnramDual.algebraMap_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:54.880803+00:00
-- url     : https://prove2.me/submissions/b4ccc584-b91d-47b4-b2ff-b9bab1d839d0

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
noncomputable section
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E]
variable (E)
namespace GlobalTheory.CompanionTheory.UnramDual
theorem _root_.solution {a : k} (ha : valuation k a ≤ 1) :
    valuation E (algebraMap k E a) ≤ 1 := by
  have h1 : (a : k) ≤ᵥ 1 := by
    rw [← map_one (valuation k)] at ha
    exact (Valuation.Compatible.vle_iff_le (v := valuation k) a 1).2 ha
  have h2 : algebraMap k E a ≤ᵥ algebraMap k E 1 := (ValuativeExtension.vle_iff_vle a 1).2 h1
  have h3 := (Valuation.Compatible.vle_iff_le (v := valuation E) _ _).1 h2
  simpa using h3
end GlobalTheory.CompanionTheory.UnramDual
