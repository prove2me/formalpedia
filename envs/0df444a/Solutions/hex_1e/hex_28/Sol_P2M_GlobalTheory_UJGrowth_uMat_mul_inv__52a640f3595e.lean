-- Prove2me | solution 1 for P2M_GlobalTheory_UJGrowth_uMat_mul_inv__52a640f3595e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:15.902367+00:00
-- url     : https://prove2.me/submissions/bad68922-868b-425e-9cbe-48de24f5fabf

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJHaarEntryBoundedPolynomialGrowth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open scoped Matrix
open GlobalTheory GlobalTheory.UJGrowth
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.UJGrowth
theorem _root_.solution (g : Formalism.REAL.UJ ε) : Formalism.MainNotions.S.uMat g * Formalism.MainNotions.S.uMat g⁻¹ = 1 := by
  rw [← show Formalism.MainNotions.S.uMat (g * g⁻¹) = Formalism.MainNotions.S.uMat g * Formalism.MainNotions.S.uMat g⁻¹ from rfl, mul_inv_cancel]
  rfl
end GlobalTheory.UJGrowth
