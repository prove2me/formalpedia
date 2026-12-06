-- Prove2me | solution 1 for PositivityTheory.LocInh.inv_galBdRField_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:22:19.029618+00:00
-- url     : https://prove2.me/submissions/aabadb90-32b4-43b0-89a3-af9f6bde12d9

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Theorems.hex_c1.hex_9b.Thm_PositivityTheory_LocInh_inv_galBdRField_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution {K : IntermediateField ℚ_[l] (Om l)} (σ : Gal(PadicAlgCl l/K)) :
    galBdRField σ = Per6.σD (σ.restrictScalars ℚ_[l]) :=
  inv_galBdRField_congr σ (Per6.toBot (σ.restrictScalars ℚ_[l])) fun _ => rfl
end PositivityTheory.LocInh
