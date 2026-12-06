-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_GaloisCommutant_coe__Q_067c58940308
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:27:12.720572+00:00
-- url     : https://prove2.me/submissions/7709b58d-d0b3-4ad3-bd99-fd2b91e7e850

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris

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
open PositivityTheory.LocInh.GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh.GaloisCommutant
theorem _root_.solution (g : GQ l) :
    ((χQ l g : ℚ_[l]ˣ) : ℚ_[l]) = ((cycloChar ⊥ (Per6.toBot g) : ℤ_[l]) : ℚ_[l]) := rfl
end PositivityTheory.LocInh.GaloisCommutant
