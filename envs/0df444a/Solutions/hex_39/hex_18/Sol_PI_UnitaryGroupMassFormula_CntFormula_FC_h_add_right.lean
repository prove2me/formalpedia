-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.FC.h_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:21:50.609848+00:00
-- url     : https://prove2.me/submissions/ba08c2a6-0b17-485a-9fc4-0e46cb142774

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
namespace PI.UnitaryGroupMassFormula.CntFormula.FC
theorem _root_.solution (H : Loc.HermSp M V) (x y y' : V) : H.h x (y + y') = H.h x y + H.h x y' := by
  rw [H.h_herm (y + y') x, H.h_add_left, map_add, ← H.h_herm y x, ← H.h_herm y' x]
end PI.UnitaryGroupMassFormula.CntFormula.FC
