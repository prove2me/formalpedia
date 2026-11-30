-- Prove2me | solution 1 for PIW.MassDataColumns.inG_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:50:28.757494+00:00
-- url     : https://prove2.me/submissions/6e0cc21b-4ef2-431a-9e65-32121e257f81

import Definitions.hex_e9.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_FirstProjMkVecEqMulVec
import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution {X : HidaSetting D} {p : TypX X} {a b : FpX X p} (ha : InG X p a) (hb : InG X p b) : InG X p (a - b) := by
  obtain ⟨y1, rfl⟩ := ha
  obtain ⟨y2, rfl⟩ := hb
  exact ⟨y1 - y2, by push_cast; ring⟩
end PIW.MassDataColumns
