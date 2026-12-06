-- Prove2me | solution 2 for PI.AprimeInfW.isOpen_IndI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:45.417243+00:00
-- url     : https://prove2.me/submissions/aa3783c4-57b8-45b2-b1ed-b65e14671914

import Mathlib
import Definitions.hex_de.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushInv
import Definitions.hex_5a.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushLF
import Theorems.hex_5f.hex_70.Thm_PI_AprimeInfW_isOpen_linIndep
import Theorems.hex_b7.hex_a2.Thm_PI_AprimeInfW_lip_ainf
import Theorems.hex_6a.hex_d5.Thm_PI_AprimeInfW_isOpen_units_Ainf
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open scoped TensorProduct
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets Matrix
namespace PI.AprimeInfW
theorem _root_.solution {D : D7} (X : HidaSetting D) : IsOpen (IndI X) := by
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  exact isOpen_linIndep (Module.finBasis X.B.I.F X.B.I.E) (Ainf X.B.I.F) (isOpen_units_Ainf _) (lip_ainf _)
end PI.AprimeInfW
