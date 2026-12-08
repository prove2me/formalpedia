-- Prove2me | solution 3 for GlobalTheory.SphLineComm.evFin_atPl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:11:09.099981+00:00
-- url     : https://prove2.me/submissions/90ae48f4-f56f-44b4-8412-72dbb7d9fb71

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b5.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitQuotientFiniteReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (v w : Pl F) (β : Fv F v) :
    evFin F w (atPl v β) = Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F w (singleFin v β) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold evFin; try unfold atPl; try unfold Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV; first | rfl | omega | ring | norm_num | simp_all | grind)
