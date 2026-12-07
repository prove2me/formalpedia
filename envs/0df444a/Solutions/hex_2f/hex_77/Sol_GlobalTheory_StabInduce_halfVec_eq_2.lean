-- Prove2me | solution 2 for GlobalTheory.StabInduce.halfVec_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:27:30.00631+00:00
-- url     : https://prove2.me/submissions/5bc6aaf7-d453-4ac3-902c-a006216ef1b8

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalVectorMemIdealCompletedLatticeIffStatement
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_f8.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAutomorphismModHalfLevel
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StabInduce
variable {D : D7} (V : HSp D)
theorem solution (b : 𝓞 D.host.E) (z : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) :
    halfVec V b z = ((1 : Af D.host.F) ⊗ₜ[D.host.F] (b : D.host.E)) • z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
