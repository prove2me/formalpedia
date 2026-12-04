-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.lA_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:56:47.661613+00:00
-- url     : https://prove2.me/submissions/7aaee41f-9474-4ee4-92e9-207a6884292e

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Theorems.hex_14.hex_1e.Thm_Formalism_L2_Fam_ThC_lA_eA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (d : BesDat A B ι)
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (a : Fin d.ρ → AE D) : (lA d).mulVec ((eA d).mulVec a) = a := by
  rw [Matrix.mulVec_mulVec, lA_eA, Matrix.one_mulVec]
end Formalism.L2.Fam.ThC
