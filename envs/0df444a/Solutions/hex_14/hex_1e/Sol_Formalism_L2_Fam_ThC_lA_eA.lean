-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.lA_eA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:47:02.528499+00:00
-- url     : https://prove2.me/submissions/e636bd41-8986-46ea-a245-ce17afac15b7

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN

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
theorem _root_.solution : HMul.hMul (lA d) (eA d) = (1 : Matrix (Fin d.ρ) (Fin d.ρ) (AE D)) := by
  unfold lA eA
  rw [← Matrix.map_mul, (left_inv d.e d.e_iso.1).choose_spec, Matrix.map_one _ (incA D).map_zero (incA D).map_one]
end Formalism.L2.Fam.ThC
