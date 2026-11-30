-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.lift_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:04:08.845992+00:00
-- url     : https://prove2.me/submissions/f3241746-f40f-4492-a8fb-70f1454f4b0f

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_98.hex_17.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_tmul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (y : Af D.host.F ⊗[D.host.F] D.host.E) (z : AE D) : lift y * z = lift (y * finPart D z) := by
  induction y using TensorProduct.induction_on with
  | zero => rw [lift_zero, zero_mul, zero_mul, lift_zero]
  | add y y' hy hy' => rw [lift_add, add_mul, hy, hy', ← lift_add, add_mul]
  | tmul a w =>
    induction z using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero, lift_zero]
    | add z z' hz hz' => rw [mul_add, hz, hz', map_add, mul_add, lift_add]
    | tmul p w' =>
      rw [lift_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      erw [Algebra.TensorProduct.map_tmul]
      rw [Algebra.TensorProduct.tmul_mul_tmul, lift_tmul]
      congr 1
      exact Prod.ext (zero_mul _) rfl
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
