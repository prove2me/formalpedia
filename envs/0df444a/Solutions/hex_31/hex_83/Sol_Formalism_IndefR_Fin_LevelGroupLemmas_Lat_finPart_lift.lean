-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.finPart_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:04:21.835645+00:00
-- url     : https://prove2.me/submissions/e6770f47-95e6-4878-9556-5a11d26d730f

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
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (y : Af D.host.F ⊗[D.host.F] D.host.E) : finPart D (lift y) = y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [lift_zero, map_zero]
  | tmul a w =>
    rw [lift_tmul]
    erw [Algebra.TensorProduct.map_tmul]
    rfl
  | add x y hx hy => rw [lift_add, map_add, hx, hy]
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
