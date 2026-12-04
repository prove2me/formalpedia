-- Prove2me | solution 2 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.isIntM_mul_left_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:12:11.421738+00:00
-- url     : https://prove2.me/submissions/4319896e-b9b5-4da7-8b98-fa049444e84a

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_6a.hex_5f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_intM
import Theorems.hex_5e.hex_2f.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_mul
import Theorems.hex_9e.hex_46.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_intM_inv_mul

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
theorem _root_.solution {a b : ℕ} (N : Matrix (Fin b) (Fin a) (EAf D))
    (y : GL (Fin b) ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) : IsIntM (intM y * N) ↔ IsIntM N := by
  constructor
  · intro h
    have := isIntM_mul (isIntM_intM y⁻¹) h
    rwa [← Matrix.mul_assoc, intM_inv_mul, Matrix.one_mul] at this
  · intro h
    exact isIntM_mul (isIntM_intM y) h
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
