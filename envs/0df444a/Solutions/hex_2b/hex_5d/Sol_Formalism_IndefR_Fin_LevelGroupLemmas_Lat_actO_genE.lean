-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.actO_genE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:59.84425+00:00
-- url     : https://prove2.me/submissions/9c8b07f8-4f42-4df9-93c1-505977df5f2b

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_b2.hex_21.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_actO_mapLiftE
import Theorems.hex_53.hex_dd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mul_vecMulVec_mul
import Theorems.hex_cc.hex_72.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_cT_gram_E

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
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (g : GA D S) (h : GA D T) (c : EAf D) (τ : Fin T.rank → EAf D) (σ : Fin S.rank → EAf D) :
    actO S T g h (genE c τ σ) = genE c ((mt T h).map (toEAf D) *ᵥ τ) ((mt S g).map (toEAf D) *ᵥ σ) := by
  unfold genE
  rw [actO_mapLiftE, mul_vecMulVec_mul]
  congr 3
  rw [Matrix.vecMul_vecMul, ← cT_gram_E, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  congr 1
  funext k
  rw [RingHom.map_mulVec]
  rfl
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
