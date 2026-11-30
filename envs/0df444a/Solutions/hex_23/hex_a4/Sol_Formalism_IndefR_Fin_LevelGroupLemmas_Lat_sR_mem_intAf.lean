-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.sR_mem_intAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:09:31.245456+00:00
-- url     : https://prove2.me/submissions/44a4b4e1-fb03-4ebb-a719-9ef627f3d4fb

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_d0.hex_28.Thm_P2M_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntegral_star__f5585eb4772a
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution {z : EAf D} (hz : z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) :
    sR D z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨x, ⟨o, rfl⟩⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩
    · apply Subring.subset_closure
      left
      exact ⟨⟨star ((algebraMap (𝓞 D.host.E) D.host.E) o), ⟨⟨_, isIntegral_star' o⟩, rfl⟩⟩, rfl⟩
    · apply Subring.subset_closure
      right
      exact ⟨⟨y, hy⟩, by show _ = (star (1 : D.host.E)) ⊗ₜ[D.host.F] y; rw [star_one]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
