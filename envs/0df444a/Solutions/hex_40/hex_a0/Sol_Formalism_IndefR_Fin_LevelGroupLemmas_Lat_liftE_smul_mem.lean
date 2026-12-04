-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.liftE_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:50:20.257883+00:00
-- url     : https://prove2.me/submissions/68f4f087-08a0-44cf-98fd-e8ca8340ad5f

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_98.hex_17.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_tmul
import Theorems.hex_76.hex_d8.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_lift_tmul_smul_mem
import Theorems.hex_f5.hex_d5.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftE_mul_liftE
import Theorems.hex_54.hex_01.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftE_neg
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
    ∀ u ∈ latAll S T ΛS ΛT, liftE z • u ∈ latAll S T ΛS ΛT := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    intro u hu
    rcases hx with ⟨⟨x, ⟨o, rfl⟩⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩
    · show lift (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F) ((algebraMap (𝓞 D.host.E) D.host.E o) ⊗ₜ 1)) • u ∈ _
      exact lift_tmul_smul_mem (b := 1) (fun v => by rw [map_one]; exact one_mem _) o hu
    · show lift (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F) ((1 : D.host.E) ⊗ₜ y)) • u ∈ _
      have e : (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F) ((1 : D.host.E) ⊗ₜ y)) =
          y ⊗ₜ[D.host.F] ((1 : 𝓞 D.host.E) : D.host.E) := by
        rw [Algebra.TensorProduct.comm_tmul]; rfl
      rw [e, lift_tmul]
      exact lift_tmul_smul_mem (fun v => hy v) 1 hu
  | zero => intro u _; rw [liftE_zero, zero_smul]; exact zero_mem _
  | one =>
    intro u hu
    show lift (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F) ((1 : D.host.E) ⊗ₜ (1 : Af D.host.F))) • u ∈ _
    have e : (Algebra.TensorProduct.comm D.host.F D.host.E (Af D.host.F) ((1 : D.host.E) ⊗ₜ (1 : Af D.host.F))) =
        (1 : Af D.host.F) ⊗ₜ[D.host.F] ((1 : 𝓞 D.host.E) : D.host.E) := by
      rw [Algebra.TensorProduct.comm_tmul]; rfl
    rw [e, lift_tmul]
    exact lift_tmul_smul_mem (fun v => by rw [map_one]; exact one_mem _) 1 hu
  | add x y _ _ hx hy => intro u hu; rw [liftE_add, add_smul]; exact add_mem (hx u hu) (hy u hu)
  | neg x _ hx => intro u hu; rw [liftE_neg, neg_smul]; exact neg_mem (hx u hu)
  | mul x y _ _ hx hy =>
    intro u hu
    rw [← liftE_mul_liftE, mul_smul]
    exact hx _ (hy u hu)
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
