-- Prove2me | Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T06:51:07.524898+00:00
-- url     : https://prove2.me/theorems/08ddb173-4792-59c0-97c7-4dc9f85a6062
-- title:
--   Compl Smul Map ENe
-- statement:
--   Definitions and structural lemmas for Compl Smul Map ENe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/ComplSmulMapENe.lean

import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d5.hex_02.Thm_Formalism_L2_G_sec_mem_UPts
import Theorems.hex_98.hex_65.Thm_Formalism_L2_G_sec_val
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
namespace Formalism.L2.G
section Comm
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
theorem sgl_mul_ne {w w' : HeightOneSpectrum (𝓞 F)} (h : w ≠ w') (a : w.adicCompletion F) (b : w'.adicCompletion F) :
    sgl F w a * sgl F w' b = 0 := by
  apply adele_ext
  intro v
  rw [map_mul (evalV F v), map_zero]
  by_cases hv : v = w
  · subst hv; rw [sgl_apply_ne F w' b h, mul_zero]
  · rw [sgl_apply_ne F w a hv, zero_mul]
theorem iE_mul_ne {w w' : HeightOneSpectrum (𝓞 F)} (h : w ≠ w') (x : E ⊗[F] w.adicCompletion F)
    (y : E ⊗[F] w'.adicCompletion F) : iE F E w x * iE F E w' y = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, add_mul, h₁, h₂, add_zero]
  | tmul e a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add, mul_add, h₁, h₂, add_zero]
    | tmul e' a' =>
      rw [iE_tmul, iE_tmul, Algebra.TensorProduct.tmul_mul_tmul, sgl_mul_ne F h, TensorProduct.tmul_zero]
theorem mapE_mul_ne {w w' : HeightOneSpectrum (𝓞 F)} (h : w ≠ w') (X : Matrix n n (E ⊗[F] w.adicCompletion F))
    (Y : Matrix n n (E ⊗[F] w'.adicCompletion F)) : mapE F E w X * mapE F E w' Y = 0 := by
  ext a b
  simp only [mapE, Matrix.mul_apply, Matrix.map_apply, iE_mul_ne F E h, Finset.sum_const_zero, Matrix.zero_apply]
theorem eps_smul_mapE_ne {w w' : HeightOneSpectrum (𝓞 F)} (h : w ≠ w') (Y : Matrix n n (E ⊗[F] w'.adicCompletion F)) :
    epsW F E w • mapE F E w' Y = 0 := by
  ext a b
  simp only [mapE, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, epsW, iE_mul_ne F E h, Matrix.zero_apply]
theorem compl_smul_mapE_ne {w w' : HeightOneSpectrum (𝓞 F)} (h : w ≠ w') (Y : Matrix n n (E ⊗[F] w'.adicCompletion F)) :
    (1 - epsW F E w) • mapE F E w' Y = mapE F E w' Y := by
  rw [sub_smul, one_smul, eps_smul_mapE_ne F E h, sub_zero]
theorem sec_comm {w w' : HeightOneSpectrum (𝓞 F)} (h : w ≠ w') (X : GL n (E ⊗[F] w.adicCompletion F))
    (Y : GL n (E ⊗[F] w'.adicCompletion F)) : Commute (sec F E w X) (sec F E w' Y) := by
  apply Units.ext
  show (sec F E w X : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) * (sec F E w' Y : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) =
    (sec F E w' Y : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) * (sec F E w X : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
  rw [sec_val, sec_val]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add,
    smul_smul, mapE_mul_ne F E h, mapE_mul_ne F E h.symm, compl_smul_mapE_ne F E h, compl_smul_mapE_ne F E h.symm, add_zero]
  rw [mul_comm (1 - epsW F E w) (1 - epsW F E w')]
  abel
end Comm
section Family
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (σE : E →ₐ[F] E) (J : Matrix n n E)
def secU (w : HeightOneSpectrum (𝓞 F)) : UPts σE J (w.adicCompletion F) →* UPts σE J (FiniteAdeleRing (𝓞 F) F) :=
  ((sec F E w).comp (UPts σE J (w.adicCompletion F)).subtype).codRestrict _ (fun X => sec_mem_UPts F E w σE J X.2)
variable {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → HeightOneSpectrum (𝓞 F)) (hS : Function.Injective S)
def secAll : (∀ v : κ, UPts σE J ((S v).adicCompletion F)) →* UPts σE J (FiniteAdeleRing (𝓞 F) F) :=
  MonoidHom.noncommPiCoprod (fun v => secU F E σE J (S v)) (by
    intro a b hab X Y
    apply Subtype.ext
    exact sec_comm F E (fun h => hab (hS h)) _ _)
end Family
end Formalism.L2.G


