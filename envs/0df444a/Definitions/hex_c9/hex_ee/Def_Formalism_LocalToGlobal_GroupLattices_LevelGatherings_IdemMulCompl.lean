-- Prove2me | Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:20:20.166426+00:00
-- url     : https://prove2.me/theorems/c9eed03c-6bc7-5b8b-a9b1-6fc2839b9832
-- title:
--   Idem Mul Compl
-- statement:
--   Definitions and structural lemmas for Idem Mul Compl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/IdemMulCompl.lean

import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
section Glue
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (ε : A)
theorem idem_mul_compl (hε : ε * ε = ε) : ε * (1 - ε) = 0 := by
  rw [mul_sub, mul_one, hε, sub_self]
theorem compl_mul_idem (hε : ε * ε = ε) : (1 - ε) * ε = 0 := by
  rw [sub_mul, one_mul, hε, sub_self]
theorem compl_idem (hε : ε * ε = ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [sub_mul, one_mul, idem_mul_compl ε hε, sub_zero]
def glueM (hε : ε * ε = ε) : Matrix n n A × Matrix n n A →* Matrix n n A where
  toFun x := (1 - ε) • x.1 + ε • x.2
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one]
    rw [← add_smul, sub_add_cancel, one_smul]
  map_mul' := by
    intro x y
    simp only [Prod.fst_mul, Prod.snd_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
      compl_idem ε hε, hε, idem_mul_compl ε hε, compl_mul_idem ε hε, zero_smul, add_zero, zero_add]
def glue (hε : ε * ε = ε) : GL n A × GL n A →* GL n A :=
  (Units.map (glueM (n := n) ε hε)).comp MulEquiv.prodUnits.symm.toMonoidHom
theorem glue_val (hε : ε * ε = ε) (g h : GL n A) :
    (glue ε hε (g, h) : Matrix n n A) = (1 - ε) • (g : Matrix n n A) + ε • (h : Matrix n n A) := rfl
theorem glue_mem_UJ (hε : ε * ε = ε) (σ : A →+* A) (hσ : σ ε = ε) (J : Matrix n n A) {g h : GL n A} (hg : g ∈ UJ σ J) (hh : h ∈ UJ σ J) :
    glue ε hε (g, h) ∈ UJ σ J := by

  have hσ1 : σ (1 - ε) = 1 - ε := by rw [map_sub, map_one, hσ]
  have hc : ∀ (c : A) (M : Matrix n n A), cT σ (c • M) = σ c • cT σ M := by
    intro c M; ext i j; simp [cT]
  have hadd : ∀ M N : Matrix n n A, cT σ (M + N) = cT σ M + cT σ N := by
    intro M N; ext i j; simp [cT]
  have hg' : cT σ (g : Matrix n n A) * J * (g : Matrix n n A) = J := hg
  have hh' : cT σ (h : Matrix n n A) * J * (h : Matrix n n A) = J := hh
  show cT σ ((glue ε hε (g, h) : GL n A) : Matrix n n A) * J * ((glue ε hε (g, h) : GL n A) : Matrix n n A) = J
  rw [glue_val, hadd, hc, hc, hσ1, hσ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
    compl_idem ε hε, hε, idem_mul_compl ε hε, compl_mul_idem ε hε, zero_smul, add_zero, zero_add, hg', hh']
  rw [← add_smul, sub_add_cancel, one_smul]
end Glue
section Adele
variable (F : Type) [Field F] [NumberField F] (p : ℕ)
open Classical in

def eP : FiniteAdeleRing (𝓞 F) F :=
  ⟨fun v => if ((p : ℕ) : 𝓞 F) ∈ v.asIdeal then 1 else 0, Filter.Eventually.of_forall fun v => by
    by_cases h : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal
    · simp only [h, if_true]; exact one_mem _
    · simp only [h, if_false]; exact zero_mem _⟩
theorem idempotentOver_eval_eq_one (v : HeightOneSpectrum (𝓞 F)) (h : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal) : evalV F v (eP F p) = 1 := by
  show (eP F p) v = 1
  first
  | exact if_pos h
  | simp [eP, h]
theorem idempotentOver_eval_eq_zero (v : HeightOneSpectrum (𝓞 F)) (h : ((p : ℕ) : 𝓞 F) ∉ v.asIdeal) : evalV F v (eP F p) = 0 := by
  show (eP F p) v = 0
  first
  | exact if_neg h
  | simp [eP, h]
theorem projection_idem : eP F p * eP F p = eP F p := by
  have key : ∀ v, (eP F p * eP F p) v = (eP F p) v := fun v => by
    show (eP F p) v * (eP F p) v = (eP F p) v
    by_cases h : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal
    · rw [show (eP F p) v = 1 from idempotentOver_eval_eq_one F p v h, one_mul]
    · rw [show (eP F p) v = 0 from idempotentOver_eval_eq_zero F p v h, zero_mul]
  first
  | exact RestrictedProduct.ext key
  | exact Subtype.ext (funext key)
  | (ext1 v; exact key v)
variable (E : Type) [Field E] [Algebra F E]
def epsP : E ⊗[F] FiniteAdeleRing (𝓞 F) F := (1 : E) ⊗ₜ[F] eP F p
theorem isIdempotentElem_placeIdempotent : epsP F p E * epsP F p E = epsP F p E := by
  rw [epsP, Algebra.TensorProduct.tmul_mul_tmul, one_mul, projection_idem]
theorem epsP_sig (σE : E →ₐ[F] E) : sigR σE (FiniteAdeleRing (𝓞 F) F) (epsP F p E) = epsP F p E := by
  simp [sigR, epsP]
end Adele
section Rep
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
def trivP (sp : Spaces R F E) (p : ℕ) (y : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)) :
    UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F) :=
  ⟨glue (epsP F p E) (isIdempotentElem_placeIdempotent F p E) ((y : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)), 1),
    glue_mem_UJ (epsP F p E) (isIdempotentElem_placeIdempotent F p E) _ (epsP_sig F p E sp.cm.sig) _ y.2 (Subgroup.one_mem _)⟩
def repP (L : ColLevel R F E sp gp C A clsLat) (p : ℕ) (i : compL L p) :
    UPts sp.cm.sig sp.gram0 (Formalism.L2.Herm.Af F) :=
  trivP sp p (Quotient.out i)
end Rep
end Formalism.L2.G


