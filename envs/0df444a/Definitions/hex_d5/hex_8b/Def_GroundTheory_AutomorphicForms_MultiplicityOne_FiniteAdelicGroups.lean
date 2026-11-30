-- Prove2me | Definitions.hex_d5.hex_8b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicGroups
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicGroups
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:55.122604+00:00
-- url     : https://prove2.me/theorems/d58bcd31-f3bb-5436-b06e-44b50ba9cd58
-- title:
--   Finite Adelic Groups
-- statement:
--   Definitions and structural lemmas for Finite Adelic Groups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicGroups.lean

import Mathlib
import Definitions.hex_61.hex_2c.Def_GroundTheory_AutomorphicForms_WhittakerLocal
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


set_option autoImplicit false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter Set
open scoped RestrictedProduct
namespace GroundTheory.Automorphic
namespace Whittaker
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
def localChar (v : HeightOneSpectrum (𝓞 K)) : AddChar (v.adicCompletion K) ℂ where
  toFun x := (GroundTheory.Global.localAdelicChar K v x : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [AddChar.map_add_eq_mul]
theorem sigma_mem_integralGL {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {g : GL (Fin n) F} (hg : g ∈ GLnLocal.integralGL F n) :
    sigma g ∈ GLnLocal.integralGL F n := by
  rw [GLnLocal.mem_integralGL_iff] at hg ⊢
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [sigma_apply]; exact hg.1 _ _
  · rw [← sigma_inv, sigma_apply]; exact hg.2 _ _
variable (n : ℕ)
abbrev FinRes : Type _ := Πʳ v : HeightOneSpectrum (𝓞 K),
  [GL (Fin n) (v.adicCompletion K), GLnLocal.integralGL (v.adicCompletion K) n]
theorem sigma_mapsTo_integralGL : ∀ᶠ v in cofinite, MapsTo
    (sigma : GL (Fin n) ((id v : HeightOneSpectrum (𝓞 K)).adicCompletion K) → _)
    (GLnLocal.integralGL ((id v : HeightOneSpectrum (𝓞 K)).adicCompletion K) n :
      Set (GL (Fin n) ((id v : HeightOneSpectrum (𝓞 K)).adicCompletion K)))
    (GLnLocal.integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K))) :=
  Eventually.of_forall fun _ _ hg => sigma_mem_integralGL hg
def sigmaResFun : FinRes K n → FinRes K n :=
  RestrictedProduct.mapAlong _ _ id tendsto_id
    (fun v => (sigma : GL (Fin n) ((id v : HeightOneSpectrum (𝓞 K)).adicCompletion K) → _))
    (sigma_mapsTo_integralGL K n)
theorem continuous_sigmaResFun : Continuous (sigmaResFun K n) :=
  RestrictedProduct.mapAlong_continuous _ _ id tendsto_id _ (sigma_mapsTo_integralGL K n)
    fun _ => continuous_sigma
def sigmaRes : FinRes K n ≃ₜ FinRes K n where
  toFun := sigmaResFun K n
  invFun := sigmaResFun K n
  left_inv _ := RestrictedProduct.ext _ _ fun _ => sigma_sigma _
  right_inv _ := RestrictedProduct.ext _ _ fun _ => sigma_sigma _
  continuous_toFun := continuous_sigmaResFun K n
  continuous_invFun := continuous_sigmaResFun K n
def sigmaF : AdelicGLn.FiniteAdelicGL K n ≃ₜ AdelicGLn.FiniteAdelicGL K n :=
  ((AdelicGLn.finiteRestrictedEquiv K n).toHomeomorph.trans (sigmaRes K n)).trans
    (AdelicGLn.finiteRestrictedEquiv K n).symm.toHomeomorph
def unipotentF : Subgroup (AdelicGLn.FiniteAdelicGL K n) where
  carrier := {g | ∀ v, AdelicGLn.finiteRestrictedEquiv K n g v ∈
    Iwasawa.unipotent (v.adicCompletion K) n}
  mul_mem' {g h} hg hh v := by
    show AdelicGLn.finiteRestrictedEquiv K n (g * h) v ∈ _
    rw [map_mul, RestrictedProduct.mul_apply]
    exact (Iwasawa.unipotent _ n).mul_mem (hg v) (hh v)
  one_mem' v := by
    show AdelicGLn.finiteRestrictedEquiv K n 1 v ∈ _
    rw [map_one, RestrictedProduct.one_apply]
    exact (Iwasawa.unipotent _ n).one_mem
  inv_mem' {g} hg v := by
    show AdelicGLn.finiteRestrictedEquiv K n g⁻¹ v ∈ _
    rw [map_inv, RestrictedProduct.inv_apply]
    exact (Iwasawa.unipotent _ n).inv_mem (hg v)
def superdiagF (M : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K)) :
    FiniteAdeleRing (𝓞 K) K :=
  ∑ i : Fin n, ∑ j : Fin n, if j.val = i.val + 1 then M i j else 0
def psiF (g : AdelicGLn.FiniteAdelicGL K n) : ℂ :=
  (GroundTheory.Global.finiteAdelicChar K
    (superdiagF K n (g : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 K) K))) : ℂ)
variable [DecidableEq (HeightOneSpectrum (𝓞 K))]
end
end Whittaker
end GroundTheory.Automorphic


