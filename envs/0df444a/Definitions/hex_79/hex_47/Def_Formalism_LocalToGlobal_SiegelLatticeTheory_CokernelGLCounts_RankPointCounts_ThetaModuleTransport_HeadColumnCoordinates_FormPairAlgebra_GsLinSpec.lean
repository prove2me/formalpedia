-- Prove2me | Definitions.hex_79.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_GsLinSpec
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_GsLinSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:47:56.218257+00:00
-- url     : https://prove2.me/theorems/7947ff1c-5a64-5f61-aa4d-e13b61d34b5d
-- title:
--   Gs Lin Spec
-- statement:
--   Definitions and structural lemmas for Gs Lin Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/GsLinSpec.lean

import Definitions.hex_b0.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_dc.hex_c1.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamL_K
import Theorems.hex_a3.hex_f5.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamL_apply
import Theorems.hex_5d.hex_31.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_K
import Theorems.hex_f3.hex_28.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lamS_sub
import Theorems.hex_9a.hex_52.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_iL_mk
import Theorems.hex_bd.hex_16.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_iR_mk
import Theorems.hex_4c.hex_3f.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_ker_zero
import Theorems.hex_8b.hex_50.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamS_smul
import Theorems.hex_64.hex_de.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingAlgebraic_lamS_zero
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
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
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
def lamSL (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) : (Fin (r + 1) → O) →ₗ[O] E where
  toFun := lamS O cj Z
  map_add' a b := by simp [lamS, lamStarC, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by rw [lamS_smul, RingHom.id_apply, Subring.smul_def, smul_eq_mul]
variable (hO : ∀ x ∈ O, cj x ∈ O)
include hO
def lamSQ (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det) :
    MbMod (cjT O cj hO Z) →ₗ[O] E :=
  (headCols (cjT O cj hO Z)).liftQ (lamSL O cj Z) (fun k hk => by
    rw [LinearMap.mem_ker]; exact lamS_K O cj Z hO hu k hk)
omit hO in

def lamLQ (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det) :
    MbMod Z →ₗ[O] E :=
  (headCols Z).liftQ (lamL O Z) (fun k hk => by rw [LinearMap.mem_ker]; exact lamL_K O Z hu k hk)
theorem lamSQ_mk (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det)
    (y : Fin (r + 1) → O) : lamSQ O cj hO Z hu (Submodule.Quotient.mk y) = lamS O cj Z y := rfl
omit hO in
theorem lamLQ_mk (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det)
    (y : Fin (r + 1) → O) : lamLQ O Z hu (Submodule.Quotient.mk y) = lamL O Z y := rfl
theorem uniqL (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det) (t t' : O)
    (hη : EtaNZD O cj Z t t') (m m' : MbMod Z) (h : iL O cj hO Z t t' m = iL O cj hO Z t t' m')
    (hl : lamLQ O Z hu m = lamLQ O Z hu m') : m = m' := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m'
  rw [iL_mk, iL_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub] at h
  rw [lamLQ_mk, lamLQ_mk] at hl
  have h' : (Submodule.Quotient.mk (Sum.elim (u - v) (0 : Fin (r + 1) → O)) :
      (Ix r → O) ⧸ relC O cj (Z.map O.subtype) t t') = 0 := by
    rw [← h]; congr 1; funext i; rcases i with i | i <;> simp
  have := (ker_zero O cj hO Z hu t t' hη (u - v) 0 h' (by rw [map_sub, hl, sub_self])
    (lamS_zero O cj Z)).1
  rwa [Submodule.Quotient.mk_sub, sub_eq_zero] at this
theorem uniqR (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (hu : IsUnit (Z.map O.subtype).det) (t t' : O)
    (hη : EtaNZD O cj Z t t') (m m' : MbMod (cjT O cj hO Z)) (h : iR O cj hO Z t t' m = iR O cj hO Z t t' m')
    (hl : lamSQ O cj hO Z hu m = lamSQ O cj hO Z hu m') : m = m' := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m'
  rw [iR_mk, iR_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub] at h
  rw [lamSQ_mk, lamSQ_mk] at hl
  have h' : (Submodule.Quotient.mk (Sum.elim (0 : Fin (r + 1) → O) (u - v)) :
      (Ix r → O) ⧸ relC O cj (Z.map O.subtype) t t') = 0 := by
    rw [← h]; congr 1; funext i; rcases i with i | i <;> simp
  have := (ker_zero O cj hO Z hu t t' hη 0 (u - v) h' (map_zero _) (by rw [lamS_sub, hl, sub_self])).2
  rwa [Submodule.Quotient.mk_sub, sub_eq_zero] at this
section Build
variable (t t' : O) (Za Zb : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
  (hua : IsUnit (Za.map O.subtype).det) (hub : IsUnit (Zb.map O.subtype).det) (hηb : EtaNZD O cj Zb t t')
  (θ : DDc O cj (Za.map O.subtype) t t' →ₗ[O] DDc O cj (Zb.map O.subtype) t t')
include hηb
theorem gs_ex (hΓ : ∀ p ∈ GamC O cj (Za.map O.subtype) t t', (θ p.1, p.2) ∈ GamC O cj (Zb.map O.subtype) t t')
    (m : MbMod (cjT O cj hO Za)) :
    ∃ n : MbMod (cjT O cj hO Zb), θ (iR O cj hO Za t t' m) = iR O cj hO Zb t t' n ∧
      lamSQ O cj hO Zb hub n = lamSQ O cj hO Za hua m := by
  obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hp : ((Submodule.Quotient.mk (Sum.elim (0 : Fin (r + 1) → O) y') : DDc O cj (Za.map O.subtype) t t'),
      ((0 : E), lamStarC cj (Za.map O.subtype) (fun b => (y' b : E)))) ∈ GamC O cj (Za.map O.subtype) t t' :=
    ⟨Sum.elim 0 y', fun a => rfl, by simp⟩
  obtain ⟨Y₂, hY₂, he⟩ := hΓ _ hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  have hl : Y₂ (Sum.inl (Fin.last r)) = 0 := Subtype.ext h2.symm
  have hY : Y₂ = Sum.elim (0 : Fin (r + 1) → O) (fun b => Y₂ (Sum.inr b)) := by
    funext i
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hl
      · simpa using hY₂ j
    · rfl
  refine ⟨Submodule.Quotient.mk (fun b => Y₂ (Sum.inr b)), ?_, ?_⟩
  · rw [iR_mk, iR_mk, h1, ← hY]
  · rw [lamSQ_mk, lamSQ_mk]; exact h3.symm
theorem g_ex (hΓ : ∀ p ∈ GamC' O cj (Za.map O.subtype) t t', (θ p.1, p.2) ∈ GamC' O cj (Zb.map O.subtype) t t')
    (m : MbMod Za) :
    ∃ n : MbMod Zb, θ (iL O cj hO Za t t' m) = iL O cj hO Zb t t' n ∧ lamLQ O Zb hub n = lamLQ O Za hua m := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  have hp : ((Submodule.Quotient.mk (Sum.elim y (0 : Fin (r + 1) → O)) : DDc O cj (Za.map O.subtype) t t'),
      (lamC (Za.map O.subtype) (fun a => (y a : E)), (0 : E))) ∈ GamC' O cj (Za.map O.subtype) t t' :=
    ⟨Sum.elim y 0, fun b => rfl, by simp⟩
  obtain ⟨Y₂, hY₂, he⟩ := hΓ _ hp
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  have hl : Y₂ (Sum.inr (Fin.last r)) = 0 := Subtype.ext h3.symm
  have hY : Y₂ = Sum.elim (fun a => Y₂ (Sum.inl a)) (0 : Fin (r + 1) → O) := by
    funext i
    rcases i with i | i
    · rfl
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hl
      · simpa using hY₂ j
  refine ⟨Submodule.Quotient.mk (fun a => Y₂ (Sum.inl a)), ?_, ?_⟩
  · rw [iL_mk, iL_mk, h1, ← hY]
  · rw [lamLQ_mk, lamLQ_mk, lamL_apply, lamL_apply]; exact h2.symm
theorem addR (f : MbMod (cjT O cj hO Za) → MbMod (cjT O cj hO Zb))
    (hf : ∀ m, θ (iR O cj hO Za t t' m) = iR O cj hO Zb t t' (f m) ∧ lamSQ O cj hO Zb hub (f m) = lamSQ O cj hO Za hua m)
    (m m' : MbMod (cjT O cj hO Za)) : f (m + m') = f m + f m' := by
  apply uniqR O cj hO Zb hub t t' hηb
  · rw [map_add (iR O cj hO Zb t t'), ← (hf (m + m')).1, ← (hf m).1, ← (hf m').1, map_add (iR O cj hO Za t t'), map_add θ]
  · rw [map_add (lamSQ O cj hO Zb hub), (hf (m + m')).2, (hf m).2, (hf m').2, map_add (lamSQ O cj hO Za hua)]
theorem smulR (f : MbMod (cjT O cj hO Za) → MbMod (cjT O cj hO Zb))
    (hf : ∀ m, θ (iR O cj hO Za t t' m) = iR O cj hO Zb t t' (f m) ∧ lamSQ O cj hO Zb hub (f m) = lamSQ O cj hO Za hua m)
    (c : O) (m : MbMod (cjT O cj hO Za)) : f (c • m) = c • f m := by
  apply uniqR O cj hO Zb hub t t' hηb
  · rw [map_smul (iR O cj hO Zb t t'), ← (hf (c • m)).1, ← (hf m).1, map_smul (iR O cj hO Za t t'), map_smul θ]
  · rw [map_smul (lamSQ O cj hO Zb hub), (hf (c • m)).2, (hf m).2, map_smul (lamSQ O cj hO Za hua)]
theorem addL (f : MbMod Za → MbMod Zb)
    (hf : ∀ m, θ (iL O cj hO Za t t' m) = iL O cj hO Zb t t' (f m) ∧ lamLQ O Zb hub (f m) = lamLQ O Za hua m)
    (m m' : MbMod Za) : f (m + m') = f m + f m' := by
  apply uniqL O cj hO Zb hub t t' hηb
  · rw [map_add (iL O cj hO Zb t t'), ← (hf (m + m')).1, ← (hf m).1, ← (hf m').1, map_add (iL O cj hO Za t t'), map_add θ]
  · rw [map_add (lamLQ O Zb hub), (hf (m + m')).2, (hf m).2, (hf m').2, map_add (lamLQ O Za hua)]
theorem smulL (f : MbMod Za → MbMod Zb)
    (hf : ∀ m, θ (iL O cj hO Za t t' m) = iL O cj hO Zb t t' (f m) ∧ lamLQ O Zb hub (f m) = lamLQ O Za hua m)
    (c : O) (m : MbMod Za) : f (c • m) = c • f m := by
  apply uniqL O cj hO Zb hub t t' hηb
  · rw [map_smul (iL O cj hO Zb t t'), ← (hf (c • m)).1, ← (hf m).1, map_smul (iL O cj hO Za t t'), map_smul θ]
  · rw [map_smul (lamLQ O Zb hub), (hf (c • m)).2, (hf m).2, map_smul (lamLQ O Za hua)]
def gsLin (hΓ : ∀ p ∈ GamC O cj (Za.map O.subtype) t t', (θ p.1, p.2) ∈ GamC O cj (Zb.map O.subtype) t t') :
    MbMod (cjT O cj hO Za) →ₗ[O] MbMod (cjT O cj hO Zb) where
  toFun m := (gs_ex O cj hO t t' Za Zb hua hub hηb θ hΓ m).choose
  map_add' := addR O cj hO t t' Za Zb hua hub hηb θ _ (fun m => (gs_ex O cj hO t t' Za Zb hua hub hηb θ hΓ m).choose_spec)
  map_smul' c m := by
    rw [RingHom.id_apply]
    exact smulR O cj hO t t' Za Zb hua hub hηb θ _ (fun m => (gs_ex O cj hO t t' Za Zb hua hub hηb θ hΓ m).choose_spec) c m
def gLin (hΓ : ∀ p ∈ GamC' O cj (Za.map O.subtype) t t', (θ p.1, p.2) ∈ GamC' O cj (Zb.map O.subtype) t t') :
    MbMod Za →ₗ[O] MbMod Zb where
  toFun m := (g_ex O cj hO t t' Za Zb hua hub hηb θ hΓ m).choose
  map_add' := addL O cj hO t t' Za Zb hua hub hηb θ _ (fun m => (g_ex O cj hO t t' Za Zb hua hub hηb θ hΓ m).choose_spec)
  map_smul' c m := by
    rw [RingHom.id_apply]
    exact smulL O cj hO t t' Za Zb hua hub hηb θ _ (fun m => (g_ex O cj hO t t' Za Zb hua hub hηb θ hΓ m).choose_spec) c m
end Build
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic


