-- Prove2me | Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T02:29:08.124541+00:00
-- url     : https://prove2.me/theorems/c9a7e8d3-3a5c-5745-9b45-552301f38ec3
-- title:
--   Multideg Add
-- statement:
--   Definitions and structural lemmas for Multideg Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_1a.hex_9e.Thm_Formalism_CountingSumsFrames_RoomIProof_core
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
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
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
abbrev MonH (X : Loc) := ((X.TT × Bool) × Fin (X.m + 1)) →₀ ℕ
def ndM (X : Loc) (m : MonH X) : ℕ := degUS (hhLetters X.TT) 1 m
section Tail
variable (C0 Cde CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (O : Type) [CommRing O] [IsDomain O] (w : O) (mm : ℝ) (n o : ℕ)
abbrev SSe (ε : ℕ) : Submodule O (RHH O X) :=
  SSg O C0 Cde CE1 CE2 X (mm + ((n - ε : ℕ) : ℝ) * ka1 X) (((X.c - (n - ε) : ℕ) : ℝ) * ka1 X) (o + ε)
def tailSub : Submodule O (RHH O X) where
  carrier := {P | ∃ τ : ℕ → RHH O X, (∀ ε ∈ Finset.Ico 1 n, τ ε ∈ SSe C0 Cde CE1 CE2 X O mm n o ε) ∧
    InWj w (P - ∑ ε ∈ Finset.Ico 1 n, (w ^ ε) • τ ε) n}
  add_mem' := by
    rintro P Q ⟨τ, h1, h2⟩ ⟨τ', k1, k2⟩
    refine ⟨fun ε => τ ε + τ' ε, fun ε hε => Submodule.add_mem _ (h1 ε hε) (k1 ε hε), ?_⟩
    have e : P + Q - ∑ ε ∈ Finset.Ico 1 n, (w ^ ε) • (τ ε + τ' ε) =
        (P - ∑ ε ∈ Finset.Ico 1 n, (w ^ ε) • τ ε) + (Q - ∑ ε ∈ Finset.Ico 1 n, (w ^ ε) • τ' ε) := by
      simp only [smul_add, Finset.sum_add_distrib]
      abel
    rw [e]
    exact (wjSub w n).add_mem h2 k2
  zero_mem' := ⟨fun _ => 0, fun _ _ => Submodule.zero_mem _, by
    simp only [smul_zero, Finset.sum_const_zero, sub_zero]; exact (wjSub w n).zero_mem⟩
  smul_mem' := by
    rintro a P ⟨τ, h1, h2⟩
    refine ⟨fun ε => a • τ ε, fun ε hε => Submodule.smul_mem _ _ (h1 ε hε), ?_⟩
    have e : a • P - ∑ ε ∈ Finset.Ico 1 n, (w ^ ε) • a • τ ε = a • (P - ∑ ε ∈ Finset.Ico 1 n, (w ^ ε) • τ ε) := by
      rw [smul_sub, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun ε _ => smul_comm _ _ _
    rw [e]
    exact (wjSub w n).smul_mem a h2
variable {C0 Cde CE1 CE2 X O w mm n o}
end Tail
section Liftable
variable (C0 Cde CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O]
  [Algebra (WF X.p X.n') O] (w : O) (mm : ℝ) (n o : ℕ)
abbrev lift1 : RHH O X →ₐ[KK O] RHH O X := liftSubst X.p X.n' O w 1 (hhLetters X.TT) 1
def liftSub : Submodule O (RHH O X) where
  carrier := {σ | ∃ raw : RHH O X, IsCleanAwayFromPlane X O w 1 o raw ∧ lift1 X O w raw - σ ∈ tailSub C0 Cde CE1 CE2 X O w mm n o}
  add_mem' := by
    rintro P Q ⟨r, h1, h2⟩ ⟨r', k1, k2⟩
    refine ⟨r + r', (cleanSub X O w 1 o).add_mem h1 k1, ?_⟩
    have e : lift1 X O w (r + r') - (P + Q) = (lift1 X O w r - P) + (lift1 X O w r' - Q) := by
      rw [map_add]; abel
    rw [e]
    exact Submodule.add_mem _ h2 k2
  zero_mem' := ⟨0, (cleanSub X O w 1 o).zero_mem, by simp⟩
  smul_mem' := by
    rintro a P ⟨r, h1, h2⟩
    refine ⟨a • r, (cleanSub X O w 1 o).smul_mem a h1, ?_⟩
    have e : lift1 X O w (a • r) - a • P = a • (lift1 X O w r - P) := by
      rw [AlgHom.map_smul_of_tower, smul_sub]
    rw [e]
    exact Submodule.smul_mem _ _ h2
end Liftable
section Cls
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]
def TCls (w : O) (dgT : X.TT × Bool → ℕ) (oT cnt : ℕ) (P : RHH O X) : Prop :=
  ∀ M : MonH X, (P.coeff M ≠ 0 → ∀ l, multideg M l = dgT l) ∧
    ∃ c : O, P.coeff M = algebraMap O (KK O) (w ^ (max cnt (ndM X M - oT)) * c)
end Cls
structure FacSys (C0 Cde CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] (w : O) (mm : ℝ) (n o : ℕ) (σ : RHH O X) where
  κ : Type
  fin : Fintype κ
  mult : κ → ℕ
  f : κ → RHH O X
  sg : κ → RHH O X
  od : κ → ℕ
  dg : κ → X.TT × Bool → ℕ
  fR : RHH O X
  sgR : RHH O X
  oR : ℕ
  fac : ∀ a, IsFac w (f a) (od a) (sg a)
  sgHom : ∀ a, ∀ m ∈ (sg a).support, ndM X m = od a
  liftPol : ∀ a, lift1 X O w (f a) ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (dg a)
  sgPol : ∀ a, sg a ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (dg a)
  rigA : InA fR
  rigLift : lift1 X O w fR = (w ^ oR) • sgR
  rigInt : InA sgR
  clean : ∀ g' : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n'), IsGLW g' →
    ratPlane X.p X.n' 1 g' ≠ ratPlane X.p X.n' 1 1 →
    InWjRg X.p X.n' O w 1 (hhLetters X.TT) g' (fR * ∏ a, f a ^ mult a) (o + X.c)
  total : fR * ∏ a, f a ^ mult a ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (hhDegs X.TT X.aT X.bT)
  ordEq : oR + ∑ a, mult a * od a = o
  symEq : sgR * ∏ a, sg a ^ mult a = σ
  core : ∀ u : κ → ℕ, (∀ a, u a ≤ mult a) → ∀ (M : MonH X) (e : ℕ), 1 ≤ e → ∑ a, u a ≤ e → e < n →
    (∀ l, multideg M l = ∑ a, u a * dg a l) → ndM X M ≤ ∑ a, u a * od a + e →
    sgR * (∏ a, sg a ^ (mult a - u a)) * monomial M 1 ∈ SSe C0 Cde CE1 CE2 X O mm n o e
section Asm
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mm : ℝ} {n o : ℕ} {σ : RHH O X}
end Asm
end Formalism.MainNotions.ColumnSystems.Pf


