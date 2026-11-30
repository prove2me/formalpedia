-- Prove2me | Definitions.hex_75.hex_07.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColF
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZColF
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:54:33.342505+00:00
-- url     : https://prove2.me/theorems/750773a8-7e82-5bef-8a00-51e05930d309
-- title:
--   NZCol F
-- statement:
--   Definitions and structural lemmas for NZCol F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColF.lean

import Definitions.hex_01.hex_37.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
namespace Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical Module
variable {D : D7} (c : LatCmp D) {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts)
def TAbs (D : D7) : Prop :=
  ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w = (D.mem u).A.T → ∀ x : (D.div.Nu u).V,
    ∃ m : ℕ, ∀ a ∈ (D.plEq w).asIdeal ^ m, D.nuIn u (a • x) ∈ LT.Nlam D u w
theorem cand_of_VV {p : ℕ} (h : VV X K (aL L) (bL L) p ≠ ∅) : Cand D L K p := by
  unfold VV at h
  by_contra hc
  rw [if_neg fun h' => hc h'.1] at h
  exact h rfl
theorem VV_fin : {p | VV X K (aL L) (bL L) p ≠ ∅}.Finite := by
  refine (Set.finite_lt_nat ⌈L.sc.X'⌉₊).subset fun p hp => ?_
  have h1 := (cand_of_VV X K hp).2.1
  exact Nat.lt_ceil.mpr h1
theorem cmpN_mem_M (u w hg) (y : (D.div.Nu u).V) (hy : y ∈ DV.MramL D u) : c.cmpN u w hg y ∈ (D.gat u w hg).M := by
  rw [← c.cmp_M u w hg]
  exact Submodule.subset_span ⟨D.nuIn u y, hy, rfl⟩
theorem cmpN_mem_Vram (hv : c.VramDef Y) (u w hg) (y : (D.div.Nu u).V) : c.cmpN u w hg y ∈ Y.Vram u w hg := by
  have h1 : D.nuIn u y ∈ (D.fm u).ramSub := by rw [← D.nuIn_range u]; exact ⟨y, rfl⟩
  have h2 : c.cmpN u w hg y ∈ (Y.Vram u w hg : Set (D.gat u w hg).Fn) := by
    rw [hv u w hg]
    exact Submodule.subset_span ⟨D.nuIn u y, h1, rfl⟩
  exact h2
theorem exists_residueChar_pow_smul_mem (hv : c.VramDef Y) (u w hg) : ∃ N : ℕ, ∀ y ∈ DV.MramL D u,
    ((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) ^ N • c.cmpN u w hg y ∈ NP X Y K u w hg := by
  refine ⟨⌈tauP X K (aL L) (bL L) (D.what₂.places.resChar w)⌉.toNat +
    ∑ t0 ∈ VV X K (aL L) (bL L) (D.what₂.places.resChar w),
      ⌈Sv X K (aL L) (bL L) (D.what₂.places.resChar w) t0⌉.toNat, fun y hy => ?_⟩
  have hM := cmpN_mem_M c u w hg y hy
  have hV := cmpN_mem_Vram c Y hv u w hg y
  rw [pow_add, mul_smul]
  unfold NP
  refine ⟨⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, Finset.empty_subset _, _, hM, ?_⟩), ?_⟩,
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hV)⟩
  · simp [yProd]
  · exact ⟨_, Submodule.smul_mem _ _ hM, rfl⟩
def nuDataOf (hv : c.VramDef Y) (hT : TAbs D) : NuData c where
  S p := VV X K (aL L) (bL L) p ≠ ∅
  S_fin := VV_fin X K
  NPf := NP X Y K
  exists_residueChar_pow_smul_mem := exists_residueChar_pow_smul_mem c X Y K hv
  T_abs := hT
def lenOf (D : D7) (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (u : D.what₂.Word) (w : D.what₂.places.Pl) : ℚ :=
  ((DV.lenLoc (D.plEq w) (N u) (DV.MramL D u)).toNat : ℚ) / (D.what₂.places.ramIdx w : ℚ)
variable (hv : c.VramDef Y) (hT : TAbs D)
end Formalism.BasicNotions.Examples₂.NZ


