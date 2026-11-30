-- Prove2me | Definitions.hex_3d.hex_df.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExistsLatInst
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:27:14.675875+00:00
-- url     : https://prove2.me/theorems/3ddfcd7c-16b0-56fb-9611-2fe2dcfc0d49
-- title:
--   Exists Lat Inst
-- statement:
--   Definitions and structural lemmas for Exists Lat Inst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExistsLatInst.lean

import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0c.hex_ae.Thm_Formalism_MainNotions_Inhab_gatTiesCB_pos
import Theorems.hex_be.hex_ef.Thm_Formalism_MainNotions_Inhab_vOfCB_injOn
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_08.hex_68.Thm_P2M_Formalism_MainNotions_Inhab_withGatCB_n__f88bbe94bf72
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
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.BasicNotions.Examples₂
section Base
variable {N : ℕ} [NeZero N]
end Base
section BaseA
variable {φ : Formalism.HC.Frame}
theorem bsA_add_nsmul (h t : φ.A) (i : ℕ) : bsA h (t + i • h) = bsA h t := by
  induction i with
  | zero => simp
  | succ i ih => rw [succ_nsmul, ← add_assoc, bsA_step, ih]
theorem bsA_idem (h t : φ.A) : bsA h (bsA h t) = bsA h t := by
  obtain ⟨i, hi⟩ := bsA_eq h t
  rw [hi, bsA_add_nsmul, ← hi]
theorem bsA_unique (h x x' : φ.A) (i : ℕ) (e : bsA h x' = bsA h x + i • h) : bsA h x' = bsA h x := by
  rw [← bsA_idem h x', e, bsA_add_nsmul, bsA_idem]
end BaseA
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (sc : Scale) (eOf : ℕ → ℕ)
def baseB : D.what₂.Word → ℕ → Set (G.HH D) := fun _ p => {t | ∃ x, bsA (G.stepP D p) x = t}
def rOfB : D.what₂.Word → ℕ → ℕ := fun _ p => if (p : ℝ) < sc.p0 D.R.k then G.rG sc else 1
def recB : D7 := withGatCB D h0 (rOfB D sc) eOf (baseB D)
def tiesB : GatTies (recB D h0 sc eOf) := gatTiesCB D h0 (rOfB D sc) eOf (baseB D)
theorem stepP_of_gidx {T p : ℕ} (hg : GIdx D.host T p) : G.stepP D p = G.hP D p := by
  unfold G.stepP
  rw [if_neg]
  intro h
  have h1 : D.host.cls p = PrimeClass.inertClass := hg.2.2.1
  have h2 : D.host.cls p = PrimeClass.signal := h
  rw [h1] at h2
  exact PrimeClass.noConfusion h2
theorem baseB_sep (u : D.what₂.Word) {T p : ℕ} (hg : GIdx D.host T p) :
    ∀ t ∈ baseB D u p, ∀ t' ∈ baseB D u p, ∀ i : ℕ, t' = t + i • G.hP D p → t' = t := by
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ i e
  rw [stepP_of_gidx D hg] at e ⊢
  exact bsA_unique _ _ _ i e
def posHypB {L : SizeData₂ (recB D h0 sc eOf)} (X : G.Inst (recB D h0 sc eOf) L) (hbs : X.bs = bsA) (hsc : L.sc = sc) :
    PosHyp (tiesB D h0 sc eOf) X where
  vOf := vOfCB D h0 (rOfB D sc) eOf (baseB D)
  inj := fun u w hg => by
    have h := vOfCB_injOn D h0 (rOfB D sc) eOf (baseB D) u w hg (baseB_sep D u hg)
    intro t ht t' ht' e
    have m : ∀ y, y ∈ G.reps X (D.what₂.places.resChar w) → y ∈ baseB D u (D.what₂.places.resChar w) := by
      intro y hy
      unfold G.reps at hy
      rw [hbs] at hy
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hy
      exact ⟨x, hx⟩
    exact h (m t ht) (m t' ht') e
  n_eq := fun u w hg t0 _ => withGatCB_n' D h0 (rOfB D sc) eOf (baseB D) u w hg _
  pos := fun u w hg t0 ht0 s => by
    have m : t0 ∈ baseB D u (D.what₂.places.resChar w) := by
      unfold G.reps at ht0
      rw [hbs] at ht0
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 ht0
      exact ⟨x, hx⟩
    exact gatTiesCB_pos D h0 (rOfB D sc) eOf (baseB D) u w hg (baseB_sep D u hg) m s
  r_eq := fun u w hg => by
    rw [hsc]
    rfl
end Formalism.MainNotions.Inhab
end


