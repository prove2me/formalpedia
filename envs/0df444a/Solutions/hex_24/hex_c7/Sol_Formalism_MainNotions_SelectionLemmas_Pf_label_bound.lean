-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.label_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:22.957466+00:00
-- url     : https://prove2.me/submissions/155c7053-9ed8-4e02-aaa1-d3a4c2b2db87

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_aa.hex_c8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_exists_nonW
import Theorems.hex_9a.hex_bc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_vsDeg_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r} {p : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (l : Fin n' × Fin (r + K) →₀ ℕ) (hl : IsLabel p X.F l)
    (h0 : ∀ t, t ∉ X.F.TT → ∀ c, l (t, c) = 0) :
    (vsDeg l : ℝ) ≤ (X.F.TT.card : ℝ) * (Dat.k (r := r) K * X.Q) := by
  have hV := hX.valid
  have hc : ∀ t ∈ X.F.TT, ∀ c, (l (t, c) : ℝ) ≤ X.Q := by
    intro t ht c
    obtain ⟨j, x, hx, hw, rfl⟩ := exists_nonW hV t ht
    have h1 := hl j x hx hw c
    have h2 := hX.twist j x hx
    have h3 : ((l (posOf n' x, c) : ℕ) : ℝ) < (p : ℝ) ^ X.F.dist j x := by exact_mod_cast h1
    linarith
  have hterm : ∀ t : Fin n', (∑ c : Fin (r + K), (l (t, c) : ℝ) * (wtVS (t, c) : ℝ)) ≤
      if t ∈ X.F.TT then Dat.k (r := r) K * X.Q else 0 := by
    intro t
    split_ifs with ht
    · calc (∑ c : Fin (r + K), (l (t, c) : ℝ) * (wtVS (t, c) : ℝ)) ≤ ∑ c : Fin (r + K), X.Q := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hw : (wtVS (t, c) : ℝ) ≤ 1 := by
              unfold wtVS
              split_ifs <;> norm_num
            have hw0 : (0:ℝ) ≤ (wtVS (t, c) : ℝ) := Nat.cast_nonneg _
            have hl0 : (0:ℝ) ≤ (l (t, c) : ℝ) := Nat.cast_nonneg _
            nlinarith [hc t ht c]
        _ = Dat.k (r := r) K * X.Q := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rfl
    · have : ∀ c, l (t, c) = 0 := h0 t ht
      simp [this]
  rw [vsDeg_sum]
  push_cast
  calc (∑ t : Fin n', ∑ c : Fin (r + K), (l (t, c) : ℝ) * (wtVS (t, c) : ℝ))
      ≤ ∑ t : Fin n', (if t ∈ X.F.TT then Dat.k (r := r) K * X.Q else 0) := Finset.sum_le_sum fun t _ => hterm t
    _ = (X.F.TT.card : ℝ) * (Dat.k (r := r) K * X.Q) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
end Formalism.MainNotions.SelectionLemmas.Pf
