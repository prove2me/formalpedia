-- Prove2me | Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:29:26.131227+00:00
-- url     : https://prove2.me/theorems/412cbed5-59d2-533e-a6ba-848c585be82f
-- title:
--   Least Split Auxiliary Prime Theta Chain Spec
-- statement:
--   Definitions and structural lemmas for Least Split Auxiliary Prime Theta Chain Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LeastSplitAuxiliaryPrimeThetaChainSpec.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_54.hex_de.Thm_GlobalTheory_SignedHC_GridData_a_m
import Theorems.hex_7d.hex_c5.Thm_GlobalTheory_SignedHC_GridData_a_sub_a
import Theorems.hex_bc.hex_9b.Thm_GlobalTheory_SignedHC_GridData_entries_lam
import Theorems.hex_67.hex_83.Thm_GlobalTheory_SignedHC_GridData_mem_cloudHalf
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_SignedHC_GridData_mem_tops
import Theorems.hex_e2.hex_3b.Thm_GlobalTheory_SignedHC_GridData_mem_weightX
import Theorems.hex_25.hex_1b.Thm_GlobalTheory_SignedHC_GridData_mid_eq
import Theorems.hex_83.hex_80.Thm_GlobalTheory_SignedHC_GridData_n_eq
import Theorems.hex_30.hex_f8.Thm_GlobalTheory_SignedHC_GridData_nearMid_of_floor
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block
import Theorems.hex_ba.hex_72.Thm_GlobalTheory_SignedHC_highestWeight_antitone
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
section Comb
variable {G : GlobalTheory.SignedHC.GridData}
theorem blockC'_between (hm : G.NearMid) (hs : 1 ≤ G.s) (hg : G.s < G.ga) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ G.m) {x : ℚ}
    (hx : x ∈ G.blockC' i) : G.a i < x ∧ x < G.a i + G.ga := by
  have e1 := abs_le.1 (abs_sub_le_of_mem_block hx)
  have e2 := abs_le.1 (hm i (mem_Icc.2 ⟨h1, h2⟩))
  rw [G.mid_eq h1] at e2
  rw [Nat.cast_sub hs] at e1
  have e3 : (G.s : ℚ) + 1 ≤ G.ga := by exact_mod_cast hg
  push_cast at e1
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
theorem a_add_le {i j : ℕ} (h : i < j) : G.a j + G.ga ≤ G.a i := by
  have e := G.a_sub_a i j
  have h1 : (i : ℚ) + 1 ≤ j := by exact_mod_cast h
  have h2 : (0 : ℚ) ≤ G.ga := by positivity
  nlinarith
theorem cloudHalf_lt {x : ℚ} (hx : x ∈ G.cloudHalf) : x < G.a G.m := by
  obtain ⟨i, h1, h2, rfl⟩ := GridData.mem_cloudHalf.1 hx
  have h3 : G.v i ≤ G.v 2 := by
    rcases h1.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (G.v_anti 2 i le_rfl h h2).le
  have h4 : (G.v i : ℚ) ≤ G.v 2 := by exact_mod_cast h3
  have h5 : (0 : ℚ) ≤ G.ga := by positivity
  rw [G.a_m, GridData.vHalf]; linarith
theorem card_weightX_zero (hm : G.NearMid) (hs : 1 ≤ G.s) (hg : G.s < G.ga) : (G.weightX 0).card = G.nTop := by
  have hga : (0 : ℚ) < G.ga := by exact_mod_cast (by omega : 0 < G.ga)
  have hle : ∀ {i j : ℕ}, i ≤ j → G.a j ≤ G.a i := fun h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · linarith [a_add_le (G := G) h]
  have c1 : G.tops.card = G.m + 1 := by
    rw [GridData.tops, card_image_of_injective, card_range]
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · linarith [a_add_le (G := G) h']
    · exact h'
    · linarith [a_add_le (G := G) h']
  have c2 : G.cloudHalf.card = G.k - 1 := by
    rw [GridData.cloudHalf, card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj h
      have hi := mem_Icc.1 (mem_coe.1 hi)
      have hj := mem_Icc.1 (mem_coe.1 hj)
      have e : G.v i = G.v j := by
        have : (G.v i : ℚ) = G.v j := by simp only [GridData.vHalf] at h; linarith
        exact_mod_cast this
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd e (G.v_anti i j hi.1 h' hj.2).ne'
      · exact h'
      · exact absurd e (G.v_anti j i hj.1 h' hi.2).ne
  have c3 : ((Icc 1 G.m).biUnion G.blockC').card = G.m * (G.s - 1) := by
    rw [card_biUnion]
    · simp [GridData.blockC']
    · intro i hi j hj hij
      have hi := mem_Icc.1 (mem_coe.1 hi)
      have hj := mem_Icc.1 (mem_coe.1 hj)
      refine disjoint_left.2 fun x h1 h2 => ?_
      have b1 := blockC'_between hm hs hg hi.1 hi.2 h1
      have b2 := blockC'_between hm hs hg hj.1 hj.2 h2
      rcases lt_or_gt_of_ne hij with h | h <;> linarith [a_add_le (G := G) h, b1.1, b1.2, b2.1, b2.2]
  have d1 : Disjoint G.tops G.cloudHalf := disjoint_left.2 fun x h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := GridData.mem_tops.1 h1
    linarith [cloudHalf_lt h2, hle hi]
  have d2 : Disjoint (G.tops ∪ G.cloudHalf) ((Icc 1 G.m).biUnion G.blockC') := disjoint_left.2 fun x h1 h2 => by
    obtain ⟨i, hi, h2⟩ := mem_biUnion.1 h2
    have hi := mem_Icc.1 hi
    have b := blockC'_between hm hs hg hi.1 hi.2 h2
    rcases mem_union.1 h1 with h1 | h1
    · obtain ⟨l, -, rfl⟩ := GridData.mem_tops.1 h1
      rcases lt_or_ge l i with h | h
      · linarith [a_add_le (G := G) h, b.2]
      · linarith [hle h, b.1]
    · linarith [cloudHalf_lt h1, hle hi.2, b.1]
  have := G.two_le_k
  rw [GridData.weightX, GridData.entries_lam, Icc_eq_empty (a := 1) (b := 0) (by omega), biUnion_empty, union_empty,
    card_union_of_disjoint d2, card_union_of_disjoint d1, c1, c2, c3, GridData.nTop, G.n_eq]
  omega
theorem inCoset_weightX_zero (hs : Odd G.s) : InCoset (1 / 2) (G.weightX 0) := by
  intro x hx
  rcases GridData.mem_weightX.1 hx with h | h | ⟨i, -, -, h⟩ | ⟨l, h1, h2, -⟩
  · obtain ⟨i, -, rfl⟩ := GridData.mem_tops.1 h
    exact ⟨G.v 2 + (G.m + 1 - i) * G.ga, by unfold GridData.a; push_cast; ring⟩
  · obtain ⟨i, -, -, rfl⟩ := GridData.mem_cloudHalf.1 h
    exact ⟨G.v i - 1, by unfold GridData.vHalf; push_cast; ring⟩
  · obtain ⟨a, -, rfl⟩ := mem_block.1 h
    obtain ⟨u, hu⟩ := hs
    refine ⟨G.cen i + u - 1 - a, ?_⟩
    rw [hu, Nat.add_sub_cancel]; push_cast; ring
  · omega
end Comb
variable (D)
def sLen : ℕ := D.R.r + 6
def nRk : ℕ := D.R.r + 1
def bigN : ℕ := D.R.k + D.R.m * (D.R.t + sLen D + 1)
def rankV (i j : ℕ) : ℕ := D.R.r + j * D.R.t + i * sLen D
def rankP (i : ℕ) : ℕ := nRk D + i * (sLen D - 1)
def rankX (j : ℕ) : ℕ := rankP D D.R.m + j * (D.R.t + 1)
def cloudLen : ℕ :=
  univ.sup fun τ => ((GridData.ofHCParam (D.hc τ) 0 0 0).v 2 - (GridData.ofHCParam (D.hc τ) 0 0 0).v D.R.k).toNat
def GapBound (C : ℝ) (g : ℕ) : Prop :=
  C * (bigN D : ℝ) ^ 3 + C * (nRk D : ℝ) ^ 7 + C * (nRk D : ℝ) ^ 3 * Real.sqrt (cloudLen D) ≤ g ∧
    2 * bigN D ^ 3 + 2 * sLen D + 2 < g ∧ 48 * (nRk D : ℝ) ^ 2 * Real.sqrt D.R.m ≤ g
def gap (C : ℝ) : ℕ :=
  max (max ⌈C * (bigN D : ℝ) ^ 3 + C * (nRk D : ℝ) ^ 7 + C * (nRk D : ℝ) ^ 3 * Real.sqrt (cloudLen D)⌉₊
    (2 * bigN D ^ 3 + 2 * sLen D + 3)) ⌈48 * (nRk D : ℝ) ^ 2 * Real.sqrt D.R.m⌉₊
theorem gapBound_iff (C : ℝ) (g : ℕ) : GapBound D C g ↔ gap D C ≤ g := by
  simp only [GapBound, gap, max_le_iff, Nat.ceil_le, and_assoc, Nat.lt_iff_add_one_le]
theorem isLeast_gap (C : ℝ) : IsLeast {g | GapBound D C g} (gap D C) :=
  ⟨(gapBound_iff D C _).2 le_rfl, fun g hg => (gapBound_iff D C g).1 hg⟩
def cen (C : ℝ) (τ : D.what₂.Tau) (i : ℕ) : ℤ := ⌊(GridData.ofHCParam (D.hc τ) (sLen D) (gap D C) 0).mid i⌋
def num (C : ℝ) (τ : D.what₂.Tau) : GlobalTheory.SignedHC.GridData := GridData.ofHCParam (D.hc τ) (sLen D) (gap D C) (cen D C τ)
theorem num_nearMid (C : ℝ) (τ : D.what₂.Tau) : (num D C τ).NearMid := GridData.nearMid_of_floor _ fun _ _ => rfl
theorem odd_r : Odd D.R.r := by
  obtain ⟨a, ha⟩ := D.R.k_even
  obtain ⟨b, hb⟩ := D.R.m_even
  have := D.R.two_le_m
  exact ⟨a + b - 1, by unfold Ranks.r; omega⟩
theorem odd_sLen : Odd (sLen D) := (odd_r D).add_even (by decide)
theorem sLen_lt_gap (C : ℝ) : sLen D < gap D C := by
  have := (isLeast_gap D C).1.2.1
  omega
theorem card_weight (C : ℝ) (τ : D.what₂.Tau) : ((num D C τ).weightX 0).card = rankP D D.R.m :=
  card_weightX_zero (num_nearMid D C τ) (odd_sLen D).pos (sLen_lt_gap D C)
def La (C : ℝ) (τ : D.what₂.Tau) : DomWeight (rankP D D.R.m) where
  w := fun a => ⌊highestWeight _ (card_weight D C τ) a⌋
  anti := fun _ _ h => Int.floor_mono (highestWeight_antitone _ (inCoset_weightX_zero (odd_sLen D)) h)
def parV (C : ℝ) (i j : ℕ) (τ : D.what₂.Tau) : SPar :=
  shift (if Odd (i + j) then -(1 / 2) else 0) ((num D C τ).parD i j)
abbrev q0 : ℕ := Formalism.MainNotions.q0Av D
def sizeP (C b : ℝ) : ℝ :=
  C * (D.R.f : ℝ) ^ 2 * (nRk D : ℝ) ^ 6 *
    Real.log (b * nRk D * D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde' * |(discr D.host.E : ℝ)|)
def depth0 (C b : ℝ) : ℕ := ⌊sizeP D C b / Real.log (q0 D)⌋₊ + 1
def S1 : Finset (HeightOneSpectrum (𝓞 D.host.F)) :=
  Formalism.L2.DIV.primesOf ((D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde' : ℕ) : 𝓞 D.host.F)
end GlobalTheory.ChiGrid
end


