-- Prove2me | solution 1 for GlobalTheory.StdGrid.std_grid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:22:16.173513+00:00
-- url     : https://prove2.me/submissions/a9b3759b-1577-4687-bd7b-3463489311e4

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_08.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InterlaceHalf
import Theorems.hex_61.hex_eb.Thm_GlobalTheory_StdGrid_scale_bounds
import Theorems.hex_44.hex_9b.Thm_GlobalTheory_StdGrid_cut_gap
import Theorems.hex_83.hex_ca.Thm_GlobalTheory_StdGrid_interlace_half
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
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S.ThB
open GlobalTheory GlobalTheory.StdGrid
namespace GlobalTheory.StdGrid
theorem _root_.solution : ∃ Cg₀ : ℝ, ∀ (Ch Cg : ℝ), Cg₀ ≤ Cg → ∀ (P : M.Par) (lam : Fin (2 * P.r + P.k + 1) → ℝ) (ka b g : ℝ), 2 ≤ P.k → StdHyp Ch Cg P.k P.r (PI.BesselPeriodGGP.eps48 P.k P.r) lam (fun i => P.u (i.val + 1)) (fun i => P.u' (i.val + 1)) (P.T * (1 / ka) ^ (2 * P.r)) (P.T' * (1 / ka) ^ (2 * P.r)) ka b → (∀ i ∈ Finset.Icc 1 P.k, (∃ a : ℤ, P.u i = (a : ℝ) + ((P.k : ℝ) - 1) / 2) ∧ ∃ a : ℤ, P.u' i = (a : ℝ) + ((P.k : ℝ) - 1) / 2) → AllGaps lam g → StdNum (2 * |Ch|) b (max (Cg * ((2 * P.r + 2 : ℕ) : ℝ) ^ 3) g / 2) P lam ∧ P.T ≤ b ^ ((2 * |Ch|) * ((2 * P.r + 2 : ℕ) : ℝ)) ∧ P.T' ≤ b ^ ((2 * |Ch|) * ((2 * P.r + 2 : ℕ) : ℝ)) ∧ ∀ n₀ : ℕ, ((∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i) → n₀ = 30 * (P.r + 1) ^ 2 + 6) → (¬ (∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i) → n₀ = 0) → Cases P n₀ := by
  refine ⟨36, ?_⟩
  intro Ch Cg hCg P lam ka b g hk hS hint hg
  obtain ⟨⟨hanti, hhalf⟩, hI, hI', hka, hka1, hka2, hT1, hT1', hT2, hT2', hlb, hub, hub', hgap, -,
    ⟨bv, hbv, hshape⟩, hcase⟩ := hS
  have hr : (0 : ℝ) ≤ P.r := Nat.cast_nonneg _

  let s1 : Fin (2 * P.r + P.k + 1) := ⟨P.k - 1, by omega⟩
  let s2 : Fin (2 * P.r + P.k + 1) := ⟨P.k, by omega⟩
  have h12 : s1 < s2 := by simp only [s1, s2, Fin.mk_lt_mk]; omega
  have hbelow : ∀ i : Fin P.k, lam s1 < P.u (i.val + 1) := by
    intro i
    by_cases hi : i.val + 1 < P.k
    · have h1 := (hI.1 i.val hi).1
      have h2 : lam s1 ≤ lam ⟨i.val, by omega⟩ := hanti.antitone (by simp only [s1, Fin.mk_le_mk]; omega)
      exact lt_of_le_of_lt h2 h1
    · have h1 := hI.2 (by omega)
      have he : i.val = P.k - 1 := by have := i.isLt; omega
      rw [he]
      exact h1
  have hn1 := (hshape s1).2 (fun h => by
    obtain ⟨i, hi⟩ := h.2
    exact absurd (hbelow i) (not_lt.2 hi.le))
  have hn2 := (hshape s2).2 (fun h => by
    obtain ⟨i, hi⟩ := h.2
    exact absurd ((hanti h12).trans (hbelow i)) (not_lt.2 hi.le))
  have hd : |lam s1 - lam s2| ≤ bv := by
    rw [abs_le]; constructor <;> linarith [hn1.1, hn1.2, hn2.1, hn2.2]
  have hbvb : bv ≤ b := by
    have := hlb s1
    have := neg_abs_le (lam s1)
    linarith [hn1.2]
  have hmaxgap : AllGaps lam (max (Cg * ((2 * P.r + 2 : ℕ) : ℝ) ^ 3) g) :=
    fun s t h => max_le (hgap s t h) (hg s t h)
  have hcb := (hmaxgap s1 s2 h12.ne).trans (hd.trans hbvb)
  have hc4 : 36 ≤ max (Cg * ((2 * P.r + 2 : ℕ) : ℝ) ^ 3) g := by
    refine le_trans ?_ (le_max_left _ _)
    have h1 : (1 : ℝ) ≤ ((2 * P.r + 2 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by push_cast; linarith)
    nlinarith
  have hb1 : 1 ≤ b := by linarith
  have hkb : (P.k : ℝ) ≤ b := by
    have h0 : (1 : ℝ) ≤ ((2 * P.r + P.k + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ P.k := Nat.cast_nonneg _
      push_cast; linarith
    have h1 : ((2 * P.r + P.k + 1 : ℕ) : ℝ) ≤ ((2 * P.r + P.k + 1 : ℕ) : ℝ) ^ 7 := le_self_pow₀ h0 (by norm_num)
    have h2 : (P.k : ℝ) ≤ ((2 * P.r + P.k + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  obtain ⟨hTl, hTu⟩ := scale_bounds P.r hb1 hka hka1 hka2 hT1 hT2
  obtain ⟨hTl', hTu'⟩ := scale_bounds P.r hb1 hka hka1 hka2 hT1' hT2'
  have hh := interlace_half hhalf (fun i hi => (hint i hi).1) hI
  have hh' := interlace_half hhalf (fun i hi => (hint i hi).2) hI'
  refine ⟨⟨fun l hl => ⟨by linarith, by linarith, hkb, ?_, ?_, hlb, ?_, ?_, ?_, hTl, hTl'⟩,
    fun s hs => ⟨(hh s hs).1, (hh s hs).2, (hh' s hs).1, (hh' s hs).2⟩⟩, hTu, hTu', ?_⟩
  · rw [Finset.mem_Icc] at hl
    have := hub ⟨l - 1, by omega⟩
    simpa [Nat.sub_add_cancel hl.1] using this
  · rw [Finset.mem_Icc] at hl
    have := hub' ⟨l - 1, by omega⟩
    simpa [Nat.sub_add_cancel hl.1] using this
  · intro s t hst
    have h1 := hmaxgap s t hst.ne
    rw [abs_of_pos (sub_pos.2 (hanti hst))] at h1
    linarith
  · exact fun s hs => ⟨fun _ => (hh s hs).1, fun _ => (hh s hs).2⟩
  · exact fun s hs => ⟨fun _ => (hh' s hs).1, fun _ => (hh' s hs).2⟩
  · intro n₀ he hne
    have hL : ((30 * (P.r + 1) ^ 2 + 6 : ℕ) : ℝ) ≤ Cg * ((P.r : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((P.r : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      push_cast; nlinarith
    rcases hcase with ⟨heq, l, hl, hsl, -⟩ | ⟨hneq, hcut⟩
    · have hall : ∀ i ∈ Finset.Icc 1 P.k, P.u i = P.u' i := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have := congrFun heq ⟨i - 1, by omega⟩
        simpa [Nat.sub_add_cancel hi.1] using this
      right
      refine ⟨he hall, hall, l + 1, by omega, hl, ?_⟩
      rw [he hall, ← hall (l + 1) (by simp; omega), ← hall (l + 1 + 1) (by simp; omega)]
      simp only at hsl
      linarith
    · left
      refine ⟨hne (fun hall => hneq (funext fun i => hall _ (by simp))), ?_⟩
      obtain ⟨l, hl⟩ := cut_gap (le_trans (Nat.cast_nonneg _) hL) hcut
      exact ⟨l.val + 1, by simp, hL.trans hl⟩
end GlobalTheory.StdGrid
