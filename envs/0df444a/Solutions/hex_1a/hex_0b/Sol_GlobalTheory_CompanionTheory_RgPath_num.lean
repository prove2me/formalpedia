-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgPath.num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:44:52.05944+00:00
-- url     : https://prove2.me/submissions/346aaf45-2de0-487f-a415-c0c0e0d5f29c

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_00.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GoodPathReplicate
import Theorems.hex_60.hex_9a.Thm_GlobalTheory_CompanionTheory_RgPath_exists_pos_lower
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open Finset CompanionTheory.RgExh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgPath
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgPath
theorem _root_.solution (χ : Fin n → ℂ) (B : ℝ) : ∃ C δ : ℝ, 0 < δ ∧ ∀ N₀ : ℝ, ∃ (m : Fin n → ℕ) (N : ℝ),
    N₀ ≤ N ∧ (∀ a b, (χ a).re < (χ b).re → m a ≤ m b) ∧ (∀ a, 1 ≤ m a) ∧ 0 < N ∧
    FarLabels χ (fun a => χ a + (m a : ℂ)) B ∧
    (∀ a b, a ≠ b → δ * N ≤ |((χ a).re + m a) - ((χ b).re + m b)|) ∧
    ∀ a, |(χ a).re + m a| ≤ C * N ∧ |(χ a).im| ≤ C := by
  classical
  set x : Fin n → ℝ := fun a => (χ a).re with hx
  set M : ℝ := ∑ a, ‖χ a‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnorm : ∀ a, ‖χ a‖ ≤ M := fun a =>
    Finset.single_le_sum (f := fun a => ‖χ a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  have hxM : ∀ a, |x a| ≤ M := fun a => (Complex.abs_re_le_norm _).trans (hnorm a)
  have hiM : ∀ a, |(χ a).im| ≤ M := fun a => (Complex.abs_im_le_norm _).trans (hnorm a)
  obtain ⟨e1, he1, hE1⟩ := exists_pos_lower (fun p : Fin n × Fin n => x p.2 - x p.1)
  obtain ⟨κ, hκ, hK⟩ := exists_pos_lower
    (fun p : Finset (Fin n) × Finset (Fin n) => -(∑ i ∈ p.1, x i - ∑ i ∈ p.2, x i))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (n + 1) ≤ e1 ∧ ε * (2 * n ^ 2 + 2) ≤ κ := by
    refine ⟨min (e1 / (n + 1)) (κ / (2 * n ^ 2 + 2)), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    · exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hidx : ∀ a : Fin n, (0 : ℝ) ≤ ((a : ℕ) : ℝ) ∧ ((a : ℕ) : ℝ) ≤ n := fun a =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast a.2.le⟩
  set c : Fin n → ℝ := fun a => x a + ε * ((a : ℕ) : ℝ) + M + 1 with hc
  have hc1 : ∀ a, 1 ≤ c a := fun a => by
    have h1 := (abs_le.1 (hxM a)).1
    have h2 : 0 ≤ ε * ((a : ℕ) : ℝ) := mul_nonneg hε.le (hidx a).1
    simp only [hc]; linarith
  have hc2 : ∀ a, c a ≤ 2 * M + 1 + ε * n := fun a => by
    have h1 := (abs_le.1 (hxM a)).2
    have h2 : ε * ((a : ℕ) : ℝ) ≤ ε * n := mul_le_mul_of_nonneg_left (hidx a).2 hε.le
    simp only [hc]; linarith
  have hmonoc : ∀ a b, x a < x b → c a ≤ c b := fun a b h => by
    have h1 : e1 ≤ x b - x a := hE1 (a, b) (sub_pos.2 h)
    have h2 : ε * ((a : ℕ) : ℝ) ≤ ε * n := mul_le_mul_of_nonneg_left (hidx a).2 hε.le
    have h3 : 0 ≤ ε * ((b : ℕ) : ℝ) := mul_nonneg hε.le (hidx b).1
    simp only [hc]; nlinarith
  have hgapc : ∀ a b, a ≠ b → ε ≤ c a - c b ∨ ε ≤ c b - c a := by
    have hlt : ∀ a b, x a < x b → ε ≤ c b - c a := fun a b h => by
      have h1 : e1 ≤ x b - x a := hE1 (a, b) (sub_pos.2 h)
      have h2 : ε * ((a : ℕ) : ℝ) ≤ ε * n := mul_le_mul_of_nonneg_left (hidx a).2 hε.le
      have h3 : 0 ≤ ε * ((b : ℕ) : ℝ) := mul_nonneg hε.le (hidx b).1
      simp only [hc]; nlinarith
    have heq : ∀ a b : Fin n, x a = x b → (a : ℕ) < (b : ℕ) → ε ≤ c b - c a := fun a b h hab => by
      have h1 : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
      have h2 := mul_le_mul_of_nonneg_left h1 hε.le
      simp only [hc, h]; nlinarith
    intro a b hab
    rcases lt_trichotomy (x a) (x b) with h | h | h
    · exact Or.inr (hlt a b h)
    · rcases lt_or_gt_of_ne (fun e => hab (Fin.ext e) : (a : ℕ) ≠ (b : ℕ)) with h' | h'
      · exact Or.inr (heq a b h h')
      · exact Or.inl (heq b a h.symm h')
    · exact Or.inl (hlt b a h)
  refine ⟨3 * M + 2 + ε * n, ε / 2, by positivity, fun N₀ => ?_⟩
  set N : ℝ := max (max N₀ 2) (max (2 * (2 * M + 1) / ε * 2) (2 * (n + |B| + 1) / κ)) with hN
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hNa : 2 * (2 * M + 1) / ε * 2 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNb : 2 * (n + |B| + 1) / κ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hNε : 2 * M + 1 ≤ ε / 2 * N := by
    have : 2 * (2 * M + 1) / ε ≤ N / 2 := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have hNκ : (n : ℝ) + B < κ / 2 * N := by
    rw [div_le_iff₀ hκ] at hNb
    have := le_abs_self B
    linarith
  set m : Fin n → ℕ := fun a => ⌊N * c a⌋₊ with hm
  have hNc : ∀ a, 0 ≤ N * c a := fun a => mul_nonneg (by linarith) (by linarith [hc1 a])
  have hfl : ∀ a, (m a : ℝ) ≤ N * c a := fun a => Nat.floor_le (hNc a)
  have hfu : ∀ a, N * c a < m a + 1 := fun a => Nat.lt_floor_add_one _
  refine ⟨m, N, hNN₀, ?_, ?_, by linarith, ?_, ?_, ?_⟩
  · intro a b h
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (hmonoc a b h) (by linarith))
  · intro a
    refine Nat.le_floor ?_
    have := hc1 a
    push_cast
    nlinarith
  · intro I I' _ hcard hv
    have hvx : (∑ i ∈ I, χ i - ∑ i ∈ I', χ i).re = ∑ i ∈ I, x i - ∑ i ∈ I', x i := by
      simp [hx, Complex.re_sum]
    rw [hvx] at hv
    have hKv : κ ≤ -(∑ i ∈ I, x i - ∑ i ∈ I', x i) := hK (I, I') (by simpa using hv)
    have hsumc : ∀ S : Finset (Fin n), ∑ i ∈ S, c i =
        ∑ i ∈ S, x i + ε * ∑ i ∈ S, ((i : ℕ) : ℝ) + S.card * (M + 1) := fun S => by
      simp only [hc, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have hup : ∑ i ∈ I, (m i : ℝ) ≤ N * ∑ i ∈ I, c i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hfl i
    have hlo : N * ∑ i ∈ I', c i - I'.card ≤ ∑ i ∈ I', (m i : ℝ) := by
      have : ∑ i ∈ I', N * c i ≤ ∑ i ∈ I', ((m i : ℝ) + 1) :=
        Finset.sum_le_sum fun i _ => (hfu i).le
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      linarith
    have hA : ∑ i ∈ I, ((i : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : ∑ i ∈ I, ((i : ℕ) : ℝ) ≤ I.card • (n : ℝ) :=
        Finset.sum_le_card_nsmul _ _ _ fun i _ => (hidx i).2
      have h2 : (I.card : ℝ) ≤ n := by
        have := Finset.card_le_univ I
        simp only [Fintype.card_fin] at this
        exact_mod_cast this
      rw [nsmul_eq_mul] at h1
      nlinarith
    have hA' : 0 ≤ ∑ i ∈ I', ((i : ℕ) : ℝ) := Finset.sum_nonneg fun i _ => (hidx i).1
    have hk : (I'.card : ℝ) ≤ n := by
      have := Finset.card_le_univ I'
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have hend : (∑ i ∈ I, (χ i + (m i : ℂ)) - ∑ i ∈ I', (χ i + (m i : ℂ))).re =
        (∑ i ∈ I, x i + ∑ i ∈ I, (m i : ℝ)) - (∑ i ∈ I', x i + ∑ i ∈ I', (m i : ℝ)) := by
      simp [hx, Complex.re_sum, Finset.sum_add_distrib]
    show (∑ i ∈ I, (χ i + (m i : ℂ)) - ∑ i ∈ I', (χ i + (m i : ℂ))).re < -B
    rw [hend]
    rw [hsumc] at hup
    rw [hsumc] at hlo
    rw [hcard] at hup
    set X := ∑ i ∈ I, x i
    set X' := ∑ i ∈ I', x i
    set A := ∑ i ∈ I, ((i : ℕ) : ℝ)
    set A' := ∑ i ∈ I', ((i : ℕ) : ℝ)
    set k : ℝ := (I'.card : ℝ)
    have hinner : X - X' + ε * (A - A') ≤ -(κ / 2) := by
      have h1 : ε * (A - A') ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hε.le
      have h2 : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
      nlinarith
    have hmul : N * (X - X' + ε * (A - A')) ≤ N * (-(κ / 2)) :=
      mul_le_mul_of_nonneg_left hinner (by linarith)
    nlinarith
  · intro a b hab
    have hxa := abs_le.1 (hxM a)
    have hxb := abs_le.1 (hxM b)
    have h1 := hfl a
    have h2 := hfl b
    have h3 := hfu a
    have h4 := hfu b
    have hNp : 0 ≤ N := by linarith
    rcases hgapc a b hab with h | h
    · have hh := mul_le_mul_of_nonneg_left h hNp
      refine le_abs.2 (Or.inl ?_)
      nlinarith
    · have hh := mul_le_mul_of_nonneg_left h hNp
      refine le_abs.2 (Or.inr ?_)
      nlinarith
  · intro a
    have hNp : 0 ≤ N := by linarith
    have hεn : 0 ≤ ε * n := by positivity
    refine ⟨?_, (hiM a).trans (by linarith)⟩
    have hxa := abs_le.1 (hxM a)
    have h1 := hfl a
    have h2 : N * c a ≤ N * (2 * M + 1 + ε * n) := mul_le_mul_of_nonneg_left (hc2 a) hNp
    have hm0 : (0 : ℝ) ≤ m a := Nat.cast_nonneg _
    have h3 : M ≤ N * M := by nlinarith
    refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith
    · show x a + m a ≤ _
      nlinarith
end GlobalTheory.CompanionTheory.RgPath
