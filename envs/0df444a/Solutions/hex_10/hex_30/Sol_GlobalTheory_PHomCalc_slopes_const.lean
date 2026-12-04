-- Prove2me | solution 1 for GlobalTheory.PHomCalc.slopes_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:41:54.734773+00:00
-- url     : https://prove2.me/submissions/c31bd6e5-7677-4b29-bde2-cddb40235732

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PHomCalc
namespace GlobalTheory.PHomCalc
theorem _root_.solution {p h s m : ℕ} (hp : 2 ≤ p) (hs : s < h) (hm : 1 ≤ m) (a b : ℝ → ℤ)
    (ha : ∀ r t : ℝ, 0 < r → r < t → t < 1 → a t ≤ a r)
    (hb : ∀ r t : ℝ, 0 < r → r < t → t < 1 → b t ≤ b r)
    (hbq : ∀ r : ℝ, 0 < r → r < 1 → b (r / (p:ℝ) ^ h) = b r + s)
    (hg : ∀ r : ℝ, 0 < r → r < 1 / (p:ℝ) → a (p * r) - m * b (p * r) = a r - m * b r) :
    ∀ r t : ℝ, 0 < r → r < 1 → 0 < t → t < 1 → a t - m * b t = a r - m * b r := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℤ, ∀ r, g r = a r - m * b r := ⟨_, fun _ => rfl⟩
  have hper : ∀ r : ℝ, 0 < r → r < 1 → ∀ i : ℕ, g (r / (p:ℝ) ^ i) = g r := by
    intro r hr hr1 i
    induction i with
    | zero => simp
    | succ i ih =>
      have hpos : 0 < r / (p:ℝ) ^ (i + 1) := by positivity
      have hlt : r / (p:ℝ) ^ (i + 1) < 1 / (p:ℝ) := by
        rw [pow_succ, ← div_div]
        apply div_lt_div_of_pos_right _ hp0
        calc r / (p:ℝ) ^ i ≤ r := div_le_self hr.le (one_le_pow₀ hp1.le)
          _ < 1 := hr1
      have := hg _ hpos hlt
      have e : (p:ℝ) * (r / (p:ℝ) ^ (i + 1)) = r / (p:ℝ) ^ i := by
        rw [pow_succ]; field_simp
      rw [e] at this
      rw [hgdef] at ih ⊢
      rw [← this]; exact ih
  have hstep : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < 1 → r₂ < p * r₁ → g r₂ ≤ g r₁ := by
    intro r₁ r₂ h1 h12 h2 h2p
    have hr2 : 0 < r₂ := by linarith
    by_contra hcon
    push_neg at hcon
    have hclaim : ∀ i : ℕ, b r₂ + i ≤ b (r₂ / (p:ℝ) ^ i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hpi : (0:ℝ) < (p:ℝ) ^ i := by positivity
        have hu : 0 < r₁ / (p:ℝ) ^ i := by positivity
        have huv : r₁ / (p:ℝ) ^ i < r₂ / (p:ℝ) ^ i := div_lt_div_of_pos_right h12 hpi
        have hv1 : r₂ / (p:ℝ) ^ i < 1 :=
          lt_of_le_of_lt (div_le_self (by linarith) (one_le_pow₀ hp1.le)) h2
        have gu : g (r₁ / (p:ℝ) ^ i) = g r₁ := hper r₁ h1 (by linarith) i
        have gv : g (r₂ / (p:ℝ) ^ i) = g r₂ := hper r₂ (by linarith) h2 i
        have hau := ha _ _ hu huv hv1
        rw [hgdef, hgdef] at gu gv hcon
        have hdrop : b (r₂ / (p:ℝ) ^ i) + 1 ≤ b (r₁ / (p:ℝ) ^ i) := by
          have h3 : (m:ℤ) * b (r₂ / (p:ℝ) ^ i) < m * b (r₁ / (p:ℝ) ^ i) := by linarith
          have := lt_of_mul_lt_mul_left h3 (by positivity)
          omega
        have hw : r₂ / (p:ℝ) ^ (i + 1) < r₁ / (p:ℝ) ^ i := by
          rw [div_lt_div_iff₀ (by positivity) hpi, pow_succ]
          nlinarith [mul_lt_mul_of_pos_left h2p hpi]
        have hbw := hb _ _ (by positivity) hw (by linarith)
        push_cast
        linarith
    have := hclaim h
    rw [hbq r₂ (by linarith) h2] at this
    omega
  have hle : ∀ r t : ℝ, 0 < r → r ≤ t → t < 1 → g t = g r := by
    intro r t hr hrt ht
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := t / r) (y := (p:ℝ))
      (by rw [le_div_iff₀ hr]; linarith) hp1
    have hpn : (0:ℝ) < (p:ℝ) ^ n := by positivity
    have ht'1 : r ≤ t / (p:ℝ) ^ n := by
      rw [le_div_iff₀ hpn]; rw [le_div_iff₀ hr] at hn1; linarith
    have ht'2 : t / (p:ℝ) ^ n < p * r := by
      rw [div_lt_iff₀ hpn]; rw [div_lt_iff₀ hr, pow_succ] at hn2; nlinarith
    have ht'lt : t / (p:ℝ) ^ n < 1 :=
      lt_of_le_of_lt (div_le_self (by linarith) (one_le_pow₀ hp1.le)) ht
    have hgt : g (t / (p:ℝ) ^ n) = g t := hper t (by linarith) ht n
    rw [← hgt]
    set t' := t / (p:ℝ) ^ n
    have ht'0 : 0 < t' := by linarith
    rcases ht'1.lt_or_eq with hlt | heq
    · apply le_antisymm (hstep r t' hr hlt ht'lt ht'2)
      have e : g (t' / p) = g t' := by simpa using hper t' (by linarith) ht'lt 1
      rw [← e]
      apply hstep (t' / p) r (by positivity) ?_ (by linarith) ?_
      · rw [div_lt_iff₀ hp0]; nlinarith
      · rw [mul_div_cancel₀ _ hp0.ne']; exact hlt
    · rw [heq]
  intro r t hr hr1 ht ht1
  rw [← hgdef, ← hgdef]
  rcases le_total r t with h' | h'
  · exact hle r t hr h' ht1
  · exact (hle t r ht h' hr1).symm
end GlobalTheory.PHomCalc
