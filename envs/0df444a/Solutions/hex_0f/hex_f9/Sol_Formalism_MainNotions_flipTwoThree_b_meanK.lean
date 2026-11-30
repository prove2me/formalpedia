-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_meanK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:44.902518+00:00
-- url     : https://prove2.me/submissions/dfcc8728-0337-47af-92dd-b87ad370367e

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_33.hex_37.Thm_Formalism_MainNotions_flipTwoThree_b_nums
import Theorems.hex_bc.hex_6d.Thm_Formalism_MainNotions_flipTwoThree_b_mem_tops
import Theorems.hex_61.hex_84.Thm_Formalism_MainNotions_flipTwoThree_b_N_le
import Theorems.hex_97.hex_75.Thm_Formalism_MainNotions_flipTwoThree_b_wJ_eq
import Theorems.hex_78.hex_ea.Thm_Formalism_MainNotions_flipTwoThree_b_nuN_cast
import Theorems.hex_9c.hex_4b.Thm_Formalism_MainNotions_flipTwoThree_b_nuN_anti
import Theorems.hex_a1.hex_d7.Thm_Formalism_MainNotions_flipTwoThree_b_placeTerm
import Theorems.hex_4a.hex_ff.Thm_Formalism_MainNotions_flipTwoThree_b_wJ_mono
import Theorems.hex_2d.hex_fa.Thm_Formalism_MainNotions_flipTwoThree_b_nu_tail
import Theorems.hex_bd.hex_6e.Thm_Formalism_MainNotions_flipTwoThree_b_Z2N
import Theorems.hex_6f.hex_3a.Thm_Formalism_MainNotions_flipTwoThree_b_mem_thicks
import Theorems.hex_ae.hex_30.Thm_Formalism_MainNotions_flipTwoThree_b_top_not_thick
import Theorems.hex_ea.hex_eb.Thm_Formalism_MainNotions_flipTwoThree_b_toNat_cast
import Theorems.hex_1d.hex_74.Thm_Formalism_MainNotions_flipTwoThree_b_coef
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (Cn Cper Cth C2 : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x : ℝ), adm1 D Cn Cper x → adm2 D Cn Cth x →
    ∀ (u : D.what₂.Word) (b L b' Sc eta : ℝ),
    Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta → Wts D u Cn x b b' Sc eta →
    ∀ j < D.R.m, (∑ s, Z1rhs D u C2 L j s) / (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) ≤
      (∑ t ∈ tops D, (aT D u t * Real.log (aT D u t) - aT D u t - aT D u t * logOm D t)) + LOW D u j +
        C * D.R.f * D.R.N D.R.m * b' * L := by
  classical
  by_cases hCn : 0 ≤ Cn
  swap
  · exact ⟨0, fun D x _ _ u b L b' Sc eta hn => absurd (b_nums hn).2.1 hCn⟩
  set C₀ := Cn + 1 + |Cper| + |Cth| + |C2| with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  obtain ⟨C, hC⟩ := b_Z2N C₀ hC₀0
  refine ⟨C, fun D x h1 h2 u b L b' Sc eta hn hw j hj => ?_⟩
  obtain ⟨hL1, -, hb4, hbb, hN, hsm, hL, h8⟩ := b_nums hn
  have hb0 : 0 < b := hn.1
  have hSc : 1 ≤ Sc := hn.2.2.2.2.2.2.1
  have heta : 1 ≤ eta := hn.2.2.2.2.2.2.2.1
  have hx : 2 ≤ x := hn.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv : 1 ≤ D.host.v := hn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlin := hn.2.2.2.2.2.2.2.2.2.2.1
  have hm2 := hn.2.2.2.2.2.2.2.2.2.2.2.1
  have hmt : (0 : ℝ) ≤ D.R.m * D.R.t := by positivity
  have hk : 0 < D.R.k := by have := D.R.m_add_three_le_k; omega
  have hlogT : 0 ≤ Real.log (Tu D u : ℝ) := Real.log_natCast_nonneg _
  have hlogg : 0 ≤ Real.log ((D.host.g 0 : ℝ) * D.host.g 1) := by
    rw [← Nat.cast_mul]; exact Real.log_natCast_nonneg _
  have hTau : Nonempty D.what₂.Tau := by
    apply Fintype.card_pos_iff.1
    rw [D.what₂.card_Tau]; unfold Ranks.f Ranks.n; positivity
  obtain ⟨τ0⟩ := hTau
  have hxb : b ≤ x * b := by nlinarith
  have hxb0 : 0 ≤ x * b := by linarith
  have hloga : Real.log (x * b) ≤ L := by
    refine le_trans (Real.log_le_log (by nlinarith) ?_) hL
    nlinarith
  have hNj := D.R.N_pos j
  have hNN : (D.R.N j : ℝ) ≤ D.R.N D.R.m := by exact_mod_cast b_N_le D hj.le
  have hNN1 : (D.R.N (j + 1) : ℝ) ≤ D.R.N D.R.m := by exact_mod_cast b_N_le D hj
  have hf0 : (0 : ℝ) ≤ D.R.f := by positivity
  have key := hC D.what₂.Tau (D.what₂.LL →+* ℂ) (tops D) (thicks D) (D.R.N j) (D.R.N D.R.m) D.R.m hNj
    (fun τ => nuN D u τ j) (fun τ => ⌊lamCol D u τ 0⌋.toNat) (fun τ => ⌊wJ D u τ j⌋.toNat)
    (x * b) b' L (Real.log (Tu D u)) (Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) (logOm D τ0)
    (fun τ s => Real.log (D.gx.Om τ s)) (fun s => Real.log (thetaLocalFactorAtIndex D u j s ^ 2)) (Z1rhs D u C2 L j)
    (Finset.disjoint_left.2 fun τ h h' => b_top_not_thick D τ ((b_mem_tops D τ).1 h) ((b_mem_thicks D τ).1 h'))
    (b_N_le D hj.le) hL1 hloga (by linarith) (by linarith) (by linarith) hlogT hlogg hm2
    (fun τ => b_nuN_anti D u τ hj)
    (fun τ hτ => by
      have ht := (b_mem_tops D τ).1 hτ
      obtain ⟨w1, w2, -, -, w5, -, w7, -⟩ := hw τ
      obtain ⟨t1, t2, t3, t4, t5⟩ := w2 ht
      have hA : ((⌊lamCol D u τ 0⌋.toNat : ℕ) : ℝ) = (lamCol D u τ 0 : ℝ) :=
        b_toNat_cast _ (w1 0 hk) (by
          have : (0 : ℝ) ≤ (lamCol D u τ 0 : ℝ) := by linarith
          exact_mod_cast this)
      have hw0 : (b' : ℝ) ≤ (wJ D u τ j : ℝ) := by
        have h3 : (wJ D u τ 0 : ℝ) ≤ (wJ D u τ j : ℝ) := by exact_mod_cast b_wJ_mono hw τ (Nat.zero_le j) hj
        have h4 : -(lamCol D u τ (D.R.k - 1) : ℝ) ≤ (wJ D u τ 0 : ℝ) := by exact_mod_cast w7
        linarith
      have hW : ((⌊wJ D u τ j⌋.toNat : ℕ) : ℝ) = (wJ D u τ j : ℝ) :=
        b_toNat_cast _ ⟨-((D.fm u).lam D.R.m τ).w ⟨D.R.N j, b_N_lt D hj⟩, by rw [b_wJ_eq D u τ hj, Int.cast_neg]⟩ (by
          have : (0 : ℝ) ≤ (wJ D u τ j : ℝ) := by linarith
          exact_mod_cast this)
      have hw2 := w5 (b_top_not_thick D τ ht) j hj
      refine ⟨by rw [hA]; exact t1, by rw [hA]; exact t2, ?_, by rw [hW]; exact hw2, ?_⟩
      · have : ((nuN D u τ j ⟨0, hNj⟩ : ℕ) : ℝ) = ((⌊lamCol D u τ 0⌋.toNat + ⌊wJ D u τ j⌋.toNat : ℕ) : ℝ) := by
          rw [b_nuN_cast D u τ hj, Nat.cast_add, hA, hW]
          unfold lamLiftN
          rw [if_pos hk]
        exact_mod_cast this
      · intro i hi
        have hC2 : 3 * b' ≤ (2 + C₀) * b' := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have := abs_nonneg Cper; have := abs_nonneg Cth; have := abs_nonneg C2
          linarith
        refine le_trans ?_ hC2
        by_cases hik : i.1 < D.R.k
        · rw [b_nuN_cast D u τ hj]
          unfold lamLiftN
          rw [if_pos hik]
          have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
          by_cases hl : i.1 < D.R.k - 1
          · have := (t5 i.1 hi0 hl).2
            linarith
          · have : i.1 = D.R.k - 1 := by omega
            rw [this]
            linarith
        · have := b_nu_tail hw τ hj i hik
          linarith)
    (fun τ hτ hτ' i => by
      have ht : ¬ IsTop D τ := fun h => hτ ((b_mem_tops D τ).2 h)
      have ht' : ¬ IsThick D τ := fun h => hτ' ((b_mem_thicks D τ).2 h)
      obtain ⟨-, -, w3, -, w5, -, -, -⟩ := hw τ
      have hC2 : (2 + Cn) * b' ≤ (2 + C₀) * b' := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        have := abs_nonneg Cper; have := abs_nonneg Cth; have := abs_nonneg C2
        linarith
      refine le_trans ?_ hC2
      by_cases hik : i.1 < D.R.k
      · rw [b_nuN_cast D u τ hj]
        unfold lamLiftN
        rw [if_pos hik]
        have h3 := (w3 ht i.1 hik).2
        have h4 := w5 ht' j hj
        have h5 : Cn * Sc ≤ Cn * b' := mul_le_mul_of_nonneg_left (by linarith) hCn
        linarith
      · have := b_nu_tail hw τ hj i hik
        nlinarith)
    (fun τ => h1.1 τ τ0)
    (le_trans (h1.2 u b L b' Sc eta hn τ0) (mul_le_mul_of_nonneg_right (by
      have := abs_nonneg Cth; have := abs_nonneg C2; have := le_abs_self Cper
      linarith) (by linarith)))
    (by
      refine le_trans (h2 u b L b' Sc eta hn j hj).2 ?_
      rw [D.what₂.card_Tau]
      have e1 : Cth * D.R.f * (D.R.N j : ℝ) * (D.R.N (j + 1) : ℝ) * L =
          Cth * (D.R.f * (D.R.N j : ℝ) * (D.R.N (j + 1) : ℝ) * L) := by ring
      have e2 : C₀ * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * L = C₀ * (D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * L) := by ring
      rw [e1, e2]
      refine b_coef (by
        have := abs_nonneg Cper; have := abs_nonneg C2
        linarith) (by positivity) ?_
      rw [pow_two, ← mul_assoc]
      gcongr)
    (fun s => by
      unfold Z1rhs
      rw [D.what₂.card_Tau, Finset.sum_congr rfl fun τ _ => b_placeTerm D u τ hj (Real.log (D.gx.Om τ s))]
      have e1 : C2 * D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N (j + 1) : ℝ) ^ 2 *
          (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) =
          C2 * (D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N (j + 1) : ℝ) ^ 2 *
          (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))) := by ring
      have e2 : C₀ * D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N D.R.m : ℝ) ^ 2 *
          (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) =
          C₀ * (D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N D.R.m : ℝ) ^ 2 *
          (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))) := by ring
      rw [e1, e2]
      have : C2 * (D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N (j + 1) : ℝ) ^ 2 *
          (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))) ≤
          C₀ * (D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N D.R.m : ℝ) ^ 2 *
          (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))) := by
        refine b_coef (by
          have := abs_nonneg Cper; have := abs_nonneg Cth
          linarith) (by positivity) ?_
        gcongr
      linarith)
  rw [D.what₂.card_Tau] at key
  refine le_trans key (le_of_eq ?_)
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    have ht := (b_mem_tops D τ).1 hτ
    obtain ⟨w1, w2, -⟩ := hw τ
    have hA : ((⌊lamCol D u τ 0⌋.toNat : ℕ) : ℝ) = (lamCol D u τ 0 : ℝ) :=
      b_toNat_cast _ (w1 0 hk) (by
        have : (0 : ℝ) ≤ (lamCol D u τ 0 : ℝ) := by have := (w2 ht).1; linarith
        exact_mod_cast this)
    unfold Formalism.HermitianLattices.TraceIntegrality.topTerm aT
    rw [hA, h1.1 τ τ0]
  · unfold LOW
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [b_placeTerm D u τ hj, h1.1 τ τ0]
end Formalism.MainNotions.flipTwoThree
