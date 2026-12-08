-- Prove2me | solution 1 for Noba2018.Periodic.deterministicPeriodicOptimality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:01:47.320216+00:00
-- url     : https://prove2.me/submissions/4b7b7915-fad1-48e8-b178-656bcb9f11ee

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b1.hex_9e.Thm_Noba2018_Periodic_deterministicPeriodicGeometry
import Theorems.hex_96.hex_14.Thm_Noba2018_Periodic_deterministicPolicyPrefixBound
import Theorems.hex_ac.hex_3a.Thm_Noba2018_Periodic_discountedPrefixDominance

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (T : ℕ → Ω → ℝ≥0) (r q x : ℝ)
    (hT : IsObservationClock L r T) (hq : 0 < q) (hx : 0 ≤ x) (hc : 0 ≤ L.c)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω)
    (hPath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c*(t : ℝ))
    (hAdm : IsPolicy L x T (barrierPayments L x 0 T)) :
    actualBarrier L q x 0 T = optimalValue L q x T := by
  let b := barrierPayments L x 0 T
  have H (a : ℕ → Ω → ℝ) (ha : IsPolicy L x T a) :
      policyValue L q x T a ≤ policyValue L q x T b := by
    unfold policyValue
    apply lintegral_mono_ae
    filter_upwards [hPath,ha.2.1] with ω hp hcap
    have hm := (hT.2.2.1 ω).2.1
    obtain ⟨hbpay,hruin⟩ :=
      deterministicPeriodicGeometry L T ω x hx hc hp hm (hCount ω)
    have hb (n : ℕ) : b n ω ≥ 0 := by
      unfold b barrierPayments
      exact sub_nonneg.mpr (le_max_left _ _)
    have hAP := deterministicPolicyPrefixBound L T a ω x hx hc hp hm
      (fun n => (hcap n).2)
    have hBP (n : ℕ) : (∑ j ∈ Finset.range (n+1), b j ω) = x+L.c*(T n ω : ℝ) := by
      induction n with
      | zero => simp [b,hbpay]
      | succ n ih =>
        rw [Finset.sum_range_succ,ih]
        have he := hbpay (n+1)
        change b (n+1) ω = _ at he
        rw [he]
        simp only [Nat.succ_ne_zero,if_false,zero_add]
        ring
    let w := fun n => Real.exp (-q*(T n ω : ℝ))
    have hw (n : ℕ) : 0 ≤ w n := (Real.exp_pos _).le
    have hwa : Antitone w := by
      intro i j hij
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (NNReal.coe_le_coe.mpr (hm.monotone hij)) (neg_nonpos.mpr hq.le))
    have hprefix (n : ℕ) :
        (∑ j ∈ Finset.range n, a j ω) ≤ (∑ j ∈ Finset.range n, b j ω) := by
      cases n with
      | zero => simp
      | succ n => rw [hBP n]; exact hAP n
    have hbnd := discountedPrefixDominance
      (fun n => a n ω) (fun n => b n ω) w (fun n => (hcap n).1) hb hw hwa hprefix
    calc
      _ ≤ ∑' n, ENNReal.ofReal (w n*a n ω) := by
        apply ENNReal.tsum_le_tsum
        intro n
        split_ifs
        · exact le_rfl
        · exact bot_le
      _ ≤ ∑' n, ENNReal.ofReal (w n*b n ω) := hbnd
      _ = _ := by
        change ruin L x T b ω = ⊤ at hruin
        simp [hruin,w]
  change policyValue L q x T b = ⨆ (a : ℕ → Ω → ℝ) (_ : IsPolicy L x T a), policyValue L q x T a
  have hb' : IsPolicy L x T b := hAdm
  exact le_antisymm
    (le_iSup_of_le b (le_iSup (fun _ : IsPolicy L x T b => policyValue L q x T b) hb'))
    (iSup_le fun a => iSup_le (H a))
