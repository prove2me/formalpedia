-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GMon.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:53.959737+00:00
-- url     : https://prove2.me/submissions/c2f41d36-8cf2-48e8-9369-eaf2e05eb2d0

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Theorems.hex_12.hex_80.Thm_PositivityTheory_UnitarySelfGeneration_GMon_update_mem
import Theorems.hex_89.hex_8b.Thm_PositivityTheory_UnitarySelfGeneration_GMon_analyticAt_update_right
import Theorems.hex_ad.hex_11.Thm_PositivityTheory_UnitarySelfGeneration_GMon_divide
import Theorems.hex_88.hex_6d.Thm_PositivityTheory_UnitarySelfGeneration_GMon_spread

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}
namespace PositivityTheory.UnitarySelfGeneration.GMon
theorem _root_.solution {F : (Fin e → ℂ) → ℂ} {r : ℝ} (hr : 0 < r) (S : Finset (Fin e)) (i : Fin e)
    (hF : AnalyticOnNhd ℂ F (ball 0 r))
    (hne : ∀ z ∈ ball (0 : Fin e → ℂ) r, z i ≠ 0 → (∀ j ∈ S, j ≠ i → z j ≠ 0) → F z ≠ 0) :
    ∃ (k : ℕ) (G : (Fin e → ℂ) → ℂ), AnalyticOnNhd ℂ G (ball 0 r) ∧
      (∀ z ∈ ball (0 : Fin e → ℂ) r, (∀ j ∈ S, j ≠ i → z j ≠ 0) → G z ≠ 0) ∧
      ∀ z ∈ ball (0 : Fin e → ℂ) r, F z = z i ^ k * G z := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ k : ℕ, ∃ G : (Fin e → ℂ) → ℂ, AnalyticOnNhd ℂ G (ball 0 r) ∧
      ∀ z ∈ ball (0 : Fin e → ℂ) r, F z = z i ^ k * G z := by
    intro k
    induction k with
    | zero => exact ⟨F, hF, fun z _ => by simp⟩
    | succ k ih =>
      obtain ⟨G, hG, hFG⟩ := ih
      have h1 : ∃ b ∈ ball (0 : Fin e → ℂ) r, (∀ j ∈ S, j ≠ i → b j ≠ 0) ∧ G b = 0 := by
        by_contra h
        push Not at h
        obtain ⟨z, hz, hz'⟩ := hcon k G hG h
        exact hz' (hFG z hz)
      obtain ⟨b, hb, hbS, hb0⟩ := h1
      have h2 := spread S i hG (fun z hz hzi hzS hG0 => hne z hz hzi hzS (by rw [hFG z hz, hG0, mul_zero]))
        hb hbS hb0
      obtain ⟨G', hG', hE⟩ := divide i hG h2
      exact ⟨G', hG', fun z hz => by rw [hFG z hz, hE z hz]; ring⟩
  set b : Fin e → ℂ := fun _ => ((r / 2 : ℝ) : ℂ) with hbdef
  have hb : b ∈ ball (0 : Fin e → ℂ) r := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    intro j
    simp only [hbdef, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
  have hm : ∀ᶠ t in 𝓝 (0 : ℂ), Function.update b i t ∈ ball (0 : Fin e → ℂ) r := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with t ht using update_mem hb i (mem_ball_zero_iff.mp ht)
  have hφ : AnalyticAt ℂ (fun t => F (Function.update b i t)) 0 :=
    AnalyticAt.comp (hF _ hm.self_of_nhds) (analyticAt_update_right i b 0)
  have htop : analyticOrderAt (fun t => F (Function.update b i t)) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun k => ?_
    obtain ⟨G, hG, hFG⟩ := hall k
    refine (natCast_le_analyticOrderAt hφ).mpr ⟨fun t => G (Function.update b i t),
      AnalyticAt.comp (hG _ hm.self_of_nhds) (analyticAt_update_right i b 0), ?_⟩
    filter_upwards [hm] with t ht
    rw [hFG _ ht]
    simp
  rw [analyticOrderAt_eq_top] at htop
  have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), False := by
    filter_upwards [nhdsWithin_le_nhds htop, nhdsWithin_le_nhds hm, self_mem_nhdsWithin] with t h1 h2 h3
    refine hne _ h2 (by simpa using h3) (fun j _ hji => ?_) h1
    rw [Function.update_of_ne hji]
    simp only [hbdef]
    exact_mod_cast (half_pos hr).ne'
  obtain ⟨_, h⟩ := h3.exists
  exact h
end PositivityTheory.UnitarySelfGeneration.GMon
