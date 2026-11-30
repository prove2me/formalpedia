-- Prove2me | solution 1 for GlobalTheory.exists_eq_unit_mul_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:37:58.032605+00:00
-- url     : https://prove2.me/submissions/9992a19d-8b52-44b7-acb5-b4e1527d3236

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Theorems.hex_03.hex_00.Thm_GlobalTheory_update_mem_polydisc
import Theorems.hex_c3.hex_4e.Thm_GlobalTheory_exists_eq_coord_pow_mul
import Theorems.hex_88.hex_f3.Thm_GlobalTheory_ne_zero_on_hyperplane_of_eventually_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℝ}
namespace GlobalTheory
theorem _root_.solution (S : Finset ι) {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (univ.pi fun j => ball 0 (r j)))
    (h0 : ∀ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), (∀ j ∈ S, z j ≠ 0) → f z ≠ 0) :
    ∃ (u : (ι → ℂ) → ℂ) (m : ι → ℕ), DifferentiableOn ℂ u (univ.pi fun j => ball 0 (r j)) ∧
      ∀ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), u z ≠ 0 ∧ f z = u z * ∏ i ∈ S, z i ^ m i := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, 0, hf, fun z hz => ⟨h0 z hz (by simp), by simp⟩⟩
  | insert i S hi ih =>
    rcases (univ.pi fun j => ball (0 : ℂ) (r j)).eq_empty_or_nonempty with he | ⟨b, hb⟩
    · exact ⟨f, 0, hf, by simp [he]⟩
    have hr : ∀ j, 0 < r j := fun j => pos_of_mem_ball (hb j trivial)
    have hup : ∀ z : ι → ℂ, (∀ j ∈ S, z j ≠ 0) → ∀ t : ℂ, t ≠ 0 →
        ∀ j ∈ insert i S, update z i t j ≠ 0 := by
      intro z hz t ht j hj
      rcases eq_or_ne j i with rfl | hji
      · simpa using ht
      · simpa [hji] using hz j ((Finset.mem_insert.1 hj).resolve_left hji)
    have ha : (fun j => ((r j / 2 : ℝ) : ℂ)) ∈ univ.pi fun j => ball (0 : ℂ) (r j) := by
      intro j _
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos (hr j)).le]
      exact half_lt_self (hr j)
    obtain ⟨k, g, hg, hfg, hg1⟩ := exists_eq_coord_pow_mul hf i ha fun t ht ht0 =>
      h0 _ (update_mem_polydisc ha ht)
        (hup _ (fun j _ => Complex.ofReal_ne_zero.2 (half_pos (hr j)).ne') t ht0)
    have hg0 : ∀ z ∈ univ.pi fun j => ball (0 : ℂ) (r j), (∀ j ∈ S, z j ≠ 0) →
        ∀ t ∈ ball (0 : ℂ) (r i), t ≠ 0 → g (update z i t) ≠ 0 := by
      intro z hz hz' t ht ht0
      have := h0 _ (update_mem_polydisc hz ht) (hup z hz' t ht0)
      rw [hfg _ (update_mem_polydisc hz ht)] at this
      exact right_ne_zero_of_mul this
    obtain ⟨u, m, hu, hu'⟩ := ih hg fun z hz hz' => by
      rw [← update_eq_self i z]
      rcases eq_or_ne (z i) 0 with hzi | hzi
      · rw [hzi]
        refine ne_zero_on_hyperplane_of_eventually_ne_zero hg i hg1 hz ?_
        have h2 : ∀ᶠ y in 𝓝 z, ∀ j ∈ S, y j ≠ 0 := (Filter.eventually_all_finset S).2 fun j hj =>
          (continuous_apply j).continuousAt.eventually_ne (hz' j hj)
        filter_upwards [h2, (isOpen_set_pi finite_univ fun _ _ => isOpen_ball).mem_nhds hz]
          with y hy1 hy2 using hg0 y hy2 hy1
      · exact hg0 z hz hz' _ (hz i trivial) hzi
    refine ⟨u, update m i k, hu, fun z hz => ⟨(hu' z hz).1, ?_⟩⟩
    rw [hfg z hz, (hu' z hz).2, Finset.prod_insert hi, update_self, mul_left_comm]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
end GlobalTheory
