-- Prove2me | solution 1 for P2M_GlobalTheory_Bergman_finite_and_finrank_le__87fdc9f85408
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:15:07.419624+00:00
-- url     : https://prove2.me/submissions/f40add9f-c9c2-485a-87d2-3d51efac3896

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
import Theorems.hex_b4.hex_fe.Thm_P2M_GlobalTheory_Bergman_finrank_le_of_finite__57cc8b044614

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.Bergman
theorem _root_.solution [IsFiniteMeasure μ]
    [∀ x, FiniteDimensional ℂ (E x)] {r : ℕ} (hr : ∀ x, finrank ℂ (E x) ≤ r)
    (l : ∀ x, V →ₗ[ℂ] E x) (hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ)
    (hnorm : ∀ f, ‖f‖ ^ 2 = ∫ x, ‖l x f‖ ^ 2 ∂μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f x, ‖l x f‖ ^ 2 ≤ C * ‖f‖ ^ 2) :
    FiniteDimensional ℂ V ∧ (finrank ℂ V : ℝ) ≤ r * C * μ.real Set.univ := by
  have hfin : FiniteDimensional ℂ V := by
    have hrank : Module.rank ℂ V ≤ (⌊r * C * μ.real Set.univ⌋₊ : ℕ) := by
      refine rank_le fun s hs => ?_
      let W : Submodule ℂ V := Submodule.span ℂ (s : Set V)
      have hW : finrank ℂ W = s.card := finrank_span_finset_eq_card hs
      have := finrank_le_of_finite' (μ := μ) (V := W) hr (fun x => (l x).comp W.subtype)
        (fun f => hint f) (fun f => hnorm f) hC (fun f x => h f x)
      rw [hW] at this
      exact Nat.le_floor this
    exact Module.rank_lt_aleph0_iff.1 (hrank.trans_lt (Cardinal.nat_lt_aleph0 _))
  exact ⟨hfin, finrank_le_of_finite' hr l hint hnorm hC h⟩
end GlobalTheory.Bergman
