-- Prove2me | solution 1 for NullConeGravity.finite_window_hilbert_schmidt_approximation
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T23:00:56.277767+00:00
-- url     : https://prove2.me/submissions/a4c8bb20-176e-473c-a2d8-d368c5b53575

import Theorems.hex_aa.hex_be.Thm_NullConeGravity_product_state_null_defect
import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter
open scoped Topology

theorem solution {ι κ H D : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : Filter D) (q : κ × ι → H) (hq : Orthonormal ℂ q)
    (x : H) (N : κ × ι → ℂ) (M : D → κ × ι → ℂ)
    (mixed : ∀ p, inner ℂ (q p) x = N p)
    (reflectedNorm : ‖x‖ ^ 2 = ∑' p, ‖N p‖ ^ 2)
    (entry : ∀ p, Tendsto (fun a => M a p) f (𝓝 (N p))) :
    let cut := fun (S : Finset κ) (T : Finset ι) (w : κ × ι → ℂ) =>
      ∑ p ∈ S.product T, w p • q p
    Tendsto (fun u : Finset κ × Finset ι => cut u.1 u.2 N) atTop (𝓝 x) ∧
      (∀ (S : Finset κ) (T : Finset ι) (a : D),
        ‖cut S T (M a) - cut S T N‖ ^ 2 =
          ∑ p ∈ S.product T, ‖M a p - N p‖ ^ 2) ∧
      (∀ (S : Finset κ) (T : Finset ι),
        Tendsto (fun a => ‖cut S T (M a) - cut S T N‖ ^ 2) f (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (S : Finset κ) (T : Finset ι),
        ∀ᶠ a in f, ‖cut S T (M a) - x‖ < ε) := by
  classical
  intro cut
  have series : HasSum (fun p => N p • q p) x :=
    (NullConeGravity.product_state_null_defect q hq x N mixed).2.2.2.mpr reflectedNorm
  have cofinal : Tendsto (fun u : Finset κ × Finset ι => u.1.product u.2) atTop atTop := by
    refine tendsto_atTop.2 fun s => eventually_atTop.2 ?_
    refine ⟨(s.image Prod.fst, s.image Prod.snd), ?_⟩
    intro u hu p hp
    exact Finset.mem_product.mpr
      ⟨hu.1 (Finset.mem_image_of_mem _ hp), hu.2 (Finset.mem_image_of_mem _ hp)⟩
  have finiteSums :
      Tendsto (fun s : Finset (κ × ι) => ∑ p ∈ s, N p • q p) atTop (𝓝 x) := series
  have cutoff : Tendsto (fun u : Finset κ × Finset ι => cut u.1 u.2 N) atTop (𝓝 x) :=
    finiteSums.comp cofinal
  have error (S : Finset κ) (T : Finset ι) (a : D) :
      ‖cut S T (M a) - cut S T N‖ ^ 2 =
        ∑ p ∈ S.product T, ‖M a p - N p‖ ^ 2 := by
    change ‖(∑ p ∈ S.product T, M a p • q p) - (∑ p ∈ S.product T, N p • q p)‖ ^ 2 = _
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul]
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      hq.orthogonalFamily.norm_sum (fun p => M a p - N p) (S.product T)
  have window (S : Finset κ) (T : Finset ι) :
      Tendsto (fun a => cut S T (M a)) f (𝓝 (cut S T N)) := by
    exact tendsto_finsetSum _ (fun p _ => (entry p).smul tendsto_const_nhds)
  refine ⟨cutoff, error, ?_, ?_⟩
  · intro S T
    simpa using ((window S T).sub (tendsto_const_nhds (x := cut S T N))).norm.pow 2
  · intro ε hε
    have windowNear := cutoff.eventually (Metric.ball_mem_nhds x (half_pos hε))
    obtain ⟨u, hu⟩ := windowNear.exists
    refine ⟨u.1, u.2, ?_⟩
    have readingNear := (window u.1 u.2).eventually
      (Metric.ball_mem_nhds (cut u.1 u.2 N) (half_pos hε))
    filter_upwards [readingNear] with a ha
    calc
      ‖cut u.1 u.2 (M a) - x‖ = dist (cut u.1 u.2 (M a)) x := (dist_eq_norm _ _).symm
      _ ≤ dist (cut u.1 u.2 (M a)) (cut u.1 u.2 N) + dist (cut u.1 u.2 N) x :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hu)
      _ = ε := add_halves ε
