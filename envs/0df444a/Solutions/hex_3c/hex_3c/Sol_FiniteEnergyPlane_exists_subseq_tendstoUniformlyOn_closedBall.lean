-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendstoUniformlyOn_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T20:12:21.894865+00:00
-- url     : https://prove2.me/submissions/5038c7a7-0596-4cd1-ab94-745b0f5eb1dd

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_a8.hex_64.Thm_FiniteEnergyPlane_morrey_closedBall
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli



/-! `exists_subseq_tendstoUniformlyOn_closedBall`: uniform Hölder and sup bounds plus
Arzelà–Ascoli on the compact disk. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real BoundedContinuousFunction

theorem rk2_main (p : ℝ) (hp : 2 < p) (u : ℕ → ℂ → ℂ)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) (closedBall 0 1)) (B : ℝ≥0)
    (hB : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ B)
    (hD : ∀ n, eLpNorm (fun z => fderiv ℝ (u n) z) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℂ → ℂ,
      TendstoUniformlyOn (fun i => u (ψ i)) v atTop (closedBall 0 1) := by
  classical
  obtain ⟨C, hC⟩ := morrey_closedBall p hp
  set L : ℝ := (C : ℝ) * (2 * B) with hL
  have hL0 : 0 ≤ L := by positivity
  set α : ℝ := 1 - 2 / p with hα
  have hαpos : 0 < α := by
    rw [hα, sub_pos, div_lt_one (by linarith)]; linarith
  have hsum : ∀ n, (C : ℝ≥0∞) * (eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
      eLpNorm (fun z => fderiv ℝ (u n) z) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) ≤
      ENNReal.ofReal L := by
    intro n
    rw [hL, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    refine mul_le_mul' le_rfl ((add_le_add (hB n) (hD n)).trans_eq ?_)
    rw [← ENNReal.coe_add, two_mul, ← NNReal.coe_add, ENNReal.ofReal_coe_nnreal]
  have hHol : ∀ n, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      dist (u n x) (u n y) ≤ L * dist x y ^ α := by
    intro n x hx y hy
    have h := ((hC (u n) (hu n) x hx y hy).1).trans
      (mul_le_mul' (hsum n) le_rfl)
    rw [← ENNReal.ofReal_mul hL0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rwa [dist_eq_norm]
  have hSup : ∀ n, ∀ x ∈ closedBall (0 : ℂ) 1, ‖u n x‖ ≤ L := by
    intro n x hx
    have h := ((hC (u n) (hu n) x hx x hx).2).trans (hsum n)
    rwa [ENNReal.ofReal_le_ofReal_iff hL0] at h
  haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let g : ℕ → (↥(closedBall (0 : ℂ) 1)) →ᵇ ℂ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : ↥(closedBall (0 : ℂ) 1) => u n x, (hu n).continuousOn.restrict⟩
  have hg : ∀ n x, g n x = u n x := fun _ _ => rfl
  have heq : Equicontinuous (fun f : Set.range g => ⇑(f : (↥(closedBall (0 : ℂ) 1)) →ᵇ ℂ)) := by
    intro x
    have hb : Tendsto (fun y : ↥(closedBall (0 : ℂ) 1) => L * dist y x ^ α) (𝓝 x) (𝓝 0) := by
      have h0 : Tendsto (fun y : ↥(closedBall (0 : ℂ) 1) => dist y x) (𝓝 x) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 x)).dist (tendsto_const_nhds (x := x)))
      have := (((Real.continuous_rpow_const hαpos.le).tendsto 0).comp h0).const_mul L
      simpa [Function.comp, Real.zero_rpow hαpos.ne'] using this
    refine Metric.equicontinuousAt_of_continuity_modulus _ hb _
      (Eventually.of_forall fun y f => ?_)
    obtain ⟨_, n, rfl⟩ := f
    show dist (g n x) (g n y) ≤ L * dist y x ^ α
    rw [hg, hg, dist_comm y x, Subtype.dist_eq]
    exact hHol n x x.2 y y.2
  have hK := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) L)
    (isCompact_closedBall 0 L) (Set.range g)
    (by
      rintro f x ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff, hg]
      exact hSup n x x.2)
    heq
  obtain ⟨G, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := g)
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨ψ, hψ, fun x => if h : x ∈ closedBall (0 : ℂ) 1 then G ⟨x, h⟩ else 0, ?_⟩
  have hU := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).1 hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.1 hU) ε hε] with i hi x hx
  have := hi ⟨x, hx⟩
  simp only [dif_pos hx]
  simpa [Function.comp, hg] using this

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (p : ℝ) (hp : 2 < p) (u : ℕ → ℂ → ℂ)
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) (closedBall 0 1)) (B : ℝ≥0)
    (hB : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ B)
    (hD : ∀ n, eLpNorm (fun z => fderiv ℝ (u n) z) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℂ → ℂ,
      TendstoUniformlyOn (fun i => u (ψ i)) v atTop (closedBall 0 1) :=
  rk2_main p hp u hu B hB hD
