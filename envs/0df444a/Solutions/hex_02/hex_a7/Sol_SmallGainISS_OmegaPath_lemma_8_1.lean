-- Prove2me | solution 1 for SmallGainISS.OmegaPath.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:55:45.08576+00:00
-- url     : https://prove2.me/submissions/9f2e2d60-f539-4fb3-bad4-af467cbdd68b

import Definitions.hex_50.hex_c4.Def_SmallGainISS_OmegaPath_GainOperator
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed


open scoped NNReal
open Filter Topology
namespace SmallGainISS.OmegaPath

/-- Lemma 8.1 (p. 21). If `Γ_μ` satisfies (SGC) and `s ∈ Ω(Γ_μ)`, then `Γ_μᵏ(s) → 0`. -/
theorem _root_.solution {n : ℕ} (Γ : SmallGainISS.Lyapunov.GainMatrix n) (μ : Fin n → (Fin n → ℝ≥0) → ℝ≥0)
    (hΓ : ∀ i j, SmallGainISS.Lyapunov.IsKOrZero (Γ i j)) (hdiag : SmallGainISS.Lyapunov.ZeroDiagonal Γ) (hμ : ∀ i, SmallGainISS.Lyapunov.IsMAF (μ i))
    (hcomp : Compatible Γ μ) (hsgc : SGC (gainOp Γ μ))
    (s : Fin n → ℝ≥0) (hs : s ∈ SmallGainISS.Lyapunov.Omega (gainOp Γ μ)) :
    Tendsto (fun k : ℕ => (gainOp Γ μ)^[k] s) atTop (𝓝 0) := by
  classical
  let T := gainOp Γ μ
  have hμm (i : Fin n) : Monotone (μ i) := by
    intro x y hxy
    let F (r : ℝ≥0) := μ i (fun j => y j + r)
    have hFc : Continuous F := (hμ i).1.comp (continuous_pi fun j => continuous_const.add continuous_id)
    have he : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), μ i x ≤ F r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hs : SmallGainISS.Lyapunov.SLt x (fun j => y j + r) :=
        fun j => (hxy j).trans_lt (lt_add_of_pos_right _ hr)
      exact ((hμ i).2.2.1 _ _ hs).le
    have hlim : Tendsto F (𝓝[>] (0 : ℝ≥0)) (𝓝 (F 0)) := hFc.continuousWithinAt.tendsto
    simpa [F] using (ge_of_tendsto hlim he)
  have hΓm (i j : Fin n) : Monotone (Γ i j) := by
    rcases hΓ i j with hg | hz
    · exact hg.2.1.monotone
    · rw [hz]
      exact monotone_const
  have hΓc (i j : Fin n) : Continuous (Γ i j) := by
    rcases hΓ i j with hg | hz
    · exact hg.1
    · rw [hz]
      exact continuous_const
  have hTm : Monotone T := fun x y hxy i => hμm i (fun j => hΓm i j (hxy j))
  have hTc : Continuous T :=
    continuous_pi (fun i => (hμ i).1.comp (continuous_pi (fun j => (hΓc i j).comp (continuous_apply j))))
  have hstart : T s ≤ s := fun i => (hs i).le
  let V (k : ℕ) := (T^[k]) s
  have hanti : Antitone V := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [V,Function.iterate_succ_apply]
    exact (hTm.iterate k) hstart
  let p : Fin n → ℝ≥0 := fun i => ⨅ k, V k i
  have hV : Tendsto V atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_atTop_ciInf (fun a b hab => hanti hab i) (OrderBot.bddBelow _)
  have h₁ : Tendsto (fun k => T (V k)) atTop (𝓝 (T p)) := hTc.continuousAt.tendsto.comp hV
  have h₂ : Tendsto (fun k => T (V k)) atTop (𝓝 p) := by
    convert hV.comp (tendsto_add_atTop_nat 1) using 1
    funext k
    simp only [Function.comp_apply,V,Function.iterate_succ_apply']
  have hFix : T p = p := tendsto_nhds_unique h₁ h₂
  have hp : p = 0 := by
    by_contra hne
    exact hsgc p hne (by change p ≤ T p; rw [hFix])
  simpa only [hp] using hV


end SmallGainISS.OmegaPath
