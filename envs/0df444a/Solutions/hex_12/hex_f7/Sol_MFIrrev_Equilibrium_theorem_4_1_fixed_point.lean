-- Prove2me | solution 1 for MFIrrev.Equilibrium.theorem_4_1_fixed_point
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:08:41.731186+00:00
-- url     : https://prove2.me/submissions/5d8bc2ce-0426-4583-ba83-e98734ddd89e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_c8.hex_32.Thm_MFIrrev_Equilibrium_thresholds_lower_bound
import Theorems.hex_00.hex_28.Thm_MFIrrev_Equilibrium_thresholds_continuous
import Theorems.hex_4d.hex_5c.Thm_MFIrrev_Equilibrium_stationary_mean_map
import Theorems.hex_66.hex_ce.Thm_MFIrrev_Equilibrium_theorem_4_1_step_1
import Theorems.hex_f0.hex_09.Thm_MFIrrev_Equilibrium_fixed_point_rectangle

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevF

open MFIrrev.Equilibrium

theorem main (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) ∧ ∃ a : Fin 2 → ℝ, (∀ j, 0 < a j) ∧
      (∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) ∧
      ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧ ∀ j : Fin 2,
        Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ∧
        Q j = (piStat m j)⁻¹ * ∫ z, (if z.2 = j then z.1 else 0) ∂μ := by
  classical
  obtain ⟨aLow, haLow, hthr⟩ := thresholds_lower_bound m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21
    hpin P S hS
  -- the threshold map
  set A : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Q =>
    if h : ∀ j, 0 < Q j then Classical.choose (hthr Q h) else aLow with hAdef
  have hA_spec : ∀ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) → (∀ j, aLow j ≤ A Q j) ∧
      ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ A Q j < y) := by
    intro Q hQ
    simp only [hAdef, dif_pos hQ]
    exact Classical.choose_spec (hthr Q hQ)
  have hA_pos : ∀ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) → ∀ j, 0 < A Q j :=
    fun Q hQ j => (haLow j).trans_le ((hA_spec Q hQ).1 j)
  have hA_anti : ∀ Q Q' : Fin 2 → ℝ, (∀ j, 0 < Q j) → (∀ j, Q j ≤ Q' j) → ∀ j, A Q' j ≤ A Q j := by
    intro Q Q' hQ hQQ'
    have hQ' : ∀ j, 0 < Q' j := fun j => (hQ j).trans_le (hQQ' j)
    exact (theorem_4_1_step_1 m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q Q' hQ hQQ').2
      (A Q) (A Q') (fun j => (hA_pos Q hQ j).le) (fun j => (hA_pos Q' hQ' j).le)
      (hA_spec Q hQ).2 (hA_spec Q' hQ').2
  have hA_cont : ContinuousOn A {Q | ∀ j, 0 < Q j} :=
    thresholds_continuous m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 hpin P S hS A
      (fun Q hQ => ⟨fun j => (hA_pos Q hQ j).le, (hA_spec Q hQ).2⟩)
  obtain ⟨Mf, hMcont, hMmono, hMpos, hMlaw⟩ := stationary_mean_map m hδ hσ hp hρ hc hκ hφ hζ hα0
    hα1 hφρδ hA21 hpin P S hS hθ x hx i
  -- stationary weights
  have hπ : ∀ j, 0 < piStat m j := by
    intro j
    have h0 := (hp 0).1
    have h1 := (hp 1).1
    fin_cases j
    · simp [piStat, twoStatePi]; positivity
    · simp [piStat, twoStatePi]; positivity
  -- the map R and the box
  set R : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Q j => Mf (A Q) j / piStat m j with hR
  set L : Fin 2 → ℝ := fun j => Mf aLow j / piStat m j with hL
  have hLpos : ∀ j, 0 < L j := fun j => div_pos (hMpos aLow haLow j) (hπ j)
  set U : Fin 2 → ℝ := R L with hU
  have hRle : ∀ a a' : Fin 2 → ℝ, (∀ j, 0 < a j) → (∀ j, a j ≤ a' j) → ∀ j,
      Mf a j / piStat m j ≤ Mf a' j / piStat m j :=
    fun a a' ha haa' j => div_le_div_of_nonneg_right (hMmono a a' ha haa' j) (hπ j).le
  have hLU : ∀ j, L j ≤ U j := fun j => hRle aLow (A L) haLow (hA_spec L hLpos).1 j
  have hbox_pos : ∀ Q ∈ Icc L U, ∀ j, 0 < Q j := fun Q hQ j => (hLpos j).trans_le (hQ.1 j)
  have hmaps : ∀ Q ∈ Icc L U, R Q ∈ Icc L U := by
    intro Q hQ
    have hQp := hbox_pos Q hQ
    refine ⟨fun j => hRle aLow (A Q) haLow (hA_spec Q hQp).1 j, fun j => ?_⟩
    exact hRle (A Q) (A L) (hA_pos Q hQp) (hA_anti L Q hLpos (fun k => hQ.1 k)) j
  have hanti : ∀ Q Q', Q ∈ Icc L U → Q' ∈ Icc L U → Q ≤ Q' → R Q' ≤ R Q := by
    intro Q Q' hQ hQ' hle j
    exact hRle (A Q') (A Q) (hA_pos Q' (hbox_pos Q' hQ')) (hA_anti Q Q' (hbox_pos Q hQ) hle) j
  have hcont : ContinuousOn R (Icc L U) := by
    have h1 : ContinuousOn A (Icc L U) := hA_cont.mono (fun Q hQ => hbox_pos Q hQ)
    have h2 : ContinuousOn Mf (A '' Icc L U) :=
      hMcont.mono (by rintro _ ⟨Q, hQ, rfl⟩; exact hA_pos Q (hbox_pos Q hQ))
    have h3 : ContinuousOn (fun Q => Mf (A Q)) (Icc L U) := h2.comp h1 (mapsTo_image _ _)
    apply continuousOn_pi.2
    intro j
    exact ((continuous_apply j).comp_continuousOn h3).div_const _
  obtain ⟨Qs, hQs, hfix⟩ := fixed_point_rectangle L U hLU R hcont hmaps hanti
  have hQsp := hbox_pos Qs hQs
  obtain ⟨μ, hμ, hμj⟩ := hMlaw (A Qs) (hA_pos Qs hQsp)
  refine ⟨Qs, hQsp, A Qs, hA_pos Qs hQsp, (hA_spec Qs hQsp).2, μ, hμ, fun j => ⟨(hμj j).1, ?_⟩⟩
  rw [(hμj j).2]
  have := congrFun hfix j
  simp only [hR] at this
  rw [← this, div_eq_inv_mul]

end MFIrrevF

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) ∧ ∃ a : Fin 2 → ℝ, (∀ j, 0 < a j) ∧
      (∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) ∧
      ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧ ∀ j : Fin 2,
        Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ∧
        Q j = (piStat m j)⁻¹ * ∫ z, (if z.2 = j then z.1 else 0) ∂μ :=
  MFIrrevF.main m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 hθ hpin P S hS x hx i
