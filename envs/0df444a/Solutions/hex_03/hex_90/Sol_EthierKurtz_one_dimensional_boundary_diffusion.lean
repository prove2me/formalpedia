-- Prove2me | solution 1 for EthierKurtz.one_dimensional_boundary_diffusion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:30:32.161166+00:00
-- url     : https://prove2.me/submissions/bb276acf-7a82-4c2e-aa6d-779a5be9468e

import Definitions.hex_1d.hex_cf.Def_EthierKurtz_IsStronglyContinuousContractionSemigroup
import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph
import Theorems.hex_60.hex_ce.Thm_EthierKurtz_feller_generation_of_positive_maximum
import Theorems.hex_5e.hex_75.Thm_EthierKurtz_boundaryDiffusionGraph_linear
import Theorems.hex_f0.hex_f4.Thm_EthierKurtz_boundaryDiffusionGraph_isClosed
import Theorems.hex_8c.hex_9a.Thm_EthierKurtz_boundaryDiffusionGraph_positive_maximum
import Theorems.hex_09.hex_e5.Thm_EthierKurtz_boundaryDiffusionGraph_dense_domain
import Theorems.hex_72.hex_4d.Thm_EthierKurtz_boundaryDiffusionGraph_dense_range

open Filter MeasureTheory
open scoped Topology ENNReal

theorem solution
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ)
    (hq : ∀ i : Fin 2,
      let e := if i = 0 then r₀ else r₁
      let uv := EthierKurtz.diffusionBoundaryTests a b r e
      uv.1 < ∞ → uv.2 < ∞ → q i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ T : ℝ → C(Set.Icc r₀ r₁, ℝ) →L[ℝ] C(Set.Icc r₀ r₁, ℝ),
      EthierKurtz.IsStronglyContinuousContractionSemigroup T ∧
      (∀ t : ℝ, 0 ≤ t → ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T t f x) ∧
      (∀ t : ℝ, 0 ≤ t → T t 1 = 1) ∧
      (∀ f g, Tendsto (fun t : ℝ => t⁻¹ • (T t f - f))
        (𝓝[>] (0 : ℝ)) (𝓝 g) ↔ (f, g) ∈ EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q) := by
  obtain ⟨h0, hadd, hsmul, hone⟩ := EthierKurtz.boundaryDiffusionGraph_linear r₀ r₁ a b r q
  let G : Submodule ℝ (C(Set.Icc r₀ r₁, ℝ) × C(Set.Icc r₀ r₁, ℝ)) :=
    { carrier := EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q
      add_mem' := fun hx hy => hadd _ _ hx hy
      zero_mem' := h0
      smul_mem' := fun c x hx => hsmul c x hx }
  have hG : (G : Set (C(Set.Icc r₀ r₁, ℝ) × C(Set.Icc r₀ r₁, ℝ))) =
      EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q := rfl
  have hcl : closure (G : Set (C(Set.Icc r₀ r₁, ℝ) × C(Set.Icc r₀ r₁, ℝ))) =
      EthierKurtz.boundaryDiffusionGraph r₀ r₁ a b r q := by
    rw [hG]
    exact (EthierKurtz.boundaryDiffusionGraph_isClosed r₀ r₁ hends a b r hr ha hb hpos q).closure_eq
  have := EthierKurtz.feller_generation_of_positive_maximum (X := Set.Icc r₀ r₁) G
    (by
      exact EthierKurtz.boundaryDiffusionGraph_positive_maximum r₀ r₁ hends a b r hr ha hb hpos q hq)
    (by
      rw [hG]
      exact EthierKurtz.boundaryDiffusionGraph_dense_domain r₀ r₁ hends a b r hr ha hb hpos q)
    ⟨1, one_pos, by
      rw [hG]
      simpa using EthierKurtz.boundaryDiffusionGraph_dense_range r₀ r₁ hends a b r hr ha hb hpos q hq⟩
    (by rw [hcl]; exact hone)
  rw [hcl] at this
  exact this
