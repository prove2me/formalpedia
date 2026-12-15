-- Prove2me | solution 1 for Young.Hybrid.sum_theta_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:58.438423+00:00
-- url     : https://prove2.me/submissions/46ecd656-c255-41d2-87e2-66e4c97783a3

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# From primitive `θ` to all `θ`

Young's Section 5 proves Theorems 1.5 and 1.6 for the norm `Δ_prim` (his (5.7)), where `θ` runs
over the primitive characters mod `k` only. Every `θ` mod `k` is induced by a unique primitive
`θ*` mod some `j ∣ k`, and `λ_{χθ,t}(a, b) = λ_{χθ*,t}(a, b)` when `(ab, k) = 1` and `0` otherwise.
Hence (`youngBound_all_of_prim`)

`Δ(Q, k, T, N) ≤ ∑_{j ∣ k} Δ_prim(Q, j, T, N)`,

and with the divisor bound every bound `H1(e)`, `H2(e)` for `Δ_prim` transfers to `Δ`
(`h1_all_of_prim`, `h2_all_of_prim`). So Theorems 1.5 and 1.6 for `Δ_prim` give Theorem 1.1
(`theorem11_of_prim`).
-/

open Finset MeasureTheory Real

namespace Young.Hybrid



















/-! ### Transferring `H1` and `H2` -/









end Young.Hybrid



open Finset MeasureTheory Real
open Young
open Young.Hybrid

open scoped Classical in
/-- Every `θ` mod `k` is a lift of a primitive character mod a divisor of `k`. -/
theorem solution {k : ℕ} (hk : k ≠ 0) (G : DirichletCharacter ℂ k → ℝ) (hG : ∀ θ, 0 ≤ G θ) :
    ∑ θ, G θ ≤ ∑ j ∈ k.divisors, ∑ ψ : DirichletCharacter ℂ j with ψ.IsPrimitive,
      G (liftChar k ⟨j, ψ⟩) := by
  classical
  rw [← sum_sigma (f := fun x ↦ G (liftChar k x))]
  set S := k.divisors.sigma fun j ↦
    (univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive) with hS
  have hmaps : ∀ x ∈ S, liftChar k x ∈ (univ : Finset (DirichletCharacter ℂ k)) :=
    fun _ _ ↦ mem_univ _
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun θ _ ↦ ?_
  have hmem : (⟨θ.conductor, θ.primitiveCharacter⟩ : Σ j, DirichletCharacter ℂ j) ∈
      S.filter (fun x ↦ liftChar k x = θ) := by
    rw [mem_filter, hS, mem_sigma, Nat.mem_divisors, mem_filter]
    refine ⟨⟨⟨θ.conductor_dvd_level, hk⟩, mem_univ _, θ.primitiveCharacter_isPrimitive⟩, ?_⟩
    simp only [liftChar, dif_pos θ.conductor_dvd_level]
    exact θ.changeLevel_primitiveCharacter
  calc G θ = G (liftChar k ⟨_, θ.primitiveCharacter⟩) := by rw [(mem_filter.1 hmem).2]
    _ ≤ ∑ x ∈ S.filter (fun x ↦ liftChar k x = θ), G (liftChar k x) :=
        single_le_sum (f := fun x ↦ G (liftChar k x)) (fun x _ ↦ hG _) hmem
