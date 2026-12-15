-- Prove2me | Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
-- name    : Young_Hybrid_Duality
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:28:03.737513+00:00
-- url     : https://prove2.me/theorems/36b3bf10-613c-5bb0-a564-2d2dccbedfd8
-- title:
--   Young hybrid large sieve: Duality definitions
-- statement:
--   Definitions for module `Duality` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.fam`: Sums over the family $q \in  moduli Q k$, $\chi $ primitive mod $q$, $\theta $ mod $k$.
--   - `Young.Hybrid.Kern`: A kernel $\Lambda _{q,\chi ,\theta }(t, x)$, e.g. $\lambda _{\chi \theta ,t}(x)$.
--   - `Young.Hybrid.Coef`: Coefficients $\beta _{q,\chi ,\theta }(t)$.
--   - `Young.Hybrid.lamK`: Young's kernel $\lambda _{\chi \theta ,t}(x)$.
--   - `Young.Hybrid.primalSum`: The sum $\sum _{(a,b)} \alpha _{a,b} \Lambda (t, (a,b))$.
--   - `Young.Hybrid.genSum`: The primal quadratic form for the moduli $Qs$ and the kernel $\Lambda $.
--   - `Young.Hybrid.GenBound`: The primal bound for the moduli $Qs$ and the kernel $\Lambda $.
--   - `Young.Hybrid.dualVec`: The dual vector $\sum _{q,\chi ,\theta } \int  \beta _{q,\chi ,\theta }(t) \Lambda _{q,\chi ,\theta }(t, x) dt$.
--   - `Young.Hybrid.betaNormSq`: $\sum _{q,\chi ,\theta } \int  |\beta _{q,\chi ,\theta }|^2$.
--   - `Young.Hybrid.DualBound`: The dual bound, for continuous $\beta $.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Duality for Young's quadratic form

`Δ(Q, k, T, N)` is also the norm of the dual form (Young's (1.4)):
`∑_{(a,b)} |∑_{q,χ,θ} ∫ β_{q,χ,θ}(t) λ_{χθ,t}(a,b) dt|² ≤ Δ ∑_{q,χ,θ} ∫ |β_{q,χ,θ}|²`.
We take `β` continuous in `t`, which is enough for both directions
(`dualBound_of_youngBound`, `youngBound_of_dualBound`).
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- Sums over the family `q ∈ moduli Q k`, `χ` primitive mod `q`, `θ` mod `k`. -/
noncomputable def fam {M : Type*} [AddCommMonoid M] (Qs : Finset ℕ) (k : ℕ)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → M) : M := by
  classical
  exact ∑ q ∈ Qs, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, f q χ θ

section fam

variable {Qs : Finset ℕ} {k : ℕ}



















end fam



/-- A kernel `Λ_{q,χ,θ}(t, x)`, e.g. `λ_{χθ,t}(x)`. -/
abbrev Kern (k : ℕ) := (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → ℕ × ℕ → ℂ

/-- Coefficients `β_{q,χ,θ}(t)`. -/
abbrev Coef (k : ℕ) := (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → ℂ

/-- Young's kernel `λ_{χθ,t}(x)`. -/
noncomputable def lamK (Θ : ThetaSel) (k : ℕ) : Kern k := fun _ χ θ t x ↦ lamΘ Θ χ θ t x



variable {k : ℕ}

/-- The sum `∑_{(a,b)} α_{a,b} Λ(t, (a,b))`. -/
noncomputable def primalSum (N : ℝ) (α : ℕ × ℕ → ℂ) (Λ : Kern k) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ) : ℂ :=
  ∑ x ∈ pairs N, α x * Λ q χ θ t x



/-- The primal quadratic form for the moduli `Qs` and the kernel `Λ`. -/
noncomputable def genSum (Qs : Finset ℕ) (k : ℕ) (T N : ℝ) (Λ : Kern k) (α : ℕ × ℕ → ℂ) : ℝ :=
  fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖primalSum N α Λ q χ θ t‖ ^ 2)

/-- The primal bound for the moduli `Qs` and the kernel `Λ`. -/
def GenBound (Qs : Finset ℕ) (k : ℕ) (T N : ℝ) (Λ : Kern k) (D : ℝ) : Prop :=
  ∀ α : ℕ × ℕ → ℂ, genSum Qs k T N Λ α ≤ D * ∑ x ∈ pairs N, ‖α x‖ ^ 2







/-- The dual vector `∑_{q,χ,θ} ∫ β_{q,χ,θ}(t) Λ_{q,χ,θ}(t, x) dt`. -/
noncomputable def dualVec (Qs : Finset ℕ) (k : ℕ) (T : ℝ) (Λ : Kern k) (β : Coef k)
    (x : ℕ × ℕ) : ℂ :=
  fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, β q χ θ t * Λ q χ θ t x)

/-- `∑_{q,χ,θ} ∫ |β_{q,χ,θ}|²`. -/
noncomputable def betaNormSq (Qs : Finset ℕ) (k : ℕ) (T : ℝ) (β : Coef k) : ℝ :=
  fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖β q χ θ t‖ ^ 2)



/-- The dual bound, for continuous `β`. -/
def DualBound (Qs : Finset ℕ) (k : ℕ) (T N : ℝ) (Λ : Kern k) (D : ℝ) : Prop :=
  ∀ β : Coef k, (∀ q χ θ, Continuous (β q χ θ)) →
    ∑ x ∈ pairs N, ‖dualVec Qs k T Λ β x‖ ^ 2 ≤ D * betaNormSq Qs k T β









variable {Qs : Finset ℕ} {T N D : ℝ} {Λ : Kern k}





end Young.Hybrid


