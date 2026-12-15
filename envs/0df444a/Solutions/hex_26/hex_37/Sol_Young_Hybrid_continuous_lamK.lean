-- Prove2me | solution 1 for Young.Hybrid.continuous_lamK
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:34.391357+00:00
-- url     : https://prove2.me/submissions/72da6f25-bab7-4b19-a5fd-0980bdb046fc

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_76.hex_c8.Thm_Young_Hybrid_continuous_lamTheta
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



section fam

variable {Qs : Finset ℕ} {k : ℕ}



















end fam











variable {k : ℕ}































variable {Qs : Finset ℕ} {T N D : ℝ} {Λ : Kern k}





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid

theorem solution (Θ : ThetaSel) (k : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (x : ℕ × ℕ) : Continuous fun t ↦ lamK Θ k q χ θ t x :=
  continuous_lamTheta Θ χ θ x
