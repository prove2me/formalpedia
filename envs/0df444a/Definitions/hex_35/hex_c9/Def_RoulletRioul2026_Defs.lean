-- Prove2me | Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
-- name    : RoulletRioul2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T03:41:59.443322+00:00
-- url     : https://prove2.me/theorems/35c96dd8-1cac-5f79-80ca-f9e503fc1704
-- title:
--   Entropy, convolution, minimum output entropy f_G, Mrs. Gerber's lemma, the symmetric family P_s and elasticity
-- statement:
--   Distributions on a finite abelian group G are points of stdSimplex R G. ent P = sum_g -P(g) ln P(g) (nats; negMulLog 0 = 0). conv P Q (g) = sum_h P(h) Q(g - h), the law of X + Y. minOutEnt G x y = inf of H(X + Y) over independent X, Y with H(X) = x, H(Y) = y (equation (11)). MGLHolds G: for every y in [0, ln |G|], x -> minOutEnt G x y is convex on [0, ln |G|]. On Z_3 = ZMod 3: cosPert A theta (j) = A cos(2 pi j / 3 + theta) (equation (16)), unif3 = (1/3, 1/3, 1/3), symDist s = ((1 + 2s)/3, (1 - s)/3, (1 - s)/3) (equation (34)), phi3 s = H(symDist s) (equation (35)), phi3inv = invFunOn phi3 [0, 1], and elasticity phi theta = theta (-phi''(theta)) / (-phi'(theta)) (equation (6)).
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Sections II to IV

import Mathlib

/-!
# Definitions for Roullet and Rioul (2026), Mrs. Gerber's lemma on `ℤ₃`

A. Roullet and O. Rioul, "A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma",
arXiv:2612.21934 (2026).

Probability distributions on a finite abelian group `G` are points of Mathlib's `stdSimplex ℝ G`.
Shannon entropy is in nats, `H(P) = ∑ -P(g) ln P(g)`, using Mathlib's `Real.negMulLog`
(`negMulLog 0 = 0`). The law of `X + Y` for independent `X ∼ P`, `Y ∼ Q` is the circular
convolution `(P * Q)(g) = ∑_h P(h) Q(g - h)`. The cyclic group `ℤ₃` is `ZMod 3`, with
elements `0, 1, 2` read through `ZMod.val`.
-/

set_option autoImplicit false

noncomputable section

namespace RoulletRioul2026

open Real

/-- Shannon entropy in nats of a function `P : G → ℝ` (a distribution when `P ∈ stdSimplex`). -/
def ent {G : Type*} [Fintype G] (P : G → ℝ) : ℝ := ∑ g, negMulLog (P g)

/-- Circular convolution on an additive group: the law of `X + Y` for independent `X ∼ P`,
`Y ∼ Q`. -/
def conv {G : Type*} [Fintype G] [AddGroup G] (P Q : G → ℝ) : G → ℝ :=
  fun g => ∑ h, P h * Q (g - h)

/-- The minimum output entropy `f_G(x, y)`: the least `H(X + Y)` over independent `G`-valued
`X`, `Y` with `H(X) = x` and `H(Y) = y` (equation (11) for `G = ℤ₃`). -/
def minOutEnt (G : Type*) [Fintype G] [AddGroup G] (x y : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ P ∈ stdSimplex ℝ G, ∃ Q ∈ stdSimplex ℝ G,
    ent P = x ∧ ent Q = y ∧ ent (conv P Q) = z}

/-- Mrs. Gerber's lemma for `G`: for every fixed `y ∈ [0, ln |G|]`, `x ↦ f_G(x, y)` is convex on
`[0, ln |G|]`. Jog and Anantharam conjectured it for every finite abelian group. -/
def MGLHolds (G : Type*) [Fintype G] [AddGroup G] : Prop :=
  ∀ y ∈ Set.Icc (0 : ℝ) (log (Fintype.card G)),
    ConvexOn ℝ (Set.Icc (0 : ℝ) (log (Fintype.card G))) (fun x => minOutEnt G x y)

/-- The cosine perturbation `j ↦ A cos(2πj/3 + θ)` on `ℤ₃` (equation (16)). -/
def cosPert (A θ : ℝ) : ZMod 3 → ℝ := fun j => A * cos (2 * π * (j.val : ℝ) / 3 + θ)

/-- The uniform distribution `U = (1/3, 1/3, 1/3)` on `ℤ₃`. -/
def unif3 : ZMod 3 → ℝ := fun _ => 1 / 3

/-- The symmetric distribution `P_s = ((1 + 2s)/3, (1 - s)/3, (1 - s)/3)` on `ℤ₃`, whose first
DFT coefficient is `s` (equation (34)). -/
def symDist (s : ℝ) : ZMod 3 → ℝ := fun j => if j = 0 then (1 + 2 * s) / 3 else (1 - s) / 3

/-- `φ₃(s) = H(P_s)` (equation (35)). -/
def phi3 (s : ℝ) : ℝ := ent (symDist s)

/-- The inverse `φ₃⁻¹ : [0, ln 3] → [0, 1]`, as Mathlib's `invFunOn` on `[0, 1]`. -/
def phi3inv (x : ℝ) : ℝ := Function.invFunOn phi3 (Set.Icc 0 1) x

/-- The elasticity of sensitivity `E_S(θ) = θ S'(θ) / S(θ)` with `S = -φ'` (equation (6)). -/
def elasticity (φ : ℝ → ℝ) (θ : ℝ) : ℝ := θ * (-deriv (deriv φ) θ) / (-deriv φ θ)

end RoulletRioul2026


