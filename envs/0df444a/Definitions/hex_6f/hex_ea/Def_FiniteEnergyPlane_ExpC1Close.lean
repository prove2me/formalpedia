-- Prove2me | Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
-- name    : FiniteEnergyPlane_ExpC1Close
-- status  : Definition
-- author  : @Mazecto
-- created : 2026-12-12T16:54:35.536484+00:00
-- url     : https://prove2.me/theorems/6fea4afb-6b2f-51f4-ba0f-b40e61288d71
-- title:
--   $C^1$ closeness of punctured disks with exponential control on the ends
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, and identify the symplectization $\mathbb{R}\times S$ with $\mathbb{R}^4\setminus\{0\}$ through $y=e^{2a}x$ with $x\in S$. For $y\ne0$ write
--   $$\varphi(y)=(a(y),\pi(y))\in\mathbb{R}\times\mathbb{R}^4$$
--   for the symplectization coordinate and the radial projection to $S$, with the product (sup) metric. A punctured disk is a map $u$ on the closed unit disk $\overline{D}$ minus a finite set $\Gamma$ of punctures; its end at $z\in\Gamma$ is read in the cylindrical coordinates
--   $$(s,t)\longmapsto \varphi\big(u(z+e^{-2\pi(s+it)})\big)$$
--   (`endCoord`), with $s$ large near the puncture.
--
--   **Definition.** Let $r,\alpha,\eta$ be real numbers. A punctured disk $(\Gamma,u)$ is *$\eta$-close in $C^1$ with exponential rate $\alpha$ on the ends of radius $2r$* to $(\Gamma_0,u_0)$ if there is a bijection $\sigma:\Gamma\to\Gamma_0$ with $|z-\sigma(z)|<\eta$ for all $z\in\Gamma$, such that:
--
--   1. **Compact part.** At every $z\in\overline{D}$ whose distance to $\Gamma\cup\Gamma_0$ is at least $r$,
--   $$\operatorname{dist}\big(\varphi(u(z)),\varphi(u_0(z))\big)<\eta,\qquad \big\|D(\varphi\circ u)(z)-D(\varphi\circ u_0)(z)\big\|<\eta,$$
--   with derivatives taken within $\overline{D}$.
--   2. **Ends.** For every $z\in\Gamma$ there is a shift $c\in\mathbb{R}^2$ of the cylindrical coordinates such that, writing $f$ for the end of $u$ at $z$ and $f_0$ for the end of $u_0$ at $\sigma(z)$, at every $q=(s,t)$ with $e^{-2\pi s}<2r$,
--   $$\operatorname{dist}\big(f(q),f_0(q+c)\big)\le\eta\,e^{-\alpha s},\qquad \big\|Df(q)-Df_0(q+c)\big\|\le\eta\,e^{-\alpha s}.$$
--
--   This is an end-sensitive closeness of punctured pseudoholomorphic disks: the shift $c$ allows two disks asymptotic to the same periodic orbit with different asymptotic constants, while the weight $e^{-\alpha s}$ controls the ends on the whole half-cylinder.
--
--   **Formalization Note** $\varphi$ is `symplCoord H y = (aCoord H y, proj H y)` in `ℝ × V 1`; the end of $u$ at $z$ is `endCoord H u z q = symplCoord H (u (cylEndAt z q.1 q.2))` for `q : ℝ × ℝ`; the bijection is an `Equiv` between the Finsets coerced to types; derivatives on the compact part are `fderivWithin ℝ · (closedBall 0 1)` and on the ends `fderiv ℝ` of maps `ℝ × ℝ → ℝ × V 1`, compared in operator norm. The predicate is `IsExpC1Close H r α η Γ u Γ₀ u₀`.
-- source:
--   Setting of H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (local model near a punctured disk); cylindrical coordinates at the punctures as in Section 4

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

/-!
# `C¹` closeness of punctured disks with exponential control on the ends

Setting of `FiniteEnergyPlane_SpanningDisk` for `n = 1`: `S = H⁻¹(1) ⊂ V 1 = ℝ⁴` strictly star-shaped,
and the symplectization `ℝ × S` is `V 1 \ {0}` with `y = e^{2 aCoord y} • proj y`. A punctured disk is
a map `u : ℂ → V 1` used on the closed unit disk minus a finite set `Γ` of punctures, and the end of
`u` at `z ∈ Γ` is read in the cylindrical coordinates `(s, t) ↦ cylEndAt z s t = z + e^{-2π(s+it)}`.
-/

namespace FiniteEnergyPlane

open Metric

noncomputable section

/-- The symplectization coordinates `(aCoord H y, proj H y) ∈ ℝ × V 1` of `y`. -/
def symplCoord (H : V 1 → ℝ) (y : V 1) : ℝ × V 1 := (aCoord H y, proj H y)

/-- The end of `u` at `z` in cylindrical coordinates: `(s, t) ↦ symplCoord H (u (cylEndAt z s t))`. -/
def endCoord (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ) : ℝ × V 1 :=
  symplCoord H (u (cylEndAt z q.1 q.2))

/-- `(Γ, u)` is `η`-close to `(Γ₀, u₀)` in `C¹` with exponential rate `α` on the ends of radius `2r`:
there is a bijection `σ : Γ ≃ Γ₀` moving each puncture by less than `η` such that
* at every point `z` of the closed unit disk at distance at least `r` from `Γ ∪ Γ₀`, the symplectization
  coordinates of `u` and `u₀` and their first derivatives (within the closed disk) differ by less
  than `η`;
* at each `z ∈ Γ`, for some shift `c` of the cylindrical coordinates, the end of `u` at `z` and the
  end of `u₀` at `σ z` shifted by `c` and their first derivatives differ by at most `η e^{-α s}` at
  every `(s, t)` with `e^{-2πs} < 2r`. -/
def IsExpC1Close (H : V 1 → ℝ) (r α η : ℝ) (Γ : Finset ℂ) (u : ℂ → V 1) (Γ₀ : Finset ℂ)
    (u₀ : ℂ → V 1) : Prop :=
  ∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, r ≤ dist z w) →
      dist (symplCoord H (u z)) (symplCoord H (u₀ z)) < η ∧
        ‖fderivWithin ℝ (fun y => symplCoord H (u y)) (closedBall 0 1) z -
            fderivWithin ℝ (fun y => symplCoord H (u₀ y)) (closedBall 0 1) z‖ < η) ∧
    ∀ z : Γ, ∃ c : ℝ × ℝ, ∀ q : ℝ × ℝ, Real.exp (-(2 * Real.pi * q.1)) < 2 * r →
      dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ η * Real.exp (-(α * q.1)) ∧
        ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
          η * Real.exp (-(α * q.1))

end

end FiniteEnergyPlane


