-- Prove2me | Definitions.hex_a0.hex_0b.Def_Hatcher_HomotopyGroupMap
-- name    : Hatcher_HomotopyGroupMap
-- status  : Definition
-- author  : @mathandai2026
-- created : 2026-12-09T13:44:05.419634+00:00
-- url     : https://prove2.me/theorems/a00be82e-1d27-5359-9045-fbc65d9927b3
-- title:
--   Hatcher §4.1: the map $\varphi_*\colon\pi_n(X,x_0)\to\pi_n(Y,\varphi(x_0))$ induced by a continuous map
-- statement:
--   Let $X$ and $Y$ be topological spaces, let $x_0\in X$, and let $\varphi\colon X\to Y$ be a continuous map. For $n\ge 0$ let $I^n=[0,1]^n$ with boundary $\partial I^n$. Recall that $\pi_n(X,x_0)$ is the set of homotopy classes of maps $f\colon (I^n,\partial I^n)\to (X,x_0)$, where homotopies are required to send $\partial I^n$ to $x_0$ at all times; for $n=0$ it is the set of path components of $X$.
--
--   The **map induced by $\varphi$** is
--
--   $$
--   \varphi_*\colon \pi_n(X,x_0)\longrightarrow \pi_n\big(Y,\varphi(x_0)\big),\qquad \varphi_*[f]=[\varphi\circ f].
--   $$
--
--   It is well defined: composing with $\varphi$ sends maps $(I^n,\partial I^n)\to(X,x_0)$ to maps $(I^n,\partial I^n)\to(Y,\varphi(x_0))$, and homotopies relative to $\partial I^n$ to homotopies relative to $\partial I^n$. The construction is functorial: $(\mathrm{id}_X)_*=\mathrm{id}$ and $(\psi\circ\varphi)_*=\psi_*\circ\varphi_*$.
--
--   These maps give meaning to the phrase "$\varphi$ induces isomorphisms on homotopy groups". That phrase is the hypothesis of Whitehead's theorem and the definition of a weak homotopy equivalence.
--
--   **Formalization Note** $\pi_n(X,x_0)$ is Mathlib's `HomotopyGroup (Fin n) X x₀` (notation `π_ n X x₀`): the quotient of the generalized loops `Ω^ (Fin n) X x₀` by homotopy relative to the boundary of the cube. `Hatcher.homotopyGroupMap φ x₀` is defined for an arbitrary index type `N` in place of `Fin n`, as a map of sets. For $n\ge 1$ it is a group homomorphism (Hatcher, p. 342), but only the underlying function is defined here. Accordingly, "$\varphi_*$ is an isomorphism" is expressed as `Function.Bijective (Hatcher.homotopyGroupMap φ x₀)`. The auxiliary `Hatcher.genLoopComp φ γ` is the composite $\varphi\circ\gamma$, viewed as a generalized loop at $\varphi(x_0)$. The file also contains the simp lemmas `genLoopComp_apply` and `homotopyGroupMap_mk`, and the functoriality lemmas `homotopyGroupMap_id` and `homotopyGroupMap_comp`.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press, 2002 (author's edition: https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.1, p. 342 (the map φ_*: π_n(X, x0) → π_n(Y, y0), φ_*[f] = [φf], induced by a map φ: (X, x0) → (Y, y0); its well-definedness and the functor properties (φψ)_* = φ_*ψ_*, 11_* = 11); definition of π_n(X, x0) as homotopy classes of maps (I^n, ∂I^n) → (X, x0) rel ∂I^n, §4.1, p. 340.

import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Maps induced on homotopy groups

Hatcher, *Algebraic Topology* (2002), §4.1, p. 342: a map `φ : (X, x₀) → (Y, y₀)` induces
`φ_* : π_n(X, x₀) → π_n(Y, y₀)`, defined by `φ_*([f]) = [φ f]`.

Here `π_n(X, x₀)` is Mathlib's `HomotopyGroup (Fin n) X x₀` (notation `π_ n X x₀`): homotopy
classes, relative to the boundary `∂Iⁿ`, of maps `(Iⁿ, ∂Iⁿ) → (X, x₀)`
(Hatcher, §4.1, p. 340). The definition below works for an arbitrary index type `N`.
-/

set_option autoImplicit false

open scoped Topology Topology.Homotopy unitInterval

namespace Hatcher

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Post-composition of a generalized loop `γ : (I^N, ∂I^N) → (X, x)` with a continuous map
`φ : X → Y`. The result `φ ∘ γ` sends `∂I^N` to `φ x`, so it is a generalized loop at `φ x`. -/
def genLoopComp (φ : C(X, Y)) {x : X} (γ : Ω^ N X x) : Ω^ N Y (φ x) :=
  ⟨φ.comp γ.1, fun y hy => congrArg φ (GenLoop.boundary γ y hy)⟩

@[simp]
theorem genLoopComp_apply (φ : C(X, Y)) {x : X} (γ : Ω^ N X x) (t : I^N) :
    genLoopComp φ γ t = φ (γ t) :=
  rfl

/-- **The map induced on homotopy groups** (Hatcher, *Algebraic Topology*, §4.1, p. 342).
A continuous map `φ : X → Y` induces `φ_* : π_n(X, x) → π_n(Y, φ x)`, `φ_*[γ] = [φ ∘ γ]`
(here for an arbitrary index type `N`; `N = Fin n` gives `π_n`). It is well defined because
post-composing a homotopy relative to `∂I^N` with `φ` gives a homotopy relative to `∂I^N`. -/
def homotopyGroupMap (φ : C(X, Y)) (x : X) : HomotopyGroup N X x → HomotopyGroup N Y (φ x) :=
  Quotient.map' (genLoopComp φ) fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h φ

@[simp]
theorem homotopyGroupMap_mk (φ : C(X, Y)) {x : X} (γ : Ω^ N X x) :
    homotopyGroupMap φ x ⟦γ⟧ = ⟦genLoopComp φ γ⟧ :=
  rfl

/-- Functoriality: the identity map induces the identity. -/
theorem homotopyGroupMap_id (x : X) :
    homotopyGroupMap (N := N) (ContinuousMap.id X) x = id := by
  funext q
  induction q using Quotient.inductionOn
  rfl

/-- Functoriality: `(ψ ∘ φ)_* = ψ_* ∘ φ_*`. -/
theorem homotopyGroupMap_comp (φ : C(X, Y)) (ψ : C(Y, Z)) (x : X) :
    homotopyGroupMap (N := N) (ψ.comp φ) x =
      homotopyGroupMap ψ (φ x) ∘ homotopyGroupMap φ x := by
  funext q
  induction q using Quotient.inductionOn
  rfl

end Hatcher


