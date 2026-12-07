-- Prove2me | Definitions.hex_bf.hex_a8.Def_BulkSpectralGap_QuasiLocal
-- name    : BulkSpectralGap_QuasiLocal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:18.065657+00:00
-- url     : https://prove2.me/theorems/bfa82ad6-423e-5550-bdaf-0669a3011757
-- title:
--   Quasi-local spin algebra, states, finite-range dynamics, KMS ground states, $G_\gamma$ and $\Delta_{\mathrm{bulk}}$
-- statement:
--   Quantum spin systems in the thermodynamic limit (Section 1 of the paper).
--
--   1. **Sites and regions.** The sites form a set $V$ with a distance $\mathrm{dist}$ and finite regions $\Lambda(L)$, $L\in\mathbb N$, the closed balls of radius $L$ about a fixed site; for $\mathbb Z^D$ with the sup-distance, $\Lambda(L)=\{-L,\dots,L\}^D$.
--   2. **Local algebras.** Each site carries $\mathbb C^q$; a finite region $S$ has the algebra $\mathcal A_S=\bigotimes_{i\in S}M_q(\mathbb C)$, and $\mathcal A_S\subseteq\mathcal A_T$ for $S\subseteq T$ via $a\mapsto a\otimes 1_{T\setminus S}$. The local observables form $\mathcal A_{\mathrm{loc}}=\bigcup_S\mathcal A_S$, whose norm closure is the quasi-local algebra $\mathcal A$ (Eq. (S1)).
--   3. **States.** A state $\omega$ is a normalized positive linear functional, $\omega(1)=1$ and $\omega(a^*a)\ge0$. A state is **pure** if it is not a nontrivial convex combination of two distinct states.
--   4. **Dynamics.** A finite-range interaction assigns to each finite $S$ a self-adjoint $\Phi(S)\in\mathcal A_S$ with $\Phi(S)\ne0$ only if $\operatorname{diam}S\le l$; the local Hamiltonians are $H_T=\sum_{S\subseteq T}\Phi(S)$ (Eq. (S2)) and the derivation is $\delta_F(a)=i[H_{\Lambda(L)},a]$ for $a\in\mathcal A_{\mathrm{loc}}$ and $L$ large (Eq. (S5)).
--   5. **KMS ground states** (Definition 1.3): states with
--   $$-i\,\omega\big(a^*\delta_F(a)\big)\ge0\qquad\text{for all }a.$$
--   6. **The bulk-gap inequality** (Eq. (S13)) with parameter $\gamma$:
--   $$-i\,\omega\big(a^*\delta_F(a)\big)\ge\gamma\big(\omega(a^*a)-|\omega(a)|^2\big)\qquad\text{for all }a,$$
--   and $G_\gamma$ is the set of KMS ground states satisfying it (p. 16).
--   7. **Bulk spectral gap** (Definition 1.11, Eq. (S21)):
--   $$\Delta_{\mathrm{bulk}}=\sup\{\gamma\ge0\mid G_\gamma\neq\emptyset\}.$$
--
--   These are the objects every result of the mission is stated in.
--
--   **Formalization Note** A state is recorded by its restriction to $\mathcal A_{\mathrm{loc}}$: a family of linear functionals on the $\mathcal A_S$ that is normalized, positive and consistent with the embeddings (it extends uniquely to $\mathcal A$); conditions on the domain of $\delta_F$ are imposed on its core $\mathcal A_{\mathrm{loc}}$. A local observable is a region together with a matrix on its configurations. The derivation of $a$ supported in $S$ is computed with $H_U$, $U=S\cup\Lambda(R+l)$, $R$ the radius of $S$; when the regions are the balls of a pseudometric (`SiteSpace.IsExhaustion`), $U$ contains every interaction term meeting $S$. Complex inequalities use the order of $\mathbb C$ ($z\ge0$ iff $z$ is real and nonnegative), as the paper reads Eq. (S6) (p. 13). $\Delta_{\mathrm{bulk}}$ takes values in $[0,\infty]$.
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Section 1, pp. 12-17: Eqs. (S1), (S2), (S5), Definitions 1.2, 1.3, Eq. (S13), the sets G_γ (p. 16), Definition 1.11 (Eq. (S21))

import Mathlib

open Matrix
open scoped ComplexOrder ENNReal

noncomputable section

namespace BulkSpectralGap

/-!
# Quasi-local spin algebra, states, finite-range dynamics, KMS ground states and `Δ_bulk`

Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, *The bulk spectral gap is certifiable from above but
uncomputable from below*, arXiv:2606.03836v5, Section 1 (pp. 12–17): Eqs. (S1), (S2), (S5),
Definition 1.2, Definition 1.3 (Eq. (S6)), Eq. (S13), the sets `G_γ` (p. 16) and Definition 1.11
(Eq. (S21)).

**Formalization Note.**
* Sites form a type `V` with an `ℕ`-valued distance, a distinguished site and the finite regions
  `Λ(L)` (`SiteSpace`); `SiteSpace.IsExhaustion` says that `Λ(L)` is exactly the closed ball of
  radius `L` about the distinguished site and that the distance is a pseudometric. For `ℤ^D` with
  the sup-distance the balls are `{-L,…,L}^D`.
* Every site carries `ℂ^Q` (`Q` a finite type, `|Q| = q`). The local algebra `A_S` of a finite
  region `S` is the matrix algebra on the configurations `S → Q`; `embed` is `a ↦ a ⊗ 1_{T \ S}`.
  A local observable (`LocObs`) is a region together with an element of its local algebra, so
  `A_loc = ⋃_S A_S` modulo these embeddings.
* A state of the quasi-local algebra `A` is encoded by its restriction to `A_loc`: a family of
  linear functionals on the `A_S`, normalized, positive and consistent under `embed`
  (`Functional.IsState`). Such a family is bounded (norm `1` on every `A_S`) and extends uniquely to
  a state of `A`; conversely every state of `A` restricts to one. Conditions over the domain of
  `δ_F` are stated on its core `A_loc`.
* `Dyn` bundles a site space, an interaction `Φ(S) ∈ A_S` and an interaction length `l`;
  `Dyn.IsValid` asks `Φ(S) = Φ(S)^*` and `Φ(S) ≠ 0 ⇒ diam S ≤ l`. The derivation of a local
  observable `a` supported in `S` is `δ_F(a) = i[H_U, a]` with `U = S ∪ Λ(R + l)`, `R` the radius
  of `S`; for a valid system `U` contains every interaction term meeting `S`, so this is Eq. (S5).
* Complex inequalities use the order of `ℂ` (`0 ≤ z` iff `z` is real and nonnegative), which is the
  source's reading of `−iω(a^*δ_F(a)) ≥ 0` (p. 13: "Eq. (S6) implicitly requires
  `−iω(a^*δ_F(a)) ∈ ℝ`").
* `Δ_bulk` is an extended nonnegative real: the supremum of an empty set is `0` and of an
  unbounded set `∞`.
-/

/-- Site space: an `ℕ`-valued distance, a distinguished site and the regions `Λ(L)`. -/
structure SiteSpace (V : Type) where
  /-- lattice (or graph) distance -/
  dist : V → V → ℕ
  /-- distinguished site (the origin of `ℤ^D`, the vertex `v₀` of the kagome lattice) -/
  origin : V
  /-- the finite regions `Λ(L)` -/
  ball : ℕ → Finset V

/-- `Λ(L)` is the closed ball of radius `L` about the distinguished site for a pseudometric. -/
structure SiteSpace.IsExhaustion {V : Type} (X : SiteSpace V) : Prop where
  dist_self : ∀ x, X.dist x x = 0
  dist_comm : ∀ x y, X.dist x y = X.dist y x
  dist_triangle : ∀ x y z, X.dist x z ≤ X.dist x y + X.dist y z
  mem_ball : ∀ L v, v ∈ X.ball L ↔ X.dist X.origin v ≤ L

variable {V : Type} [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Configurations of a finite region `S` (basis of `⊗_{i ∈ S} ℂ^Q`). -/
abbrev Cfg (Q : Type) (S : Finset V) := (↥S → Q)

/-- The local algebra `A_S = ⊗_{i ∈ S} M_q(ℂ)`, as matrices on configurations. -/
abbrev Obs (Q : Type) [Fintype Q] [DecidableEq Q] (S : Finset V) :=
  Matrix (Cfg Q S) (Cfg Q S) ℂ

/-- The embedding `A_S → A_T`, `a ↦ a ⊗ 1_{T \ S}`, for `S ⊆ T`. -/
def embed {S T : Finset V} (h : S ⊆ T) (a : Obs Q S) : Obs Q T :=
  fun σ τ =>
    if ∀ x : ↥T, x.1 ∉ S → σ x = τ x then
      a (fun y => σ ⟨y.1, h y.2⟩) (fun y => τ ⟨y.1, h y.2⟩)
    else 0

/-- A single-site matrix `m ∈ M_q(ℂ)` as an element of `A_{{v}}`. -/
def single (v : V) (m : Matrix Q Q ℂ) : Obs Q ({v} : Finset V) :=
  fun σ τ => m (σ ⟨v, Finset.mem_singleton_self v⟩) (τ ⟨v, Finset.mem_singleton_self v⟩)

/-- The single-site matrix `m` acting at site `v` inside the region `T` (zero if `v ∉ T`). -/
def placeAt (T : Finset V) (v : V) (m : Matrix Q Q ℂ) : Obs Q T :=
  if h : v ∈ T then embed (Finset.singleton_subset_iff.mpr h) (single v m) else 0

/-- A local observable: an element of `A_S` for some finite region `S` (an element of `A_loc`). -/
structure LocObs (V Q : Type) [DecidableEq V] [Fintype Q] [DecidableEq Q] where
  /-- the support region -/
  supp : Finset V
  /-- the observable on that region -/
  op : Obs Q supp

namespace LocObs

/-- Product in `A_loc` (both factors embedded into the union of the supports). -/
def mul (a b : LocObs V Q) : LocObs V Q :=
  ⟨a.supp ∪ b.supp, embed Finset.subset_union_left a.op * embed Finset.subset_union_right b.op⟩

/-- Sum in `A_loc`. -/
def add (a b : LocObs V Q) : LocObs V Q :=
  ⟨a.supp ∪ b.supp, embed Finset.subset_union_left a.op + embed Finset.subset_union_right b.op⟩

/-- Scalar multiple. -/
def smul (c : ℂ) (a : LocObs V Q) : LocObs V Q := ⟨a.supp, c • a.op⟩

/-- Adjoint `a^*`. -/
def star (a : LocObs V Q) : LocObs V Q := ⟨a.supp, a.opᴴ⟩

/-- The identity of `A_loc`. -/
def one : LocObs V Q := ⟨∅, 1⟩

end LocObs

/-- A family of functionals `ω_S : A_S → ℂ`, one for every finite region; a state of `A` is
encoded by such a family satisfying `Functional.IsState`. -/
structure Functional (V Q : Type) [DecidableEq V] [Fintype Q] [DecidableEq Q] where
  /-- the functional on `A_S` -/
  φ : (S : Finset V) → Obs Q S → ℂ

namespace Functional

/-- Evaluation on a local observable. -/
def eval (ω : Functional V Q) (a : LocObs V Q) : ℂ := ω.φ a.supp a.op

/-- `ω` is (the restriction to `A_loc` of) a state: linear, normalized, positive and consistent
with the embeddings `A_S ⊆ A_T`. -/
structure IsState (ω : Functional V Q) : Prop where
  map_add : ∀ S (a b : Obs Q S), ω.φ S (a + b) = ω.φ S a + ω.φ S b
  map_smul : ∀ S (c : ℂ) (a : Obs Q S), ω.φ S (c • a) = c * ω.φ S a
  map_one : ∀ S, ω.φ S 1 = 1
  nonneg : ∀ S (a : Obs Q S), 0 ≤ ω.φ S (aᴴ * a)
  consistent : ∀ (S T : Finset V) (h : S ⊆ T) (a : Obs Q S), ω.φ T (embed h a) = ω.φ S a

/-- Pure state: an extreme point of the state space (not a nontrivial convex combination of two
distinct states). -/
def IsPure (ω : Functional V Q) : Prop :=
  ω.IsState ∧
    ∀ ω₁ ω₂ : Functional V Q, ω₁.IsState → ω₂.IsState → ∀ s : ℝ, 0 < s → s < 1 →
      (∀ S (a : Obs Q S), ω.φ S a = (s : ℂ) * ω₁.φ S a + (1 - (s : ℂ)) * ω₂.φ S a) →
      ∀ S (a : Obs Q S), ω₁.φ S a = ω₂.φ S a

/-- The product state `⊗_i |e⟩` of a fixed basis vector `e ∈ Q` (e.g. `ω_A` of Eq. (S65) and `ν` of
Eq. (S66)): `ω(a) = ⟨e…e| a |e…e⟩`. -/
def productBasis (e : Q) : Functional V Q :=
  ⟨fun _ a => a (fun _ => e) (fun _ => e)⟩

end Functional

/-- A dynamical system induced by a finite-range interaction (Definition 1.2): site space,
interaction `Φ(S) ∈ A_S` and interaction length `l`. -/
structure Dyn (V Q : Type) [DecidableEq V] [Fintype Q] [DecidableEq Q] where
  /-- sites, distance, regions `Λ(L)` -/
  X : SiteSpace V
  /-- the interaction -/
  Φ : (S : Finset V) → Obs Q S
  /-- the interaction length -/
  l : ℕ

namespace Dyn

/-- Standing assumptions of Section 1.1: `Λ(L)` are the balls of a pseudometric, `Φ(S)` is
self-adjoint, and `Φ(S) ≠ 0` only if `diam S ≤ l`. -/
structure IsValid (D : Dyn V Q) : Prop where
  exhaustion : D.X.IsExhaustion
  selfAdjoint : ∀ S, (D.Φ S)ᴴ = D.Φ S
  finiteRange : ∀ S, D.Φ S ≠ 0 → ∀ x ∈ S, ∀ y ∈ S, D.X.dist x y ≤ D.l

/-- Local Hamiltonian `H_T = ∑_{S ⊆ T} Φ(S)` of a finite region (Eq. (S2)). -/
def ham (D : Dyn V Q) (T : Finset V) : Obs Q T :=
  ∑ S ∈ T.powerset.attach, embed (Finset.mem_powerset.mp S.2) (D.Φ S.1)

/-- The region on which `δ_F(a) = i[H, a]` is evaluated for `a` supported in `S`:
`S ∪ Λ(R + l)` with `R = max_{x ∈ S} dist(origin, x)`. -/
def derivRegion (D : Dyn V Q) (S : Finset V) : Finset V :=
  S ∪ D.X.ball (S.sup (D.X.dist D.X.origin) + D.l)

/-- The derivation `δ_F` on `A_loc` (Eq. (S5)): `δ_F(a) = i[H_U, a]` for `U` large enough. -/
def deriv (D : Dyn V Q) (a : LocObs V Q) : LocObs V Q :=
  ⟨D.derivRegion a.supp,
    Complex.I • (D.ham (D.derivRegion a.supp) * embed (T := D.derivRegion a.supp) Finset.subset_union_left a.op -
      embed (T := D.derivRegion a.supp) Finset.subset_union_left a.op * D.ham (D.derivRegion a.supp))⟩

/-- **KMS ground state** (Definition 1.3, Eq. (S6)): `ω` is a state with `−iω(a^*δ_F(a)) ≥ 0` for
every `a ∈ A_loc` (a core for `δ_F`). -/
def IsKMSGroundState (D : Dyn V Q) (ω : Functional V Q) : Prop :=
  ω.IsState ∧ ∀ a : LocObs V Q, 0 ≤ -Complex.I * ω.eval (a.star.mul (D.deriv a))

/-- The bulk-gap inequality (S13) for one local observable `a`:
`−iω(a^*δ_F(a)) ≥ γ (ω(a^*a) − |ω(a)|²)`. -/
def GapIneqAt (D : Dyn V Q) (ω : Functional V Q) (γ : ℝ) (a : LocObs V Q) : Prop :=
  (γ : ℂ) * (ω.eval (a.star.mul a) - (Complex.normSq (ω.eval a) : ℂ)) ≤
    -Complex.I * ω.eval (a.star.mul (D.deriv a))

/-- The bulk-gap inequality (S13) for every `a ∈ A_loc`. -/
def GapIneq (D : Dyn V Q) (ω : Functional V Q) (γ : ℝ) : Prop :=
  ∀ a : LocObs V Q, D.GapIneqAt ω γ a

/-- `G_γ` (p. 16): KMS ground states satisfying Eq. (S13) with parameter `γ`. -/
def G (D : Dyn V Q) (γ : ℝ) : Set (Functional V Q) :=
  {ω | D.IsKMSGroundState ω ∧ D.GapIneq ω γ}

/-- **Bulk spectral gap** (Definition 1.11, Eq. (S21)): `Δ_bulk = sup {γ ≥ 0 | G_γ ≠ ∅}`, in
`[0, ∞]`. -/
def bulkGap (D : Dyn V Q) : ℝ≥0∞ :=
  ⨆ (γ : ℝ) (_ : 0 ≤ γ) (_ : (D.G γ).Nonempty), ENNReal.ofReal γ

end Dyn

end BulkSpectralGap


