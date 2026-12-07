-- Prove2me | Definitions.hex_99.hex_30.Def_OpCharQT_GPT
-- name    : OpCharQT_GPT
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:12.010737+00:00
-- url     : https://prove2.me/theorems/9930241e-f37d-5598-9ce8-fbac18dbdc28
-- title:
--   Bipartite general probabilistic theories with two local sides, and the GPT closure
-- statement:
--   A **theory** at the bipartite level consists of Alice's unit effect $\mathbb 1_A\in V_A$, Bob's unit effect $\mathbb 1_B\in W^*$ (where $W=V_B^*$ is the space of Bob's unnormalized states), and six cones: Alice's and Bob's effect cones $P_A(1)\subseteq V_A$, $P_B(1)\subseteq W^*$, their state cones $D_A(1)\subseteq V_A^*$, $D_B(1)\subseteq W$, the bipartite effect cone $P(2)$ and state cone $D(2)$. A bipartite state $\rho$ is recorded as the map $\hat\rho:V_A\to W$, $e\mapsto\rho(e\otimes\cdot)$ (Eq. (3)); a bipartite effect $\phi\in V_B\otimes V_A$ as $\hat\phi:W\to V_A$, $\sigma\mapsto(\sigma\otimes\cdot)(\phi)$ (Eq. (4)); their pairing is $\langle\rho,\phi\rangle=\mathrm{tr}(\hat\rho\hat\phi)$, and the product effect $f\otimes e$ is $\sigma\mapsto f(\sigma)e$.
--
--   1. State and effect spaces: $S(n)=\{\rho\in D(n)\mid\rho(\mathbb 1^{\otimes n})=1\}$ and $E(n)=P(n)\cap(\mathbb 1^{\otimes n}-P(n))$.
--   2. The **GPT axioms** of Sec. I A: all cones are convex; the effect cones are closed and pointed; the units lie in the relative interiors of the local effect cones; the state cones lie in the polar duals of the effect cones, are pointed, and generate the dual of the span of the effect cones.
--   3. The two **App. IX B regularity conditions**: $D(2)$ is closed and $\mathbb 1\otimes\mathbb 1$ lies in the relative interior of $P(2)$.
--   4. The CHSH expression $\omega(A_0\otimes B_0+A_0\otimes B_1+A_1\otimes B_0-A_1\otimes B_1)$ with $A_i=2e_i-\mathbb 1$, $B_j=2f_j-\mathbb 1$.
--   5. The **GPT closure** of given units, local effects, bipartite states and bipartite effects: the smallest theory, cone by cone, among all theories with these units that contain the data, whose six cones are closed convex cones, and which are closed under the operations whose consistency Algorithm 1 of [13] checks (symmetrization omitted): units are effects; tensor products of local states (effects) are bipartite states (effects); partial contractions of bipartite states with local effects are local states and of bipartite effects with local states are local effects; entanglement swapping $\llbracket D\,P\,D\rrbracket\subseteq D$ and dual swapping $\llbracket P\,D\,P\rrbracket\subseteq P$.
--
--   These are the objects in which every statement of the mission is phrased; the effective GPT of Theorem 14 is a GPT closure.
--
--   **Formalization Note** The spaces carry a norm only to fix their (unique) topology. Only the levels $n=1,2$ are recorded, since every object of the paper is bipartite. Algorithm 1 of [13] (L. J. Dmello, L. T. Ligthart, D. Gross, PRA 110, 022225 (2024), read in arXiv:2405.13819v4) builds $P(n),D(n)$ from given bipartite cones after a consistency check; the closure here reads those checks as closure requirements and takes the least family satisfying them, with topologically closed cones (Sec. I A requires closed effect cones).
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Sec. I A, pp. 1-2; Sec. I A 1, p. 2; App. IX B, p. 17; Algorithm 1 and Eqs. (6)-(12) of arXiv:2405.13819v4, pp. 3-4

import Mathlib

set_option autoImplicit false

/-!
# Bipartite general probabilistic theories with two local sides

arXiv:2610.03694v2, Sec. I A (pp. 1–2), and the GPT closure of Sec. I A 1 (Algorithm 1 of
L. J. Dmello, L. T. Ligthart, D. Gross, Phys. Rev. A 110, 022225 (2024), arXiv:2405.13819v4,
with the symmetrization step omitted).

Every object of the paper is bipartite, so a theory is recorded at the levels `n = 1, 2`, in the
"linear map" picture of Sec. III C and Lemma 7 of the paper:

* `VA` is Alice's local space (her effects live in `VA`), `W` is the space of Bob's (unnormalized)
  local states, i.e. `V_B*` in the paper; Bob's effects are functionals `W →L[ℝ] ℝ`.
* a bipartite state `ρ` is recorded as `ρ̂ : VA →L[ℝ] W`, `e ↦ ρ(e ⊗ ·)` (Eq. (3)); its value on
  the product effect `e ⊗ f` is `f (ρ̂ e)`;
* a bipartite effect `ϕ ∈ V_B ⊗ V_A` (an Erwin effect, or a product `f ⊗ e`) is recorded as
  `ϕ̂ : W →L[ℝ] VA`, `σ ↦ (σ ⊗ ·)(ϕ)` (Eq. (4)); the product effect `f ⊗ e` is `f.smulRight e`;
* the pairing of a bipartite state with a bipartite effect is `tr(ρ̂ ∘ ϕ̂)` on `W` (Lemma 7).

The spaces carry a norm only to fix their (unique Hausdorff vector space) topology.
-/

noncomputable section

namespace OpCharQT

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A convex cone containing `0`: closed under addition and multiplication by nonnegative
reals. -/
def IsConvexCone {M : Type*} [AddCommGroup M] [Module ℝ M] (s : Set M) : Prop :=
  (0 : M) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ s, c • x ∈ s

/-- A cone `P` is pointed if `P ∩ −P = {0}`. -/
def IsPointed {M : Type*} [AddCommGroup M] (s : Set M) : Prop :=
  ∀ x, x ∈ s → -x ∈ s → x = 0

/-- The pairing `⟨ρ, ϕ⟩ = tr(ρ̂ ∘ ϕ̂)` of a bipartite state with a bipartite effect. -/
def pair2 (ρ : VA →L[ℝ] W) (ϕ : W →L[ℝ] VA) : ℝ :=
  LinearMap.trace ℝ W ((ρ.comp ϕ : W →L[ℝ] W) : W →ₗ[ℝ] W)

/-- A bipartite theory: unit effects of Alice and Bob together with the six cones
`P_A(1), P_B(1), D_A(1), D_B(1), P(2), D(2)`. -/
structure Theory (VA W : Type*) [NormedAddCommGroup VA] [NormedSpace ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- Alice's unit effect `1`. -/
  oneA : VA
  /-- Bob's unit effect `1`. -/
  oneB : W →L[ℝ] ℝ
  /-- Alice's effect cone `P(1)`. -/
  PA : Set VA
  /-- Bob's effect cone `P(1)`. -/
  PB : Set (W →L[ℝ] ℝ)
  /-- Alice's state cone `D(1)`. -/
  DA : Set (VA →L[ℝ] ℝ)
  /-- Bob's state cone `D(1)`. -/
  DB : Set W
  /-- The bipartite effect cone `P(2)` (as maps `ϕ̂ : W → VA`). -/
  P2 : Set (W →L[ℝ] VA)
  /-- The bipartite state cone `D(2)` (as maps `ρ̂ : VA → W`). -/
  D2 : Set (VA →L[ℝ] W)

namespace Theory

variable (T : Theory VA W)

/-- The bipartite unit `1 ⊗ 1`, as the map `σ ↦ 1_B(σ) • 1_A`. -/
def unit2 : W →L[ℝ] VA := T.oneB.smulRight T.oneA

/-- Alice's state space `S_A(1) = {τ ∈ D_A(1) | τ(1) = 1}`. -/
def SA : Set (VA →L[ℝ] ℝ) := {τ | τ ∈ T.DA ∧ τ T.oneA = 1}

/-- Bob's state space `S_B(1) = {σ ∈ D_B(1) | 1(σ) = 1}`. -/
def SB : Set W := {σ | σ ∈ T.DB ∧ T.oneB σ = 1}

/-- The bipartite state space `S(2) = {ρ ∈ D(2) | ρ(1 ⊗ 1) = 1}`. -/
def S2 : Set (VA →L[ℝ] W) := {ρ | ρ ∈ T.D2 ∧ T.oneB (ρ T.oneA) = 1}

/-- Alice's effect space `E_A(1) = P_A(1) ∩ (1 − P_A(1))`. -/
def EA : Set VA := {e | e ∈ T.PA ∧ T.oneA - e ∈ T.PA}

/-- Bob's effect space `E_B(1) = P_B(1) ∩ (1 − P_B(1))`. -/
def EB : Set (W →L[ℝ] ℝ) := {f | f ∈ T.PB ∧ T.oneB - f ∈ T.PB}

/-- The bipartite effect space `E(2) = P(2) ∩ (1 ⊗ 1 − P(2))`. -/
def E2 : Set (W →L[ℝ] VA) := {ϕ | ϕ ∈ T.P2 ∧ T.unit2 - ϕ ∈ T.P2}

/-- The GPT axioms of Sec. I A (pp. 1–2), at the levels `n = 1, 2`:
1. all six sets are convex cones;
2. the effect cones are closed and pointed;
3. the unit effects lie in the relative interior of the local effect cones;
4. the state cones lie in the polar duals of the corresponding effect cones;
5. the state cones are pointed and generating on `span(P)*` (stated as: an element of `span P`
   on which every state vanishes is `0`). -/
def IsGPT : Prop :=
  (IsConvexCone T.PA ∧ IsConvexCone T.PB ∧ IsConvexCone T.P2 ∧
    IsConvexCone T.DA ∧ IsConvexCone T.DB ∧ IsConvexCone T.D2) ∧
  (IsClosed T.PA ∧ IsClosed T.PB ∧ IsClosed T.P2) ∧
  (IsPointed T.PA ∧ IsPointed T.PB ∧ IsPointed T.P2) ∧
  (T.oneA ∈ intrinsicInterior ℝ T.PA ∧ T.oneB ∈ intrinsicInterior ℝ T.PB) ∧
  ((∀ τ ∈ T.DA, ∀ e ∈ T.PA, 0 ≤ τ e) ∧ (∀ σ ∈ T.DB, ∀ f ∈ T.PB, 0 ≤ f σ) ∧
    (∀ ρ ∈ T.D2, ∀ ϕ ∈ T.P2, 0 ≤ pair2 ρ ϕ)) ∧
  (IsPointed T.DA ∧ IsPointed T.DB ∧ IsPointed T.D2) ∧
  ((∀ x ∈ Submodule.span ℝ T.PA, (∀ τ ∈ T.DA, τ x = 0) → x = 0) ∧
    (∀ f ∈ Submodule.span ℝ T.PB, (∀ σ ∈ T.DB, f σ = 0) → f = 0) ∧
    (∀ ϕ ∈ Submodule.span ℝ T.P2, (∀ ρ ∈ T.D2, pair2 ρ ϕ = 0) → ϕ = 0))

/-- The two extra hypotheses that the proof of the Lemma of App. IX B (p. 17) uses at level
`n = 2` but that Sec. I A does not state: the bipartite state cone `D(2)` is closed, and the unit
`1 ⊗ 1` lies in the relative interior of `P(2)`. (Declared correction; see the App. IX B lemma.) -/
def AppBRegular : Prop :=
  IsClosed T.D2 ∧ T.unit2 ∈ intrinsicInterior ℝ T.P2

/-- The CHSH expression `ω(A₀⊗B₀ + A₀⊗B₁ + A₁⊗B₀ − A₁⊗B₁)` for the `±1`-valued observables
`A_i = 2e_i − 1`, `B_j = 2f_j − 1` (Eqs. (10)–(11) of [13]); its supremum in absolute value over
`ω ∈ S(2)` and effects `e_i ∈ E_A(1)`, `f_j ∈ E_B(1)` is the CHSH value of the theory
(Eq. (12) of [13]). -/
def chsh (ω : VA →L[ℝ] W) (e₀ e₁ : VA) (f₀ f₁ : W →L[ℝ] ℝ) : ℝ :=
  let A₀ := (2 : ℝ) • e₀ - T.oneA
  let A₁ := (2 : ℝ) • e₁ - T.oneA
  let B₀ := (2 : ℝ) • f₀ - T.oneB
  let B₁ := (2 : ℝ) • f₁ - T.oneB
  B₀ (ω A₀) + B₁ (ω A₀) + B₀ (ω A₁) - B₁ (ω A₁)

/-- Componentwise inclusion of theories with the same units: `T` is contained in `G`. -/
def Sub (G : Theory VA W) : Prop :=
  T.oneA = G.oneA ∧ T.oneB = G.oneB ∧ T.PA ⊆ G.PA ∧ T.PB ⊆ G.PB ∧ T.DA ⊆ G.DA ∧
    T.DB ⊆ G.DB ∧ T.P2 ⊆ G.P2 ∧ T.D2 ⊆ G.D2

/-- The closure operations of Algorithm 1 of [13] (its consistency checks, read as closure
requirements, without the symmetrization axiom), at the bipartite level:
1. the six sets are closed convex cones;
2. the units are effects (`1 ∈ P(1)`, Axiom 3(a));
3. tensor products of local states are bipartite states and tensor products of local effects are
   bipartite effects (Axioms 3(b), 4(b));
4. partial contractions of bipartite states with local effects are local states, and of
   bipartite effects with local states are local effects (Axiom 5; this contains
   `D(1) = cone⟨D, 1⟩` and `P(1) = cone⟨D(1), P⟩` of Algorithm 1);
5. entanglement swapping `⟦D P D⟧ ⊆ D` and dual swapping `⟦P D P⟧ ⊆ P`. -/
def ClosedUnderOps : Prop :=
  (IsConvexCone T.PA ∧ IsConvexCone T.PB ∧ IsConvexCone T.P2 ∧
    IsConvexCone T.DA ∧ IsConvexCone T.DB ∧ IsConvexCone T.D2) ∧
  (IsClosed T.PA ∧ IsClosed T.PB ∧ IsClosed T.P2 ∧
    IsClosed T.DA ∧ IsClosed T.DB ∧ IsClosed T.D2) ∧
  (T.oneA ∈ T.PA ∧ T.oneB ∈ T.PB) ∧
  (∀ τ ∈ T.DA, ∀ σ ∈ T.DB, τ.smulRight σ ∈ T.D2) ∧
  (∀ e ∈ T.PA, ∀ f ∈ T.PB, f.smulRight e ∈ T.P2) ∧
  (∀ ρ ∈ T.D2, ∀ e ∈ T.PA, ρ e ∈ T.DB) ∧
  (∀ ρ ∈ T.D2, ∀ f ∈ T.PB, f.comp ρ ∈ T.DA) ∧
  (∀ ϕ ∈ T.P2, ∀ σ ∈ T.DB, ϕ σ ∈ T.PA) ∧
  (∀ ϕ ∈ T.P2, ∀ τ ∈ T.DA, τ.comp ϕ ∈ T.PB) ∧
  (∀ ρ ∈ T.D2, ∀ ϕ ∈ T.P2, ∀ ρ' ∈ T.D2, ρ.comp (ϕ.comp ρ') ∈ T.D2) ∧
  (∀ ϕ ∈ T.P2, ∀ ρ ∈ T.D2, ∀ ϕ' ∈ T.P2, ϕ.comp (ρ.comp ϕ') ∈ T.P2)

end Theory

/-- The input of the GPT closure: units, sets of local effects of Alice and Bob, a set of
bipartite states and a set of bipartite effects. -/
structure ClosureData (VA W : Type*) [NormedAddCommGroup VA] [NormedSpace ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- Alice's unit. -/
  oneA : VA
  /-- Bob's unit. -/
  oneB : W →L[ℝ] ℝ
  /-- Alice's local effects. -/
  effA : Set VA
  /-- Bob's local effects. -/
  effB : Set (W →L[ℝ] ℝ)
  /-- Bipartite states. -/
  states : Set (VA →L[ℝ] W)
  /-- Bipartite effects. -/
  effects : Set (W →L[ℝ] VA)

namespace ClosureData

variable (Δ : ClosureData VA W)

/-- A theory admits the data `Δ`: same units, contains the data, closed under the operations. -/
def Admits (T : Theory VA W) : Prop :=
  T.oneA = Δ.oneA ∧ T.oneB = Δ.oneB ∧ Δ.effA ⊆ T.PA ∧ Δ.effB ⊆ T.PB ∧
    Δ.states ⊆ T.D2 ∧ Δ.effects ⊆ T.P2 ∧ T.ClosedUnderOps

/-- The **GPT closure** of the data (Sec. I A 1): the smallest theory, componentwise, among all
theories with the given units that contain the data and are closed under the operations of
Algorithm 1 of [13] (symmetrization omitted). Each cone is the intersection of the corresponding
cones of all admitting theories (the whole spaces form one such theory). -/
def closure : Theory VA W where
  oneA := Δ.oneA
  oneB := Δ.oneB
  PA := {x | ∀ T : Theory VA W, Δ.Admits T → x ∈ T.PA}
  PB := {x | ∀ T : Theory VA W, Δ.Admits T → x ∈ T.PB}
  DA := {x | ∀ T : Theory VA W, Δ.Admits T → x ∈ T.DA}
  DB := {x | ∀ T : Theory VA W, Δ.Admits T → x ∈ T.DB}
  P2 := {x | ∀ T : Theory VA W, Δ.Admits T → x ∈ T.P2}
  D2 := {x | ∀ T : Theory VA W, Δ.Admits T → x ∈ T.D2}

end ClosureData

end OpCharQT


