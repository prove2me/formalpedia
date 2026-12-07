-- Prove2me | Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
-- name    : OpCharQT_Experiment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:06.635392+00:00
-- url     : https://prove2.me/theorems/582dd65f-b477-53bc-90c3-3409c1529c21
-- title:
--   An instance of the qubit group generator experiment, the teleportation hierarchy and Condition 1
-- statement:
--   An **instance** of the qubit group generator experiment consists of the angle $\theta$, units $\mathbb 1_A,\mathbb 1_B$, Alice's and Bob's effects $e_s,f_t$ ($s,t\in\mathbb Z_3$), a bipartite state $\hat\rho:V_A\to W$ and Erwin's effects $\hat\phi^{(r)}_\mu:W\to V_A$ ($r\in\mathbb Z_3$, $\mu\in\mathbb Z_2^2$).
--
--   1. Observables $A_s=e_s-\neg e_s=2e_s-\mathbb 1$, $B_t=2f_t-\mathbb 1$, $A_3=\mathbb 1_A$, $B_3=\mathbb 1_B$.
--   2. Teleportation maps $\Lambda^{(r)}_\mu=\hat\rho\hat\phi^{(r)}_\mu:W\to W$ (Eq. (5)) and, for settings and outcomes $(r_1,\mu_1),\dots,(r_N,\mu_N)$ of $N$ Erwins using IID copies of $\rho$, $\Lambda^{(\vec r)}_{\vec\mu}=\Lambda^{(r_N)}_{\mu_N}\cdots\Lambda^{(r_1)}_{\mu_1}$; the probability $p(\vec\mu|\vec r)=\Lambda^{(\vec r)}_{\vec\mu}\hat\rho(\mathbb 1)(\mathbb 1)$; the normalized map $\tilde\Lambda=\Lambda/p$; and the product of individually normalized maps $\prod_{i=N}^{1}\Lambda^{(r_i)}_{\mu_i}/p(\mu_i|r_i)$.
--   3. Zero-padded settings $\vec 0_{n_1}\circ r\circ\vec 0_{n_2}$ with outcomes $\vec m_1\circ\mu\circ\vec m_2$ (Eq. (2)), and all-zero settings $\vec 0_N$.
--   4. **Condition 1** in the form Eq. (8): $\hat\rho(A_\nu)(B_\alpha)=(C^{(0)}_{00})_{\nu\alpha}$ and, for every zero-padded setting,
--   $$\Lambda^{(\vec\zeta)}_{\vec\mu}\hat\rho(A_\nu)(B_\alpha)=p(\vec\mu|\vec\zeta)\,\big(K_{\vartheta(\vec m_1)}C^{(r)}_\mu K_{\vartheta(\vec m_2)}\big)_{\nu\alpha}.$$
--   5. The measurement condition $\sum_\mu\phi^{(r)}_\mu=\mathbb 1\otimes\mathbb 1$; the instance lies in a GPT $G$ (same units, $e_s\in E_A(1)$, $f_t\in E_B(1)$, $\phi^{(r)}_\mu\in P(2)$, $\rho\in S(2)$); and the GPT closure of the experiment's data ($e_s,\neg e_s,f_t,\neg f_t,\rho,\phi^{(r)}_\mu$).
--
--   Condition 1 encodes that the correlations of the group generator experiment are stable under iterated teleportation; it is the hypothesis of every result of the mission.
--
--   **Formalization Note** The level-$N$ correlation $\Lambda^{(\vec\zeta)}_{\vec\mu}\hat\rho(A_\nu)(B_\alpha)$ is $B_\alpha$ applied to the composite of teleportation maps applied to $\hat\rho(A_\nu)$; the first Erwin's map acts first. Condition 1 is stated without dividing by $p$.
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Sec. II, pp. 2-3; Definition 1 and Condition 1, p. 4; Sec. III C, Eqs. (3)-(8), p. 5

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT

set_option autoImplicit false

/-!
# An instance of the qubit group generator experiment and the teleportation hierarchy

arXiv:2610.03694v2, Sec. II (pp. 2–3), Sec. III A–C (pp. 4–5).

An instance consists of the angle `θ`, Alice's and Bob's units and three two-outcome effects
each (`A_s = e_s − ¬e_s = 2e_s − 1`, `B_t = 2f_t − 1`, `A₃ = B₃ = 1`), the bipartite preparation
`ρ` (as `ρ̂ : VA → W`, Eq. (3)) and Erwin's effects `ϕ⁽ʳ⁾_μ` (as `ϕ̂⁽ʳ⁾_μ : W → VA`, Eq. (4)).
IID copies of `ρ` are used in every level `T_N` (Sec. III B); a level-`N` loop is the composite
`Λ^{(r_N)}_{μ_N} ∘ ⋯ ∘ Λ^{(r_1)}_{μ_1}` of teleportation maps `Λ⁽ʳ⁾_μ = ρ̂ ∘ ϕ̂⁽ʳ⁾_μ` (Eq. (5)),
the first Erwin acting first.
-/

noncomputable section

namespace OpCharQT

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The data of one instance of the qubit group generator experiment (Sec. II, Fig. 1). -/
structure Instance (VA W : Type*) [NormedAddCommGroup VA] [NormedSpace ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  /-- The rotation angle `θ` of the experiment. -/
  θ : ℝ
  /-- Alice's unit effect. -/
  oneA : VA
  /-- Bob's unit effect. -/
  oneB : W →L[ℝ] ℝ
  /-- Alice's effects `e_s` (outcome `+1` of setting `s ∈ ℤ₃`). -/
  e : Fin 3 → VA
  /-- Bob's effects `f_t` (outcome `+1` of setting `t ∈ ℤ₃`). -/
  f : Fin 3 → (W →L[ℝ] ℝ)
  /-- The bipartite preparation `ρ`, as `ρ̂ : VA → W`, `e ↦ ρ(e ⊗ ·)`. -/
  ρ : VA →L[ℝ] W
  /-- Erwin's effects `ϕ⁽ʳ⁾_μ`, as `ϕ̂⁽ʳ⁾_μ : W → VA`, `σ ↦ (σ ⊗ ·)(ϕ⁽ʳ⁾_μ)`. -/
  φ : Fin 3 → Z22 → (W →L[ℝ] VA)

namespace Instance

variable (I : Instance VA W)

/-- Alice's observables `A₀, A₁, A₂` (`A_s = e_s − ¬e_s = 2e_s − 1`) and `A₃ = 1`. -/
def A (ν : Fin 4) : VA :=
  if h : (ν : ℕ) < 3 then (2 : ℝ) • I.e ⟨ν, h⟩ - I.oneA else I.oneA

/-- Bob's observables `B₀, B₁, B₂` (`B_t = 2f_t − 1`) and `B₃ = 1`. -/
def B (α : Fin 4) : W →L[ℝ] ℝ :=
  if h : (α : ℕ) < 3 then (2 : ℝ) • I.f ⟨α, h⟩ - I.oneB else I.oneB

/-- Erwin's teleportation map `Λ⁽ʳ⁾_μ := ρ̂ ϕ̂⁽ʳ⁾_μ : W → W` (Eq. (5)). -/
def Λ (r : Fin 3) (μ : Z22) : W →L[ℝ] W := I.ρ.comp (I.φ r μ)

/-- The teleportation map of a chain of Erwins with settings and outcomes
`[(r₁, μ₁), …, (r_N, μ_N)]`: `Λ^{(r_N)}_{μ_N} ⋯ Λ^{(r_1)}_{μ_1}` (p. 5; the first Erwin acts
first). -/
def chain : List (Fin 3 × Z22) → (W →L[ℝ] W)
  | [] => 1
  | x :: l => chain l * I.Λ x.1 x.2

/-- `p(μ⃗|r⃗) := Λ^{(r⃗)}_{μ⃗} ρ̂(1)(1)` (p. 5). -/
def prob (l : List (Fin 3 × Z22)) : ℝ := I.oneB (I.chain l (I.ρ I.oneA))

/-- The normalized teleportation map `Λ̃ := Λ / p` (p. 6). -/
def normChain (l : List (Fin 3 × Z22)) : W →L[ℝ] W := (I.prob l)⁻¹ • I.chain l

/-- The individually normalized teleportation map `Λ⁽ʳ⁾_μ / p(μ|r)`. -/
def normSingle (r : Fin 3) (μ : Z22) : W →L[ℝ] W := (I.prob [(r, μ)])⁻¹ • I.Λ r μ

/-- `∏_{i=N}^{1} (Λ^{(rᵢ)}_{μᵢ} / p(μᵢ|rᵢ))` (Theorem 16, p. 11): the product of the individually
normalized maps, the first list entry acting first (standing rightmost). -/
def normProd (l : List (Fin 3 × Z22)) : W →L[ℝ] W :=
  (l.map fun x => I.normSingle x.1 x.2).reverse.prod

/-- Zero-padded settings with outcomes (Eq. (2), p. 4): settings `0_{n₁} ∘ r ∘ 0_{n₂}` with
outcomes `m₁ ∘ μ ∘ m₂`, where `n₁ = len m₁`, `n₂ = len m₂`. -/
def zp (m₁ : List Z22) (r : Fin 3) (μ : Z22) (m₂ : List Z22) : List (Fin 3 × Z22) :=
  m₁.map (fun a => ((0 : Fin 3), a)) ++ (r, μ) :: m₂.map (fun a => ((0 : Fin 3), a))

/-- Settings `0_N` with outcomes `μ⃗` (the set `Z₀`, p. 6). -/
def zeros (μs : List Z22) : List (Fin 3 × Z22) := μs.map (fun a => ((0 : Fin 3), a))

/-- **Condition 1** (p. 4), in the unconditional form Eq. (8) (p. 5):
1. `T₀`: `ρ̂(A_ν)(B_α) = (C⁽⁰⁾₀₀)_{να}`;
2. for every zero-padded setting `ζ = 0_{n₁} ∘ r ∘ 0_{n₂}` (length `N ≥ 1`) and outcome
   `m₁ ∘ μ ∘ m₂`: `Λ^{(ζ)}_{μ⃗} ρ̂(A_ν)(B_α) = p(μ⃗|ζ) (K_{ϑ(m₁)} C⁽ʳ⁾_μ K_{ϑ(m₂)})_{να}`. -/
def Condition1 : Prop :=
  (∀ ν α : Fin 4, I.B α (I.ρ (I.A ν)) = C I.θ 0 0 ν α) ∧
  ∀ (m₁ : List Z22) (r : Fin 3) (μ : Z22) (m₂ : List Z22) (ν α : Fin 4),
    I.B α (I.chain (zp m₁ r μ m₂) (I.ρ (I.A ν))) =
      I.prob (zp m₁ r μ m₂) * corrTarget I.θ m₁ r μ m₂ ν α

/-- Erwin's effects form a measurement for each setting: `∑_μ ϕ⁽ʳ⁾_μ = 1 ⊗ 1` (p. 5). -/
def MeasCond : Prop := ∀ r : Fin 3, ∑ μ : Z22, I.φ r μ = I.oneB.smulRight I.oneA

/-- The instance lives in the GPT `G`: the units are `G`'s units, `e_s`, `f_t` are effects,
the `ϕ⁽ʳ⁾_μ` are bipartite effects forming measurements, and `ρ` is a bipartite state. -/
def InGPT (G : Theory VA W) : Prop :=
  I.oneA = G.oneA ∧ I.oneB = G.oneB ∧ (∀ s, I.e s ∈ G.EA) ∧ (∀ t, I.f t ∈ G.EB) ∧
    (∀ r μ, I.φ r μ ∈ G.P2) ∧ I.MeasCond ∧ I.ρ ∈ G.S2

/-- The states and effects that go into the specification of the experiment: the units, the
effects `e_s, ¬e_s, f_t, ¬f_t`, the state `ρ` and Erwin's effects. -/
def data : ClosureData VA W where
  oneA := I.oneA
  oneB := I.oneB
  effA := Set.range I.e ∪ Set.range (fun s => I.oneA - I.e s)
  effB := Set.range I.f ∪ Set.range (fun t => I.oneB - I.f t)
  states := {I.ρ}
  effects := Set.range (fun p : Fin 3 × Z22 => I.φ p.1 p.2)

/-- The GPT closure of the experiment's states and effects (Sec. I A 1, Sec. III, p. 3). -/
def closure : Theory VA W := I.data.closure

end Instance

end OpCharQT


