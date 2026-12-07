-- Prove2me | Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup
-- name    : OpCharQT_Semigroup
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:11.486253+00:00
-- url     : https://prove2.me/theorems/bdae6b5a-3cfb-5c19-8fbf-58aac2d8c3a9
-- title:
--   The teleportation semigroup $\bar S$, the group $G_P$, $\bar\vartheta$, $\Pi_\varphi$, $\varphi$, the restriction of Lemma 7 and the effective GPT
-- statement:
--   1. $S=\{\tilde\Lambda^{(\vec 0_N)}_{\vec\mu}\mid N\ge1\}$ and its closure $\bar S$ in $\mathrm{End}(W)$.
--   2. Right ideals of a subsemigroup $T$ (nonempty $R\subseteq T$ with $RT\subseteq R$), minimal right ideals, idempotents lying in a minimal right ideal, and $G_P=PTP$.
--   3. The extension $\bar\vartheta:\bar S\to\mathbb Z_2^2$: a point of $\bar S$ receives the value $\mu$ whose class $\{\tilde\Lambda^{(\vec 0_N)}_{\vec\mu}\mid\vartheta(\vec\mu)=\mu\}$ has it as a limit point (Lemma 11 asserts uniqueness); $\ker\vartheta=\{g\in G_P\mid\bar\vartheta(g)=0\}$.
--   4. A normalized Haar measure $m$ of a compact group $K$ with identity $P$, as a probability measure on $\mathrm{End}(W)$ concentrated on $K$ and invariant under left multiplication by $K$; $\Pi_\varphi=\int g\,dm(g)$ (Eq. (12)); $\varphi(\mu)=\Pi_\varphi(P\tilde\Lambda^{(0)}_\mu P)\Pi_\varphi$; $\Pi_\pi=\hat\rho^{-1}\Pi_\varphi\hat\rho$.
--   5. The restricted objects of Theorem 14: $A_\nu\mapsto\Pi_\pi A_\nu$, $B_\alpha\mapsto\Pi_\varphi^tB_\alpha$, $\hat\rho\mapsto\Pi_\varphi\hat\rho\Pi_\pi$, $\hat\phi^{(r)}_\mu\mapsto\Pi_\pi\hat\phi^{(r)}_\mu\Pi_\varphi$, and the **effective GPT**, the GPT closure of the restricted objects.
--   6. The restriction of Lemma 7 to a complement $U$ of $\ker\hat\rho$ and to $\mathrm{img}\,\hat\rho$: $\hat\rho\mapsto\tilde\rho$, $\hat\phi\mapsto\pi\hat\phi\iota$, Alice's effects $e\mapsto\pi e$, Bob's effects $f\mapsto f\circ\iota$.
--
--   These objects carry the paper's passage from teleportation correlations to the compact group $G_P$, the representation $\varphi$ of $\mathbb Z_2^2$ and the effective GPT.
--
--   **Formalization Note** The topology of $\mathrm{End}(W)$ is the norm topology and its measurable structure the Borel one. The paper's restriction "$A_\nu\mapsto A_\nu\iota$, $B_\alpha\mapsto\pi B_\alpha$" (Lemma 7) has the letters exchanged relative to the spaces the maps act on; the restriction here applies $\pi$ to Alice's effects and $\iota$ to Bob's.
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Sec. III D, pp. 6-9 (Corollary 6, Lemma 7, Theorem 9, Lemma 11, Eqs. (11)-(12), Theorem 14); Sec. IV, p. 10

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment

set_option autoImplicit false

/-!
# The teleportation semigroup, its compact group, and the effective GPT

arXiv:2610.03694v2, Sec. III D (pp. 6–9) and Sec. IV (p. 10).

* `S = {Λ̃^{(0_N)}_{μ⃗} | N ≥ 1}` and its closure `S̄` in `End(W)` (`W = V_B*`), p. 6–7;
* minimal right ideals, idempotents and `G_P = P S̄ P` (Theorem 9, p. 7);
* the extension `ϑ̄ : S̄ → ℤ₂²` of `ϑ` (Lemma 11, p. 7), assigning to a limit point the limiting
  value of `ϑ`;
* the Haar projection `Π_φ = ∫_{ker ϑ} g dm(g)` (Eq. (12)), the map `φ` (p. 8),
  `Π_π = ρ̂⁻¹ Π_φ ρ̂` (p. 9);
* the restriction of Lemma 7 (p. 6–7) and the restricted ("effective") objects of Theorem 14
  (p. 9), whose GPT closure is the effective GPT.

The topology on `W →L[ℝ] W` is the norm topology (unique, `W` being finite-dimensional), and its
measurable structure is the Borel one.
-/

noncomputable section

namespace OpCharQT

open MeasureTheory

/-- `R` is a right ideal of the subsemigroup `T`: nonempty, `R ⊆ T`, and `R T ⊆ R`. -/
def IsRightIdealIn {M : Type*} [Mul M] (T R : Set M) : Prop :=
  R.Nonempty ∧ R ⊆ T ∧ ∀ x ∈ R, ∀ t ∈ T, x * t ∈ R

/-- `R` is a minimal right ideal of `T`: a right ideal containing no smaller right ideal. -/
def IsMinimalRightIdealIn {M : Type*} [Mul M] (T R : Set M) : Prop :=
  IsRightIdealIn T R ∧ ∀ R', IsRightIdealIn T R' → R' ⊆ R → R' = R

/-- `P` is an idempotent lying in some minimal right ideal of `T` (Theorem 9). -/
def IsMinIdempotent {M : Type*} [Mul M] (T : Set M) (P : M) : Prop :=
  P * P = P ∧ ∃ R, IsMinimalRightIdealIn T R ∧ P ∈ R

/-- `G_P := P T P` (Theorem 9). -/
def GP {M : Type*} [Mul M] (T : Set M) (P : M) : Set M := {g | ∃ x ∈ T, g = P * x * P}

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace Instance

variable (I : Instance VA W)

/-- The semigroup `S := {Λ̃^{(ζ)}_{μ⃗} | ζ ∈ Z₀}` of normalized all-zero teleportation maps,
`Z₀ = {0_N | N ≥ 1}` (Corollary 6, p. 6). -/
def S : Set (W →L[ℝ] W) := {x | ∃ μs : List Z22, μs ≠ [] ∧ x = I.normChain (zeros μs)}

/-- The closure `S̄` of `S` in `End(W)` (Lemma 8, p. 7). -/
def Sbar : Set (W →L[ℝ] W) := _root_.closure I.S

/-- The elements of `S` coming from outcome lists with `ϑ(μ⃗) = μ`. -/
def Smu (μ : Z22) : Set (W →L[ℝ] W) :=
  {x | ∃ μs : List Z22, μs ≠ [] ∧ vartheta μs = μ ∧ x = I.normChain (zeros μs)}

open Classical in
/-- The extension `ϑ̄ : S̄ → ℤ₂²` of `ϑ` (Lemma 11, p. 7): a point of `S̄` is assigned the
value `μ` whose class `{Λ̃^{(0_N)}_{μ⃗} | ϑ(μ⃗) = μ}` has it as a limit point ("assign the
limiting value of `ϑ(μ⃗)` to the limit point"); `0` off `S̄`. Lemma 11 states that this value is
unique on `S̄`. -/
def thetaBar (x : W →L[ℝ] W) : Z22 :=
  if h : ∃ μ, x ∈ _root_.closure (I.Smu μ) then h.choose else 0

/-- `ker ϑ ⊆ G_P` (p. 7). -/
def kerTheta (P : W →L[ℝ] W) : Set (W →L[ℝ] W) := {g | g ∈ GP I.Sbar P ∧ I.thetaBar g = 0}

/-- `m` is the normalized Haar measure of the compact group `K` (with identity `P`), as a measure
on `End(W)`: a probability measure concentrated on `K` and invariant under left multiplication
by every element of `K`. -/
def IsHaarProb (K : Set (W →L[ℝ] W)) (m : Measure (W →L[ℝ] W)) : Prop :=
  IsProbabilityMeasure m ∧ m Kᶜ = 0 ∧ ∀ g ∈ K, m.map (fun x => g * x) = m

/-- The projection `Π_φ := ∫_{ker ϑ} g dm(g)` (Eq. (12), p. 7). -/
def PiPhi (m : Measure (W →L[ℝ] W)) : W →L[ℝ] W := ∫ x, x ∂m

/-- `φ(μ) := Π_φ g_μ Π_φ` with the representative `g_μ = P Λ̃⁽⁰⁾_μ P ∈ G_P` (p. 8; the
transversal used in the proof of Theorem 13). -/
def phiRep (P : W →L[ℝ] W) (m : Measure (W →L[ℝ] W)) (μ : Z22) : W →L[ℝ] W :=
  PiPhi m * (P * I.normChain [((0 : Fin 3), μ)] * P) * PiPhi m

/-- `Π_π := ρ̂⁻¹ Π_φ ρ̂` (p. 9), for a two-sided inverse `ρinv` of `ρ̂`. -/
def PiPi (ρinv : W →L[ℝ] VA) (m : Measure (W →L[ℝ] W)) : VA →L[ℝ] VA :=
  ρinv.comp ((PiPhi m).comp I.ρ)

/-- The restricted objects of Theorem 14 (p. 9): `A_ν ↦ Π_π A_ν`, `B_α ↦ Π_φᵗ B_α`,
`ρ̂ ↦ Π_φ ρ̂ Π_π`, `ϕ̂⁽ʳ⁾_μ ↦ Π_π ϕ̂⁽ʳ⁾_μ Π_φ` (and correspondingly for the effects `e_s, f_t`
and the units, so that `A_ν, B_α` of the new instance are `Π_π A_ν`, `B_α ∘ Π_φ`). -/
def effective (ρinv : W →L[ℝ] VA) (m : Measure (W →L[ℝ] W)) : Instance VA W where
  θ := I.θ
  oneA := I.PiPi ρinv m I.oneA
  oneB := I.oneB.comp (PiPhi m)
  e := fun s => I.PiPi ρinv m (I.e s)
  f := fun t => (I.f t).comp (PiPhi m)
  ρ := (PiPhi m).comp (I.ρ.comp (I.PiPi ρinv m))
  φ := fun r μ => (I.PiPi ρinv m).comp ((I.φ r μ).comp (PiPhi m))

/-- The **effective GPT** (Theorem 14, p. 9): the GPT closure of the restricted objects. -/
def effectiveGPT (ρinv : W →L[ℝ] VA) (m : Measure (W →L[ℝ] W)) : Theory VA W :=
  (I.effective ρinv m).closure

/-! ### The restriction of Lemma 7 -/

/-- `img ρ̂ ⊆ W` (`W = V_B*`). -/
abbrev rangeρ : Submodule ℝ W := LinearMap.range (I.ρ : VA →ₗ[ℝ] W)

/-- The projection `π : VA → U` onto a complement `U` of `ker ρ̂` along `ker ρ̂` (Lemma 7). -/
def projU (U : Submodule ℝ VA) (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) :
    VA →L[ℝ] U :=
  LinearMap.toContinuousLinearMap (Submodule.projectionOnto U _ hU)

/-- `ρ̃ : U → img ρ̂`, the restriction of `ρ̂` (Lemma 7). -/
def rhoTilde (U : Submodule ℝ VA) : U →L[ℝ] I.rangeρ :=
  (I.ρ.comp U.subtypeL).codRestrict I.rangeρ (fun _ => LinearMap.mem_range_self _ _)

/-- The restricted instance of Lemma 7 on `U` and `img ρ̂`: `ρ̂ ↦ ρ̃`, `ϕ̂⁽ʳ⁾_μ ↦ π ϕ̂⁽ʳ⁾_μ ι`,
Alice's effects `e ↦ π e`, Bob's effects `f ↦ f ∘ ι` (`ι : img ρ̂ → W` the inclusion). -/
def restrict (U : Submodule ℝ VA) (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) :
    Instance U I.rangeρ where
  θ := I.θ
  oneA := I.projU U hU I.oneA
  oneB := I.oneB.comp I.rangeρ.subtypeL
  e := fun s => I.projU U hU (I.e s)
  f := fun t => (I.f t).comp I.rangeρ.subtypeL
  ρ := I.rhoTilde U
  φ := fun r μ => (I.projU U hU).comp ((I.φ r μ).comp I.rangeρ.subtypeL)

end Instance

end OpCharQT


