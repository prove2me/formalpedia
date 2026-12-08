-- Prove2me | Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
-- name    : FTQLPhases_Phases
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:06.381999+00:00
-- url     : https://prove2.me/theorems/ff025681-c1fd-5a69-8ba8-7354cca059b9
-- title:
--   Encoded information and Eq. (12), recovery channels, recoverability, fault tolerance, FTQL phases, stability, FTQL triviality, LC phases of sets (Definitions 3, 6-11, Section IV C)
-- statement:
--   Decoding maps $D:S(H)\to S(H_{\log})$ are channels (Definition 3). $\Lambda:\Sigma_1\to\Sigma_2$ if every $\Lambda(\rho_1)$ is $\approx$ some $\rho_2\in\Sigma_2$; $\Lambda_1,\Lambda_2$ reverse each other w.r.t. $\Omega$ if $D_2\circ\Lambda_1\approx D_1$ on $\Sigma_1$ and $D_1\circ\Lambda_2\approx D_2$ on $\Sigma_2$ (Eq. (12)).
--
--   **Definition 6.** $R$ is a recovery channel for $(\Sigma,D)$ if $R(\rho)\in\Sigma$ for every state and $D\circ R\approx D$ on $\Sigma$. **Definition 7.** $N$ is $R$-recoverable if $\sup_{\rho\in\Sigma}\|D(\rho)-D\circ R\circ N(\rho)\|_1=1/\Omega(\mathrm{poly}(n))$. **Definition 8.** $\Lambda:\Sigma_1\to\Sigma_2$ is fault tolerant given $D_2$ against $(N_\tau,M_\zeta)$ if there are $\tau^\star,\zeta^\star>0$ independent of $n$ and a continuous $\eta$ with $\eta(0,0)=0$ such that for $\tau<\tau^\star$, $\zeta<\zeta^\star$ there is one recovery channel $R_2$ for $\Sigma_2$ such that every noisy realization in $(N_\tau,M_\zeta)$ has a residual channel $\tilde N\in N_{\eta(\tau,\zeta)}$ (independent of the input) with $\Lambda^N(\rho_1)\approx\tilde N\circ\Lambda(\rho_1)$ on $\Sigma_1$ and $\tilde N$ $R_2$-recoverable. **Definition 9.** $\Sigma_1\sim\Sigma_2$ if shallow QL circuits ($r_i\ell_i=O(\mathrm{polylog}(n))$) $\Lambda_1:\Sigma_1\to\Sigma_2$, $\Lambda_2:\Sigma_2\to\Sigma_1$ satisfy Eq. (12) and are both fault tolerant. **Definition 10.** $\Sigma$ is stable if one recovery channel $R$ and $\lambda^\star>0$ make $L_{\lambda^\star}$ $R$-recoverable. **Definition 11.** $\Sigma$ is FTQL trivial if a region $A$ with $|A|=O(1)$ and a fixed state $\sigma_B$ on its complement give $\rho\approx\rho_A\otimes\sigma_B$ for all $\rho\in\Sigma$. **Section IV C.** $\Sigma_1,\Sigma_2$ are in the same LC phase if property 1 of Definition 9 holds for shallow locally reversible LC circuits.
--
--   **Formalization Note** "For all $\rho\in\Sigma$, $X\approx Y$" is read uniformly over $\Sigma$. In Definition 8, $\tau\in(0,\tau^\star)$ (classes are indexed by $\tau\in(0,1)$), $\zeta\in[0,\zeta^\star)$, and $\eta$ is continuous and nonnegative on $[0,\tau^\star)\times[0,\zeta^\star)$ ($\eta$ is a noise strength; strengths lie in $[0,1)$, p. 6). For a single state (Section III D) the decoding map is the trace into a one-dimensional logical space.
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Definition 3 and Eq. (12), pp. 5-6; Definitions 6-10, pp. 8-9; Definition 11, p. 11; Section IV C, p. 11

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits

/-!
# Encoded information, recovery, fault tolerance, FTQL phases, stability, triviality, LC phases

Coane, Gu, Kubica, arXiv:2609.39879v1, Definition 3 and Eq. (12) (pp. 5-6), Definitions 6-10
(pp. 8-9), Definition 11 (p. 11), Section IV C (p. 11).

**Formalization Note.**
* Every object is a family over `k`; `n k = |V k|`; `≈` is `1/Ω(poly(n))` closeness in trace norm.
  Statements "for all `ρ ∈ Σ`, `X(ρ) ≈ Y(ρ)`" are read uniformly over `Σ` (`UnifSmall`), the form
  Definition 7 writes with `sup`.
* Decoding maps are channels `D k : S(H_k) → S(H_log)` into a fixed logical space `Lg`.
* `MapsTo Λ Σ₁ Σ₂` is `Λ : Σ₁ → Σ₂` (every `Λ(ρ₁)` is `≈` some state of `Σ₂`);
  `ReverseEachOther` is Eq. (12).
* Definition 8 (`IsFTWith` with given critical strengths and residual-strength function,
  `IsFaultTolerant` with them existentially quantified): `τ⋆, ζ⋆ > 0` independent of `n`, `η`
  continuous on `[0, τ⋆) × [0, ζ⋆)` with `η(0,0) = 0`, and nonnegative there (`η` is a noise
  strength; classes are indexed by strengths in `[0, 1)`, p. 6); for every `τ ∈ (0, τ⋆)`, `ζ ∈ [0, ζ⋆)`
  there is one recovery channel `R₂` for `Σ₂` such that every noisy realization in
  `(𝒩_τ, M_ζ)` has a residual channel `Ñ ∈ 𝒩_{η(τ,ζ)}`, independent of the input state, with
  `Λ^N(ρ₁) ≈ Ñ ∘ Λ(ρ₁)` on `Σ₁` and `Ñ` `R₂`-recoverable. (Classes are indexed by `τ ∈ (0, 1)` in
  Definition 5, hence `τ > 0`; `ζ = 0` is noiseless measurement.) The mapping property
  `Λ : Σ₁ → Σ₂` is stated separately.
* Definition 9 (`FTQLEquiv`): shallow (`r_i ℓ_i = O(polylog n)`) QL circuits in both directions
  that map the sets into each other, satisfy Eq. (12), and are fault tolerant.
* Section IV C (`LCEquiv`): property 1 of Definition 9 by shallow locally reversible LC circuits.
-/

open Matrix

namespace FTQLPhases

variable {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d]
variable {Lg : Type} [Fintype Lg] [DecidableEq Lg]

/-- `Σ` is a family of convex sets of states. -/
def IsConvexStates (Sig : ∀ k, Set (Op (V k) d)) : Prop :=
  ∀ k, Convex ℝ (Sig k) ∧ ∀ ρ ∈ Sig k, IsState ρ

/-- `D` is a family of decoding maps (channels into the logical space), Definition 3. -/
def IsDecoding (D : ∀ k, SupOp (Cfg (V k) d) Lg) : Prop := ∀ k, IsChannel (D k)

/-- `Λ : Σ₁ → Σ₂`: every `Λ(ρ₁)`, `ρ₁ ∈ Σ₁`, is `≈` some `ρ₂ ∈ Σ₂` (p. 6), uniformly. -/
def MapsTo (Λ : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d)) (S₁ S₂ : ∀ k, Set (Op (V k) d)) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k, ∀ ρ ∈ S₁ k, ∃ ρ₂ ∈ S₂ k,
    trDist (Λ k ρ) ρ₂ ≤ C * ((famSize V k : ℝ) + 1) ^ (-c)

/-- Eq. (12): `Λ₁` and `Λ₂` reverse each other with respect to `Ω`. -/
def ReverseEachOther (Λ₁ Λ₂ : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d))
    (S₁ S₂ : ∀ k, Set (Op (V k) d)) (D₁ D₂ : ∀ k, SupOp (Cfg (V k) d) Lg) : Prop :=
  UnifSmall (famSize V) S₁ (fun k ρ => trDist (D₂ k (Λ₁ k ρ)) (D₁ k ρ)) ∧
  UnifSmall (famSize V) S₂ (fun k ρ => trDist (D₁ k (Λ₂ k ρ)) (D₂ k ρ))

/-- Definition 6: `R` is a recovery channel for `Σ` and `D`. -/
def IsRecovery (Sig : ∀ k, Set (Op (V k) d)) (D : ∀ k, SupOp (Cfg (V k) d) Lg)
    (R : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d)) : Prop :=
  (∀ k, IsChannel (R k)) ∧ (∀ k (ρ : Op (V k) d), IsState ρ → R k ρ ∈ Sig k) ∧
  UnifSmall (famSize V) Sig (fun k ρ => trDist (D k (R k ρ)) (D k ρ))

/-- Definition 7: `N` acting on `Σ` with `D` is `R`-recoverable,
`sup_{ρ ∈ Σ} ‖D(ρ) − D ∘ R ∘ N(ρ)‖₁ = 1/Ω(poly(n))`. -/
def IsRecoverable (Sig : ∀ k, Set (Op (V k) d)) (D : ∀ k, SupOp (Cfg (V k) d) Lg)
    (R N : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d)) : Prop :=
  UnifSmall (famSize V) Sig (fun k ρ => trDist (D k ρ) (D k (R k (N k ρ))))

/-- Definition 8 with given critical strengths `τs, ζs` and residual strength `η`. -/
def IsFTWith (Λ : ∀ k, QLCircuit (V k) d) (S₁ S₂ : ∀ k, Set (Op (V k) d))
    (D₂ : ∀ k, SupOp (Cfg (V k) d) Lg) (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d)))
    (τs ζs : ℝ) (η : ℝ → ℝ → ℝ) : Prop :=
  ∀ τ ζ : ℝ, 0 < τ → τ < τs → 0 ≤ ζ → ζ < ζs →
    ∃ R₂ : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d), IsRecovery S₂ D₂ R₂ ∧
      ∀ N : ∀ k, (Λ k).Noise, (∀ k, (Λ k).NoiseIn (𝒩 τ k) ζ (N k)) →
        ∃ Nt : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d), (∀ k, Nt k ∈ 𝒩 (η τ ζ) k) ∧
          UnifSmall (famSize V) S₁
            (fun k ρ => trDist ((Λ k).noisy (N k) ρ) (Nt k ((Λ k).apply ρ))) ∧
          IsRecoverable S₂ D₂ R₂ Nt

/-- Admissible critical strengths and residual-strength function (Definition 8). -/
def IsCritData (τs ζs : ℝ) (η : ℝ → ℝ → ℝ) : Prop :=
  0 < τs ∧ 0 < ζs ∧ ContinuousOn (Function.uncurry η) (Set.Ico 0 τs ×ˢ Set.Ico 0 ζs) ∧
    η 0 0 = 0 ∧ ∀ τ ζ : ℝ, 0 ≤ τ → τ < τs → 0 ≤ ζ → ζ < ζs → 0 ≤ η τ ζ

/-- Definition 8: `Λ` is fault tolerant, given `D₂`, against `(𝒩_τ, M_ζ)`. -/
def IsFaultTolerant (Λ : ∀ k, QLCircuit (V k) d) (S₁ S₂ : ∀ k, Set (Op (V k) d))
    (D₂ : ∀ k, SupOp (Cfg (V k) d) Lg)
    (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d))) : Prop :=
  ∃ (τs ζs : ℝ) (η : ℝ → ℝ → ℝ), IsCritData τs ζs η ∧ IsFTWith Λ S₁ S₂ D₂ 𝒩 τs ζs η

/-- Definition 9: `Σ₁ ∼ Σ₂` (same FTQL phase) w.r.t. `D₁, D₂` and `(𝒩_τ, M_ζ)`. -/
def FTQLEquiv (G : ∀ k, SimpleGraph (V k)) (S₁ S₂ : ∀ k, Set (Op (V k) d))
    (D₁ D₂ : ∀ k, SupOp (Cfg (V k) d) Lg)
    (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d))) : Prop :=
  ∃ (Λ₁ Λ₂ : ∀ k, QLCircuit (V k) d) (r₁ ℓ₁ r₂ ℓ₂ : ℕ → ℕ),
    IsQLCircuit G Λ₁ r₁ ℓ₁ S₁ ∧ IsQLCircuit G Λ₂ r₂ ℓ₂ S₂ ∧
    PolylogBounded (famSize V) (fun k => (r₁ k * ℓ₁ k : ℕ)) ∧
    PolylogBounded (famSize V) (fun k => (r₂ k * ℓ₂ k : ℕ)) ∧
    MapsTo (fun k => (Λ₁ k).apply) S₁ S₂ ∧ MapsTo (fun k => (Λ₂ k).apply) S₂ S₁ ∧
    ReverseEachOther (fun k => (Λ₁ k).apply) (fun k => (Λ₂ k).apply) S₁ S₂ D₁ D₂ ∧
    IsFaultTolerant Λ₁ S₁ S₂ D₂ 𝒩 ∧ IsFaultTolerant Λ₂ S₂ S₁ D₁ 𝒩

/-- Definition 10: `Σ` with `D` is stable: one recovery channel `R` and `λ⋆ > 0` (independent of
`n`) such that every noise family in `L_{λ⋆}` is `R`-recoverable. -/
def IsStable (Sig : ∀ k, Set (Op (V k) d)) (D : ∀ k, SupOp (Cfg (V k) d) Lg) : Prop :=
  ∃ R : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d), IsRecovery Sig D R ∧
    ∃ lam : ℝ, 0 < lam ∧ ∀ N : ∀ k, SupOp (Cfg (V k) d) (Cfg (V k) d),
      (∀ k, N k ∈ LocStoch lam) → IsRecoverable Sig D R N

/-- Definition 11: `Σ` is FTQL trivial: a region `A` of `O(1)` qudits and a fixed state `σ_B` on
its complement `B` with `ρ ≈ ρ_A ⊗ σ_B` for every `ρ ∈ Σ` (uniformly). -/
def IsFTQLTrivial (Sig : ∀ k, Set (Op (V k) d)) : Prop :=
  ∃ (A : ∀ k, Finset (V k)) (CA : ℕ)
    (σB : ∀ k, Matrix (↥((A k)ᶜ) → ZMod d) (↥((A k)ᶜ) → ZMod d) ℂ),
    (∀ k, (A k).card ≤ CA) ∧ (∀ k, IsState (σB k)) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k, ∀ ρ ∈ Sig k,
      ∃ ρA : Matrix (↥(A k) → ZMod d) (↥(A k) → ZMod d) ℂ, IsState ρA ∧
        trDist ρ (tensorSplit (A k) ρA (σB k)) ≤ C * ((famSize V k : ℝ) + 1) ^ (-c)

/-- Section IV C: `Σ₁` and `Σ₂` are in the same LC phase — property 1 of Definition 9 holds for
a pair of shallow locally reversible LC circuits. -/
def LCEquiv (G : ∀ k, SimpleGraph (V k)) (S₁ S₂ : ∀ k, Set (Op (V k) d))
    (D₁ D₂ : ∀ k, SupOp (Cfg (V k) d) Lg) : Prop :=
  ∃ (ℓ₁ ℓ₂ r₁ r₂ : ℕ → ℕ) (C₁ : ∀ k, LCCircuit (V k) d (ℓ₁ k))
    (C₂ : ∀ k, LCCircuit (V k) d (ℓ₂ k)),
    (∀ k, (C₁ k).IsRange (G k) (r₁ k)) ∧ (∀ k, (C₂ k).IsRange (G k) (r₂ k)) ∧
    IsLocRev G ℓ₁ C₁ r₁ S₁ ∧ IsLocRev G ℓ₂ C₂ r₂ S₂ ∧
    PolylogBounded (famSize V) (fun k => (r₁ k * ℓ₁ k : ℕ)) ∧
    PolylogBounded (famSize V) (fun k => (r₂ k * ℓ₂ k : ℕ)) ∧
    MapsTo (fun k => (C₁ k).apply) S₁ S₂ ∧ MapsTo (fun k => (C₂ k).apply) S₂ S₁ ∧
    ReverseEachOther (fun k => (C₁ k).apply) (fun k => (C₂ k).apply) S₁ S₂ D₁ D₂

/-- The family of singleton sets `{ρ k}`. -/
def singletonFam (ρ : ∀ k, Op (V k) d) : ∀ k, Set (Op (V k) d) := fun k => {ρ k}

/-- The trace map `ρ ↦ Tr ρ` into a one-dimensional logical space: the decoding map of a single
state (Section III D, `Ω` has one element). -/
def traceDecoder (k : ℕ) : SupOp (Cfg (V k) d) Unit := fun ρ => Matrix.of fun _ _ => ρ.trace

end FTQLPhases


