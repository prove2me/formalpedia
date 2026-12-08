-- Prove2me | Definitions.hex_b2.hex_f3.Def_HaagEntropic_Petz
-- name    : HaagEntropic_Petz
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:50.147463+00:00
-- url     : https://prove2.me/theorems/b2f34be7-0bbc-52f1-b6c7-d7770d3a4606
-- title:
--   Modified Petz dual map without faithfulness, Eq. (A.3)
-- statement:
--   Let $N\subseteq M\subseteq B(H)$ be von Neumann algebras and $\phi$ a normal state on $M$; $p=\operatorname{supp}\phi\in M$, $q=\operatorname{supp}\phi|_N\in N$, $M_0=pMp$, $N_0=qNq$ (on which $\phi$ is faithful), $\iota_0:N_0\to M_0$, $a\mapsto pap$.
--
--   - A **standard form** of the faithful normal state $\phi$ on a corner $S$ (unit $u$) is an injective unital $*$-homomorphism $\pi$ of $S$ onto a von Neumann algebra on a Hilbert space $K$, with Tomita–Takesaki data (published `StandardModularData`: cyclic separating unit vector $\xi$, modular conjugation $J$, modular operator $\Delta$, $\sigma_t(X)=\Delta^{it}X\Delta^{-it}$) and $\phi=\langle\xi,\pi(\cdot)\xi\rangle$ on $S$.
--   - The **Petz dual** $P$ of $\iota_0$ is the map with $\langle J_N\pi_N(y)\xi_N,\,P(X)\xi_N\rangle=\langle J_M\pi_M(pyp)\xi_M,\,X\xi_M\rangle$ for $X\in\pi_M(M_0)$, $y\in N_0$.
--   - The **modified Petz dual** ([80, Eq. (19)], [78]) is the average of the rotated Petz duals $\sigma^N_{t/2}\circ P\circ\sigma^M_{-t/2}$ against $\beta_0(t)=\pi/(2(\cosh(\pi t)+1))$: $\pi_N(\alpha_0(x))=\int\beta_0(t)\,\sigma^N_{t/2}(P(\sigma^M_{-t/2}(\pi_M x)))\,dt$ (weakly).
--   - **Eq. (A.3)**: $\alpha(x)=\alpha_0(pxp)$ for $x\in M$.
--
--   **Formalization Note** The paper defines $\alpha_0$ only by citation of Faulkner–Hollands [80, Eq. (19)]; it is transcribed here in Heisenberg form (in finite dimensions $P(x)=\sigma^{-1/2}\Phi(\rho^{1/2}x\rho^{1/2})\sigma^{-1/2}$ for $\iota_0=\Phi^\dagger$). The standard forms are existentially quantified (the Petz dual does not depend on the choice); the weak integral carries its integrability.
-- source:
--   Liu, van Luijk, arXiv:2609.13550v2, Appendix A, Eqs. (A.1)-(A.3), pp. 13-14; [80, Eq. (19)]

import Mathlib
import Definitions.hex_1e.hex_f9.Def_BoundedRecovery
import Definitions.hex_01.hex_57.Def_HollandsSanders_CFTBound_Entanglement
import Definitions.hex_a2.hex_ea.Def_HaagEntropic_Operators

/-!
The modified Petz dual map without faithfulness (Liu and van Luijk, arXiv:2609.13550v2,
Appendix A, Eqs. (A.1)-(A.3), pp. 13-14), following Faulkner-Hollands [80, Eq. (19)] and
Junge-Renner-Sutter-Wilde-Winter [78].

Setting: von Neumann algebras `N ⊆ M ⊆ B(H)`, a normal state `ϕ` on `M`, `p = supp ϕ ∈ M`,
`q = supp(ϕ|_N) ∈ N`, the corners `M₀ = pMp` (unit `p`) and `N₀ = qNq` (unit `q`), on which `ϕ` is
faithful, and `ι₀ : N₀ → M₀`, `a ↦ pap`.

* Standard forms. A faithful normal state `φ` on a von Neumann algebra `S` (unit `u`) is
  represented in standard form by a `*`-isomorphism `π` of `S` onto a von Neumann algebra
  `T.M` on a Hilbert space `K`, with `T : StandardModularData K` (the published Tomita-Takesaki
  data: cyclic separating unit vector `ξ`, modular conjugation `J`, the spectral calculus of
  `log Δ`, modular automorphisms `σ_t(X) = Δ^{it} X Δ^{−it}`) and `φ(x) = ⟨ξ, π(x) ξ⟩`.
* Petz dual. For the state-preserving unital map `ι₀`, the Petz dual `P : T_M.M → T_N.M` is
  characterized by `⟨J_N π_N(y) ξ_N, P(X) ξ_N⟩ = ⟨J_M π_M(ι₀ y) ξ_M, X ξ_M⟩` for `X ∈ T_M.M`,
  `y ∈ N₀` (Accardi-Cecchini / KMS adjoint; in finite dimensions
  `P(x) = σ^{−1/2} Φ(ρ^{1/2} x ρ^{1/2}) σ^{−1/2}` for `ι₀ = Φ^†`, `σ = Φ(ρ)`).
* Rotated and modified Petz dual ([80, Eq. (19)], [78]): `α^t = σ^N_{t/2} ∘ P ∘ σ^M_{−t/2}` and
  `α₀ = ∫ β₀(t) α^t dt`, `β₀(t) = π / (2 (cosh(π t) + 1))`, the integral taken weakly.
* Eq. (A.3): `α(x) = α₀(p x p)` for `x ∈ M`.
-/

namespace HaagEntropic

open HollandsSanders.CFTBound OAI.BoundedRecovery MeasureTheory
open scoped InnerProductSpace

noncomputable section

universe u

/-- The weight `β₀(t) = π / (2 (cosh(π t) + 1))` of the modified Petz map ([78], [80, Eq. (19)]);
a probability density on `ℝ`. -/
def beta0 (t : ℝ) : ℝ := Real.pi / (2 * (Real.cosh (Real.pi * t) + 1))

/-- A Hilbert space `K` (in the universe of `H`) with a map `π : B(H) → B(K)` and Tomita-Takesaki
data `T` on `K`: the candidate standard form of a corner algebra of `B(H)`. -/
structure StdRep (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- the Hilbert space of the standard form -/
  K : Type u
  [instNACG : NormedAddCommGroup K]
  [instIPS : InnerProductSpace ℂ K]
  [instCS : CompleteSpace K]
  /-- the representation, relevant on the algebra -/
  π : (H →L[ℂ] H) → (K →L[ℂ] K)
  /-- modular data of the represented algebra and the cyclic separating vector -/
  T : StandardModularData K

attribute [instance] StdRep.instNACG StdRep.instIPS StdRep.instCS

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `R` is a standard form of the faithful normal state `φ` on the algebra `S` with unit `u`:
`π` is an injective unital `*`-homomorphism of `S` onto the von Neumann algebra `T.M`, and
`φ(x) = ⟨ξ, π(x) ξ⟩` on `S` for the cyclic separating vector `ξ = T.xi`. -/
def StdRep.IsFor (R : StdRep H) (S : Set (H →L[ℂ] H)) (u : H →L[ℂ] H)
    (φ : (H →L[ℂ] H) → ℂ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, R.π (x * y) = R.π x * R.π y) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ c : ℂ, R.π (c • x + y) = c • R.π x + R.π y) ∧
  (∀ x ∈ S, R.π (star x) = star (R.π x)) ∧
  R.π u = 1 ∧ Set.InjOn R.π S ∧
  R.π '' S = (R.T.M : Set (R.K →L[ℂ] R.K)) ∧
  ∀ x ∈ S, φ x = ⟪R.T.xi, R.π x R.T.xi⟫_ℂ

/-- The corner `pSp = {p x p : x ∈ S}`. -/
def corner (p : H →L[ℂ] H) (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  (fun x => p * x * p) '' S

/-- `α₀` is the modified Petz dual map ([80, Eq. (19)]) of the state-preserving map
`ι₀ : N₀ → M₀`, `a ↦ p a p`, between the corners `N₀` (unit `q`) and `M₀` (unit `p`) with respect
to the faithful restrictions of `φ`: in some standard forms `RN` of `φ|_{N₀}` and `RM` of `φ|_{M₀}`,
with `P` the Petz dual of `ι₀`, the map `α₀` is the weak integral
`π_N(α₀ x) = ∫ β₀(t) σ^N_{t/2}(P(σ^M_{−t/2}(π_M x))) dt`, and maps `M₀` into `N₀`. -/
def IsModifiedPetzDual (N₀ : Set (H →L[ℂ] H)) (q : H →L[ℂ] H) (M₀ : Set (H →L[ℂ] H))
    (p : H →L[ℂ] H) (φ : (H →L[ℂ] H) → ℂ) (α₀ : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∃ RN RM : StdRep H, RN.IsFor N₀ q φ ∧ RM.IsFor M₀ p φ ∧
    ∃ P : (RM.K →L[ℂ] RM.K) → (RN.K →L[ℂ] RN.K),
      -- `P` is the Petz dual of `ι₀`
      (∀ X ∈ RM.T.M, P X ∈ RN.T.M) ∧
      (∀ X ∈ RM.T.M, ∀ y ∈ N₀,
        ⟪RN.T.J (RN.π y RN.T.xi), P X RN.T.xi⟫_ℂ =
          ⟪RM.T.J (RM.π (p * y * p) RM.T.xi), X RM.T.xi⟫_ℂ) ∧
      -- `α₀` is the `β₀`-average of the rotated Petz duals `σ^N_{t/2} ∘ P ∘ σ^M_{−t/2}`
      ∀ x ∈ M₀, α₀ x ∈ N₀ ∧ ∀ v w : RN.K,
        Integrable (fun t : ℝ => (beta0 t : ℂ) *
          ⟪v, RN.T.sigma (t / 2) (P (RM.T.sigma (-(t / 2)) (RM.π x))) w⟫_ℂ) ∧
        ⟪v, RN.π (α₀ x) w⟫_ℂ =
          ∫ t : ℝ, (beta0 t : ℂ) *
            ⟪v, RN.T.sigma (t / 2) (P (RM.T.sigma (-(t / 2)) (RM.π x))) w⟫_ℂ

/-- Eq. (A.3): `α : M → N` is the modified Petz dual map of the inclusion `N ⊆ M` with respect to the
normal state `φ` on `M`, without faithfulness: with `p = supp φ ∈ M`, `q = supp φ|_N ∈ N`,
`α(x) = α₀(p x p)` on `M` for the modified Petz dual `α₀ : pMp → qNq` of `a ↦ p a p`. -/
def IsPetzAppendixMap (N M : Set (H →L[ℂ] H)) (φ : (H →L[ℂ] H) → ℂ)
    (α : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∃ α₀ : (H →L[ℂ] H) → (H →L[ℂ] H),
    IsModifiedPetzDual (corner (supp N φ) N) (supp N φ) (corner (supp M φ) M) (supp M φ) φ α₀ ∧
    ∀ x ∈ M, α x = α₀ (supp M φ * x * supp M φ)

end

end HaagEntropic


