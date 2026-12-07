-- Prove2me | Definitions.hex_eb.hex_79.Def_BulkSpectralGap_BulkHamiltonian
-- name    : BulkSpectralGap_BulkHamiltonian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:03.327227+00:00
-- url     : https://prove2.me/theorems/eb79b687-bcc1-538f-9936-036defce7afc
-- title:
--   GNS representation, bulk Hamiltonian $H_\omega$, locally non-degenerate bulk gap, bulk-gaplessness
-- statement:
--   Spectral notions for a KMS ground state $\omega$ (Sections 1.2-1.3).
--
--   1. **GNS representation.** A triple $(\mathcal H,\pi,\Omega)$: a unital $*$-representation $\pi$ of $\mathcal A_{\mathrm{loc}}$ on a complex Hilbert space $\mathcal H$ and a vector $\Omega$ with $\langle\Omega,\pi(a)\Omega\rangle=\omega(a)$ and $\pi(\mathcal A_{\mathrm{loc}})\Omega$ dense.
--   2. **Bulk Hamiltonian** (Eq. (S10)): the positive self-adjoint operator $H_\omega$ with
--   $$H_\omega\Omega=0,\qquad H_\omega\pi(a)\Omega=-i\,\pi\big(\delta_F(a)\big)\Omega,$$
--   obtained as the closure of this operator on the core $\pi(\mathcal A_{\mathrm{loc}})\Omega$. Its spectrum $\operatorname{Spec}(H_\omega)$ is the complement of its resolvent set.
--   3. **Locally non-degenerate bulk gap of at least $\gamma$** (Definition 1.7):
--   $$\ker H_\omega=\operatorname{span}\{\Omega\}\quad\text{(S11)},\qquad \operatorname{Spec}(H_\omega)\cap(0,\gamma)=\emptyset\quad\text{(S12)}.$$
--   $H_\omega$ is **locally degenerate** when (S11) fails.
--   4. **Bulk-gaplessness** (Definition 1.12): $\omega$ is bulk-gapless if $\operatorname{Spec}(H_\omega)\cap(0,\varepsilon)\ne\emptyset$ for every $\varepsilon>0$ (S22), and strongly bulk-gapless if $[0,c]\subseteq\operatorname{Spec}(H_\omega)$ for some $c>0$ (S23). The system is strongly bulk-gapless if it has a KMS ground state and one $c>0$ satisfies (S23) for every KMS ground state.
--
--   These are the spectral sides of Proposition 1.8 and of the dichotomy in Theorem 3.1.
--
--   **Formalization Note** The GNS representation is unique up to unitary equivalence, so each condition is required for every GNS triple of $\omega$. The bulk Hamiltonian is the operator whose graph is the closure of the span of $\{(\pi(a)\Omega,-i\pi(\delta_F(a))\Omega)\}$; for a KMS ground state this is the operator of Proposition 1.4 ([BR81, Proposition 5.3.19]). The spectrum of an unbounded operator is the published platform definition `TeschlQM.Shared.spectrum`; spectra are subsets of $\mathbb C$, real intervals embedded.
-- source:
--   Xu, Schötz, Wang, Magron, Klep, Fawzi, Renou, The bulk spectral gap is certifiable from above but uncomputable from below, arXiv:2606.03836v5, Section 1.2-1.3, pp. 13-17: Eq. (S10) (Proposition 1.4), Definition 1.7 (Eqs. (S11), (S12)), Definition 1.12 (Eqs. (S22), (S23))

import Mathlib
import Definitions.hex_bf.hex_a8.Def_BulkSpectralGap_QuasiLocal
import Definitions.hex_3e.hex_1a.Def_TeschlQM_Shared_resolventSet

open Matrix
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace BulkSpectralGap

/-!
# GNS representation, bulk Hamiltonian, locally non-degenerate bulk gap, bulk-gaplessness

arXiv:2606.03836v5, Section 1.2–1.3 (pp. 13–17): the GNS triple `(𝓗_ω, π_ω, |Ω_ω⟩)`, the bulk
Hamiltonian `H_ω` of Eq. (S10) (Proposition 1.4, quoted from [BR81, Proposition 5.3.19]),
Definition 1.7 (Eqs. (S11), (S12)) and Definition 1.12 (Eqs. (S22), (S23)).

**Formalization Note.**
* `IsGNS ω π Ω` says that `π` is a unital `*`-representation of `A_loc` on a complex Hilbert space
  `𝓗` (one `*`-homomorphism per local algebra `A_S`, compatible with the embeddings), that
  `⟨Ω, π(a)Ω⟩ = ω(a)`, and that `π(A_loc)Ω` is dense. This is the GNS representation of `ω`, which
  exists and is unique up to unitary equivalence; every property below is invariant under that
  equivalence and is required for **every** GNS triple (equivalently, for one).
* The bulk Hamiltonian is the closure of the operator `π(a)Ω ↦ −iπ(δ_F(a))Ω` on the core
  `π(A_loc)Ω` (Eq. (S10)): `bulkHam` is the operator whose graph is the closure of the span of
  `{(π(a)Ω, −iπ(δ_F(a))Ω) : a ∈ A_loc}`. For a KMS ground state this closure is the graph of the
  unique positive self-adjoint operator of Proposition 1.4, and `π(A_loc)Ω` is a core for it.
* `Spec(H_ω)` is the spectrum of an unbounded operator, the complement of the resolvent set
  (`TeschlQM.Shared.spectrum`, a published platform definition); it is a subset of `ℂ`.
-/

variable {V : Type} [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- `(𝓗, π, Ω)` is a GNS representation of `ω`. -/
structure IsGNS (ω : Functional V Q) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : (S : Finset V) → Obs Q S →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) : Prop where
  compat : ∀ (S T : Finset V) (h : S ⊆ T) (a : Obs Q S), π T (embed h a) = π S a
  expect : ∀ (S : Finset V) (a : Obs Q S), ⟪Ω, π S a Ω⟫_ℂ = ω.φ S a
  cyclic : Dense ((Submodule.span ℂ (⋃ S : Finset V, Set.range fun a : Obs Q S => π S a Ω)) :
    Set H)

/-- The bulk Hamiltonian `H_ω` (Eq. (S10)): the closure of `π(a)Ω ↦ −iπ(δ_F(a))Ω`, `a ∈ A_loc`. -/
def bulkHam (D : Dyn V Q) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : (S : Finset V) → Obs Q S →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) :
    H →ₗ.[ℂ] H :=
  (Submodule.span ℂ (Set.range fun a : LocObs V Q =>
      ((π a.supp a.op) Ω, (-Complex.I) • (π (D.deriv a).supp (D.deriv a).op) Ω))).topologicalClosure
    |>.toLinearPMap

/-- The kernel `ker A = {x ∈ dom A | A x = 0}` of an unbounded operator. -/
def kerSet {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →ₗ.[ℂ] H) : Set H :=
  {x | ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = 0}

/-- **Locally non-degenerate bulk gap of at least `γ`** (Definition 1.7): in (every) GNS
representation, `ker H_ω = span{Ω_ω}` (S11) and `Spec(H_ω) ∩ (0, γ) = ∅` (S12). -/
def HasLocNondegGap (D : Dyn V Q) (ω : Functional V Q) (γ : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : (S : Finset V) → Obs Q S →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), IsGNS ω π Ω →
      kerSet (bulkHam D π Ω) = (Submodule.span ℂ {Ω} : Set H) ∧
        TeschlQM.Shared.spectrum (bulkHam D π Ω) ∩ (Complex.ofReal '' Set.Ioo 0 γ) = ∅

/-- `H_ω` is locally degenerate: `ker H_ω ≠ span{Ω_ω}` (in every GNS representation). -/
def IsLocallyDegenerate (D : Dyn V Q) (ω : Functional V Q) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : (S : Finset V) → Obs Q S →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), IsGNS ω π Ω →
      kerSet (bulkHam D π Ω) ≠ (Submodule.span ℂ {Ω} : Set H)

/-- `ω` is **bulk-gapless** (Definition 1.12, Eq. (S22)): `Spec(H_ω) ∩ (0, ε) ≠ ∅` for every
`ε > 0`. -/
def IsBulkGaplessState (D : Dyn V Q) (ω : Functional V Q) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : (S : Finset V) → Obs Q S →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), IsGNS ω π Ω →
      ∀ ε : ℝ, 0 < ε →
        (TeschlQM.Shared.spectrum (bulkHam D π Ω) ∩ (Complex.ofReal '' Set.Ioo 0 ε)).Nonempty

/-- `[0, c] ⊆ Spec(H_ω)` in every GNS representation of `ω` (Eq. (S23) for a given `c`). -/
def IccSubsetSpec (D : Dyn V Q) (ω : Functional V Q) (c : ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : (S : Finset V) → Obs Q S →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), IsGNS ω π Ω →
      Complex.ofReal '' Set.Icc 0 c ⊆ TeschlQM.Shared.spectrum (bulkHam D π Ω)

/-- `ω` is **strongly bulk-gapless** (Definition 1.12, Eq. (S23)): `[0, c] ⊆ Spec(H_ω)` for some
`c > 0`. -/
def IsStronglyBulkGaplessState (D : Dyn V Q) (ω : Functional V Q) : Prop :=
  ∃ c : ℝ, 0 < c ∧ IccSubsetSpec D ω c

/-- The dynamical system is **strongly bulk-gapless** (Definition 1.12): it has a KMS ground
state, and one `c > 0` satisfies Eq. (S23) for every KMS ground state. -/
def IsStronglyBulkGapless (D : Dyn V Q) : Prop :=
  (∃ ω, D.IsKMSGroundState ω) ∧ ∃ c : ℝ, 0 < c ∧ ∀ ω, D.IsKMSGroundState ω → IccSubsetSpec D ω c

/-- `Spec(H_ω) = [0, ∞)` in every GNS representation of `ω`. -/
def SpecIsHalfLine (D : Dyn V Q) (ω : Functional V Q) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : (S : Finset V) → Obs Q S →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), IsGNS ω π Ω →
      TeschlQM.Shared.spectrum (bulkHam D π Ω) = Complex.ofReal '' Set.Ici 0

end BulkSpectralGap


