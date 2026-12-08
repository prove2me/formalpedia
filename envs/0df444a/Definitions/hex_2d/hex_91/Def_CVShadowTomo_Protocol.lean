-- Prove2me | Definitions.hex_2d.hex_91.Def_CVShadowTomo_Protocol
-- name    : CVShadowTomo_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:43.849486+00:00
-- url     : https://prove2.me/theorems/2d913154-1eb3-5747-a66b-f90b30ce78c5
-- title:
--   The Gaussian shadow protocol: $f_{\mu,T}$ (55), $\psi_x$, the channel $\mathcal M$ (52), $p_T(S,x)$, the shadow (66), the reduced shadow (69) and the function (70)
-- statement:
--   Fix $T\in\mathrm{Sp}(2m)$ and a probability measure $\mu$ on $\mathrm{Sp}(2m)$ (a probability measure on real $2m\times2m$ matrices carried by the symplectic ones).
--
--   - $f_{\mu,T}(x)=\int d\mu(S)\,e^{-\frac12\|TSx\|^2}$ (55).
--   - The seed $\psi=U_T^\dagger|0\rangle\langle0|U_T$ and the POVM elements $\psi_x=\mathcal D(x)\psi\mathcal D(x)^\dagger$ (p. 8).
--   - The measurement channel (52): $\mathcal M(Z)=\int d\mu(S)\int\frac{d^{2m}x}{(2\pi)^m}\langle\psi_x|U_SZU_S^\dagger|\psi_x\rangle\,U_S^\dagger\psi_xU_S$, entrywise, with $\langle\psi_x|W|\psi_x\rangle=\operatorname{Tr}[\psi_xW]$.
--   - The density $p_T(S,x)=\langle Tx|U_{TS}\rho U_{TS}^\dagger|Tx\rangle$ and the round law $p_T\cdot(\mu\otimes d^{2m}x/(2\pi)^m)$ on $\mathrm{Sp}(2m)\times\mathbb R^{2m}$ (Lemma 6).
--   - The shadow's characteristic function (66): $\hat\chi(u)=e^{-\frac14\|TSu\|^2-iu^\intercal\Omega S^{-1}x}/f_{\mu,T}(u)$; the reduced shadow on a region $A$ of $r$ modes, $\hat\chi_A(u_A)=\hat\chi(u_A,0)$ (68), paired with $Z_A$ by (69): $\hat\rho_A(Z_A)=\int\frac{d^{2r}u_A}{(2\pi)^r}\hat\chi_A(u_A)^*\chi_{Z_A}(u_A)$.
--   - The function (70): $(S,x,u)\mapsto\chi_{Z_A}(u)\chi_{|Tx\rangle\langle Tx|}(TS(u,0)^\intercal)p_T(S,x)/f_{\mu,T}(u,0)$.
--
--   **Formalization Note** The shadow is not an operator (p. 10); it is defined only through its characteristic function and the pairing (69), as in the paper. $U_SZU_S^\dagger$ is the symplectic conjugation of `CVShadowTomo.PhaseSpace`.
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Section IV, pp. 8-10, Eqs. (50)-(70)

import Mathlib
import Definitions.hex_b8.hex_ee.Def_CVShadowTomo_PhaseSpace

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

/-!
# The Gaussian classical-shadow protocol (Section IV)

Becker, Datta, Lami, Rouzé, arXiv:2211.07578v2, Section IV, pp. 8-10, Eqs. (50)-(70).

A round: draw `S ∈ Sp(2m)` from a probability measure `μ`, apply `U_S`, and measure the Gaussian
POVM `{ψ_x d^{2m}x/(2π)^m}` with `ψ_x = D(x) ψ D(−x)`, `|ψ⟩ = U_T^†|0⟩` a zero-mean pure Gaussian
state (`T ∈ Sp(2m)`). Every object is defined from the paper's formulas; `U_S Z U_S^†` is
`sympConj S Z` (the operator with characteristic function `χ_Z(S^{−1}·)`).
-/

/-- `μ` is a probability measure on the symplectic group `Sp(2m)`: a probability measure on real
`2m × 2m` matrices that is carried by the symplectic matrices. -/
def IsSympProb {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure (PMat ι)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ S ∂μ, IsSymplectic S

/-- `f_{μ,T}(x) = ∫ dμ(S) e^{−½‖TSx‖²}` (55). -/
def fMu {ι : Type} [Fintype ι] (μ : Measure (PMat ι)) (T : PMat ι) (x : Phase ι) : ℝ :=
  ∫ S, Real.exp (-(sqNorm ((T * S) *ᵥ x)) / 2) ∂μ

/-- The vacuum `|0⟩⟨0|`. -/
def vacuum {ι : Type} [Fintype ι] : Op ι := dyad (fun _ => 0) (fun _ => 0)

/-- The measurement seed `ψ = |ψ⟩⟨ψ|` with `|ψ⟩ = U_T^†|0⟩` (p. 8): `U_T^† |0⟩⟨0| U_T` is the
conjugation by `U_{T^{−1}}`. -/
def seed {ι : Type} [Fintype ι] [DecidableEq ι] (T : PMat ι) : Op ι := sympConj T⁻¹ vacuum

/-- The POVM element `ψ_x = D(x) ψ D(x)^†` (p. 8). -/
def psiX {ι : Type} [Fintype ι] [DecidableEq ι] (T : PMat ι) (x : Phase ι) : Op ι :=
  opMul (opMul (disp x) (seed T)) (disp x).conjTranspose

/-- The measurement channel `ℳ` of (52):
`ℳ(Z) = ∫dμ(S) ∫ d^{2m}x/(2π)^m ⟨ψ_x|U_S Z U_S^†|ψ_x⟩ U_S^† ψ_x U_S`, entrywise in the Fock basis;
`⟨ψ_x|W|ψ_x⟩ = Tr[ψ_x W]` for the rank-one projector `ψ_x`, and `U_S^† ψ_x U_S` is the
conjugation by `U_{S^{−1}}`. -/
def measChan {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure (PMat ι)) (T : PMat ι)
    (Z : Op ι) : Op ι :=
  fun n n' => ∫ S, ∫ x, (((2 * Real.pi) ^ Fintype.card ι : ℝ) : ℂ)⁻¹ *
    opTrace (opMul (psiX T x) (sympConj S Z)) * sympConj S⁻¹ (psiX T x) n n' ∂volume ∂μ

/-- The density `p_T(S, x) = ⟨Tx|U_{TS} ρ U_{TS}^†|Tx⟩` of Lemma 6, with respect to
`μ ⊗ d^{2m}x/(2π)^m` on `Sp(2m) × ℝ^{2m}` (`|Tx⟩` the coherent state (26)). -/
def pT {ι : Type} [Fintype ι] [DecidableEq ι] (T : PMat ι) (ρ : Op ι) (S : PMat ι)
    (x : Phase ι) : ℝ :=
  (braKet (coherent (T *ᵥ x)) (sympConj (T * S) ρ)).re

/-- The joint law of one round `(S, x)` on `Sp(2m) × ℝ^{2m}`: the measure with density
`p_T(S, x)` with respect to `μ ⊗ d^{2m}x/(2π)^m` (Lemma 6). -/
def roundMeasure {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure (PMat ι)) (T : PMat ι)
    (ρ : Op ι) : Measure (PMat ι × Phase ι) :=
  (μ.prod ((ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι))⁻¹ • (volume : Measure (Phase ι)))).withDensity
    (fun p => ENNReal.ofReal (pT T ρ p.1 p.2))

/-- The (improper) characteristic function of the classical shadow of the round `(S, x)`, (66):
`χ̂(u) = e^{−¼‖TSu‖² − i u^⊺ΩS^{−1}x} / f_{μ,T}(u)`. -/
def shadowChar {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure (PMat ι)) (T : PMat ι)
    (S : PMat ι) (x : Phase ι) (u : Phase ι) : ℂ :=
  Complex.exp ((-(sqNorm ((T * S) *ᵥ u)) / 4 : ℝ) - Complex.I * (symp u (S⁻¹ *ᵥ x) : ℂ)) /
    (fMu μ T u : ℂ)

/-- The reduced shadow on a region `A`, `χ̂_A(u_A) = χ̂(u_A, 0)` (68), paired with an operator
`Z_A` on the modes of `A` by (69): `ρ̂_A(Z_A) = ∫ d^{2r}u_A/(2π)^r χ̂_A(u_A)^* χ_{Z_A}(u_A)`,
`r = |A|`. -/
def reducedShadow {m : ℕ} (μ : Measure (PMat (Fin m))) (T : PMat (Fin m)) (A : Finset (Fin m))
    (Z : Op A) (S : PMat (Fin m)) (x : Phase (Fin m)) : ℂ :=
  (((2 * Real.pi) ^ A.card : ℝ) : ℂ)⁻¹ *
    ∫ u : Phase A, star (shadowChar μ T S x (embedPhase A u)) * charFn Z u

/-- The function (70) of `(S, x, u) ∈ Sp(2m) × ℝ^{2m} × ℝ^{2r}`:
`χ_{Z_A}(u) χ_{|Tx⟩⟨Tx|}(TS(u, 0)^⊺) p_T(S, x) / f_{μ,T}(u, 0)`. -/
def fn70 {m : ℕ} (μ : Measure (PMat (Fin m))) (T : PMat (Fin m)) (ρ : Op (Fin m))
    (A : Finset (Fin m)) (Z : Op A) (p : PMat (Fin m) × Phase (Fin m) × Phase A) : ℂ :=
  charFn Z p.2.2 * charFn (coherentProj (T *ᵥ p.2.1)) ((T * p.1) *ᵥ embedPhase A p.2.2) *
    (pT T ρ p.1 p.2.1 : ℂ) / (fMu μ T (embedPhase A p.2.2) : ℂ)

end CVShadowTomo


