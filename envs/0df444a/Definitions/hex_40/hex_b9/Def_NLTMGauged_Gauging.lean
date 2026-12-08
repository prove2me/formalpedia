-- Prove2me | Definitions.hex_40.hex_b9.Def_NLTMGauged_Gauging
-- name    : NLTMGauged_Gauging
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:23.480655+00:00
-- url     : https://prove2.me/theorems/40b925cb-784b-579a-9f15-daf5b33bc4fc
-- title:
--   Abstract cup-product gauging data, dressed X generators, the gauged Hamiltonian H_G and the gauged code (Eqs. (77)-(79), (109))
-- statement:
--   The paper gauges $C^1(X,\mathcal F)\to C^2\to C^3$, $C^1(X,\mathcal G)\to C^2\to C^3$ and $E^2\to E^3\to E^4$ with a trilinear form $\tilde I_\xi$ from the cellular cup product. Its cover, sheaves and cycle are fixed only by reference, so the data are taken abstractly:
--   1. a finite field $F$ of characteristic 2 ($\mathbb F_q$, $q=2^{s_q}$), with phases $(-1)^{\mathrm{Tr}_{F/\mathbb F_2}(z)}$;
--   2. three cochain complexes with coordinate bases (matrices over $F$): blocks A and B in degrees $1\to2\to3$, block E in degrees $2\to3\to4$;
--   3. the trilinear forms through which $\tilde I_\xi$ enters the dressed generators: $T_1$ on degrees $(1,2,3)$ of the arguments $(A,B,E)$, $T_2$ on $(2,1,3)$, $T_3$ on $(2,2,2)$;
--   4. `Commutes`: the Leibniz identities $T_2(\delta u,v,e)=T_1(u,\delta v,e)$ for cocycles $e$, $T_3(\delta u,b,w)=T_1(u,b,\delta w)$ for cocycles $b$, $T_3(a,\delta v,w)=T_2(a,v,\delta w)$ for cocycles $a$ (Eq. (76) in characteristic 2, which make the dressed generators commute on the $Z$-check subspace).
--
--   The physical sites are the coordinates of $C^2_A\oplus C^2_B\oplus E^3$ ($q$-dimensional qudits, basis $F$). $h^Z$ is the projector onto a nonzero coordinate of $\delta x_a$ (Eq. (78)); the dressed generators are $\tilde A^{(A)}_{\alpha v}|x\rangle=(-1)^{\mathrm{Tr}\,T_1(\alpha v,x_B,x_E)}|x_A+\alpha\delta v,x_B,x_E\rangle$, $\tilde A^{(B)}_{\alpha v}|x\rangle=(-1)^{\mathrm{Tr}\,T_2(x_A,\alpha v,x_E)}|x_A,x_B+\alpha\delta v,x_E\rangle$, $\tilde A^{(E)}_{\alpha w}|x\rangle=(-1)^{\mathrm{Tr}(T_3(x_A,x_B,\alpha w)-\lambda(\alpha w))}|x_A,x_B,x_E+\alpha\delta w\rangle$ (Eqs. (77), (109)); $H_G=H_Z+\sum_{a,v}(I-\frac1q\sum_{\alpha\in F}\tilde A^{(a)}_{\alpha v})$ (Eqs. (79), (25)); $\mathcal C_G=\ker H_G$.
--
--   **Formalization Note** This abstract form is the declared reading of the plan; Lemma 11 is stated for it.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Appendix B.1 and B.3, Eqs. (72), (76)-(79), (104)-(109), pp. 17-22

import Mathlib

/-!
# Cup-product gauging of three code blocks (abstract form)

arXiv:2609.40220v1, Appendix B.1 and B.3, Eqs. (72), (77)-(79), (104)-(113), pp. 17-22
(PDF 19-24).

The paper gauges the blocks `C^1(X,F) → C^2 → C^3`, `C^1(X,G) → C^2 → C^3` and
`E^2 → E^3 → E^4` with a trilinear form `Ĩ_ξ` built from the cellular cup product. Its cover,
sheaves and cycle `ξ` are fixed only by reference ([GJ26], [LLL26a]); this module therefore
takes the data abstractly:

* a finite field `F` of characteristic `2` (`F_q`, `q = 2^{s_q}`), with trace
  `Tr_{F/F₂} = Algebra.trace (ZMod 2) F`;
* three cochain complexes with coordinate bases, as matrices over `F`:
  block A `F^{a1} →δA1 F^{a2} →δA2 F^{a3}`, block B `F^{b1} →δB1 F^{b2} →δB2 F^{b3}`,
  block E `F^{e2} →δE2 F^{e3} →δE3 F^{e4}`;
* the three trilinear forms through which `Ĩ_ξ` enters the dressed `X` generators (77):
  `T1 = Ĩ(·,·,·)` on degrees `(1,2,3)` of `(A,B,E)`, `T2` on `(2,1,3)`, `T3` on `(2,2,2)`;
* `GaugingData.Commutes`: the Leibniz identities, for cocycle third (resp. second, first)
  arguments, that make the dressed generators commute on the `Z`-check subspace:
  `T2(δu, v, e) = T1(u, δv, e)` (`δe = 0`), `T3(δu, b, w) = T1(u, b, δw)` (`δb = 0`),
  `T3(a, δv, w) = T2(a, v, δw)` (`δa = 0`) — in characteristic `2` these are Eq. (76)'s Leibniz
  rule `Ĩ(δx,y,z) + Ĩ(x,δy,z) + Ĩ(x,y,δz) = 0` with the vanishing argument a cocycle.

Sites are the coordinates of `C^2_A ⊕ C^2_B ⊕ E^3`, each a `q`-dimensional qudit with basis `F`;
a basis state is `|x_A, x_B, x_E⟩`. For a functional `λ` on `E^2`:
* `zTerm`: `h^Z_{a,r} = 1[(δ_a x_a)_r ≠ 0]` (Eq. (78));
* `dressedX`: `Ã^{(A)}_{αv}|x⟩ = (−1)^{Tr T1(αv, x_B, x_E)} |x_A + αδ_A v, x_B, x_E⟩`,
  `Ã^{(B)}_{αv}|x⟩ = (−1)^{Tr T2(x_A, αv, x_E)} |x_A, x_B + αδ_B v, x_E⟩`,
  `Ã^{(E)}_{αw}|x⟩ = (−1)^{Tr (T3(x_A, x_B, αw) − λ(αw))} |x_A, x_B, x_E + αδ_E w⟩`
  (Eqs. (77), (109)), for coordinate basis vectors `v`, `w`;
* `gaugedHam D λ = H_Z + Σ_{a,v} (I − (1/q) Σ_α Ã^{(a)}_{αv})` (Eqs. (79), (25)), and the gauged
  code `C_G = ker H_G`.
-/

open Matrix

namespace NLTMGauged

/-- Abstract gauging data over the finite field `F`. -/
structure GaugingData (F : Type) [Field F] where
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  dA1 : Matrix (Fin a2) (Fin a1) F
  dA2 : Matrix (Fin a3) (Fin a2) F
  dB1 : Matrix (Fin b2) (Fin b1) F
  dB2 : Matrix (Fin b3) (Fin b2) F
  dE2 : Matrix (Fin e3) (Fin e2) F
  dE3 : Matrix (Fin e4) (Fin e3) F
  T1 : (Fin a1 → F) →ₗ[F] (Fin b2 → F) →ₗ[F] (Fin e3 → F) →ₗ[F] F
  T2 : (Fin a2 → F) →ₗ[F] (Fin b1 → F) →ₗ[F] (Fin e3 → F) →ₗ[F] F
  T3 : (Fin a2 → F) →ₗ[F] (Fin b2 → F) →ₗ[F] (Fin e2 → F) →ₗ[F] F

namespace GaugingData

variable {F : Type} [Field F]

/-- The three sequences are cochain complexes (`δ² = 0`). -/
def IsComplex (D : GaugingData F) : Prop :=
  D.dA2 * D.dA1 = 0 ∧ D.dB2 * D.dB1 = 0 ∧ D.dE3 * D.dE2 = 0

/-- The Leibniz identities that make the dressed `X` generators commute on the `Z`-check
subspace (see the module docstring). -/
def Commutes (D : GaugingData F) : Prop :=
  (∀ u v e, D.dE3 *ᵥ e = 0 → D.T2 (D.dA1 *ᵥ u) v e = D.T1 u (D.dB1 *ᵥ v) e) ∧
  (∀ u b w, D.dB2 *ᵥ b = 0 → D.T3 (D.dA1 *ᵥ u) b w = D.T1 u b (D.dE2 *ᵥ w)) ∧
  (∀ a v w, D.dA2 *ᵥ a = 0 → D.T3 a (D.dB1 *ᵥ v) w = D.T2 a v (D.dE2 *ᵥ w))

/-- Basis labels `(x_A, x_B, x_E) ∈ C^2_A × C^2_B × E^3` of the physical space. -/
abbrev GConfig (D : GaugingData F) := (Fin D.a2 → F) × (Fin D.b2 → F) × (Fin D.e3 → F)

variable [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

/-- The phase `(−1)^{Tr_{F/F₂} z}`. -/
noncomputable def trPhase (z : F) : ℂ :=
  (-1 : ℂ) ^ ((Algebra.trace (ZMod 2) F z).val)

/-- The `Z`-check projector `h^Z`: `1` on basis states where the coordinate `r` of `δ x` is
nonzero (Eq. (78)); `r` ranges over the coordinates of `C^3_A`, `C^3_B` and `E^4`. -/
noncomputable def zTerm (D : GaugingData F) : (Fin D.a3 ⊕ Fin D.b3 ⊕ Fin D.e4) →
    Matrix D.GConfig D.GConfig ℂ
  | Sum.inl r => Matrix.of fun x y => if x = y ∧ (D.dA2 *ᵥ x.1) r ≠ 0 then 1 else 0
  | Sum.inr (Sum.inl r) => Matrix.of fun x y => if x = y ∧ (D.dB2 *ᵥ x.2.1) r ≠ 0 then 1 else 0
  | Sum.inr (Sum.inr r) => Matrix.of fun x y => if x = y ∧ (D.dE3 *ᵥ x.2.2) r ≠ 0 then 1 else 0

/-- The dressed `X` generators `Ã^{(a)}_{α v}` (Eqs. (77), (109)) for `α ∈ F` and a coordinate
basis vector `v` of `C^1_A`, `C^1_B` or `E^2`; `λ` is the prescribed functional of Eq. (109).
Matrix entry `(x', x)` is the phase at `x` if `x'` is the translate of `x`, else `0`. -/
noncomputable def dressedX (D : GaugingData F) (lam : (Fin D.e2 → F) →ₗ[F] F) (α : F) :
    (Fin D.a1 ⊕ Fin D.b1 ⊕ Fin D.e2) → Matrix D.GConfig D.GConfig ℂ
  | Sum.inl v => Matrix.of fun x' x =>
      if x' = (x.1 + D.dA1 *ᵥ (α • Pi.single v 1), x.2.1, x.2.2) then
        trPhase (D.T1 (α • Pi.single v 1) x.2.1 x.2.2) else 0
  | Sum.inr (Sum.inl v) => Matrix.of fun x' x =>
      if x' = (x.1, x.2.1 + D.dB1 *ᵥ (α • Pi.single v 1), x.2.2) then
        trPhase (D.T2 x.1 (α • Pi.single v 1) x.2.2) else 0
  | Sum.inr (Sum.inr w) => Matrix.of fun x' x =>
      if x' = (x.1, x.2.1, x.2.2 + D.dE2 *ᵥ (α • Pi.single w 1)) then
        trPhase (D.T3 x.1 x.2.1 (α • Pi.single w 1) - lam (α • Pi.single w 1)) else 0

/-- The gauged Hamiltonian `H_G = H_Z + Σ_{a,v} (I − (1/q) Σ_{α ∈ F} Ã^{(a)}_{αv})`
(Eqs. (79), (25)). -/
noncomputable def gaugedHam (D : GaugingData F) (lam : (Fin D.e2 → F) →ₗ[F] F) :
    Matrix D.GConfig D.GConfig ℂ :=
  ∑ r, D.zTerm r +
    ∑ v, (1 - ((Fintype.card F : ℂ)⁻¹) • ∑ α : F, D.dressedX lam α v)

/-- The gauged code `C_G = ker H_G`. -/
noncomputable def gaugedCode (D : GaugingData F) (lam : (Fin D.e2 → F) →ₗ[F] F) :
    Submodule ℂ (D.GConfig → ℂ) :=
  LinearMap.ker (Matrix.toLin' (D.gaugedHam lam))

end GaugingData

end NLTMGauged


