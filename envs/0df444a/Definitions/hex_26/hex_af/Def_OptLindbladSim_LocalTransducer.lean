-- Prove2me | Definitions.hex_26.hex_af.Def_OptLindbladSim_LocalTransducer
-- name    : OptLindbladSim_LocalTransducer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:11.744827+00:00
-- url     : https://prove2.me/theorems/26afe324-0722-5ace-a73a-0d2f27446d11
-- title:
--   The local transducer: κ, β, μ of (40), the matrix M of (50), the unitary G of (53)/(159) and the catalyst γ of (44)
-- statement:
--   $\kappa=\sqrt{\delta\alpha_H/2}$, $\beta=\sqrt\delta\,\alpha_B/2$, $\mu=\kappa^2+\beta^2$ (40) and
--   $$M=\frac1{1+\mu}\begin{pmatrix}1-\mu&-2i\kappa&2\beta\\2\kappa&i(1-\kappa^2+\beta^2)&2\kappa\beta\\2\beta&-2i\kappa\beta&-1-\kappa^2+\beta^2\end{pmatrix}\ (50).$$
--   On $(\mathcal H_E\otimes\mathcal H_S)\oplus\mathcal H_{\rm priv}$, write a vector as $(|0\rangle_E\otimes s,\ \ell,\ h,\ z,\ b)$, $h_0=(\langle0|_{A_H}\otimes I)h$, $b_0=(\langle0|_{A_B}\langle0|_E\otimes I)b$, $h_\perp,b_\perp$ the remainders, $(s',h_0',b_0')=(M\otimes I)(s,h_0,b_0)$. Then $G$ is (53):
--   $$G(|0\rangle_E\otimes s,\ell,h,z,b)=\bigl(|0\rangle_E\otimes s',\ (\langle0|_{A_B}\otimes P_L)z,\ |0\rangle_{A_H}\otimes h_0'+ih_\perp,\ |0\rangle_{A_B}|0\rangle_E\otimes b_0'-b_\perp,\ |0\rangle_{A_B}\otimes\ell+[I-|0\rangle\langle0|_{A_B}\otimes P_L]z\bigr).$$
--   With $y=R_\delta\psi$ and $\bar B=B/\alpha_B$, the catalyst (44) is
--   $\gamma\psi=\bigl(\kappa(I+iU_H)(|0\rangle_{A_H}\otimes y),\ \beta[(|0\rangle_{A_B}|0\rangle_E\otimes y)+U_B^\dagger(|0\rangle_{A_B}\otimes\bar By)],\ \beta[I-(|0\rangle\langle0|_{A_B}\otimes P_L)]U_B(|0\rangle_{A_B}|0\rangle_E\otimes y)\bigr)$.
--   `zeroE` is $|0\rangle_E\otimes I_S$.
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Section 3, (40), (44), (50), (53), pp. 14-17; restated (157)-(159), p. 49

import Definitions.hex_7c.hex_d1.Def_OptLindbladSim_RationalStep

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Section 3, (40), (44), (50), (53), pp. 14-17, restated as
(157)-(159), p. 49: the parameters `κ, β, μ`, the matrix `M`, the oracle-independent unitary `G` on
`(H_E ⊗ H_S) ⊕ H_priv`, and the catalyst map `γ : H_S → H_priv`.

**Formalization Note** `G` is given by its action (53)/(159) on a vector `v` with components
`s` (`|0⟩_E ⊗ H_S`), `ℓ` (`H_L ⊗ H_S`), `h`, `z`, `b` (the three private summands), and its matrix is
read off column by column. `h₀`, `b₀` are the `|0⟩_{A_H}` and `|0⟩_{A_B}|0⟩_E` components;
`h⊥`, `b⊥` the rest. The first private summand of `Priv` holds `h`, the second `z`, the third `b`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Matrix ComplexConjugate

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- `κ = √(δ α_H / 2)` (40). -/
def kappa (δ αH : ℝ) : ℝ := Real.sqrt (δ * αH / 2)

/-- `β = √δ α_B / 2` (40). -/
def betaP (δ αB : ℝ) : ℝ := Real.sqrt δ * αB / 2

/-- `μ = κ² + β²` (40). -/
def muP (κ β : ℝ) : ℝ := κ ^ 2 + β ^ 2

/-- The coefficient matrix `M` of (50) = (157). -/
def Mmat (κ β : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 + muP κ β : ℝ) : ℂ)⁻¹ •
    !![((1 - muP κ β : ℝ) : ℂ), -2 * Complex.I * κ, 2 * β;
       2 * κ, Complex.I * ((1 - κ ^ 2 + β ^ 2 : ℝ) : ℂ), 2 * κ * β;
       2 * β, -2 * Complex.I * κ * β, ((-1 - κ ^ 2 + β ^ 2 : ℝ) : ℂ)]

/-- The local space `(H_E ⊗ H_S) ⊕ H_priv` on which `G` acts. -/
abbrev Loc (AH AB ι : Type) (m : ℕ) := (Lab m × ι) ⊕ Priv AH AB ι m

variable {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
  [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ}

/-- The action (53) = (159) of `G` on a vector `v = (|0⟩_E ⊗ s, ℓ, h, z, b)`. -/
def Gvec (oH : AH) (oB : AB) (κ β : ℝ) (v : Loc AH AB ι m → ℂ) : Loc AH AB ι m → ℂ :=
  let s : ι → ℂ := fun x => v (.inl (0, x))
  let h0 : ι → ℂ := fun x => v (.inr (.inl (oH, x)))
  let b0 : ι → ℂ := fun x => v (.inr (.inr (.inr (oB, 0, x))))
  let comp : Fin 3 → ι → ℂ := ![s, h0, b0]
  let out : Fin 3 → ι → ℂ := fun r x => ∑ c : Fin 3, Mmat κ β r c * comp c x
  fun o => match o with
  | .inl (k, x) => if k = 0 then out 0 x else v (.inr (.inr (.inl (oB, k, x))))
  | .inr (.inl (a, x)) => if a = oH then out 1 x else Complex.I * v (.inr (.inl (a, x)))
  | .inr (.inr (.inl (b, f, x))) =>
      if b = oB ∧ f = 0 then out 2 x else -v (.inr (.inr (.inr (b, f, x))))
  | .inr (.inr (.inr (b, f, x))) =>
      if b = oB ∧ f ≠ 0 then v (.inl (f, x)) else v (.inr (.inr (.inl (b, f, x))))

/-- The unitary `G` of Lemma 3.1, as the matrix of (53): column `i` is `G` applied to the basis
vector `i`. It depends only on `κ, β` (and on the register structure). -/
def Gmat (oH : AH) (oB : AB) (κ β : ℝ) : Op (Loc AH AB ι m) :=
  Matrix.of fun (o i : Loc AH AB ι m) => Gvec oH oB κ β (Pi.single i 1) o

/-- `|0⟩_E ⊗ I_S : H_S → H_E ⊗ H_S`. -/
def zeroE : Matrix (Lab m × ι) ι ℂ := fun x y => if x.1 = 0 ∧ x.2 = y then 1 else 0

/-- `|0⟩_{A_H} ⊗ I_S`. -/
def zeroH (oH : AH) : Matrix (AH × ι) ι ℂ := fun x y => if x.1 = oH ∧ x.2 = y then 1 else 0

/-- `|0⟩_{A_B}|0⟩_E ⊗ I_S`. -/
def zeroBE (oB : AB) : Matrix (AB × Lab m × ι) ι ℂ :=
  fun x y => if x.1 = oB ∧ x.2.1 = 0 ∧ x.2.2 = y then 1 else 0

/-- `|0⟩_{A_B} ⊗ X` for `X : H_S → H_E ⊗ H_S`. -/
def zeroBTensor (oB : AB) (X : Matrix (Lab m × ι) ι ℂ) : Matrix (AB × Lab m × ι) ι ℂ :=
  fun x y => if x.1 = oB then X x.2 y else 0

/-- The projector `|0⟩⟨0|_{A_B} ⊗ P_L` on `A_B ⊗ E ⊗ S`. -/
def projZeroL (oB : AB) : Op (AB × Lab m × ι) :=
  fun x y => if x = y ∧ x.1 = oB ∧ x.2.1 ≠ 0 then 1 else 0

/-- The catalyst map `γ : H_S → H_priv` of (44), first form, with `y = R_δψ` and `B̄ = B/α_B`:
`γψ = (κ(I + iU_H)(|0⟩ ⊗ y), β[(|0⟩|0⟩_E ⊗ y) + U_B†(|0⟩ ⊗ B̄y)], β[I − |0⟩⟨0| ⊗ P_L]U_B(|0⟩|0⟩_E ⊗ y))`. -/
def gammaMap (oH : AH) (oB : AB) (δ αH αB : ℝ) (H : Op ι) (L : Fin m → Op ι)
    (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) : Matrix (Priv AH AB ι m) ι ℂ :=
  let κ : ℂ := kappa δ αH
  let β : ℂ := betaP δ αB
  let R := Rdel δ H L
  let Bbar : Matrix (Lab m × ι) ι ℂ := ((αB : ℂ)⁻¹) • stackB L
  let gH : Matrix (AH × ι) ι ℂ := (1 + Complex.I • UH) * (zeroH (ι := ι) oH * R)
  let gZ : Matrix (AB × Lab m × ι) ι ℂ := (zeroBE (ι := ι) (m := m) oB + UBᴴ * zeroBTensor oB Bbar) * R
  let gB : Matrix (AB × Lab m × ι) ι ℂ := (1 - projZeroL (ι := ι) (m := m) oB) * UB * (zeroBE (ι := ι) (m := m) oB * R)
  Matrix.fromRows (κ • gH) (Matrix.fromRows (β • gZ) (β • gB))

end OptLindbladSim


