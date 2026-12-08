-- Prove2me | Definitions.hex_df.hex_33.Def_RealTsirelson_CorrelationSets
-- name    : RealTsirelson_CorrelationSets
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:57.049409+00:00
-- url     : https://prove2.me/theorems/df33b3ec-6d68-5bb3-917b-7e534ac5e490
-- title:
--   The five finite-dimensional correlation sets: complex and real tensor-product and commuting models, and the real R-product model
-- statement:
--   Fix finite sets of settings $X,Y$ and outcomes $A,B$. A behaviour is a table $p(a,b\mid x,y)$ (written $p\,x\,y\,a\,b$). Each set below is the union over **all** finite dimensions.
--
--   - $C^{\rm fin}_{\rm tensor}$ (Eq. (26)): $p(a,b|x,y)=\operatorname{Tr}[\rho\,(E^x_a\otimes F^y_b)]$ for a complex density matrix $\rho$ on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ and complex POVMs $\{E^x_a\}_a$ on $\mathbb C^{d_A}$, $\{F^y_b\}_b$ on $\mathbb C^{d_B}$.
--   - $C^{\rm fin}_{\rm commuting}$ (Eqs. (27)–(29)): $p(a,b|x,y)=\operatorname{Tr}[\rho\,E^x_aF^y_b]$ on one space $\mathbb C^d$, with $[E^x_a,F^y_b]=0$ for all $x,y,a,b$.
--   - $C^{\rm fin}_{{\rm tensor},\mathbb R}$ and $C^{\rm fin}_{{\rm commuting},\mathbb R}$ (Eqs. (66)–(67)): the same with real states and real POVMs (real symmetric positive semidefinite matrices).
--   - $C^{\rm fin}_{R\text{-tensor},\mathbb R}$ (Eqs. (71)–(76)): local real spaces $\mathbb R^2\otimes\mathbb R^{d_A}$ and $\mathbb R^2\otimes\mathbb R^{d_B}$, real POVMs $\tilde A^x_a$, $\tilde B^y_b$ on them, the R-product $\tilde A\otimes_R\tilde B=P_{AB}(\tilde A\otimes\tilde B)P_{AB}$ with $P_{AB}=\tfrac12(I\otimes 1_{d_A}\otimes I\otimes 1_{d_B}-J\otimes 1_{d_A}\otimes J\otimes 1_{d_B})$, $I=1_2$, $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, a real state $\sigma$ with $\operatorname{Tr}[\sigma P_{AB}]=1$ (Eq. (76)), and $p(a,b|x,y)=\operatorname{Tr}[\sigma(\tilde A^x_a\otimes_R\tilde B^y_b)]$.
--
--   **Formalization Note** $\mathbb C^d$ is indexed by `Fin d`, with $d\in\mathbb N$ arbitrary; the bipartite space by pairs (Kronecker product). In the R-product set each local real space is indexed by `Fin 2 × Fin d` ($\mathbb R^2$ factor first) and $P_{AB}$ is written in the party-wise order of Eq. (72). Complex probabilities are $\operatorname{Re}\operatorname{Tr}$, which equals the trace here. The normalisation $\operatorname{Tr}[\sigma P_{AB}]=1$ is the condition (76) that makes the R-product tables normalised; the extra conditions (77) are not imposed. The source assumes even real dimensions for representational simplicity (p. 15); the real tensor and commuting sets range over all dimensions.
-- source:
--   arXiv:2610.06767v1, Section 3.1, Eqs. (21)–(29), pp. 7–8, and Section 3.3.1, Eqs. (66)–(76), pp. 15–17

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-!
# The five finite-dimensional correlation sets (Sections 3.1 and 3.3.1)

T. Hoffreumon and M. P. Woods, *Fermions and the Tsirelson Problem in Real Quantum Theory*,
arXiv:2610.06767v1, Section 3.1, Eqs. (21)–(29), pp. 7–8, and Section 3.3.1, Eqs. (66)–(76),
pp. 15–17.

For finite sets of settings `X, Y` and outcomes `A, B`, a behaviour is a table
`p(a, b | x, y)`, written here `p x y a b`.

* `CTensorC` (`C^fin_tensor`, Eq. (26)): `p = Tr[ρ (E^x_a ⊗ F^y_b)]` for a complex state `ρ` on
  `ℂ^{d_A} ⊗ ℂ^{d_B}` and complex POVMs `E^x` on `ℂ^{d_A}`, `F^y` on `ℂ^{d_B}`.
* `CCommC` (`C^fin_commuting`, Eq. (29)): `p = Tr[ρ E^x_a F^y_b]` on one space `ℂ^d`, every
  `E^x_a` commuting with every `F^y_b` (Eq. (27)).
* `CTensorR`, `CCommR` (`C^fin_tensor,ℝ`, `C^fin_commuting,ℝ`, Eqs. (66)–(67)): the same with real
  states and real POVMs (real symmetric positive semidefinite matrices).
* `CRTensorR` (`C^fin_R-tensor,ℝ`, Eq. (73)): local real spaces `ℝ² ⊗ ℝ^{d_A}`, `ℝ² ⊗ ℝ^{d_B}`,
  `p = Tr[σ (Ã^x_a ⊗_R B̃^y_b)]` with the R-product `Ã ⊗_R B̃ = P_AB (Ã ⊗ B̃) P_AB` (Eq. (71)),
  `P_AB = ½(I ⊗ 1_{d_A} ⊗ I ⊗ 1_{d_B} − J ⊗ 1_{d_A} ⊗ J ⊗ 1_{d_B})` (Eq. (72)), and a real state
  `σ` normalised on the range of `P_AB`, `Tr[σ P_AB] = 1` (Eq. (76)).

Each set is the union over **all** finite dimensions (`d_A, d_B, d ∈ ℕ`, any value): the
Hilbert-space dimension is finite but unbounded.

**Formalization Note.**
* `ℂ^d` is indexed by `Fin d`; a bipartite space by `Fin d_A × Fin d_B` (Kronecker product `⊗ₖ`).
  In `CRTensorR` the local real space of each party is indexed by `Fin 2 × Fin d`, the `ℝ²` factor
  first, and the bipartite one by `(Fin 2 × Fin d_A) × (Fin 2 × Fin d_B)`, the party-wise order of
  Eq. (72).
* Complex probabilities are the real part of the trace (`Complex.re`); the trace is real for a
  state and effects, so this changes no value.
* States, effects and POVMs are `RealQT.IsDensity`, `RealQT.IsPOVM` (positive semidefinite, which
  for real matrices includes symmetric).
* The source assumes even real dimensions "for representational simplicity" (p. 15); the real
  sets `CTensorR`, `CCommR` here range over all dimensions.
-/

variable (X Y A B : Type*) [Fintype A] [Fintype B]

/-- The projector `P_AB = ½(I ⊗ 1_{d_A} ⊗ I ⊗ 1_{d_B} − J ⊗ 1_{d_A} ⊗ J ⊗ 1_{d_B})` of Eq. (72),
on `(ℝ² ⊗ ℝ^{d_A}) ⊗ (ℝ² ⊗ ℝ^{d_B})`. -/
noncomputable def PAB (dA dB : ℕ) :
    Matrix ((Fin 2 × Fin dA) × (Fin 2 × Fin dB)) ((Fin 2 × Fin dA) × (Fin 2 × Fin dB)) ℝ :=
  (1 / 2 : ℝ) • ((RealQT.I2 ⊗ₖ (1 : Matrix (Fin dA) (Fin dA) ℝ)) ⊗ₖ
      (RealQT.I2 ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℝ)) -
    (RealQT.J2 ⊗ₖ (1 : Matrix (Fin dA) (Fin dA) ℝ)) ⊗ₖ
      (RealQT.J2 ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℝ)))

/-- The R-product `Ã ⊗_R B̃ = P_AB (Ã ⊗ B̃) P_AB` of Eq. (71), in the party-wise layout. -/
noncomputable def rprodPW {dA dB : ℕ} (Ea : Matrix (Fin 2 × Fin dA) (Fin 2 × Fin dA) ℝ)
    (Fb : Matrix (Fin 2 × Fin dB) (Fin 2 × Fin dB) ℝ) :
    Matrix ((Fin 2 × Fin dA) × (Fin 2 × Fin dB)) ((Fin 2 × Fin dA) × (Fin 2 × Fin dB)) ℝ :=
  PAB dA dB * (Ea ⊗ₖ Fb) * PAB dA dB

/-- `C^fin_tensor` (Eq. (26)): complex tensor-product behaviours, all finite dimensions. -/
def CTensorC : Set (X → Y → A → B → ℝ) :=
  {p | ∃ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (E : X → A → Matrix (Fin dA) (Fin dA) ℂ) (F : Y → B → Matrix (Fin dB) (Fin dB) ℂ),
      RealQT.IsDensity ρ ∧ (∀ x, RealQT.IsPOVM (E x)) ∧ (∀ y, RealQT.IsPOVM (F y)) ∧
      ∀ x y a b, p x y a b = (ρ * (E x a ⊗ₖ F y b)).trace.re}

/-- `C^fin_commuting` (Eqs. (27)–(29)): complex commuting-operator behaviours, all finite
dimensions. -/
def CCommC : Set (X → Y → A → B → ℝ) :=
  {p | ∃ (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ)
      (E : X → A → Matrix (Fin d) (Fin d) ℂ) (F : Y → B → Matrix (Fin d) (Fin d) ℂ),
      RealQT.IsDensity ρ ∧ (∀ x, RealQT.IsPOVM (E x)) ∧ (∀ y, RealQT.IsPOVM (F y)) ∧
      (∀ x y a b, Commute (E x a) (F y b)) ∧
      ∀ x y a b, p x y a b = (ρ * (E x a * F y b)).trace.re}

/-- `C^fin_tensor,ℝ` (Eq. (66)): real tensor-product behaviours, all finite dimensions. -/
def CTensorR : Set (X → Y → A → B → ℝ) :=
  {p | ∃ (dA dB : ℕ) (σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℝ)
      (E : X → A → Matrix (Fin dA) (Fin dA) ℝ) (F : Y → B → Matrix (Fin dB) (Fin dB) ℝ),
      RealQT.IsDensity σ ∧ (∀ x, RealQT.IsPOVM (E x)) ∧ (∀ y, RealQT.IsPOVM (F y)) ∧
      ∀ x y a b, p x y a b = (σ * (E x a ⊗ₖ F y b)).trace}

/-- `C^fin_commuting,ℝ` (Eq. (67)): real commuting-operator behaviours, all finite dimensions. -/
def CCommR : Set (X → Y → A → B → ℝ) :=
  {p | ∃ (d : ℕ) (σ : Matrix (Fin d) (Fin d) ℝ)
      (E : X → A → Matrix (Fin d) (Fin d) ℝ) (F : Y → B → Matrix (Fin d) (Fin d) ℝ),
      RealQT.IsDensity σ ∧ (∀ x, RealQT.IsPOVM (E x)) ∧ (∀ y, RealQT.IsPOVM (F y)) ∧
      (∀ x y a b, Commute (E x a) (F y b)) ∧
      ∀ x y a b, p x y a b = (σ * (E x a * F y b)).trace}

/-- `C^fin_R-tensor,ℝ` (Eqs. (71)–(76)): real R-product behaviours, all finite dimensions; the
state is normalised on the range of `P_AB`, `Tr[σ P_AB] = 1` (Eq. (76)). -/
def CRTensorR : Set (X → Y → A → B → ℝ) :=
  {p | ∃ (dA dB : ℕ)
      (σ : Matrix ((Fin 2 × Fin dA) × (Fin 2 × Fin dB)) ((Fin 2 × Fin dA) × (Fin 2 × Fin dB)) ℝ)
      (E : X → A → Matrix (Fin 2 × Fin dA) (Fin 2 × Fin dA) ℝ)
      (F : Y → B → Matrix (Fin 2 × Fin dB) (Fin 2 × Fin dB) ℝ),
      RealQT.IsDensity σ ∧ (σ * PAB dA dB).trace = 1 ∧
      (∀ x, RealQT.IsPOVM (E x)) ∧ (∀ y, RealQT.IsPOVM (F y)) ∧
      ∀ x y a b, p x y a b = (σ * rprodPW (E x a) (F y b)).trace}

end RealTsirelson


