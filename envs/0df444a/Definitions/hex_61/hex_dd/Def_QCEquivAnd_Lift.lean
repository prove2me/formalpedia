-- Prove2me | Definitions.hex_61.hex_dd.Def_QCEquivAnd_Lift
-- name    : QCEquivAnd_Lift
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:10.765834+00:00
-- url     : https://prove2.me/theorems/61ddeefc-6fd3-5803-b485-768079d4c5fc
-- title:
--   Lifted restrictions $D\circ\mathrm{And}_2$ (Algorithm 1), masked variables and the distribution $U_p(D\circ\mathrm{And}_2)$
-- statement:
--   Let $D$ be a semi-adaptive restriction tree for $f$ on the variables $z_1,\dots,z_n$, with core set $V$. For $\rho_f\in D$ the **lifted restriction** $\rho=\mathrm{Lift}_D(\rho_f)$ on the $2n$ variables of $f\circ\mathrm{And}_2$ takes values in $\{0,1,*,\Delta\}$:
--   $$(\rho(x_i),\rho(y_i))=\begin{cases}(\Delta,0)&\rho_f(z_i)=0,\ z_i\in V,\\(*,1)&\rho_f(z_i)=*,\ z_i\in V,\\(1,1)&\rho_f(z_i)=1,\ z_i\notin V,\\(1,0)&\rho_f(z_i)=0,\ z_i\notin V.\end{cases}$$
--   $D\circ\mathrm{And}_2=\{\mathrm{Lift}_D(\rho_f):\rho_f\in D\}$. Both $*$ and $\Delta$ are free variables when a lifted restriction is applied; the $\Delta$-variables are **masked**, $M(\rho)=\{x_i:\rho(x_i)=\Delta\}$, and $\mathbb E_{x_{M(\rho)}}[\cdot]$ averages over independent uniform assignments to them.
--
--   For $p\in(0,1)$ with $pd$ an integer, $U_p(D\circ\mathrm{And}_2)$ is the uniform distribution on $U=\{\rho\in D\circ\mathrm{And}_2:|\rho^{-1}(*)|=pd\}$.
--
--   This module also fixes the summand $(p\sqrt{ed/t})^t$ of Claim 4.2, read as $1$ at $t=0$.
--
--   **Formalization Note** The variables $x_i,y_i$ are `Sum.inl i`, `Sum.inr i` of `Fin n ⊕ Fin n`. Restricted and averaged functions are functions on the whole $2n$-cube that do not depend on the fixed variables. The core set is `coreVars D`.
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, pp. 12–14, Algorithm 1 (p. 13) and Section 4.1 (p. 14)

import Mathlib
import Definitions.hex_4a.hex_3d.Def_QCEquivAnd_Restriction
import Definitions.hex_58.hex_31.Def_QCEquivAnd_Comm

/-!
# Lifted restrictions `D ∘ And2` (Algorithm 1), masked variables and the distribution `U_p`

arXiv:2606.03249v1, Section 4, Algorithm 1 and the paragraph after it, p. 13; Section 4.1,
p. 14 (`U_p(D ∘ And2)`).

Conventions.
* The variables of `f ∘ And2` are `x₁,…,x_n, y₁,…,y_n`, indexed by `Fin n ⊕ Fin n`
  (`inl i` is `x_i`, `inr i` is `y_i`).
* A lifted restriction takes values in `{0, 1, ∗, ∆}`; both `∗` and `∆` are free variables, `∆`
  marks a masked variable.
-/

noncomputable section

open Finset

namespace QCEquivAnd

/-- The symbols `0, 1, ∗, ∆` of a lifted restriction. -/
inductive LSym
  | zero
  | one
  | star
  | mask
  deriving DecidableEq

/-- A restriction with values in `{0, 1, ∗, ∆}`. -/
abbrev LRestriction (ι : Type*) := ι → LSym

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The underlying `{0,1,∗}` restriction: `∗` and `∆` are both free. -/
def LRestriction.toRestr (ρ : LRestriction ι) : Restriction ι := fun i =>
  match ρ i with
  | LSym.zero => some false
  | LSym.one => some true
  | LSym.star => none
  | LSym.mask => none

/-- The masked variables `M(ρ) = {v : ρ(v) = ∆}`. -/
def LRestriction.masked (ρ : LRestriction ι) : Finset ι := univ.filter fun i => ρ i = LSym.mask

/-- The starred variables `ρ⁻¹(∗)`. -/
def LRestriction.stars (ρ : LRestriction ι) : Finset ι := univ.filter fun i => ρ i = LSym.star

/-- `𝔼_{x_M}[h]`: the average of `h` over independent uniform assignments to the variables in `M`,
the other variables kept. -/
def expectOver (M : Finset ι) (h : Cube ι → ℝ) : Cube ι → ℝ := fun x =>
  ((2 : ℝ) ^ M.card)⁻¹ * ∑ T ∈ M.powerset, h fun i => if i ∈ M then decide (i ∈ T) else x i

/-- `f ∘ And2` as a function of the `2n` variables `x₁,…,x_n, y₁,…,y_n`. -/
def andFunCube {n : ℕ} (f : Cube (Fin n) → Bool) : Cube (Fin n ⊕ Fin n) → Bool :=
  fun z => andFun f (fun i => z (Sum.inl i)) (fun i => z (Sum.inr i))

/-- A function `g` of the `x`-variables viewed as a function of all `2n` variables. -/
def xOnly {n : ℕ} (g : Cube (Fin n) → Bool) : Cube (Fin n ⊕ Fin n) → Bool :=
  fun z => g fun i => z (Sum.inl i)

/-- `Lift_D(ρ_f)` (Algorithm 1, p. 13), with `V` the core variables of the tree `D`:
`(ρ(x_i), ρ(y_i)) = (∆, 0)` if `ρ_f(z_i) = 0`, `z_i ∈ V`; `(∗, 1)` if `ρ_f(z_i) = ∗`, `z_i ∈ V`;
`(1, 1)` if `ρ_f(z_i) = 1`, `z_i ∉ V`; `(1, 0)` if `ρ_f(z_i) = 0`, `z_i ∉ V`. -/
def liftR {n : ℕ} (D : Finset (Restriction (Fin n))) (ρf : Restriction (Fin n)) :
    LRestriction (Fin n ⊕ Fin n)
  | Sum.inl i =>
      if i ∈ coreVars D then (if ρf i = none then LSym.star else LSym.mask) else LSym.one
  | Sum.inr i =>
      if i ∈ coreVars D then (if ρf i = none then LSym.one else LSym.zero)
      else (if ρf i = some true then LSym.one else LSym.zero)

/-- The collection `D ∘ And2 = {Lift_D(ρ_f) : ρ_f ∈ D}` of lifted restrictions (Algorithm 1). -/
def liftFamily {n : ℕ} (D : Finset (Restriction (Fin n))) : Finset (LRestriction (Fin n ⊕ Fin n)) :=
  D.image (liftR D)

/-- The restricted function `h|ρ` of a lifted restriction, `∗` and `∆` free. -/
def restrictL (ρ : LRestriction ι) (h : Cube ι → ℝ) : Cube ι → ℝ := restrictFn ρ.toRestr h

/-- The support `U = {ρ ∈ D ∘ And2 : |ρ⁻¹(∗)| = m}` of `U_p(D ∘ And2)` (p. 14), with `m = pd`. -/
def upSupport {n : ℕ} (D : Finset (Restriction (Fin n))) (m : ℕ) :
    Finset (LRestriction (Fin n ⊕ Fin n)) :=
  (liftFamily D).filter fun ρ => ρ.stars.card = m

/-- `𝔼_{ρ ∼ U_p(D ∘ And2)}[Φ(ρ)]`: the uniform average of `Φ` over `U`, where `m = pd`
(Section 4.1, p. 14). -/
def upExpect {n : ℕ} (D : Finset (Restriction (Fin n))) (m : ℕ)
    (Φ : LRestriction (Fin n ⊕ Fin n) → ℝ) : ℝ :=
  ((upSupport D m).card : ℝ)⁻¹ * ∑ ρ ∈ upSupport D m, Φ ρ

/-- The summand `(p √(e d / t))^t` of the bound of Claim 4.2 (p. 14), read as `1` at `t = 0`
(the value `√C(d,0) · p^0 = 1` of the corresponding term in the proof). -/
def claim42Term (p : ℝ) (d t : ℕ) : ℝ :=
  if t = 0 then 1 else (p * Real.sqrt (Real.exp 1 * (d : ℝ) / (t : ℝ))) ^ t

end QCEquivAnd


