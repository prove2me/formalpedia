-- Prove2me | Definitions.hex_b4.hex_fb.Def_LocalDecodersFT_Groebner
-- name    : LocalDecodersFT_Groebner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:41.173833+00:00
-- url     : https://prove2.me/theorems/b4fbeb8c-4d41-5437-8bf9-6b7966ec600b
-- title:
--   Polynomial formalism: excitation map, weight order, Gröbner bases and the parallelized division process
-- statement:
--   Let $R=\mathbb F_2[x_1^{\pm1},\dots,x_D^{\pm1}]$ and $S=\mathbb F_2[x_1,\dots,x_D]$. An element of $R^m$ is a finitely supported $\mathbb F_2$-combination of module monomials $x^ue_a$, $u\in\mathbb Z^D$. Multiplication by $x^v$ translates by $v$. The **excitation map** $\varepsilon:R^{2q}\to R^m$ of a translation-invariant code is $R$-linear, and $\varepsilon^+=\operatorname{im}\varepsilon\cap S^m$.
--
--   The **weight** of a monomial is $\Phi(x^ue_a)=\sum_i\omega_iu_i+\eta_a$. Here $\omega_i>0$, $\{1,\omega_1,\dots,\omega_D\}$ is linearly independent over $\mathbb Q$, and the $\eta_a$ are distinct positive integers. The induced order compares weights, and $\mathrm{LT}(f)$ is the monomial of $f$ of largest weight. The monomial $x^ue_a$ is divisible by $x^ve_b$ iff $a=b$ and $v\le u$. A **Gröbner basis** $G=\{g_1,\dots,g_s\}\subseteq\varepsilon^+$ (Definition 9.2) has the property that the leading term of every nonzero element of $\varepsilon^+$ is divisible by some $\mathrm{LT}(g_j)$.
--
--   **Parallelized division** (p. 108). Fix $h_j$ with $\varepsilon h_j=g_j$, write $\mathrm{LT}(g_j)=x^{a_j}e_{b_j}$, and fix a priority ordering. In one round, every monomial $x^ue_a$ of the current syndrome divisible by some $\mathrm{LT}(g_j)$ triggers the move $x^{u-a_j}h_j$ for the highest-priority such $j$. All moves are added to the correction, and the syndrome is updated by their excitation.
--
--   **Formalization Note** $R^m$ is `(Fin D → ℤ) × Fin m →₀ ZMod 2`. An $R$-linear map is an additive map commuting with translations. The priority ordering is the index order of `Fin s`, which covers every ordering after relabelling. Definition 9.1 enters only through the weight order.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Section 9.1-9.2, Definitions 9.1-9.2, pp. 106-108

import Mathlib

/-!
Haah's polynomial formalism, the weight order, Gröbner bases and the parallelized division
process (Selub, Bhardwaj, Lake, arXiv:2609.11457v2, Section 9.1-9.2, pp. 106-108).

An element of the free module `R^m`, `R = 𝔽₂[x_1^{±1}, …, x_D^{±1}]`, is a finitely supported
`𝔽₂`-valued function on module monomials `x^u e_a` (`u ∈ ℤ^D`, `a ∈ [m]`); multiplication by a
monomial `x^v` is translation by `v`. A finitely supported Pauli operator modulo phases is an
element of `R^{n}` with `n = 2q` components per unit cell. The excitation map `ε : R^{2q} → R^m`
is `R`-linear, i.e. `𝔽₂`-linear and translation-commuting.
-/

namespace LocalDecodersFT

/-- Module monomials `x^u e_a` of `R^m`, `u ∈ ℤ^D`, `a ∈ Fin m`. -/
abbrev ModMon (D m : ℕ) := (Fin D → ℤ) × Fin m

/-- Elements of the free module `R^m` over `R = 𝔽₂[x^{±1}]`: finitely supported `𝔽₂`-vectors on
module monomials. -/
abbrev LMod (D m : ℕ) := ModMon D m →₀ ZMod 2

/-- Multiplication by the monomial `x^v`: translation by `v`. -/
noncomputable def translate {D m : ℕ} (v : Fin D → ℤ) (f : LMod D m) : LMod D m :=
  Finsupp.mapDomain (fun ua : ModMon D m => (ua.1 + v, ua.2)) f

/-- An `R`-linear map `R^n → R^m` (here: an excitation map `ε : R^{2q} → R^m`): an additive
(equivalently `𝔽₂`-linear) map commuting with all translations. -/
structure TIMap (D n m : ℕ) where
  toFun : LMod D n →+ LMod D m
  comm : ∀ (v : Fin D → ℤ) (h : LMod D n), toFun (translate v h) = translate v (toFun h)

/-- `f ∈ S^m`: all module monomials of `f` lie in the non-negative orthant `ℤ^D_{≥0}`. -/
def InOrthant {D m : ℕ} (f : LMod D m) : Prop := ∀ ua ∈ f.support, ∀ i, 0 ≤ ua.1 i

/-- `ε⁺ = im ε ∩ S^m` (p. 106): syndromes in the image of `ε` supported in the non-negative
orthant. -/
def EpsPlus {D n m : ℕ} (ε : TIMap D n m) : Set (LMod D m) :=
  {f | f ∈ Set.range ε.toFun ∧ InOrthant f}

/-- The weight `Φ(x^u e_a) = ∑_i ω_i u_i + η_a` of a module monomial (p. 107). -/
def weight {D m : ℕ} (ω : Fin D → ℝ) (η : Fin m → ℕ) (ua : ModMon D m) : ℝ :=
  ∑ i, ω i * (ua.1 i : ℝ) + (η ua.2 : ℝ)

/-- Admissible weight-order data (p. 107): positive reals `ω_1, …, ω_D` such that
`{1, ω_1, …, ω_D}` is linearly independent over `ℚ`, and distinct positive integers
`η_1, …, η_m`. -/
def IsWeightOrderData {D m : ℕ} (ω : Fin D → ℝ) (η : Fin m → ℕ) : Prop :=
  (∀ i, 0 < ω i) ∧ LinearIndependent ℚ (Fin.cons (1 : ℝ) ω : Fin (D + 1) → ℝ) ∧
    (∀ a, 0 < η a) ∧ Function.Injective η

/-- `μ` is the **leading term** `LT(f)` of `f ≠ 0` for the weight order (p. 106-107): a module
monomial of `f` of strictly largest weight. -/
def IsLeadingTerm {D m : ℕ} (ω : Fin D → ℝ) (η : Fin m → ℕ) (f : LMod D m) (μ : ModMon D m) :
    Prop :=
  μ ∈ f.support ∧ ∀ ν ∈ f.support, ν ≠ μ → weight ω η ν < weight ω η μ

/-- Divisibility of module monomials: `x^u e_a` is divisible by `x^v e_b` iff `a = b` and
`v_i ≤ u_i` for every `i` (p. 106). -/
def MonDvd {D m : ℕ} (v u : ModMon D m) : Prop := v.2 = u.2 ∧ ∀ i, v.1 i ≤ u.1 i

/-- A **Gröbner basis** of `ε⁺` with respect to the weight order (Definition 9.2, p. 107), with
designated leading terms `LT(g_j) = x^{a_j} e_{b_j}`: every `g_j` is a non-zero element of `ε⁺`
with leading term `lt j`, and the leading term of every non-zero element of `ε⁺` is divisible by
some `lt j`. -/
def IsGroebnerBasis {D n m s : ℕ} (ε : TIMap D n m) (ω : Fin D → ℝ) (η : Fin m → ℕ)
    (g : Fin s → LMod D m) (lt : Fin s → ModMon D m) : Prop :=
  (∀ j, g j ∈ EpsPlus ε ∧ IsLeadingTerm ω η (g j) (lt j)) ∧
    ∀ f ∈ EpsPlus ε, f ≠ 0 → ∀ μ, IsLeadingTerm ω η f μ → ∃ j, MonDvd (lt j) μ

open Classical in
/-- The move triggered by the monomial `ua` of a syndrome in one round of the parallelized
division process (p. 108): if `ua` is divisible by some `LT(g_j)`, the Pauli move
`x^{u − a_j} h_j` for the highest-priority such `j` (the least index in the priority ordering
`Fin s`), else `0`. -/
noncomputable def triggeredMove {D n m s : ℕ} (lt : Fin s → ModMon D m) (h : Fin s → LMod D n)
    (ua : ModMon D m) : LMod D n :=
  let J : Finset (Fin s) := Finset.univ.filter fun j => MonDvd (lt j) ua
  if hJ : J.Nonempty then translate (ua.1 - (lt (J.min' hJ)).1) (h (J.min' hJ)) else 0

/-- One synchronous round's total move: the modulo-two sum of the moves triggered by all
monomials of the current syndrome `f` (all triggers computed from the pre-update syndrome). -/
noncomputable def roundMove {D n m s : ℕ} (lt : Fin s → ModMon D m) (h : Fin s → LMod D n)
    (f : LMod D m) : LMod D n :=
  ∑ ua ∈ f.support, triggeredMove lt h ua

/-- The parallelized division process (p. 108): the pair (syndrome, accumulated correction)
after `t` rounds, starting from `(f, 0)`. Each round toggles the correction by the round's move
and updates the syndrome by the excitation of that move. -/
noncomputable def divisionProcess {D n m s : ℕ} (ε : TIMap D n m) (lt : Fin s → ModMon D m)
    (h : Fin s → LMod D n) (f : LMod D m) : ℕ → LMod D m × LMod D n
  | 0 => (f, 0)
  | t + 1 =>
    let p := divisionProcess ε lt h f t
    (p.1 + ε.toFun (roundMove lt h p.1), p.2 + roundMove lt h p.1)

end LocalDecodersFT


