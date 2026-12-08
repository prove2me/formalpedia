-- Prove2me | Definitions.hex_de.hex_e6.Def_HarrowThesis_Tradeoffs_Reduces
-- name    : HarrowThesis_Tradeoffs_Reduces
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T15:22:34.049623+00:00
-- url     : https://prove2.me/theorems/dee61b20-890a-5c5e-a7cc-da0655c45cd7
-- title:
--   Exact reduction $(\mathcal N_1:\omega_1)\overset{*}{\ge}(\mathcal N_2:\omega_2)$ (Eqs. (1.5)–(1.6)) and its depth-$\ell$ version
-- statement:
--   (p. 29) $(\mathcal N_1:\omega_1)\overset{*}{\ge}(\mathcal N_2:\omega_2)$ if there are local operations $\mathcal E_A:A_2'\to A_1'$, $\mathcal D_A:A_1\to A_2$ for Alice and $\mathcal E_B:B_2'\to B_1'$, $\mathcal D_B:B_1\to B_2$ for Bob with
--   $$\mathcal N_2=(\mathcal D_A\otimes\mathcal D_B)\,\mathcal N_1\,(\mathcal E_A\otimes\mathcal E_B)\qquad(1.5)$$
--   and the simulation is **valid**: every extension $\zeta_2\supseteq\omega_2$ (a state on $A_2'B_2'$ whose restriction to $A_2^{\rm rel}B_2^{\rm rel}$ is $\omega_2$) is mapped to an extension $(\mathcal E_A\otimes\mathcal E_B)\zeta_2\supseteq\omega_1$ (1.6).
--
--   For depth-$\ell$ resources (p. 31): $(\mathcal N:\omega)^\ell\overset{*}{\ge}(\mathcal N':\omega')^{\ell'}$ if there is an injective $f:[\ell']\to[\ell]$ with $(\mathcal N_{f(i)}:\omega_{f(i)})\overset{*}{\ge}(\mathcal N'_i:\omega'_i)$ for all $i$.
--
--   **Formalization Note** The page prints (1.6) as "for every $\zeta_1\supset\omega_1$, $\zeta_2:=(\mathcal E_A\otimes\mathcal E_B)\zeta_1\supset\omega_2$". Since $\mathcal E_A\otimes\mathcal E_B$ maps $A_2'B_2'$ to $A_1'B_1'$ it can only act on states of $A_2'B_2'$; the definition reads the condition as "valid inputs of $\mathcal N_2$ are encoded into valid inputs of $\mathcal N_1$", the only type-correct reading and the one the word *valid* describes. A depth-$\ell$ resource is a list; its order carries no meaning (protocols may use the entries in any order).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eqs. (1.5)–(1.6), p. 29, and p. 31

import Mathlib
import Definitions.hex_a1.hex_5b.Def_HarrowThesis_Tradeoffs_FinRes

/-!
# Exact reduction of finite resources (Harrow, Eqs. (1.5)–(1.6), and its depth-ℓ version)

Harrow, arXiv:quant-ph/0512255v1, §1.2.2, p. 29, and p. 31 (resources of depth > 1).
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Tradeoffs

/-- The local product `E_A ⊗ E_B` of an Alice map `A₁ → A₂` and a Bob map `B₁ → B₂`, acting on the
joint system `A₁B₁ → A₂B₂`. -/
noncomputable def localMap {A1 A2 B1 B2 : Type} [Fintype A1] [Fintype A2] [Fintype B1]
    [Fintype B2] [DecidableEq A1] [DecidableEq B1]
    (EA : MatrixMap A1 A2 ℂ) (EB : MatrixMap B1 B2 ℂ) : MatrixMap (A1 × B1) (A2 × B2) ℂ :=
  EA ⊗ₖₘ EB

/-- **Exact reduction** `(N₁ : ω₁) *≥ (N₂ : ω₂)`, Harrow, arXiv:quant-ph/0512255v1, Eqs. (1.5)–(1.6),
p. 29: there are local operations `E_A : A′₂ → A′₁`, `D_A : A₁ → A₂` for Alice and
`E_B : B′₂ → B′₁`, `D_B : B₁ → B₂` for Bob with
`N₂ = (D_A ⊗ D_B) N₁ (E_A ⊗ E_B)` (1.5), and the simulation is *valid*: every extension of `ω₂`
(every state on `A′₂B′₂` whose restriction to `A₂^rel B₂^rel` is `ω₂`) is mapped by `E_A ⊗ E_B` to
an extension of `ω₁` (1.6).

Correction of a typo in (1.6): the page writes "for every `ζ₁ ⊃ ω₁`, `ζ₂ := (E_A ⊗ E_B)ζ₁ ⊃ ω₂`",
but `E_A ⊗ E_B` maps `A′₂B′₂` to `A′₁B′₁`, so it can only be applied to extensions of `ω₂`; the
condition is that valid inputs of `N₂` are encoded into valid inputs of `N₁`. -/
def FinRes.Reduces (r₁ r₂ : FinRes) : Prop :=
  ∃ (EA : MatrixMap r₂.slot.Ain r₁.slot.Ain ℂ) (EB : MatrixMap r₂.slot.Bin r₁.slot.Bin ℂ)
    (DA : MatrixMap r₁.slot.Aout r₂.slot.Aout ℂ) (DB : MatrixMap r₁.slot.Bout r₂.slot.Bout ℂ),
    HarrowThesis.Resources.IsOperation EA ∧ HarrowThesis.Resources.IsOperation EB ∧ HarrowThesis.Resources.IsOperation DA ∧ HarrowThesis.Resources.IsOperation DB ∧
    r₂.op = localMap DA DB ∘ₗ r₁.op ∘ₗ localMap EA EB ∧
    ∀ ζ : Matrix r₂.slot.In r₂.slot.In ℂ, HarrowThesis.Resources.IsDensity ζ → r₂.slot.relPart ζ = r₂.slot.ω →
      r₁.slot.relPart (localMap EA EB ζ) = r₁.slot.ω

/-- **Exact reduction of depth-ℓ resources** (p. 31): `(N : ω)^ℓ *≥ (N′ : ω′)^{ℓ′}` if there is an
injective `f : [ℓ′] → [ℓ]` with `(N_{f(i)} : ω_{f(i)}) *≥ (N′_i : ω′_i)` for all `i`. A depth-ℓ
resource is a list of finite resources (its order carries no meaning: protocols may use the
entries in any order). -/
def ListReduces (L L' : List FinRes) : Prop :=
  ∃ f : Fin L'.length → Fin L.length, Function.Injective f ∧
    ∀ i, FinRes.Reduces (L.get (f i)) (L'.get i)

end HarrowThesis.Tradeoffs


