-- Prove2me | Definitions.hex_23.hex_8a.Def_HarrowThesis_UnitaryGates_Reduces
-- name    : HarrowThesis_UnitaryGates_Reduces
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:30:27.34214+00:00
-- url     : https://prove2.me/theorems/238a46db-9a81-5d3e-a697-59afd70f8172
-- title:
--   Local maps and exact reduction $(\mathcal N_1:\omega_1)\,{*}{\ge}\,(\mathcal N_2:\omega_2)$ (Eqs. (1.5)–(1.6))
-- statement:
--   `localMap` $\mathcal E_A\otimes\mathcal E_B$ is the product of an Alice and a Bob operation. **Exact reduction** (Eqs. (1.5)–(1.6), p. 29): $\mathcal N_2=(\mathcal D_A\otimes\mathcal D_B)\mathcal N_1(\mathcal E_A\otimes\mathcal E_B)$ for local operations, with every extension of $\omega_2$ encoded into an extension of $\omega_1$; `ListReduces` is its depth-$\ell$ version (p. 31). This module duplicates, unchanged, the corresponding module of the Chapter 1 draft (`HarrowThesis.Resources`, mission 01, not yet published; drafts cannot import drafts).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eqs. (1.5)–(1.6), p. 29, and p. 31

import Mathlib
import Definitions.hex_38.hex_c6.Def_HarrowThesis_UnitaryGates_FinRes

/-!
# Exact reduction of finite resources (Harrow, Eqs. (1.5)–(1.6), and its depth-ℓ version)

Harrow, arXiv:quant-ph/0512255v1, §1.2.2, p. 29, and p. 31 (resources of depth > 1).

This module duplicates the Chapter 1 draft `HarrowThesis.Resources` (chunk 01, not yet published:
drafts cannot import drafts) in the Chapter 2 sub-namespace, unchanged except where noted.
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.UnitaryGates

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

end HarrowThesis.UnitaryGates


