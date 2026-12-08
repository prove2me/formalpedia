-- Prove2me | Definitions.hex_cc.hex_88.Def_HarrowThesis_Resources_ResClass
-- name    : HarrowThesis_Resources_ResClass
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:31.814412+00:00
-- url     : https://prove2.me/theorems/cc882f4d-f902-54d5-a3b3-168d80218095
-- title:
--   Equivalence classes $\widetilde{\mathcal R}$ of resources with $\ge$, $+$ and scaling (Definition 1.26)
-- statement:
--   **Definition 1.26** (p. 40). $\tilde\alpha$ is the set of all $\alpha'\in\mathcal R$ with $\alpha'\equiv\alpha$; $\widetilde{\mathcal R}$ is the set of equivalence classes of resources in $\mathcal R$. On $\widetilde{\mathcal R}$: $\tilde\alpha\ge\tilde\beta$ iff $\alpha'\ge\beta'$ for all $\alpha'\in\tilde\alpha$ and $\beta'\in\tilde\beta$; $\tilde\alpha+\tilde\beta$ is the union of $\widetilde{\alpha'+\beta'}$ over all $\alpha'\in\tilde\alpha$, $\beta'\in\tilde\beta$; $z\tilde\alpha$ is the union of $\widetilde{z\alpha'}$ over all $\alpha'\in\tilde\alpha$. The operations are defined on arbitrary sets of resources; the theorems apply them to classes.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Definition 1.26, p. 40

import Mathlib
import Definitions.hex_c3.hex_f6.Def_HarrowThesis_Resources_AsymRes

/-!
# Equivalence classes of resources (Harrow, Definition 1.26)

Harrow, arXiv:quant-ph/0512255v1, Definition 1.26, p. 40.
-/

namespace HarrowThesis.Resources

/-- The **equivalence class** `α̃` of `α` (Definition 1.26, p. 40): the set of all resources
`α′ ∈ R` with `α′ ≡ α`. -/
def AsymRes.cls (α : AsymRes) : Set AsymRes :=
  {α' | α'.InR ∧ α'.Equiv α}

/-- `R̃`, the set of equivalence classes of resources in `R` (Definition 1.26). -/
def ResClasses : Set (Set AsymRes) :=
  {A | ∃ α : AsymRes, α.InR ∧ A = α.cls}

/-- The relation `≥` on `R̃` (Definition 1.26): `α̃ ≥ β̃` iff `α′ ≥ β′` for all `α′ ∈ α̃` and
`β′ ∈ β̃`. -/
def ClassGe (A B : Set AsymRes) : Prop :=
  ∀ α' ∈ A, ∀ β' ∈ B, α'.Ge β'

/-- The operation `+` on `R̃` (Definition 1.26): `α̃ + β̃` is the union of `(α′ + β′)~` over all
`α′ ∈ α̃` and `β′ ∈ β̃`. -/
def classAdd (A B : Set AsymRes) : Set AsymRes :=
  ⋃ α' ∈ A, ⋃ β' ∈ B, (α' + β').cls

/-- The operation `·` on `R̃` (Definition 1.26): `zα̃` is the union of `(zα′)~` over all
`α′ ∈ α̃` (for positive real `z`). -/
noncomputable def classSmul (z : ℝ) (A : Set AsymRes) : Set AsymRes :=
  ⋃ α' ∈ A, (z • α').cls

end HarrowThesis.Resources


