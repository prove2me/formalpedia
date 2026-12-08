-- Prove2me | Definitions.hex_38.hex_c6.Def_HarrowThesis_UnitaryGates_FinRes
-- name    : HarrowThesis_UnitaryGates_FinRes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:27:09.479407+00:00
-- url     : https://prove2.me/theorems/38c6ad6d-b1a6-5207-a89b-1f97064eefce
-- title:
--   Finite resources $(\mathcal N:\omega)$, their distance and appending maps (Definition 1.5)
-- statement:
--   **Definition 1.5** (pp. 28–29). A finite dynamic resource $(\mathcal N:\omega)$ is an operation $\mathcal N:A'B'\to AB$ with inputs split as $A'=A^{\rm abs}A^{\rm rel}$, $B'=B^{\rm abs}B^{\rm rel}$ and a test state $\omega^{A^{\rm rel}B^{\rm rel}}$ (`Slot`, `FinRes`, validity `FinRes.IsValid`). A static resource $\rho^{AB}$ is its appending map $\sigma\mapsto\operatorname{Tr}(\sigma)\rho$ (`staticRes`). Two resources with the same slot are at distance $\|\mathcal N'-\mathcal N\|_\omega$ (p. 29). This module duplicates, unchanged, the corresponding module of the Chapter 1 draft (`HarrowThesis.Resources`, mission 01, not yet published; drafts cannot import drafts).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Definition 1.5 and the distance of resources, pp. 28–29

import Mathlib
import Definitions.hex_4e.hex_db.Def_HarrowThesis_Resources_opDist

/-!
# Finite resources (Harrow, Definition 1.5)

Harrow, arXiv:quant-ph/0512255v1, Definition 1.5 and the distance of resources, pp. 28–29.

This module duplicates the Chapter 1 draft `HarrowThesis.Resources` (chunk 01, not yet published:
drafts cannot import drafts) in the Chapter 2 sub-namespace, unchanged except where noted.
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.UnitaryGates

/-- The **systems and test state** of a finite dynamic resource `(N : ω)` (Definition 1.5,
pp. 28–29): Alice's input `A′ = A^abs A^rel`, Bob's input `B′ = B^abs B^rel`, the outputs `A`
(Alice) and `B` (Bob), all finite, and the test state `ω^{A^rel B^rel}`. Two resources with the
same `Slot` have the same systems and the same test state. Fields: `Aabs`, `Arel` (Alice's
absolute and relative inputs), `Babs`, `Brel` (Bob's), `Aout`, `Bout` (outputs), `ω` (test state). -/
structure Slot where
  (Aabs Arel Babs Brel Aout Bout : Type)
  [fAabs : Fintype Aabs]
  [fArel : Fintype Arel]
  [fBabs : Fintype Babs]
  [fBrel : Fintype Brel]
  [fAout : Fintype Aout]
  [fBout : Fintype Bout]
  [dAabs : DecidableEq Aabs]
  [dArel : DecidableEq Arel]
  [dBabs : DecidableEq Babs]
  [dBrel : DecidableEq Brel]
  [dAout : DecidableEq Aout]
  [dBout : DecidableEq Bout]
  /-- The test state `ω^{A^rel B^rel}`. -/
  ω : Matrix (Arel × Brel) (Arel × Brel) ℂ

attribute [instance] Slot.fAabs Slot.fArel Slot.fBabs Slot.fBrel Slot.fAout Slot.fBout
  Slot.dAabs Slot.dArel Slot.dBabs Slot.dBrel Slot.dAout Slot.dBout

/-- Alice's input system `A′ = A^abs A^rel`. -/
abbrev Slot.Ain (s : Slot) : Type := s.Aabs × s.Arel
/-- Bob's input system `B′ = B^abs B^rel`. -/
abbrev Slot.Bin (s : Slot) : Type := s.Babs × s.Brel
/-- The joint input `A′B′`. -/
abbrev Slot.In (s : Slot) : Type := s.Ain × s.Bin
/-- The joint output `AB`. -/
abbrev Slot.Out (s : Slot) : Type := s.Aout × s.Bout

/-- Restriction of a state on `A′B′` to the relative systems `A^rel B^rel`. -/
def Slot.relPart (s : Slot) (ρ : Matrix s.In s.In ℂ) : Matrix (s.Arel × s.Brel) (s.Arel × s.Brel) ℂ :=
  fun i j => ∑ a : s.Aabs, ∑ b : s.Babs, ρ ((a, i.1), (b, i.2)) ((a, j.1), (b, j.2))

/-- The regrouping `A′B′ = (A^abs A^rel)(B^abs B^rel) ≃ (A^rel B^rel)(A^abs B^abs)`, relative part
first, used to apply Eq. (1.3) to a resource. -/
def Slot.relAbsEquiv (s : Slot) : (s.Arel × s.Brel) × (s.Aabs × s.Babs) ≃ s.In where
  toFun p := ((p.2.1, p.1.1), (p.2.2, p.1.2))
  invFun q := ((q.1.2, q.2.2), (q.1.1, q.2.1))
  left_inv p := rfl
  right_inv q := rfl

/-- A **finite dynamic resource** `(N : ω)` (Definition 1.5, p. 28): an operation
`N : A′B′ → AB` together with its systems and test state `ω^{A^rel B^rel}` (`slot`). A finite
static resource `ρ^{AB}` is the dynamic resource `A_ρ` with no inputs (see `staticRes`); a proper
dynamic resource is one with `A^rel B^rel = ∅` (trivial relative systems). -/
structure FinRes where
  /-- Systems and test state. -/
  slot : Slot
  /-- The operation `N : A′B′ → AB`. -/
  op : MatrixMap slot.In slot.Out ℂ

/-- The data of Definition 1.5 is genuine: `N` is a quantum operation (CPTP) and `ω` is a state. -/
def FinRes.IsValid (r : FinRes) : Prop :=
  HarrowThesis.Resources.IsOperation r.op ∧ HarrowThesis.Resources.IsDensity r.slot.ω

/-- **Distance of two dynamic resources with the same test state** (p. 29):
`‖(N′ : ω) − (N : ω)‖ := ‖N′ − N‖_ω`, Eq. (1.3) with relative input `A^rel B^rel` and absolute
input `A^abs B^abs`. -/
noncomputable def Slot.dist (s : Slot) (N' N : MatrixMap s.In s.Out ℂ) : ENNReal :=
  HarrowThesis.Resources.opDist (HarrowThesis.Resources.reindexIn s.relAbsEquiv N') (HarrowThesis.Resources.reindexIn s.relAbsEquiv N) s.ω

/-- The test state of the slot is a **product state between Alice and Bob**,
`ω^{A^rel B^rel} = ω^{A^rel} ⊗ ω^{B^rel}` with states `ω^{A^rel}`, `ω^{B^rel}` (p. 29: "we will almost
always consider resources where the test state ω is a product state"). -/
def Slot.HasProductTest (s : Slot) : Prop :=
  ∃ (ωA : Matrix s.Arel s.Arel ℂ) (ωB : Matrix s.Brel s.Brel ℂ),
    HarrowThesis.Resources.IsDensity ωA ∧ HarrowThesis.Resources.IsDensity ωB ∧ s.ω = Matrix.kroneckerMap (· * ·) ωA ωB

/-- The **appending map** `A_ρ` of a state `ρ^{AB}` (p. 24): the operation with no inputs that
outputs `ρ`, `A_ρ(σ) = Tr(σ) ρ`. As a finite resource it is the static resource `ρ^{AB}`
(Definition 1.5: a static resource is identified with `A_ρ`, a proper dynamic resource). -/
noncomputable def staticRes {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : FinRes where
  slot :=
    { Aabs := Unit, Arel := Unit, Babs := Unit, Brel := Unit, Aout := A, Bout := B, ω := 1 }
  op :=
    { toFun := fun σ => σ.trace • ρ
      map_add' := fun σ τ => by rw [Matrix.trace_add, add_smul]
      map_smul' := fun c σ => by rw [Matrix.trace_smul, smul_eq_mul, mul_smul]; rfl }

end HarrowThesis.UnitaryGates


