-- Prove2me | Definitions.hex_fc.hex_ca.Def_HarrowThesis_UnitaryGates_Tensor
-- name    : HarrowThesis_UnitaryGates_Tensor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:30:27.440868+00:00
-- url     : https://prove2.me/theorems/fccad0c7-9a83-5d8f-b875-96a64fcd52c1
-- title:
--   Tensor products of resources, the standard protocol and sequential copies (Definitions 1.6, 1.8)
-- statement:
--   Tensor product of finite resources $(\mathcal N_1\otimes\mathcal N_2:\omega_1\otimes\omega_2)$ (p. 29), the null resource, tensor powers $(\mathcal N:\omega)^{\otimes k}$, the **standard protocol** $S[(\mathcal N:\omega)_\ell]=(\bigotimes_i\mathcal N_i:\bigotimes_i\omega_i)$ (Definition 1.8, p. 31) and $k$ sequential copies $\alpha^{\times k}$ of a depth-$\ell$ resource (Definition 1.6, p. 30). This module duplicates, unchanged, the corresponding module of the Chapter 1 draft (`HarrowThesis.Resources`, mission 01, not yet published; drafts cannot import drafts).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Definition 1.6 (p. 30) and Definition 1.8 (p. 31)

import Mathlib
import Definitions.hex_38.hex_c6.Def_HarrowThesis_UnitaryGates_FinRes

/-!
# Tensor products of finite resources and the standard protocol (Harrow, Definition 1.8)

Harrow, arXiv:quant-ph/0512255v1, p. 29 (tensor product of dynamic resources), Definition 1.6
(tensor powers and concatenation of depth-ℓ resources, p. 30) and Definition 1.8 (p. 31).

This module duplicates the Chapter 1 draft `HarrowThesis.Resources` (chunk 01, not yet published:
drafts cannot import drafts) in the Chapter 2 sub-namespace, unchanged except where noted.
-/

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.UnitaryGates

/-- Systems and test state of `(N₁ : ω₁) ⊗ (N₂ : ω₂)`: Alice's absolute input `A₁^abs A₂^abs`, …,
outputs `A₁A₂`, `B₁B₂`, test state `ω₁ ⊗ ω₂` on `(A₁^rel A₂^rel)(B₁^rel B₂^rel)`. -/
def Slot.tensor (s t : Slot) : Slot where
  Aabs := s.Aabs × t.Aabs
  Arel := s.Arel × t.Arel
  Babs := s.Babs × t.Babs
  Brel := s.Brel × t.Brel
  Aout := s.Aout × t.Aout
  Bout := s.Bout × t.Bout
  ω := fun i j => s.ω (i.1.1, i.2.1) (j.1.1, j.2.1) * t.ω (i.1.2, i.2.2) (j.1.2, j.2.2)

/-- Regrouping of the joint input of `s ⊗ t` into (input of `s`) × (input of `t`). -/
def Slot.tensorInEquiv (s t : Slot) : (s.tensor t).In ≃ s.In × t.In where
  toFun x := (((x.1.1.1, x.1.2.1), (x.2.1.1, x.2.2.1)), ((x.1.1.2, x.1.2.2), (x.2.1.2, x.2.2.2)))
  invFun y := (((y.1.1.1, y.2.1.1), (y.1.1.2, y.2.1.2)), ((y.1.2.1, y.2.2.1), (y.1.2.2, y.2.2.2)))
  left_inv x := rfl
  right_inv y := rfl

/-- Regrouping of the joint output of `s ⊗ t` into (output of `s`) × (output of `t`). -/
def Slot.tensorOutEquiv (s t : Slot) : (s.tensor t).Out ≃ s.Out × t.Out where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  left_inv x := rfl
  right_inv y := rfl

/-- **Tensor product of finite resources** (p. 29):
`(N₁ : ω₁) ⊗ (N₂ : ω₂) := (N₁ ⊗ N₂ : ω₁ ⊗ ω₂)`. -/
noncomputable def FinRes.tensor (r q : FinRes) : FinRes where
  slot := r.slot.tensor q.slot
  op := MatrixMap.submatrix ℂ (r.slot.tensorOutEquiv q.slot) ∘ₗ (r.op ⊗ₖₘ q.op) ∘ₗ
    MatrixMap.submatrix ℂ (r.slot.tensorInEquiv q.slot).symm

/-- The trivial (null) resource `∅`: no systems (one-dimensional), the identity operation and the
trivial test state; the unit of the tensor product. -/
def FinRes.null : FinRes where
  slot := { Aabs := Unit, Arel := Unit, Babs := Unit, Brel := Unit, Aout := Unit, Bout := Unit,
            ω := 1 }
  op := MatrixMap.submatrix ℂ (fun _ => (((), ()), ((), ())))

/-- Tensor product of a list of finite resources `(N₁ : ω₁) ⊗ ⋯ ⊗ (N_ℓ : ω_ℓ)` (the empty product
is the null resource). -/
noncomputable def tensorList : List FinRes → FinRes
  | [] => FinRes.null
  | r :: L => r.tensor (tensorList L)

/-- The **standard protocol** `S`, Harrow, arXiv:quant-ph/0512255v1, Definition 1.8, p. 31:
`S[(N : ω)^ℓ] = (⊗_{i=1}^ℓ N_i : ⊗_{i=1}^ℓ ω_i)`, the depth-1 tensor product of the list. -/
noncomputable def standardProtocol (L : List FinRes) : FinRes :=
  tensorList L

/-- Tensor power `(N : ω)^{⊗k}` of a finite resource. -/
noncomputable def FinRes.tensorPow (r : FinRes) (k : ℕ) : FinRes :=
  tensorList (List.replicate k r)

/-- Tensor power of a depth-ℓ resource, taken entrywise (Definition 1.6, p. 30):
`((N : ω)^ℓ)^{⊗k} := ((N₁ : ω₁)^{⊗k}, …, (N_ℓ : ω_ℓ)^{⊗k})`. -/
noncomputable def listTensorPow (L : List FinRes) (k : ℕ) : List FinRes :=
  L.map (fun r => r.tensorPow k)

/-- `k` sequential copies `(α)^{×k}` of a depth-ℓ resource (Definition 1.6 notation `×`, and
Definition 1.16 "k sequential uses"): the depth-`kℓ` collection made of `k` copies of each entry. -/
def listTimes (L : List FinRes) (k : ℕ) : List FinRes :=
  (List.replicate k L).flatten

end HarrowThesis.UnitaryGates


