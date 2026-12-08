-- Prove2me | Definitions.hex_dd.hex_b8.Def_HarrowThesis_Tradeoffs_Tensor
-- name    : HarrowThesis_Tradeoffs_Tensor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T15:22:54.482438+00:00
-- url     : https://prove2.me/theorems/ddb879e9-8d6f-54f0-86a1-0602ebfd4200
-- title:
--   Tensor products of finite resources, the standard protocol $\mathbf S$ (Definition 1.8), tensor powers and $k$ sequential copies of depth-$\ell$ resources
-- statement:
--   (p. 29) $(\mathcal N_1:\omega_1)\otimes(\mathcal N_2:\omega_2):=(\mathcal N_1\otimes\mathcal N_2:\omega_1\otimes\omega_2)$, with Alice's systems $A_1A_2$ and Bob's $B_1B_2$. The empty tensor product is the null resource (trivial systems, identity operation).
--
--   **Definition 1.8** (p. 31): the **standard protocol** flattens a depth-$\ell$ resource into its depth-1 tensor product, $\mathbf S[(\mathcal N:\omega)^\ell]=(\bigotimes_{i=1}^\ell\mathcal N_i:\bigotimes_{i=1}^\ell\omega_i)$.
--
--   (Definition 1.6, p. 30) The tensor power of a depth-$\ell$ resource is taken entrywise, $((\mathcal N:\omega)^\ell)^{\otimes k}:=((\mathcal N_1:\omega_1)^{\otimes k},\dots,(\mathcal N_\ell:\omega_\ell)^{\otimes k})$; and $(\alpha)^{\times k}$ denotes $k$ sequential copies, the depth-$k\ell$ collection made of $k$ copies of each entry (Definition 1.6's $\times$ notation; Definition 1.16, "k sequential uses").
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Definition 1.6, p. 30, Definition 1.8, p. 31, and p. 29

import Mathlib
import Definitions.hex_a1.hex_5b.Def_HarrowThesis_Tradeoffs_FinRes

/-!
# Tensor products of finite resources and the standard protocol (Harrow, Definition 1.8)

Harrow, arXiv:quant-ph/0512255v1, p. 29 (tensor product of dynamic resources), Definition 1.6
(tensor powers and concatenation of depth-ℓ resources, p. 30) and Definition 1.8 (p. 31).
-/

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Tradeoffs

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

end HarrowThesis.Tradeoffs


