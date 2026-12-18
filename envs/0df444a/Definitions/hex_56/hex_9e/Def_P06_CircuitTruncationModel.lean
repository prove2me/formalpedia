-- Prove2me | Definitions.hex_56.hex_9e.Def_P06_CircuitTruncationModel
-- name    : P06_CircuitTruncationModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:49:00.815525+00:00
-- url     : https://prove2.me/theorems/569e3488-fd00-5016-8918-9aea8469032b
-- title:
--   Shared arithmetic circuits and recursive degree layers
-- statement:
--   A topologically ordered finite arithmetic DAG over F₂ with constant, input, sum and product gates, its ordinary polynomial semantics, and recursively computed homogeneous layers through a degree bound.
-- source:
--   P06 research archive, degree auditing and polynomial identity testing; homogeneous truncation semantic component; no originality claim.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic

namespace PitAuditCircuit

abbrev Coeff := ZMod 2
abbrev Poly := MvPolynomial ℕ Coeff
abbrev Scaled := Polynomial Poly

inductive Gate : Nat → Type where
  | zero {n : Nat} : Gate n
  | one {n : Nat} : Gate n
  | input {n : Nat} (v : ℕ) : Gate n
  | add {n : Nat} (left right : Fin n) : Gate n
  | mul {n : Nat} (left right : Fin n) : Gate n

abbrev Circuit (s : Nat) := (i : Fin s) → Gate i.val

noncomputable def evalAt {s : Nat} (c : Circuit s) : (n : Nat) → n < s → Poly
  | n, hn =>
    match c ⟨n, hn⟩ with
    | .zero => 0
    | .one => 1
    | .input v => MvPolynomial.X v
    | .add left right =>
        evalAt c left.val (Nat.lt_trans left.isLt hn) +
          evalAt c right.val (Nat.lt_trans right.isLt hn)
    | .mul left right =>
        evalAt c left.val (Nat.lt_trans left.isLt hn) *
          evalAt c right.val (Nat.lt_trans right.isLt hn)
termination_by n _ => n

noncomputable def evalScaledAt {s : Nat} (c : Circuit s) : (n : Nat) → n < s → Scaled
  | n, hn =>
    match c ⟨n, hn⟩ with
    | .zero => 0
    | .one => 1
    | .input v => Polynomial.C (MvPolynomial.X v) * Polynomial.X
    | .add left right =>
        evalScaledAt c left.val (Nat.lt_trans left.isLt hn) +
          evalScaledAt c right.val (Nat.lt_trans right.isLt hn)
    | .mul left right =>
        evalScaledAt c left.val (Nat.lt_trans left.isLt hn) *
          evalScaledAt c right.val (Nat.lt_trans right.isLt hn)
termination_by n _ => n

noncomputable def layerAt {s : Nat} (d : Nat) (c : Circuit s) :
    (n : Nat) → n < s → Nat → Poly
  | n, hn, k =>
    match c ⟨n, hn⟩ with
    | .zero => 0
    | .one => if k = 0 then 1 else 0
    | .input v => if k = 1 then MvPolynomial.X v else 0
    | .add left right =>
        layerAt d c left.val (Nat.lt_trans left.isLt hn) k +
          layerAt d c right.val (Nat.lt_trans right.isLt hn) k
    | .mul left right =>
        if k ≤ d then
          ∑ j ∈ Finset.range (k + 1),
            layerAt d c left.val (Nat.lt_trans left.isLt hn) j *
              layerAt d c right.val (Nat.lt_trans right.isLt hn) (k - j)
        else 0
termination_by n _ _ => n

noncomputable def layersThrough {s : Nat} (d : Nat) (c : Circuit s) (out : Fin s) : Poly :=
  ∑ k ∈ Finset.range (d + 1), layerAt d c out.val out.isLt k

noncomputable def scaledCoefficientTruncation {s : Nat} (d : Nat) (c : Circuit s)
    (out : Fin s) : Poly :=
  ∑ k ∈ Finset.range (d + 1), (evalScaledAt c out.val out.isLt).coeff k

noncomputable def homogeneousTruncation (d : Nat) (p : Poly) : Poly :=
  ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p


end PitAuditCircuit


