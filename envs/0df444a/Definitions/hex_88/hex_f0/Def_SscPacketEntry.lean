-- Prove2me | Definitions.hex_88.hex_f0.Def_SscPacketEntry
-- name    : SscPacketEntry
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:21.720608+00:00
-- url     : https://prove2.me/theorems/88f028f8-9854-554b-9640-d61173f3f817
-- title:
--   Implicit evaluation of a packet row product
-- statement:
--   A recursive coefficient evaluator chooses a local term or consumes one target-mode exponent per affine row.

import Definitions.hex_c5.hex_25.Def_SscModes
import Mathlib.Algebra.MvPolynomial.Rename

namespace Ssc.D1

/-- The constant is the local contribution after fixing the port bits. Other terms are
indexed by the target modes in this packet. -/
noncomputable def affineRow {σ R : Type} [Fintype σ] [CommSemiring R] (a : R × (σ → R)) :
    MvPolynomial σ R :=
  MvPolynomial.C a.1 + Finset.univ.sum (fun z => MvPolynomial.C (a.2 z)*MvPolynomial.X z)

/-- Read one specified coefficient directly from affine rows, choosing one term per row.
The remaining exponent vector is decreased only along a selected mode. -/
def packetCoeff {σ R : Type} [Fintype σ] [DecidableEq σ] [CommSemiring R] :
    List (R × (σ → R)) → (σ → ℕ) → R
  | [], target => if ∀ z, target z=0 then 1 else 0
  | a :: rows, target =>
    a.1*packetCoeff rows target + Finset.univ.sum (fun z =>
      if target z=0 then 0 else
        a.2 z * packetCoeff rows (fun w => if w=z then target w-1 else target w))

/-- Value of a new packet vertex at its ordered port bits. Target exponents are read
from the row product, while source powers use the forms of this packet only. -/
def packetTensor {σ τ R : Type} [Fintype σ] [Fintype τ] [DecidableEq σ] [CommSemiring R]
    (rows : List Bool → List (R × (σ → R))) (forms : List Bool → τ → R)
    (target : σ → ℕ) (source : τ → ℕ) (args : List Bool) : R :=
  packetCoeff (rows args) target * Finset.univ.prod (fun z => forms args z ^ source z)

end Ssc.D1


