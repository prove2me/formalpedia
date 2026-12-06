-- Prove2me | Definitions.hex_ad.hex_71.Def_RNotes_PartIII_Basic_Partition
-- name    : RNotes_PartIII_Basic_Partition
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:57:22.635337+00:00
-- url     : https://prove2.me/theorems/ad71a0cf-ce09-56f2-81c9-1a7e9caf47a6
-- title:
--   Lost Notebook formalization support module PartIII.Basic.Partition
-- statement:
--   Support module `RNotes.PartIII.Basic.Partition` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Basic.Partition of the rnote repository at 10f18208.

import Definitions.hex_67.hex_da.Def_RNotesQseries_Chapter01_GenFun
import Definitions.hex_6a.hex_f0.Def_RNotes_PartIII_Basic_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Basic.Partition

open PowerSeries
open scoped PowerSeries.WithPiTopology

/--
The ordinary unrestricted partition function `p(n)`.

`Nat.Partition n` is Mathlib's type of multisets of positive natural
numbers whose sum is `n`; order is forgotten and repeated parts are allowed.
-/
def partition (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/--
Bridge to the already-verified partition function in the pinned
`qseries_formalization` dependency.  Both sides unfold to
`Fintype.card (Nat.Partition n)`.
-/
@[simp] theorem partition_eq_partitionCount (n : ℕ) :
    partition n = RNotesQseries.Ch01.partitionCount n :=
  rfl

/-! ## Small values -/

@[simp] theorem partition_zero : partition 0 = 1 := by
  simpa [partition, RNotesQseries.Ch01.partitionCount] using
    RNotesQseries.Ch01.partitionCount_zero

@[simp] theorem partition_one : partition 1 = 1 := by
  simpa [partition, RNotesQseries.Ch01.partitionCount] using
    RNotesQseries.Ch01.partitionCount_one

@[simp] theorem partition_two : partition 2 = 2 := by
  simpa [partition, RNotesQseries.Ch01.partitionCount] using
    RNotesQseries.Ch01.partitionCount_two

@[simp] theorem partition_three : partition 3 = 3 := by
  simpa [partition, RNotesQseries.Ch01.partitionCount] using
    RNotesQseries.Ch01.partitionCount_three

@[simp] theorem partition_four : partition 4 = 5 := by
  simpa [partition, RNotesQseries.Ch01.partitionCount] using
    RNotesQseries.Ch01.partitionCount_four

@[simp] theorem partition_five : partition 5 = 7 := by
  simpa [partition, RNotesQseries.Ch01.partitionCount] using
    RNotesQseries.Ch01.partitionCount_five

/-! ## Analytic series -/

/--
The analytic partition generating series

  sum_{n >= 0} p(n) q^n.

As usual for Mathlib's `tsum`, this definition itself is total.  The
convergence theorem on `‖q‖ < 1`, and its identification with the analytic
Euler product, should be supplied by a separate analytic bridge theorem.
-/
noncomputable def partitionGeneratingFunction (q : ℂ) : ℂ :=
  ∑' n : ℕ, (partition n : ℂ) * q ^ n

/-! ## Formal power-series Euler identity -/

/--
The canonical formal power series whose coefficient of `X^n` is `p(n)`.
This reuses the already verified q-series dependency.
-/
noncomputable def partitionPowerSeries : ℤ⟦X⟧ :=
  RNotesQseries.PartIV.Ch19.partitionGenFun ℤ

/-- The coefficient of `X^n` is the ordinary partition number `p(n)`. -/
@[simp] theorem coeff_partitionPowerSeries (n : ℕ) :
    partitionPowerSeries.coeff n = (partition n : ℤ) := by
  change
    (RNotesQseries.PartIV.Ch19.partitionGenFun ℤ).coeff n =
      (RNotesQseries.Ch01.partitionCount n : ℤ)
  exact RNotesQseries.Ch01.coeff_partitionGenFun n

/--
Formal Euler reciprocal identity:

  (sum p(n) X^n) * (X;X)_infinity = 1.

`qPochInfPS ℤ` is the formal-power-series version of `(X;X)_infinity`.
-/
theorem partitionPowerSeries_mul_qPochInfPS :
    partitionPowerSeries *
        RNotesQseries.PartIV.Ch19.qPochInfPS ℤ = 1 := by
  simpa [partitionPowerSeries] using
    (RNotesQseries.PartIV.Ch19.partitionGenFun_mul_qPochInfPS ℤ)

/--
Euler's product expansion of the partition generating function:

  sum p(n) X^n
    = product_{i>=1} (1 + X^i + X^(2i) + ...).

Combined factor-by-factor with the formal geometric-series identity,
this is exactly the formal version of

  sum p(n) X^n = 1 / product_{i>=1} (1 - X^i).
-/
theorem partitionPowerSeries_eq_euler_product :
    partitionPowerSeries =
      ∏' i : ℕ,
        ((1 : ℤ⟦X⟧) +
          ∑' j : ℕ,
            (PowerSeries.X (R := ℤ)) ^ ((i + 1) * (j + 1))) := by
  simpa [partitionPowerSeries] using
    (RNotesQseries.Ch01.partitionGenFun_eq_euler_product ℤ)

end Partition


