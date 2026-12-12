-- Prove2me | Definitions.hex_ca.hex_c0.Def_P06RupLift
-- name    : P06RupLift
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:11:46.391636+00:00
-- url     : https://prove2.me/theorems/cac07185-589b-5537-b0d4-28d4bb7e968a
-- title:
--   Checked unit propagation with explicit complementary guards
-- statement:
--   The reason rule records the restriction as a guard sublist up to permutation, a propagated factor and previously forced factors. A trace extends its available database only after a checked restricted conflict. Each input slot retains the multiplicity of every signed factor.
-- source:
--   P06, clause-only RUP and common-power restoration, 12 December 2026, 11:09 and 11:19 UTC.

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic

namespace RupLift

variable {R I : Type} [CommRing R]

/-- Signed false-literal factors and their multiplicities in the original clause. -/
abbrev Slot (R : Type) := List (R × ℕ)

def clean (s : Slot R) : R := (s.map Prod.fst).prod
def raw (s : Slot R) : R := (s.map fun e => e.1 ^ e.2).prod
def extra (q : ℕ) (s : Slot R) : R := (s.map fun e => e.1 ^ (q-e.2)).prod

/-- A reason is used under the falsifying guard `g`. It decomposes into the
    tested factors `u` removed by restriction, the propagated factor `L`,
    and a list of factors previously forced to one. The remaining guard
    `v` is explicit, so lifting never divides in the ring. `L=1` is the
    conflict case, i.e. no unassigned factor remains. -/
inductive UnitProof (db : R → Prop) (g : List R) : R → Prop where
  | step (L : R) (u v fs : List R) (split : g.Perm (u ++ v))
      (reason : db (u.prod * (L * fs.prod)))
      (forced : ∀ x ∈ fs, UnitProof db g (1+x)) : UnitProof db g L

/-- Only inputs and previously checked lines are available as reasons.
    The terminating line has falsification polynomial one (empty clause). -/
inductive Refutation : (R → Prop) → Prop where
  | done (db : R → Prop) (empty : db 1) : Refutation db
  | learn (db : R → Prop) (g : List R) (conflict : UnitProof db g 1)
      (rest : Refutation (fun x => db x ∨ x = g.prod)) : Refutation db

def start (s : I → Slot R) (x : R) : Prop := ∃ i, clean (s i) = x

def linear [Fintype I] (a z : I → R) : R := ∑ i, a i * z i

/-- Both evaluations, with the common power made explicit at the coefficient level. -/
def Transfer [Fintype I] (s : I → Slot R) (q : ℕ) : Prop :=
  ∃ a : I → R, linear a (fun _ => 0) = 0 ∧ linear a (fun i => clean (s i)) = 1 ∧
    let b := fun i => a i ^ q * extra q (s i)
    linear b (fun _ => 0) = 0 ∧ linear b (fun i => raw (s i)) = 1

end RupLift


