-- Prove2me | Definitions.hex_16.hex_3a.Def_B66P0804
-- name    : B66P0804
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:33:49.759596+00:00
-- url     : https://prove2.me/theorems/163a01d9-7636-5545-8279-980fe2fd04a1
-- title:
--   Grouped affine equality choices and signed finite counts
-- statement:
--   An optional element of a forbidden set encodes either no equation or equality to that one forbidden output. A finite solution count is the sum of its truth indicators.
-- source:
--   Formalized research result, inventory entry P08-04.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace AffineForbiddenCounting
abbrev K := ZMod 2
abbrev Choice {G : Type} {V : G → Type} (bad : (i : G) → Finset (V i)) := (i : G) → Option ↥(bad i)
def agrees {V : Type} {bad : Finset V} : Option ↥bad → V → Prop
  | none, _ => True
  | some a, x => x = a.val
def sign {V : Type} {bad : Finset V} : Option ↥bad → ℤ
  | none => 1 | some _ => -1

noncomputable def count {X : Type} [Fintype X] (p : X → Prop) : ℤ := by
  classical exact ∑ x, if p x then 1 else 0

end AffineForbiddenCounting


