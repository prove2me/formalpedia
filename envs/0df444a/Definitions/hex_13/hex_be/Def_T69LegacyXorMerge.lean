-- Prove2me | Definitions.hex_13.hex_be.Def_T69LegacyXorMerge
-- name    : T69LegacyXorMerge
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:04:29.813504+00:00
-- url     : https://prove2.me/theorems/13be5ff3-6913-578b-be5d-d7406b57a10c
-- title:
--   Finite F₂ XOR system and quotient merge triples
-- statement:
--   Models bag assignments and each column space by finite F₂ coordinate spaces; injective linear column maps identify L/R/O with their column images. Defines the full system map and rank, consistency of the right-hand side, and the exact finite set of bag/left/right triples satisfying the target equation modulo the outside column space.
-- source:
--   MIG:frege.md#L5, source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

namespace XorMergeConsistentQuotientFiberCount

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The coefficient space of an `n`-column block over F₂. -/
abbrev BagSpace (n : ℕ) := Fin n → ZMod 2

/-- Coordinate domain for the bag, left, right, and outside columns. -/
abbrev FullDomain (n l d o : ℕ) :=
  BagSpace n × ((Fin l → ZMod 2) × ((Fin d → ZMod 2) × (Fin o → ZMod 2)))

/-- Coordinate domain for the triples counted in the quotient by the outside
column space. -/
abbrev QuotientDomain (n l d : ℕ) :=
  BagSpace n × ((Fin l → ZMod 2) × (Fin d → ZMod 2))

/-- The full system map, including all outside columns. The three injective
column maps present the left, right, and outside spaces by coordinates. -/
def FullMap {m n l d o : ℕ}
    (bagColumns : BagSpace n →ₗ[ZMod 2] (Fin m → ZMod 2))
    (leftColumns : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (rightColumns : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (outsideColumns : (Fin o → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :
    FullDomain n l d o →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun z := bagColumns z.1 + leftColumns z.2.1 +
    rightColumns z.2.2.1 + outsideColumns z.2.2.2
  map_add' x y := by simp [add_assoc, add_left_comm, add_comm]
  map_smul' c x := by simp [smul_add]

/-- Bag/left/right triples whose target equation holds modulo the image of the
outside columns. -/
def SatisfyingTriples {m n l d o : ℕ}
    (bagColumns : BagSpace n →ₗ[ZMod 2] (Fin m → ZMod 2))
    (leftColumns : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (rightColumns : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (outsideColumns : (Fin o → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (rhs : Fin m → ZMod 2) : Finset (QuotientDomain n l d) := by
  classical
  exact Finset.univ.filter fun z =>
    rhs - (bagColumns z.1 + leftColumns z.2.1 + rightColumns z.2.2) ∈
      LinearMap.range outsideColumns

/-- For every finite F₂ XOR system, if the coordinate maps for L, R, and O
are injective, the right-hand side is consistent in the full system, and the
full system has rank `r`, then the number of bag/left/right triples satisfying
the equation modulo O is exactly `2^(n + dim L + dim R + dim O - r)`. -/
def ConsistentQuotientFiberCount : Prop :=
  ∀ (m n l d o r : ℕ)
    (bagColumns : BagSpace n →ₗ[ZMod 2] (Fin m → ZMod 2))
    (leftColumns : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (rightColumns : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (outsideColumns : (Fin o → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (rhs : Fin m → ZMod 2),
    Function.Injective leftColumns → Function.Injective rightColumns →
    Function.Injective outsideColumns →
    rhs ∈ LinearMap.range (FullMap bagColumns leftColumns rightColumns outsideColumns) →
    Module.finrank (ZMod 2)
      (LinearMap.range (FullMap bagColumns leftColumns rightColumns outsideColumns)) = r →
    (SatisfyingTriples bagColumns leftColumns rightColumns outsideColumns rhs).card =
      2 ^ (n + l + d + o - r)

end XorMergeConsistentQuotientFiberCount


