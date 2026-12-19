-- Prove2me | Definitions.hex_10.hex_cd.Def_PG246_Arithmetic
-- name    : PG246_Arithmetic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:13:56.98497+00:00
-- url     : https://prove2.me/theorems/10cde31a-4c3d-5f09-b4d1-254bbebe7a7d
-- title:
--   Exact integer arithmetic for checking the 246 sieve certificate
-- statement:
--   Packed natural numbers encode exponents, coefficients and moment tables for the $50$-variable sieve certificate. These accessors and Boolean checks specify the moment recurrences and the two sparse quadratic form computations. They operate on supplied integers and finite trees, with no external data generation.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Kernel, combined into a single module of arithmetic definitions.

import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/- PrimeGapsCert.Gap246.Kernel.Core -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

/-! # Dependency-free packed accessors for the packed certificate

This module is the complete shared environment of the hot numerical kernels. It keeps
their reduction language to natural-number bit operations, booleans, and `Lean.RArray`,
without importing Mathlib or either of the other certificate implementations.
-/


namespace cert246Data

/-- Apply `k` to `n` with `n` reduced to constructor form first, at any result sort;
`eagerAt k n = k n`. -/
noncomputable def eagerAt.{u} {α : Sort u} (k : Nat → α) (n : Nat) : α :=
  Nat.rec (motive := fun _ => α) (k (nat_lit 0)) (fun i _ => k (Nat.succ i)) n

/-- `eagerAt` applies its function. -/
theorem eagerAt_eq.{u} {α : Sort u} (k : Nat → α) (n : Nat) : eagerAt k n = k n := by
  cases n <;> rfl

/-- Field `i` of a packed-leaf tree with `2^cs` fields of width `w` per leaf. -/
noncomputable def treeAt (cs pmask w mask : Nat) (tree : Lean.RArray Nat) (i : Nat) : Nat :=
  Nat.land
    (Nat.shiftRight (eagerAt tree.get (Nat.shiftRight i cs)) (Nat.mul w (Nat.land i pmask)))
    mask

/-- Index of the unordered pair `(s,t)` in a triangular table. -/
noncomputable def triIdx (s t : Nat) : Nat :=
  Bool.rec
    (Nat.add (Nat.div (Nat.mul t (Nat.succ t)) 2) s)
    (Nat.add (Nat.div (Nat.mul s (Nat.succ s)) 2) t)
    (Nat.ble (Nat.succ t) s)

/-- Signature `i`: part count in the low nibble, followed by halved parts. -/
noncomputable def sigField (sigEnc i : Nat) : Nat :=
  Nat.land (Nat.shiftRight sigEnc (Nat.shiftLeft i 6)) 18446744073709551615

/-- Number of parts in an encoded signature. -/
noncomputable def sigCount (enc : Nat) : Nat := Nat.land enc 15

/-- Halved part at position `position` in an encoded signature. -/
noncomputable def sigNib (enc position : Nat) : Nat :=
  Nat.land (Nat.shiftRight enc (Nat.shiftLeft (Nat.succ position) 2)) 15

/-- Remove the part at `position` from an encoded signature. -/
noncomputable def eraseAt (enc position : Nat) : Nat :=
  Nat.add
    (Nat.sub
      (Nat.land enc (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.succ position) 2)) 1))
      1)
    (Nat.shiftLeft (Nat.shiftRight enc (Nat.shiftLeft (Nat.add position 2) 2))
      (Nat.shiftLeft (Nat.succ position) 2))

/-- Erase-slot descriptor `j` of signature `s`. -/
noncomputable def slotField (eraseEnc s j : Nat) : Nat :=
  Nat.land (Nat.shiftRight eraseEnc (Nat.shiftLeft (Nat.add (Nat.mul 5 s) j) 4)) 65535

/-- Whether an erase-slot descriptor is used. -/
noncomputable def slotUsed (field : Nat) : Bool := Nat.beq (Nat.land field 1) 1

/-- Halved erased part in a slot descriptor. -/
noncomputable def slotPart2 (field : Nat) : Nat := Nat.land (Nat.shiftRight field 1) 15

/-- Erased-signature target in a slot descriptor. -/
noncomputable def slotTarget (field : Nat) : Nat := Nat.land (Nat.shiftRight field 5) 511

/-- Label descriptor `i`, packed into one 32-bit field. -/
noncomputable def labelField (labelEnc i : Nat) : Nat :=
  Nat.land (Nat.shiftRight labelEnc (Nat.shiftLeft i 5)) 4294967295

/-- Slack exponent of a packed label descriptor. -/
noncomputable def labelA (field : Nat) : Nat := Nat.land field 31

/-- Signature index of a packed label descriptor. -/
noncomputable def labelSignature (field : Nat) : Nat :=
  Nat.land (Nat.shiftRight field 5) 511

/-- Signature part sum of a packed label descriptor. -/
noncomputable def labelDegree (field : Nat) : Nat :=
  Nat.land (Nat.shiftRight field 14) 31

/-- Coefficient sign bit of a packed label descriptor. -/
noncomputable def labelSign (field : Nat) : Nat :=
  Nat.land (Nat.shiftRight field 19) 1

/-- Group descriptor `group`, packed into one 64-bit field. -/
noncomputable def groupField (groupEnc group : Nat) : Nat :=
  Nat.land (Nat.shiftRight groupEnc (Nat.shiftLeft group 6)) 18446744073709551615

/-- Start of a group in the array it indexes. -/
noncomputable def groupStart (field : Nat) : Nat := Nat.land field 2047

/-- Number of members of a group. -/
noncomputable def groupSize (field : Nat) : Nat :=
  Nat.land (Nat.shiftRight field 11) 2047

/-- First common degree of a group, at bit 22. -/
noncomputable def groupLowDegree (field : Nat) : Nat :=
  Nat.land (Nat.shiftRight field 22) 63

/-- Second common degree of a group, at bit 28. -/
noncomputable def groupHighDegree (field : Nat) : Nat :=
  Nat.land (Nat.shiftRight field 28) 63

/-- Inverse group-and-offset descriptor `i`, packed into one 32-bit field. -/
noncomputable def inverseField (inverseEnc i : Nat) : Nat :=
  Nat.land (Nat.shiftRight inverseEnc (Nat.shiftLeft i 5)) 4294967295

/-- Group component of an inverse descriptor. -/
noncomputable def inverseGroup (field : Nat) : Nat := Nat.land field 255

/-- Offset component of an inverse descriptor. -/
noncomputable def inverseOffset (field : Nat) : Nat :=
  Nat.land (Nat.shiftRight field 8) 2047

/-- Sparse-transform key `entry`, packed into one 32-bit field. -/
noncomputable def keyField (keyEnc entry : Nat) : Nat :=
  Nat.land (Nat.shiftRight keyEnc (Nat.shiftLeft entry 5)) 4294967295

/-- Group component of a sparse-transform key. -/
noncomputable def keyGroup (field : Nat) : Nat := Nat.land field 255

/-- Target signature of a sparse-transform key. -/
noncomputable def keyTarget (field : Nat) : Nat :=
  Nat.land (Nat.shiftRight field 8) 511

/-- Factorial as a dependency-free first-order fold. -/
noncomputable def factorialFold (n : Nat) : Nat :=
  Nat.rec (motive := fun _ ↦ Nat) 1 (fun cursor value ↦ Nat.mul (Nat.succ cursor) value) n

/-- Descending factorial as a dependency-free first-order fold. -/
noncomputable def descFactorialFold (n k : Nat) : Nat :=
  Nat.rec (motive := fun _ ↦ Nat) 1 (fun cursor value ↦ Nat.mul (Nat.sub n cursor) value) k

end cert246Data
end

/- PrimeGapsCert.Gap246.Kernel.LHS -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # First-order sparse LHS kernel -/


namespace cert246Data

/-- Label index at one position of the flattened LHS member permutation. -/
noncomputable def lhsMember (memberEnc position : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight memberEnc (Nat.shiftLeft position 4)) 65535

/-- Check a consecutive range of packed sparse-transform keys. -/
noncomputable def lhsKeysRangeCheck
    (groupCount signatureCount keyEnc lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis entry ↦
      let field := keyField keyEnc entry
      Bool.rec false (inductionHypothesis entry.succ)
        (Bool.and' (Nat.blt (keyGroup field) groupCount)
          (Nat.blt (keyTarget field) signatureCount)))
    (Nat.sub upper lower) lower

/-- Check a consecutive range of group rows in the sparse LHS location index. -/
noncomputable def lhsLocationIndexRangeCheck
    (signatureCount entryCount locationCs locationPmask keyEnc : ℕ)
    (locationTree : Lean.RArray ℕ) (lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ groupHypothesis group ↦
      Bool.rec false (groupHypothesis group.succ)
        (Nat.rec (motive := fun _ ↦ ℕ → Bool)
          (fun _ ↦ true)
          (fun _ targetHypothesis target ↦
            let location := treeAt locationCs locationPmask 16 65535 locationTree
              (Nat.add (Nat.mul group signatureCount) target)
            let key := keyField keyEnc (Nat.sub location 1)
            let valid := Bool.rec
              (Bool.and' (Nat.ble location entryCount)
                (Bool.and' (Nat.beq (keyGroup key) group)
                  (Nat.beq (keyTarget key) target)))
              true (Nat.beq location 0)
            Bool.rec false (targetHypothesis target.succ) valid)
          signatureCount 0))
    (Nat.sub upper lower) lower

/-- Check all sparse locations queried by the smaller-side LHS contraction of two groups. -/
noncomputable def lhsSupportPairCheck
    (signatureCount memberEnc labelEnc groupEnc locationCs locationPmask : ℕ)
    (locationTree : Lean.RArray ℕ) (left right : ℕ) : Bool :=
  let leftField := groupField groupEnc left
  let rightField := groupField groupEnc right
  let useLeft := Nat.ble (groupSize leftField) (groupSize rightField)
  let sourceField := Bool.rec rightField leftField useLeft
  let transformGroup := Bool.rec left right useLeft
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis cursor ↦
      let label := lhsMember memberEnc cursor
      let target := labelSignature (labelField labelEnc label)
      Bool.rec false (inductionHypothesis cursor.succ)
        (Nat.blt 0 (treeAt locationCs locationPmask 16 65535 locationTree
          (Nat.add (Nat.mul transformGroup signatureCount) target))))
    (groupSize sourceField) (groupStart sourceField)

/-- Check every smaller-side sparse-support query made by one LHS row. -/
noncomputable def lhsSupportRowCheck
    (groupCount signatureCount memberEnc labelEnc groupEnc locationCs locationPmask : ℕ)
    (locationTree : Lean.RArray ℕ) (left : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis right ↦
      Bool.rec false (inductionHypothesis right.succ)
        (lhsSupportPairCheck signatureCount memberEnc labelEnc groupEnc locationCs locationPmask
          locationTree left right))
    (Nat.sub groupCount left) left

/-- Sign bit of a packed signed natural. -/
noncomputable def signedSign (value : ℕ) : ℕ := Nat.land value 1

/-- Magnitude of a packed signed natural. -/
noncomputable def signedMagnitude (value : ℕ) : ℕ := Nat.shiftRight value 1

/-- Normalize two nonnegative lanes and pack the resulting signed natural. -/
noncomputable def signedEncode (positive negative : ℕ) : ℕ :=
  Bool.rec
    (Nat.add (Nat.shiftLeft (Nat.sub negative positive) 1) 1)
    (Nat.shiftLeft (Nat.sub positive negative) 1)
    (Nat.ble negative positive)

/-- High moment lane of one unordered signature pair. -/
noncomputable def lhsMomentTop (pairCs pairPmask pairWidth pairMask outWidth : ℕ)
    (pairTree : Lean.RArray ℕ) (left right : ℕ) : ℕ :=
  Nat.shiftRight
    (treeAt pairCs pairPmask pairWidth pairMask pairTree (triIdx left right)) outWidth

/-- Direct signed moment transform of one LHS group at one target signature. -/
noncomputable def lhsTransformValue
    (memberEnc labelEnc groupEnc coefficientCs coefficientPmask coefficientWidth
      coefficientMask pairCs pairPmask pairWidth pairMask outWidth : ℕ)
    (coefficientTree pairTree : Lean.RArray ℕ) (group target : ℕ) : ℕ :=
  let groupField := groupField groupEnc group
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
    (fun _ positive negative ↦ signedEncode positive negative)
    (fun _ inductionHypothesis cursor positive negative ↦
      let label := lhsMember memberEnc cursor
      let labelField := labelField labelEnc label
      let magnitude := treeAt coefficientCs coefficientPmask coefficientWidth coefficientMask
        coefficientTree label
      let term := Nat.mul magnitude (lhsMomentTop pairCs pairPmask pairWidth pairMask outWidth
        pairTree target (labelSignature labelField))
      Bool.rec
        (inductionHypothesis cursor.succ positive (Nat.add negative term))
        (inductionHypothesis cursor.succ (Nat.add positive term) negative)
        (Nat.beq (labelSign labelField) 0))
    (groupSize groupField) (groupStart groupField) 0 0

/-- Check a consecutive range of stored sparse LHS transform entries. -/
noncomputable def lhsTransformCheck
    (transformCs transformPmask transformWidth transformMask memberEnc labelEnc groupEnc keyEnc
      coefficientCs coefficientPmask coefficientWidth coefficientMask pairCs pairPmask pairWidth
      pairMask outWidth : ℕ)
    (transformTree coefficientTree pairTree : Lean.RArray ℕ) (lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis entry ↦
      let key := keyField keyEnc entry
      Bool.rec false (inductionHypothesis entry.succ)
        (Nat.beq (treeAt transformCs transformPmask transformWidth transformMask
          transformTree entry)
          (lhsTransformValue memberEnc labelEnc groupEnc coefficientCs coefficientPmask
            coefficientWidth coefficientMask pairCs pairPmask pairWidth pairMask outWidth
            coefficientTree pairTree (keyGroup key) (keyTarget key))))
    (Nat.sub upper lower) lower

/-- Stored signed transform value for a group and target, through a one-based location table. -/
noncomputable def lhsTransformAt
    (signatureCount locationCs locationPmask transformCs transformPmask transformWidth
      transformMask : ℕ) (locationTree transformTree : Lean.RArray ℕ)
    (group target : ℕ) : ℕ :=
  let location := treeAt locationCs locationPmask 16 65535 locationTree
    (Nat.add (Nat.mul group signatureCount) target)
  treeAt transformCs transformPmask transformWidth transformMask transformTree (Nat.sub location 1)

/-- Sparse contraction between two LHS degree groups. -/
noncomputable def lhsContractionValue
    (signatureCount memberEnc labelEnc groupEnc locationCs locationPmask transformCs
      transformPmask transformWidth transformMask coefficientCs coefficientPmask coefficientWidth
      coefficientMask : ℕ)
    (locationTree transformTree coefficientTree : Lean.RArray ℕ) (left right : ℕ) : ℕ :=
  let leftField := groupField groupEnc left
  let rightField := groupField groupEnc right
  let useLeft := Nat.ble (groupSize leftField) (groupSize rightField)
  let sourceField := Bool.rec rightField leftField useLeft
  let transformGroup := Bool.rec left right useLeft
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
    (fun _ positive negative ↦ signedEncode positive negative)
    (fun _ inductionHypothesis cursor positive negative ↦
      let label := lhsMember memberEnc cursor
      let labelField := labelField labelEnc label
      let coefficient := treeAt coefficientCs coefficientPmask coefficientWidth coefficientMask
        coefficientTree label
      let transform := lhsTransformAt signatureCount locationCs locationPmask transformCs
        transformPmask transformWidth transformMask locationTree transformTree transformGroup
        (labelSignature labelField)
      let term := Nat.mul coefficient (signedMagnitude transform)
      Bool.rec
        (inductionHypothesis cursor.succ positive (Nat.add negative term))
        (inductionHypothesis cursor.succ (Nat.add positive term) negative)
        (Nat.beq (labelSign labelField) (signedSign transform)))
    (groupSize sourceField) (groupStart sourceField) 0 0

/-- One signed upper-triangular LHS group row. -/
noncomputable def lhsRowValue
    (groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask coefficientCs coefficientPmask
      coefficientWidth coefficientMask scalarCs scalarPmask scalarWidth scalarMask : ℕ)
    (locationTree transformTree coefficientTree scalarTree : Lean.RArray ℕ) (left : ℕ) : ℕ :=
  let leftField := groupField groupEnc left
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
    (fun _ positive negative ↦ signedEncode positive negative)
    (fun _ inductionHypothesis right positive negative ↦
      let rightField := groupField groupEnc right
      let contraction := lhsContractionValue signatureCount memberEnc labelEnc groupEnc locationCs
        locationPmask transformCs transformPmask transformWidth transformMask coefficientCs
        coefficientPmask coefficientWidth coefficientMask locationTree transformTree coefficientTree
        left right
      let d := Nat.add (Nat.add (Nat.add (groupLowDegree leftField) (groupLowDegree rightField))
        (groupHighDegree leftField)) (groupHighDegree rightField)
      let aSum := Nat.add (groupLowDegree leftField) (groupLowDegree rightField)
      let scalar := treeAt scalarCs scalarPmask scalarWidth scalarMask scalarTree
        (Nat.add (Nat.mul d scalarDimension) aSum)
      let factor := Bool.rec scalar (Nat.mul 2 scalar) (Nat.blt left right)
      let term := Nat.mul factor (signedMagnitude contraction)
      Bool.rec
        (inductionHypothesis right.succ positive (Nat.add negative term))
        (inductionHypothesis right.succ (Nat.add positive term) negative)
        (Nat.beq (signedSign contraction) 0))
    (Nat.sub groupCount left) left 0 0

/-- Check a consecutive range of final sparse LHS rows. -/
noncomputable def lhsRowCheck
    (groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc locationCs locationPmask
      transformCs transformPmask transformWidth transformMask rowCs rowPmask rowWidth rowMask
      coefficientCs coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask
      scalarWidth scalarMask : ℕ)
    (locationTree transformTree rowTree coefficientTree scalarTree : Lean.RArray ℕ)
    (lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis left ↦
      Bool.rec false (inductionHypothesis left.succ)
        ((Nat.beq (treeAt rowCs rowPmask rowWidth rowMask rowTree left)
            (lhsRowValue groupCount signatureCount scalarDimension memberEnc labelEnc groupEnc
              locationCs locationPmask transformCs transformPmask transformWidth transformMask
              coefficientCs coefficientPmask coefficientWidth coefficientMask scalarCs scalarPmask
              scalarWidth scalarMask locationTree transformTree coefficientTree scalarTree left))
          && (lhsSupportRowCheck groupCount signatureCount memberEnc labelEnc groupEnc locationCs
            locationPmask locationTree left)))
    (Nat.sub upper lower) lower

end cert246Data
end

/- PrimeGapsCert.Gap246.Kernel.Moments -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # First-order kernel for the packed factorial-moment certificate

The usual moment transition is `I + N`, where `N` contains every erase-slot pair except
the two identity slots.  Iterating `N` from the empty-signature base is nilpotent: its
level can be nonzero only when it is between half the total part count and the total part
count.  The numerical checks below expose only `Nat`, `Bool`, and packed-tree operations
to the kernel.
-/


namespace cert246Data

/-- Check a packed signature-by-exponent erase-target table. -/
noncomputable def eraseTargetCheck
    (signatureCount degreeBound eraseCs erasePmask sigEnc : ℕ)
    (eraseTargetTree : Lean.RArray ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis row ↦
      let enc := sigField sigEnc row
      let entries := Nat.rec (motive := fun _ ↦ ℕ → Bool)
        (fun _ ↦ Nat.beq
          (treeAt eraseCs erasePmask 16 65535 eraseTargetTree
            (Nat.mul row (Nat.add degreeBound 1))) row)
        (fun _ positionHypothesis position ↦
          let target := treeAt eraseCs erasePmask 16 65535 eraseTargetTree
            (Nat.add (Nat.mul row (Nat.add degreeBound 1))
              (Nat.mul 2 (sigNib enc position)))
          Bool.rec false (positionHypothesis position.succ)
            (Bool.and' (Nat.blt target signatureCount)
              (Nat.beq (sigField sigEnc target) (eraseAt enc position))))
        (sigCount enc) 0
      Bool.rec false (inductionHypothesis row.succ) entries)
    signatureCount 0

/-- Factorial `n!` from a table of 256-bit fields. -/
noncomputable def factAt (factT n : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight factT (Nat.shiftLeft n 8))
    115792089237316195423570985008687907853269984665640564039457584007913129639935

/-- Whether nilpotent level `level` can be nonzero at total part count `count`. -/
noncomputable def nilActive (level count : ℕ) : Bool :=
  Bool.and' (Nat.ble level count) (Nat.ble count (Nat.mul 2 level))

/-- One application of the identity-free transition `N` through an arbitrary
predecessor lookup.

Slots `0..3` are genuine erasures and slot `4` is the identity.  Each genuine left slot
is paired with all five right slots, and the identity left slot with the four genuine
right slots. -/
noncomputable def nilEntryWith (eraseEnc factT : ℕ) (lookup : ℕ → ℕ → ℕ)
    (s t : ℕ) : ℕ :=
  let pair : ℕ → ℕ → ℕ → ℕ := fun field₁ j₂ acc₂ ↦
    let field₂ := slotField eraseEnc t j₂
    Bool.rec acc₂
      (Nat.add acc₂
        (Nat.mul
          (factAt factT (Nat.shiftLeft (Nat.add (slotPart2 field₁) (slotPart2 field₂)) 1))
          (lookup (slotTarget field₁) (slotTarget field₂))))
      (slotUsed field₂)
  let genuine : ℕ → ℕ → ℕ := fun j₁ acc₁ ↦
    let field₁ := slotField eraseEnc s j₁
    Bool.rec acc₁
      (pair field₁ 4 (pair field₁ 3 (pair field₁ 2 (pair field₁ 1 (pair field₁ 0 acc₁)))))
      (slotUsed field₁)
  let identity : ℕ → ℕ → ℕ := fun j₂ acc₂ ↦
    let field₂ := slotField eraseEnc t j₂
    Bool.rec acc₂
      (Nat.add acc₂
        (Nat.mul
          (factAt factT (Nat.shiftLeft (slotPart2 field₂) 1))
          (lookup s (slotTarget field₂))))
      (slotUsed field₂)
  identity 3 (identity 2 (identity 1 (identity 0
    (genuine 3 (genuine 2 (genuine 1 (genuine 0 0)))))))

/-- One application of the identity-free transition to a flat packed ladder. -/
noncomputable def nilEntry (tri cs pmask w mask eraseEnc factT level : ℕ)
    (tree : Lean.RArray ℕ) (s t : ℕ) : ℕ :=
  nilEntryWith eraseEnc factT
    (fun first second ↦ treeAt cs pmask w mask tree
      (Nat.add (Nat.mul (Nat.sub level 1) tri) (triIdx first second))) s t

/-- Check a row range of nilpotent level zero. -/
noncomputable def nilBaseCheck (cs pmask w mask sigEnc : ℕ) (tree : Lean.RArray ℕ)
    (tLo tHi idx0 : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ ↦ true)
    (fun _ ihT t idx cur ↦
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool)
        (fun _ idx' cur' ↦ ihT (Nat.succ t) idx' cur')
        (fun _ ihS s idx' cur' ↦
          Bool.rec false
            (ihS (Nat.succ s) (Nat.succ idx')
              (Bool.rec
                (Nat.shiftRight cur' w)
                (tree.get (Nat.shiftRight (Nat.succ idx') cs))
                (Nat.beq (Nat.land idx' pmask) pmask)))
            (Nat.beq (Nat.land cur' mask)
              (Bool.rec 0 1
                (Bool.and' (Nat.beq (sigField sigEnc s) 0)
                  (Nat.beq (sigField sigEnc t) 0)))))
        (Nat.succ t) 0 idx cur)
    (Nat.sub tHi tLo) tLo idx0
    (Nat.shiftRight (tree.get (Nat.shiftRight idx0 cs))
      (Nat.mul w (Nat.land idx0 pmask)))

/-- Check a row range of one identity-free transition level.  Inactive entries are
required to be zero, so every stored field remains certified. -/
noncomputable def nilStepCheck (tri cs pmask w mask sigEnc eraseEnc factT level : ℕ)
    (tree : Lean.RArray ℕ) (tLo tHi idx0 : ℕ) : Bool :=
  let out0 := Nat.add (Nat.mul level tri) idx0
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ ↦ true)
    (fun _ ihT t idx cur ↦
      let countT := sigCount (sigField sigEnc t)
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool)
        (fun _ idx' cur' ↦ ihT (Nat.succ t) idx' cur')
        (fun _ ihS s idx' cur' ↦
          let count := Nat.add (sigCount (sigField sigEnc s)) countT
          let expected := Bool.rec 0
            (nilEntry tri cs pmask w mask eraseEnc factT level tree s t)
            (nilActive level count)
          Bool.rec false
            (ihS (Nat.succ s) (Nat.succ idx')
              (Bool.rec
                (Nat.shiftRight cur' w)
                (tree.get (Nat.shiftRight (Nat.succ idx') cs))
                (Nat.beq (Nat.land idx' pmask) pmask)))
            (Nat.beq (Nat.land cur' mask) expected))
        (Nat.succ t) 0 idx cur)
    (Nat.sub tHi tLo) tLo out0
    (Nat.shiftRight (tree.get (Nat.shiftRight out0 cs))
      (Nat.mul w (Nat.land out0 pmask)))

/-- One entry in an independently packed nilpotent level. -/
noncomputable def nilLevelAt
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (level index : ℕ) : ℕ :=
  treeAt (shifts.get level) (pmasks.get level) (widths.get level) (masks.get level)
    (trees.get level) index

/-- A predecessor lookup in an independently packed ladder, masked by the generic
support bound for that predecessor level. -/
noncomputable def nilLevelPreviousAt (sigEnc previous : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (first second : ℕ) : ℕ :=
  Bool.rec 0
    (nilLevelAt shifts pmasks widths masks trees previous (triIdx first second))
    (nilActive previous
      (Nat.add (sigCount (sigField sigEnc first)) (sigCount (sigField sigEnc second))))

/-- One support-masked identity-free transition between independently packed levels. -/
noncomputable def nilLevelEntry (sigEnc eraseEnc factT level : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (s t : ℕ) : ℕ :=
  nilEntryWith eraseEnc factT
    (nilLevelPreviousAt sigEnc (Nat.sub level 1) shifts pmasks widths masks trees) s t

/-- A predecessor lookup that references only the immediately preceding packed tree. -/
noncomputable def nilTreePreviousAt (sigEnc previous previousShift previousPmask
    previousWidth previousMask : ℕ) (previousTree : Lean.RArray ℕ)
    (first second : ℕ) : ℕ :=
  Bool.rec 0
    (treeAt previousShift previousPmask previousWidth previousMask previousTree
      (triIdx first second))
    (nilActive previous
      (Nat.add (sigCount (sigField sigEnc first)) (sigCount (sigField sigEnc second))))

/-- One identity-free transition referencing only the immediately preceding packed tree. -/
noncomputable def nilTreeEntry (sigEnc eraseEnc factT level previousShift previousPmask
    previousWidth previousMask : ℕ) (previousTree : Lean.RArray ℕ) (s t : ℕ) : ℕ :=
  nilEntryWith eraseEnc factT
    (nilTreePreviousAt sigEnc (Nat.sub level 1) previousShift previousPmask previousWidth
      previousMask previousTree) s t

/-- Check level zero in an independently packed nilpotent ladder. -/
noncomputable def nilBaseLevelsCheck (sigEnc : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (tLo tHi idx0 : ℕ) : Bool :=
  nilBaseCheck (shifts.get 0) (pmasks.get 0) (widths.get 0) (masks.get 0) sigEnc
    (trees.get 0) tLo tHi idx0

/-- Check one transition using only its current and immediately preceding packed trees. -/
noncomputable def nilStepTreesCheck
    (currentShift currentPmask currentWidth currentMask previousShift previousPmask
      previousWidth previousMask sigEnc eraseEnc factT level : ℕ)
    (currentTree previousTree : Lean.RArray ℕ) (tLo tHi idx0 : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
    (fun _ _ ↦ true)
    (fun _ inductionHypothesis t idx ↦
      let countT := sigCount (sigField sigEnc t)
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
        (fun _ idx' ↦ inductionHypothesis (Nat.succ t) idx')
        (fun _ rowHypothesis s idx' ↦
          let count := Nat.add (sigCount (sigField sigEnc s)) countT
          Bool.rec
            (rowHypothesis (Nat.succ s) (Nat.succ idx'))
            (Bool.rec false (rowHypothesis (Nat.succ s) (Nat.succ idx'))
              (Nat.beq
                (treeAt currentShift currentPmask currentWidth currentMask currentTree idx')
                (nilTreeEntry sigEnc eraseEnc factT level previousShift previousPmask
                  previousWidth previousMask previousTree s t)))
            (nilActive level count))
        (Nat.succ t) 0 idx)
    (Nat.sub tHi tLo) tLo idx0

end cert246Data

end

/- PrimeGapsCert.Gap246.Kernel.Folds -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Kernel fold functions for the certificate computation

The functions the kernel reduces to check the certificate tables. Every term here is built
from `Nat.rec`, `Bool.rec`, `Lean.RArray.rec` and the primitive `Nat` operations; loops are
`Nat.rec` with a function-typed motive whose extra arguments carry the accumulators. Large
tables are `Lean.RArray ℕ` trees of packed leaves read through `treeAt`; boolean state
short-circuits through `Bool.rec`. The check theorems are proved by `Lean.reflBoolTrue`.

The term shapes here are fixed by measurement. The packed-field accessors live in
`PrimeGapsCert.Gap246.Kernel.Core` and are produced by `PrimeGapsCert.Gap246.Emit.Gen`;
edit both together.
-/


namespace cert246Kernel

open cert246Data (eagerAt triIdx sigField sigCount sigNib eraseAt slotField slotUsed slotPart2
  slotTarget labelField labelA labelSignature labelDegree labelSign)

/-- Field `i` of a packed-leaf tree: `t` is a `Lean.RArray ℕ` of leaves, each holding
`2^cs` fields of `w` bits (`pmask = 2^cs - 1`, `mask = 2^w - 1`); the field lives in
leaf `i >>> cs` at bit offset `w * (i &&& pmask)`. -/
noncomputable def treeAt (cs pmask w mask : ℕ) (t : Lean.RArray ℕ) (i : ℕ) : ℕ :=
  Nat.land
    (Nat.shiftRight (eagerAt t.get (Nat.shiftRight i cs)) (Nat.mul w (Nat.land i pmask)))
    mask

/-- Factorial `n!` from the factorial table `factT` (256-bit fields, `fmask = 2 ^ 256 - 1`). -/
noncomputable def factAt (fmask factT n : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight factT (Nat.shiftLeft n (nat_lit 8))) fmask

/-- Check the factorial table holds `0!, …, (count - 1)!` in 256-bit fields, peeling one
field per step, with nothing above the last field. -/
noncomputable def factCheck (fmask count factT : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ cur => Nat.beq cur (nat_lit 0))
    (fun _ ih i f cur =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.succ i) (Nat.mul f (Nat.succ i)) (Nat.shiftRight cur (nat_lit 256)))
        (Nat.beq (Nat.land cur fmask) f))
    count (nat_lit 0) (nat_lit 1) factT

/-- One level-`k + 1` moment entry for the signature pair `(s, t)` from the level-`k` tree
`tIn`: the slot recurrence `∑ over used erase slots (j₁, j₂) of
(x₁ + x₂)! * tIn[erase j₁ s, erase j₂ t]`, where the identity slot contributes erased part
`0` and target the signature itself. -/
noncomputable def stepEntry (csI pmI wI maskI fmask eraseEnc factT : ℕ) (tIn : Lean.RArray ℕ)
    (s t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ acc => acc)
    (fun _ ih₁ j₁ acc₁ =>
      ih₁ (Nat.succ j₁)
        ((fun f₁ =>
          Bool.rec (motive := fun _ => ℕ) acc₁
            ((fun p₁ g₁ =>
              Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
                (fun _ acc => acc)
                (fun _ ih₂ j₂ acc₂ =>
                  ih₂ (Nat.succ j₂)
                    ((fun f₂ =>
                      Bool.rec (motive := fun _ => ℕ) acc₂
                        (Nat.add acc₂
                          (Nat.mul
                            (factAt fmask factT
                              (Nat.shiftLeft (Nat.add p₁ (slotPart2 f₂)) (nat_lit 1)))
                            (treeAt csI pmI wI maskI tIn (triIdx g₁ (slotTarget f₂)))))
                        (slotUsed f₂))
                      (slotField eraseEnc t j₂)))
                (nat_lit 5) (nat_lit 0) acc₁)
              (slotPart2 f₁) (slotTarget f₁))
            (slotUsed f₁))
          (slotField eraseEnc s j₁)))
    (nat_lit 5) (nat_lit 0) (nat_lit 0)

/-- The outer erase-slot walk of one level-`k + 1` moment entry: `inner` runs at each used
slot of `s` among `0–3`, the walk stops at the first unused slot (the used ones are a
prefix), and the outer identity slot's body `innerId` closes the entry. Row `t`'s slots
enter through `inner` and `innerId` (`PrimeGaps.stepEntryH_walk`). -/
noncomputable def stepEntryH (eraseEnc : ℕ) (inner : ℕ → ℕ → ℕ → ℕ)
    (innerId : ℕ → ℕ → ℕ) (s : ℕ) : ℕ :=
  (fun (outer : ℕ → (ℕ → ℕ) → ℕ → ℕ) =>
    innerId s
      (outer (nat_lit 0)
        (outer (nat_lit 1) (outer (nat_lit 2) (outer (nat_lit 3) (fun a => a))))
        (nat_lit 0)))
    (fun j₁ cont acc₁ =>
      (fun f₁ =>
        Bool.rec (motive := fun _ => ℕ) acc₁
          ((fun p₁ g₁ => cont (inner p₁ g₁ acc₁)) (slotPart2 f₁) (slotTarget f₁))
          (slotUsed f₁))
        (slotField eraseEnc s j₁))

/-- Check row `t` of one level transition and hand the row's end state to `cont`: each
entry `(s, t)` (`s ≤ t`) is rebuilt by the slot recurrence over row `t`'s used slots (a
prefix of slots `0–3`, plus the identity slot with erased part `0` and target `t`) and
compared with the output cursor's field; the input cursor's own field supplies the
identity pair. -/
noncomputable def stepRow (csO pmO wO maskO csI pmI wI maskI fmask eraseEnc factT : ℕ)
    (tIn tOut : Lean.RArray ℕ) (cont : ℕ → ℕ → ℕ → ℕ → Bool)
    (t idx cur curI : ℕ) :
    Bool :=
  (fun f₀ f₁ f₂ f₃ =>
    (fun y₀ r₀ w₀ y₁ r₁ w₁ y₂ r₂ w₂ y₃ r₃ w₃ wt =>
      (fun (rowGo : (ℕ → ℕ) → Bool) =>
        Bool.rec (motive := fun _ => Bool)
          (rowGo (stepEntryH eraseEnc
            (fun p₁ g₁ acc₂ =>
              (fun fS tg =>
                Nat.add acc₂
                  (Nat.mul (Nat.land fS fmask)
                    (treeAt csI pmI wI maskI tIn
                      (Bool.rec (motive := fun _ => ℕ) (Nat.add wt g₁) (Nat.add tg t)
                        (Nat.blt t g₁)))))
                (Nat.shiftRight factT (Nat.shiftLeft p₁ (nat_lit 9)))
                (Nat.div (Nat.mul g₁ (Nat.succ g₁)) (nat_lit 2)))
            (fun _ acc₂ => acc₂)))
          (Bool.rec (motive := fun _ => Bool)
            (rowGo (stepEntryH eraseEnc
              (fun p₁ g₁ acc₂ =>
                (fun fS tg =>
                  Nat.add
                    (Nat.add acc₂
                      (Nat.mul (Nat.land (Nat.shiftRight fS y₀) fmask)
                        (treeAt csI pmI wI maskI tIn
                          (Bool.rec (motive := fun _ => ℕ) (Nat.add w₀ g₁)
                            (Nat.add tg r₀) (Nat.blt r₀ g₁)))))
                    (Nat.mul (Nat.land fS fmask)
                      (treeAt csI pmI wI maskI tIn
                        (Bool.rec (motive := fun _ => ℕ) (Nat.add wt g₁) (Nat.add tg t)
                          (Nat.blt t g₁)))))
                  (Nat.shiftRight factT (Nat.shiftLeft p₁ (nat_lit 9)))
                  (Nat.div (Nat.mul g₁ (Nat.succ g₁)) (nat_lit 2)))
              (fun s' acc₂ =>
                (fun tg' =>
                  Nat.add acc₂
                    (Nat.mul (Nat.land (Nat.shiftRight factT y₀) fmask)
                      (treeAt csI pmI wI maskI tIn
                        (Bool.rec (motive := fun _ => ℕ) (Nat.add w₀ s')
                          (Nat.add tg' r₀) (Nat.blt r₀ s')))))
                  (Nat.div (Nat.mul s' (Nat.succ s')) (nat_lit 2)))))
            (Bool.rec (motive := fun _ => Bool)
              (rowGo (stepEntryH eraseEnc
                (fun p₁ g₁ acc₂ =>
                  (fun fS tg =>
                    Nat.add
                      (Nat.add
                        (Nat.add acc₂
                          (Nat.mul (Nat.land (Nat.shiftRight fS y₀) fmask)
                            (treeAt csI pmI wI maskI tIn
                              (Bool.rec (motive := fun _ => ℕ) (Nat.add w₀ g₁)
                                (Nat.add tg r₀) (Nat.blt r₀ g₁)))))
                        (Nat.mul (Nat.land (Nat.shiftRight fS y₁) fmask)
                          (treeAt csI pmI wI maskI tIn
                            (Bool.rec (motive := fun _ => ℕ) (Nat.add w₁ g₁)
                              (Nat.add tg r₁) (Nat.blt r₁ g₁)))))
                      (Nat.mul (Nat.land fS fmask)
                        (treeAt csI pmI wI maskI tIn
                          (Bool.rec (motive := fun _ => ℕ) (Nat.add wt g₁)
                            (Nat.add tg t) (Nat.blt t g₁)))))
                    (Nat.shiftRight factT (Nat.shiftLeft p₁ (nat_lit 9)))
                    (Nat.div (Nat.mul g₁ (Nat.succ g₁)) (nat_lit 2)))
                (fun s' acc₂ =>
                  (fun tg' =>
                    Nat.add
                      (Nat.add acc₂
                        (Nat.mul (Nat.land (Nat.shiftRight factT y₀) fmask)
                          (treeAt csI pmI wI maskI tIn
                            (Bool.rec (motive := fun _ => ℕ) (Nat.add w₀ s')
                              (Nat.add tg' r₀) (Nat.blt r₀ s')))))
                      (Nat.mul (Nat.land (Nat.shiftRight factT y₁) fmask)
                        (treeAt csI pmI wI maskI tIn
                          (Bool.rec (motive := fun _ => ℕ) (Nat.add w₁ s')
                            (Nat.add tg' r₁) (Nat.blt r₁ s')))))
                    (Nat.div (Nat.mul s' (Nat.succ s')) (nat_lit 2)))))
              (Bool.rec (motive := fun _ => Bool)
                (rowGo (stepEntryH eraseEnc
                  (fun p₁ g₁ acc₂ =>
                    (fun fS tg =>
                      Nat.add
                        (Nat.add
                          (Nat.add
                            (Nat.add acc₂
                              (Nat.mul (Nat.land (Nat.shiftRight fS y₀) fmask)
                                (treeAt csI pmI wI maskI tIn
                                  (Bool.rec (motive := fun _ => ℕ) (Nat.add w₀ g₁)
                                    (Nat.add tg r₀) (Nat.blt r₀ g₁)))))
                            (Nat.mul (Nat.land (Nat.shiftRight fS y₁) fmask)
                              (treeAt csI pmI wI maskI tIn
                                (Bool.rec (motive := fun _ => ℕ) (Nat.add w₁ g₁)
                                  (Nat.add tg r₁) (Nat.blt r₁ g₁)))))
                          (Nat.mul (Nat.land (Nat.shiftRight fS y₂) fmask)
                            (treeAt csI pmI wI maskI tIn
                              (Bool.rec (motive := fun _ => ℕ) (Nat.add w₂ g₁)
                                (Nat.add tg r₂) (Nat.blt r₂ g₁)))))
                        (Nat.mul (Nat.land fS fmask)
                          (treeAt csI pmI wI maskI tIn
                            (Bool.rec (motive := fun _ => ℕ) (Nat.add wt g₁)
                              (Nat.add tg t) (Nat.blt t g₁)))))
                      (Nat.shiftRight factT (Nat.shiftLeft p₁ (nat_lit 9)))
                      (Nat.div (Nat.mul g₁ (Nat.succ g₁)) (nat_lit 2)))
                  (fun s' acc₂ =>
                    (fun tg' =>
                      Nat.add
                        (Nat.add
                          (Nat.add acc₂
                            (Nat.mul (Nat.land (Nat.shiftRight factT y₀) fmask)
                              (treeAt csI pmI wI maskI tIn
                                (Bool.rec (motive := fun _ => ℕ) (Nat.add w₀ s')
                                  (Nat.add tg' r₀) (Nat.blt r₀ s')))))
                          (Nat.mul (Nat.land (Nat.shiftRight factT y₁) fmask)
                            (treeAt csI pmI wI maskI tIn
                              (Bool.rec (motive := fun _ => ℕ) (Nat.add w₁ s')
                                (Nat.add tg' r₁) (Nat.blt r₁ s')))))
                        (Nat.mul (Nat.land (Nat.shiftRight factT y₂) fmask)
                          (treeAt csI pmI wI maskI tIn
                            (Bool.rec (motive := fun _ => ℕ) (Nat.add w₂ s')
                              (Nat.add tg' r₂) (Nat.blt r₂ s')))))
                      (Nat.div (Nat.mul s' (Nat.succ s')) (nat_lit 2)))))
                (rowGo (stepEntryH eraseEnc
                  (fun p₁ g₁ acc₂ =>
                    (fun fS tg =>
                      Nat.add
                        (Nat.add
                          (Nat.add
                            (Nat.add
                              (Nat.add acc₂
                                (Nat.mul (Nat.land (Nat.shiftRight fS y₀) fmask)
                                  (treeAt csI pmI wI maskI tIn
                                    (Bool.rec (motive := fun _ => ℕ) (Nat.add w₀ g₁)
                                      (Nat.add tg r₀) (Nat.blt r₀ g₁)))))
                              (Nat.mul (Nat.land (Nat.shiftRight fS y₁) fmask)
                                (treeAt csI pmI wI maskI tIn
                                  (Bool.rec (motive := fun _ => ℕ) (Nat.add w₁ g₁)
                                    (Nat.add tg r₁) (Nat.blt r₁ g₁)))))
                            (Nat.mul (Nat.land (Nat.shiftRight fS y₂) fmask)
                              (treeAt csI pmI wI maskI tIn
                                (Bool.rec (motive := fun _ => ℕ) (Nat.add w₂ g₁)
                                  (Nat.add tg r₂) (Nat.blt r₂ g₁)))))
                          (Nat.mul (Nat.land (Nat.shiftRight fS y₃) fmask)
                            (treeAt csI pmI wI maskI tIn
                              (Bool.rec (motive := fun _ => ℕ) (Nat.add w₃ g₁)
                                (Nat.add tg r₃) (Nat.blt r₃ g₁)))))
                        (Nat.mul (Nat.land fS fmask)
                          (treeAt csI pmI wI maskI tIn
                            (Bool.rec (motive := fun _ => ℕ) (Nat.add wt g₁)
                              (Nat.add tg t) (Nat.blt t g₁)))))
                      (Nat.shiftRight factT (Nat.shiftLeft p₁ (nat_lit 9)))
                      (Nat.div (Nat.mul g₁ (Nat.succ g₁)) (nat_lit 2)))
                  (fun s' acc₂ =>
                    (fun tg' =>
                      Nat.add
                        (Nat.add
                          (Nat.add
                            (Nat.add acc₂
                              (Nat.mul (Nat.land (Nat.shiftRight factT y₀) fmask)
                                (treeAt csI pmI wI maskI tIn
                                  (Bool.rec (motive := fun _ => ℕ) (Nat.add w₀ s')
                                    (Nat.add tg' r₀) (Nat.blt r₀ s')))))
                            (Nat.mul (Nat.land (Nat.shiftRight factT y₁) fmask)
                              (treeAt csI pmI wI maskI tIn
                                (Bool.rec (motive := fun _ => ℕ) (Nat.add w₁ s')
                                  (Nat.add tg' r₁) (Nat.blt r₁ s')))))
                          (Nat.mul (Nat.land (Nat.shiftRight factT y₂) fmask)
                            (treeAt csI pmI wI maskI tIn
                              (Bool.rec (motive := fun _ => ℕ) (Nat.add w₂ s')
                                (Nat.add tg' r₂) (Nat.blt r₂ s')))))
                        (Nat.mul (Nat.land (Nat.shiftRight factT y₃) fmask)
                          (treeAt csI pmI wI maskI tIn
                            (Bool.rec (motive := fun _ => ℕ) (Nat.add w₃ s')
                              (Nat.add tg' r₃) (Nat.blt r₃ s')))))
                      (Nat.div (Nat.mul s' (Nat.succ s')) (nat_lit 2)))))
                (slotUsed f₃))
              (slotUsed f₂))
            (slotUsed f₁))
          (slotUsed f₀))
        (fun entry =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
            (fun _ idx' cur' curI' => cont (Nat.succ t) idx' cur' curI')
            (fun _ ihS s idx' cur' curI' =>
              Bool.rec (motive := fun _ => Bool) false
                (ihS (Nat.succ s) (Nat.succ idx')
                  (Bool.rec (motive := fun _ => ℕ)
                    (Nat.shiftRight cur' wO)
                    (Lean.RArray.get tOut (Nat.shiftRight (Nat.succ idx') csO))
                    (Nat.beq (Nat.land idx' pmO) pmO))
                  (Bool.rec (motive := fun _ => ℕ)
                    (Nat.shiftRight curI' wI)
                    (Lean.RArray.get tIn (Nat.shiftRight (Nat.succ idx') csI))
                    (Nat.beq (Nat.land idx' pmI) pmI)))
                (Nat.beq (Nat.land cur' maskO)
                  (Nat.add (entry s) (Nat.land curI' maskI))))
            (Nat.succ t) (nat_lit 0) idx cur curI))
      (Nat.shiftLeft (slotPart2 f₀) (nat_lit 9)) (slotTarget f₀)
      (Nat.div (Nat.mul (slotTarget f₀) (Nat.succ (slotTarget f₀))) (nat_lit 2))
      (Nat.shiftLeft (slotPart2 f₁) (nat_lit 9)) (slotTarget f₁)
      (Nat.div (Nat.mul (slotTarget f₁) (Nat.succ (slotTarget f₁))) (nat_lit 2))
      (Nat.shiftLeft (slotPart2 f₂) (nat_lit 9)) (slotTarget f₂)
      (Nat.div (Nat.mul (slotTarget f₂) (Nat.succ (slotTarget f₂))) (nat_lit 2))
      (Nat.shiftLeft (slotPart2 f₃) (nat_lit 9)) (slotTarget f₃)
      (Nat.div (Nat.mul (slotTarget f₃) (Nat.succ (slotTarget f₃))) (nat_lit 2))
      (Nat.div (Nat.mul t (Nat.succ t)) (nat_lit 2)))
    (slotField eraseEnc t (nat_lit 0)) (slotField eraseEnc t (nat_lit 1))
    (slotField eraseEnc t (nat_lit 2)) (slotField eraseEnc t (nat_lit 3))

/-- Check rows `tLo ≤ t < tHi` of one moment-ladder level transition
(`idx0 = tLo*(tLo+1)/2`): rebuild every entry `(s, t)` (`s ≤ t`) from the level-`k` tree
`tIn` by the slot recurrence and compare it with the level-`k + 1` tree `tOut` at the
running triangular index. The two leading guards require `pmO + 1 = 2^csO` and
`pmI + 1 = 2^csI`. -/
noncomputable def stepCheck (csO pmO wO maskO csI pmI wI maskI fmask
    eraseEnc factT : ℕ) (tIn tOut : Lean.RArray ℕ) (tLo tHi idx0 : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) false
      (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
        (fun _ _ _ _ => true)
        (fun _ ihT t idx cur curI =>
          stepRow csO pmO wO maskO csI pmI wI maskI fmask eraseEnc factT tIn tOut
            ihT t idx cur curI)
        (Nat.sub tHi tLo) tLo idx0
        (Nat.shiftRight (Lean.RArray.get tOut (Nat.shiftRight idx0 csO))
          (Nat.mul wO (Nat.land idx0 pmO)))
        (Nat.shiftRight (Lean.RArray.get tIn (Nat.shiftRight idx0 csI))
          (Nat.mul wI (Nat.land idx0 pmI))))
      (Nat.beq (Nat.succ pmI) (Nat.shiftLeft (nat_lit 1) csI)))
    (Nat.beq (Nat.succ pmO) (Nat.shiftLeft (nat_lit 1) csO))

/-- Validate the signature, erase and label tables against each other, short-circuiting on
any failure. Signatures: at most `maxNib` nonzero halved parts, sorted ascending, trailing
nibbles zero. Erase slots: the used slots 0–3 list the signature's distinct parts ascending
(at most four), each targeting an in-range signature encoding with one copy of that part
removed; slot 4 is the identity slot. Labels: signature index below `S`, part sum `u`
matching the signature, `a + u ≤ aBound`. -/
noncomputable def dataCheck (S n maxNib aBound sigEnc eraseEnc labelEnc : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun _ uT =>
      Nat.rec (motive := fun _ => ℕ → Bool)
        (fun _ => true)
        (fun _ ihL i =>
          (fun fL =>
            Bool.rec (motive := fun _ => Bool) false
              (ihL (Nat.succ i))
              (Bool.and'
                (Bool.and' (Nat.blt (labelSignature fL) S)
                  (Nat.beq (labelDegree fL)
                    (Nat.land
                      (Nat.shiftRight uT (Nat.shiftLeft (labelSignature fL) (nat_lit 4)))
                      (nat_lit 65535))))
                (Nat.ble (Nat.add (labelA fL) (labelDegree fL)) aBound)))
            (labelField labelEnc i))
        n (nat_lit 0))
    (fun _ ihS s uT =>
      (fun enc =>
        (fun m =>
          Bool.rec (motive := fun _ => Bool) false
            (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
              (fun _ _ jSlot usum =>
                Nat.rec (motive := fun _ => ℕ → Bool)
                  (fun _ =>
                    Bool.rec (motive := fun _ => Bool) false
                      (ihS (Nat.succ s)
                        (Nat.add uT
                          (Nat.shiftLeft (Nat.shiftLeft usum (nat_lit 1))
                            (Nat.shiftLeft s (nat_lit 4)))))
                      (Bool.and' (Nat.ble jSlot (nat_lit 4))
                        (Nat.beq (slotField eraseEnc s (nat_lit 4))
                          (Nat.succ (Nat.shiftLeft s (nat_lit 5))))))
                  (fun _ ihJ j =>
                    Bool.rec (motive := fun _ => Bool) false
                      (ihJ (Nat.succ j))
                      (Nat.beq (slotField eraseEnc s j) (nat_lit 0)))
                  (Nat.sub (nat_lit 4) jSlot) jSlot)
              (fun _ ihT t prev jSlot usum =>
                (fun nib =>
                  Bool.rec (motive := fun _ => Bool)
                    (Bool.rec (motive := fun _ => Bool) false
                      (ihT (Nat.succ t) prev jSlot usum)
                      (Nat.beq nib (nat_lit 0)))
                    (Bool.rec (motive := fun _ => Bool) false
                      (Bool.rec (motive := fun _ => Bool)
                        (ihT (Nat.succ t) nib jSlot (Nat.add usum nib))
                        ((fun fS =>
                          Bool.rec (motive := fun _ => Bool) false
                            (ihT (Nat.succ t) nib (Nat.succ jSlot) (Nat.add usum nib))
                            (Bool.and'
                              (Bool.and' (slotUsed fS) (Nat.beq (slotPart2 fS) nib))
                              (Bool.and' (Nat.blt (slotTarget fS) S)
                                (Nat.beq (sigField sigEnc (slotTarget fS))
                                  (eraseAt enc t)))))
                          (slotField eraseEnc s jSlot))
                        (Bool.or' (Nat.beq t (nat_lit 0))
                          (Bool.not' (Nat.beq nib prev))))
                      (Bool.and' (Nat.blt (nat_lit 0) nib) (Nat.ble prev nib)))
                    (Nat.blt t m))
                  (sigNib enc t))
              maxNib (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))
            (Nat.ble m maxNib))
          (sigCount enc))
        (sigField sigEnc s))
    S (nat_lit 0) (nat_lit 0)

end cert246Kernel
end

/- PrimeGapsCert.Gap246.Kernel.Extra -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/



/-! # Supplementary kernel checks for the certificate data

Three facts the main validation fold does not establish, each needed by the moment-ladder
soundness proof (`PrimeGapsCert.Gap246.Moments.Direct.LadderSound`):
signature encodings carry nothing above their last inspected nibble, every halved part is
at most `partBound`, and the table of erase slots addresses rows in range.

Same fold discipline as `PrimeGapsCert.Gap246.Kernel.Folds`.
-/


namespace cert246Kernel

open cert246Data (sigField sigNib)

/-- Check every signature encoding: nothing above nibble `maxNib`, and every halved part
below `partBound + 1`. -/
noncomputable def encCheck (S maxNib partBound sigEnc : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => true)
    (fun _ ihS s =>
      (fun enc =>
        Bool.rec (motive := fun _ => Bool) false
          (Nat.rec (motive := fun _ => ℕ → Bool)
            (fun _ => ihS (Nat.succ s))
            (fun _ ihT t =>
              Bool.rec (motive := fun _ => Bool) false
                (ihT (Nat.succ t))
                (Nat.ble (sigNib enc t) partBound))
            maxNib (nat_lit 0))
          (Nat.blt enc (Nat.shiftLeft (nat_lit 1)
            (Nat.shiftLeft (Nat.succ maxNib) (nat_lit 2)))))
        (sigField sigEnc s))
    S (nat_lit 0)

end cert246Kernel
end

/- PrimeGapsCert.Gap246.Kernel.LHSScalar -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Auxiliary scalar-table checks for the packed LHS certificate -/


namespace cert246Data

/-- Direct enlarged-simplex scalar with every mathematical parameter explicit. -/
noncomputable def lhsScalarFormula
    (dimension epsilonDenominator degreeBound d aSum : ℕ) : ℕ :=
  Nat.mul
    (Nat.mul
      (Nat.mul
        (Nat.mul (Nat.pow (Nat.add epsilonDenominator 1) (Nat.add dimension d))
          (Nat.pow epsilonDenominator (Nat.sub (Nat.add dimension 1) d)))
        (factorialFold aSum))
      (descFactorialFold (Nat.add (Nat.mul 2 dimension) 1)
        (Nat.sub (Nat.add dimension 1) d)))
    (Nat.pow (factorialFold (Nat.add degreeBound 1)) 2)

/-- Check one row of stored enlarged-simplex scalars. -/
noncomputable def lhsScalarRowCheck
    (dimension epsilonDenominator degreeBound scalarDimension scalarCs scalarPmask scalarWidth
      scalarMask : ℕ) (scalarTree : Lean.RArray ℕ) (d : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis aSum ↦
      Bool.rec false (inductionHypothesis aSum.succ)
        (Nat.beq (treeAt scalarCs scalarPmask scalarWidth scalarMask scalarTree
            (Nat.add (Nat.mul d scalarDimension) aSum))
          (Bool.rec 0 (lhsScalarFormula dimension epsilonDenominator degreeBound d aSum)
            (Bool.and' (Nat.ble d dimension) (Nat.ble aSum d)))))
    scalarDimension 0

end cert246Data
end

/- PrimeGapsCert.Gap246.Kernel.RHS -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # First-order sparse RHS kernel -/


namespace cert246Data

/-- One 32-bit RHS feature descriptor. -/
noncomputable def rhsFeatureField (featureEnc feature : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight featureEnc (Nat.shiftLeft feature 5)) 4294967295

/-- Signature component of one RHS feature. -/
noncomputable def rhsFeatureSignature (field : ℕ) : ℕ := Nat.land field 511

/-- Residual-degree component of one RHS feature. -/
noncomputable def rhsFeatureResidual (field : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight field 9) 63

/-- Radial-degree component of one RHS feature. -/
noncomputable def rhsFeatureRadial (field : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight field 15) 63

/-- Check the feature key selected by one label-and-erasure lookup. -/
noncomputable def rhsFeatureKeyAt
    (featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask labelEnc featureEnc : ℕ)
    (sourceTree eraseTree : Lean.RArray ℕ) (label exponent : ℕ) : Bool :=
  let labelField := labelField labelEnc label
  let sourceSignature := labelSignature labelField
  let location := treeAt sourceCs sourcePmask 16 65535 sourceTree
    (Nat.add (Nat.mul label (Nat.add degreeBound 1)) exponent)
  let erasedSignature := treeAt eraseCs erasePmask 16 65535 eraseTree
    (Nat.add (Nat.mul sourceSignature (Nat.add degreeBound 1)) exponent)
  let featureField := rhsFeatureField featureEnc location
  Bool.and' (Nat.blt location featureCount)
    (Bool.and' (Nat.beq (rhsFeatureSignature featureField) erasedSignature)
      ((Nat.beq (rhsFeatureResidual featureField) (Nat.sub (labelDegree labelField) exponent))
        && (Nat.beq (rhsFeatureRadial featureField)
          (Nat.add (Nat.add (labelA labelField) exponent) 1))))

/-- Check the identity and every represented signature-part erasure of one label. -/
noncomputable def rhsFeatureKeyLabelCheck
    (featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask sigEnc labelEnc featureEnc
      : ℕ) (sourceTree eraseTree : Lean.RArray ℕ) (label : ℕ) : Bool :=
  let labelField := labelField labelEnc label
  let signatureField := sigField sigEnc (labelSignature labelField)
  (rhsFeatureKeyAt featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask labelEnc
      featureEnc sourceTree eraseTree label 0)
    && (Nat.rec (motive := fun _ ↦ ℕ → Bool)
      (fun _ ↦ true)
      (fun _ inductionHypothesis position ↦
        Bool.rec false (inductionHypothesis position.succ)
          (rhsFeatureKeyAt featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask
            labelEnc featureEnc sourceTree eraseTree label
            (Nat.mul 2 (sigNib signatureField position))))
      (sigCount signatureField) 0)

/-- Check a consecutive range of label-and-erasure RHS feature keys. -/
noncomputable def rhsFeatureKeysCheck
    (featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask sigEnc labelEnc featureEnc
      lower upper : ℕ) (sourceTree eraseTree : Lean.RArray ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis label ↦
      Bool.rec false (inductionHypothesis label.succ)
        (rhsFeatureKeyLabelCheck featureCount degreeBound sourceCs sourcePmask eraseCs erasePmask
          sigEnc labelEnc featureEnc sourceTree eraseTree label))
    (Nat.sub upper lower) lower

/-- Three natural accumulators used by the carry-free global RHS weight check.  The first
component is a magnitude bound; the other two are packed positive and negative lanes. -/
structure RhsWeightLanes where
  /-- The unsigned contribution to the weight bound. -/
  bound : ℕ
  /-- The positive lane of the signed weight contribution. -/
  positive : ℕ
  /-- The negative lane of the signed weight contribution. -/
  negative : ℕ

/-- Add one signed magnitude to a fixed-width lane selected by its feature location. -/
noncomputable def rhsWeightLanesAdd (laneWidth sign magnitude location : ℕ)
    (lanes : RhsWeightLanes) : RhsWeightLanes :=
  let shifted := Nat.shiftLeft magnitude (Nat.mul laneWidth location)
  if sign = 0 then
    { bound := Nat.add lanes.bound magnitude
      positive := Nat.add lanes.positive shifted
      negative := lanes.negative }
  else
    { bound := Nat.add lanes.bound magnitude
      positive := lanes.positive
      negative := Nat.add lanes.negative shifted }

/-- Add one label-and-erasure transition to the packed source lanes. -/
noncomputable def rhsSourceWeightLanesAdd
    (degreeBound sourceCs sourcePmask coefficientCs coefficientPmask coefficientWidth
      coefficientMask laneWidth labelEnc : ℕ)
    (sourceTree coefficientTree : Lean.RArray ℕ) (label exponent : ℕ)
    (lanes : RhsWeightLanes) : RhsWeightLanes :=
  let labelField := labelField labelEnc label
  let location := treeAt sourceCs sourcePmask 16 65535 sourceTree
    (Nat.add (Nat.mul label (Nat.add degreeBound 1)) exponent)
  let coefficient := treeAt coefficientCs coefficientPmask coefficientWidth coefficientMask
    coefficientTree label
  let magnitude := Nat.mul
    (Nat.mul (Nat.mul coefficient (factorialFold exponent))
      (factorialFold (labelA labelField)))
    (descFactorialFold (Nat.add degreeBound 1)
      (Nat.sub degreeBound (Nat.add (labelA labelField) exponent)))
  rhsWeightLanesAdd laneWidth (labelSign labelField) magnitude location lanes

/-- Test whether an exponent is the identity erasure or occurs among the represented signature
parts.  Scanning the bounded exponent alphabet avoids constructing or deduplicating a list. -/
noncomputable def rhsSignatureHasExponent (signatureField exponent : ℕ) : Bool :=
  Bool.or' (Nat.beq exponent 0)
    (Nat.rec (motive := fun _ ↦ ℕ → Bool)
      (fun _ ↦ false)
      (fun _ inductionHypothesis position ↦
        Bool.or' (Nat.beq (Nat.mul 2 (sigNib signatureField position)) exponent)
          (inductionHypothesis position.succ))
      (sigCount signatureField) 0)

/-- Generalized bounded exponent scan used by the global source-weight fold. -/
noncomputable def rhsSourceWeightExponentLanes
    (degreeBound sourceCs sourcePmask coefficientCs coefficientPmask coefficientWidth
      coefficientMask laneWidth labelEnc : ℕ)
    (sourceTree coefficientTree : Lean.RArray ℕ) (label signatureField : ℕ) :
    ℕ → ℕ → RhsWeightLanes → RhsWeightLanes
  | 0, _, lanes => lanes
  | count + 1, exponent, lanes =>
      let next := if rhsSignatureHasExponent signatureField exponent then
        rhsSourceWeightLanesAdd degreeBound sourceCs sourcePmask coefficientCs
          coefficientPmask coefficientWidth coefficientMask laneWidth labelEnc sourceTree
          coefficientTree label exponent lanes
      else lanes
      rhsSourceWeightExponentLanes degreeBound sourceCs sourcePmask coefficientCs
        coefficientPmask coefficientWidth coefficientMask laneWidth labelEnc sourceTree
        coefficientTree label signatureField count exponent.succ next

/-- Scan the bounded exponent alphabet of one source label, adding exactly its identity erasure
and its distinct represented exponents. -/
noncomputable def rhsSourceWeightLabelLanes
    (degreeBound sourceCs sourcePmask coefficientCs coefficientPmask coefficientWidth
      coefficientMask laneWidth sigEnc labelEnc : ℕ)
    (sourceTree coefficientTree : Lean.RArray ℕ) (label : ℕ)
    (lanes : RhsWeightLanes) : RhsWeightLanes :=
  let labelField := labelField labelEnc label
  let signatureField := sigField sigEnc (labelSignature labelField)
  rhsSourceWeightExponentLanes degreeBound sourceCs sourcePmask coefficientCs coefficientPmask
    coefficientWidth coefficientMask laneWidth labelEnc sourceTree coefficientTree label
    signatureField (Nat.add degreeBound 1) 0 lanes

/-- Generalized source-label scan used by the global source-weight fold. -/
noncomputable def rhsSourceWeightLabelRangeLanes
    (degreeBound sourceCs sourcePmask coefficientCs coefficientPmask coefficientWidth
      coefficientMask laneWidth sigEnc labelEnc : ℕ)
    (sourceTree coefficientTree : Lean.RArray ℕ) : ℕ → ℕ → RhsWeightLanes
  | 0, _ => { bound := 0, positive := 0, negative := 0 }
  | count + 1, label =>
      rhsSourceWeightLabelLanes degreeBound sourceCs sourcePmask coefficientCs coefficientPmask
        coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree coefficientTree label
        (rhsSourceWeightLabelRangeLanes degreeBound sourceCs sourcePmask coefficientCs
          coefficientPmask coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree
          coefficientTree count label.succ)

/-- Componentwise addition of two independently accumulated weight-lane blocks. -/
noncomputable def rhsWeightLanesMerge
    (left right : RhsWeightLanes) : RhsWeightLanes :=
  { bound := Nat.add left.bound right.bound
    positive := Nat.add left.positive right.positive
    negative := Nat.add left.negative right.negative }

/-- Scan a fixed number of equal-sized consecutive label blocks. -/
noncomputable def rhsSourceWeightBlockRangeLanes
    (degreeBound sourceCs sourcePmask coefficientCs coefficientPmask coefficientWidth
      coefficientMask laneWidth sigEnc labelEnc : ℕ)
    (sourceTree coefficientTree : Lean.RArray ℕ) (blockSize : ℕ) :
    ℕ → ℕ → RhsWeightLanes
  | 0, _ => { bound := 0, positive := 0, negative := 0 }
  | count + 1, cursor =>
      rhsWeightLanesMerge
        (rhsSourceWeightLabelRangeLanes degreeBound sourceCs sourcePmask coefficientCs
          coefficientPmask coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree
          coefficientTree blockSize cursor)
        (rhsSourceWeightBlockRangeLanes degreeBound sourceCs sourcePmask coefficientCs
          coefficientPmask coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree
          coefficientTree blockSize count (Nat.add cursor blockSize))

/-- Accumulate source labels through bounded leaf scans instead of one deep linear reduction. -/
noncomputable def rhsSourceWeightChunkedLanes
    (labelCount degreeBound sourceCs sourcePmask coefficientCs coefficientPmask coefficientWidth
      coefficientMask laneWidth sigEnc labelEnc blockSize : ℕ)
    (sourceTree coefficientTree : Lean.RArray ℕ) : RhsWeightLanes :=
  Bool.rec
    (rhsSourceWeightLabelRangeLanes degreeBound sourceCs sourcePmask coefficientCs
      coefficientPmask coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree
      coefficientTree labelCount 0)
    (rhsWeightLanesMerge
      (rhsSourceWeightBlockRangeLanes degreeBound sourceCs sourcePmask coefficientCs
        coefficientPmask coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree
        coefficientTree blockSize (labelCount / blockSize) 0)
      (rhsSourceWeightLabelRangeLanes degreeBound sourceCs sourcePmask coefficientCs
        coefficientPmask coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree
        coefficientTree (labelCount % blockSize)
        (Nat.mul (labelCount / blockSize) blockSize)))
    (Nat.blt 0 blockSize)

/-- Accumulate every canonical source transition into carry-free fixed-width lanes. -/
noncomputable def rhsSourceWeightLanes
    (labelCount degreeBound sourceCs sourcePmask coefficientCs coefficientPmask coefficientWidth
      coefficientMask laneWidth sigEnc labelEnc : ℕ)
    (sourceTree coefficientTree : Lean.RArray ℕ) : RhsWeightLanes :=
  rhsSourceWeightLabelRangeLanes degreeBound sourceCs sourcePmask coefficientCs coefficientPmask
    coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree coefficientTree
    labelCount 0

/-- Generalized stored-feature scan used by the expected-weight fold. -/
noncomputable def rhsExpectedWeightRangeLanes
    (weightCs weightPmask weightWidth weightMask laneWidth : ℕ)
    (weightTree : Lean.RArray ℕ) : ℕ → ℕ → RhsWeightLanes
  | 0, _ => { bound := 0, positive := 0, negative := 0 }
  | count + 1, feature =>
      let lanes := rhsExpectedWeightRangeLanes weightCs weightPmask weightWidth weightMask
        laneWidth weightTree count feature.succ
      let value := treeAt weightCs weightPmask weightWidth weightMask weightTree feature
      let magnitude := signedMagnitude value
      let shifted := Nat.shiftLeft magnitude (Nat.mul laneWidth feature)
      if signedSign value = 0 then
        { bound := max lanes.bound magnitude
          positive := Nat.add lanes.positive shifted
          negative := lanes.negative }
      else
        { bound := max lanes.bound magnitude
          positive := lanes.positive
          negative := Nat.add lanes.negative shifted }

/-- Combine independently accumulated expected-weight blocks, taking the largest digit bound. -/
noncomputable def rhsExpectedWeightLanesMerge
    (left right : RhsWeightLanes) : RhsWeightLanes :=
  { bound := max left.bound right.bound
    positive := Nat.add left.positive right.positive
    negative := Nat.add left.negative right.negative }

/-- Scan a fixed number of equal-sized consecutive expected-feature blocks. -/
noncomputable def rhsExpectedWeightBlockRangeLanes
    (weightCs weightPmask weightWidth weightMask laneWidth : ℕ)
    (weightTree : Lean.RArray ℕ) (blockSize : ℕ) : ℕ → ℕ → RhsWeightLanes
  | 0, _ => { bound := 0, positive := 0, negative := 0 }
  | count + 1, cursor =>
      rhsExpectedWeightLanesMerge
        (rhsExpectedWeightRangeLanes weightCs weightPmask weightWidth weightMask laneWidth
          weightTree blockSize cursor)
        (rhsExpectedWeightBlockRangeLanes weightCs weightPmask weightWidth weightMask laneWidth
          weightTree blockSize count (Nat.add cursor blockSize))

/-- Pack expected weights through bounded leaf scans instead of one deep linear reduction. -/
noncomputable def rhsExpectedWeightChunkedLanes
    (featureCount weightCs weightPmask weightWidth weightMask laneWidth blockSize : ℕ)
    (weightTree : Lean.RArray ℕ) : RhsWeightLanes :=
  Bool.rec
    (rhsExpectedWeightRangeLanes weightCs weightPmask weightWidth weightMask laneWidth weightTree
      featureCount 0)
    (rhsExpectedWeightLanesMerge
      (rhsExpectedWeightBlockRangeLanes weightCs weightPmask weightWidth weightMask laneWidth
        weightTree blockSize (featureCount / blockSize) 0)
      (rhsExpectedWeightRangeLanes weightCs weightPmask weightWidth weightMask laneWidth weightTree
        (featureCount % blockSize) (Nat.mul (featureCount / blockSize) blockSize)))
    (Nat.blt 0 blockSize)

/-- Pack the proposed feature weights into the same fixed-width positive and negative lanes.
Here `bound` records the largest stored magnitude rather than their sum. -/
noncomputable def rhsExpectedWeightLanes
    (featureCount weightCs weightPmask weightWidth weightMask laneWidth : ℕ)
    (weightTree : Lean.RArray ℕ) : RhsWeightLanes :=
  rhsExpectedWeightRangeLanes weightCs weightPmask weightWidth weightMask laneWidth weightTree
    featureCount 0

/-- A carry-free equality of two packed-natural lanes checks every RHS feature-weight fiber at
once.  The lane width and every mathematical dimension remain explicit parameters. -/
noncomputable def rhsWeightEncodingCheck
    (labelCount featureCount degreeBound sourceCs sourcePmask coefficientCs coefficientPmask
      coefficientWidth coefficientMask weightCs weightPmask weightWidth weightMask laneWidth
      sigEnc labelEnc : ℕ)
    (sourceTree coefficientTree weightTree : Lean.RArray ℕ) : Bool :=
  let source := rhsSourceWeightLanes labelCount degreeBound sourceCs sourcePmask coefficientCs
    coefficientPmask coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree
    coefficientTree
  let expected := rhsExpectedWeightLanes featureCount weightCs weightPmask weightWidth weightMask
    laneWidth weightTree
  Bool.and' (Nat.blt (Nat.add source.bound expected.bound) (Nat.pow 2 laneWidth))
    (Nat.beq (Nat.add source.positive expected.negative)
      (Nat.add source.negative expected.positive))

/-- Read one independently proposed partial weight-lane record. -/
noncomputable def rhsWeightCheckpointAt (bound positive negative : Lean.RArray ℕ)
    (block : ℕ) : RhsWeightLanes :=
  { bound := bound.get block, positive := positive.get block, negative := negative.get block }

/-- Compare all fields of a computed weight-lane record with one proposed checkpoint. -/
noncomputable def rhsWeightLanesEqCheck (actual expected : RhsWeightLanes) : Bool :=
  Bool.and' (Nat.beq actual.bound expected.bound)
    (Bool.and' (Nat.beq actual.positive expected.positive)
      (Nat.beq actual.negative expected.negative))

/-- Check one full source-label block, or the final remainder block. -/
noncomputable def rhsSourceWeightCheckpointBlockCheck
    (labelCount degreeBound sourceCs sourcePmask coefficientCs coefficientPmask coefficientWidth
      coefficientMask laneWidth sigEnc labelEnc blockSize block : ℕ)
    (sourceTree coefficientTree checkpointBound checkpointPositive checkpointNegative :
      Lean.RArray ℕ) : Bool :=
  let fullBlockCount := labelCount / blockSize
  let isFull := Nat.blt block fullBlockCount
  let count := Bool.rec (labelCount % blockSize) blockSize isFull
  let cursor := Bool.rec (Nat.mul fullBlockCount blockSize) (Nat.mul block blockSize) isFull
  rhsWeightLanesEqCheck
    (rhsSourceWeightLabelRangeLanes degreeBound sourceCs sourcePmask coefficientCs
      coefficientPmask coefficientWidth coefficientMask laneWidth sigEnc labelEnc sourceTree
      coefficientTree count cursor)
    (rhsWeightCheckpointAt checkpointBound checkpointPositive checkpointNegative block)

/-- Check one full stored-feature block, or the final remainder block. -/
noncomputable def rhsExpectedWeightCheckpointBlockCheck
    (featureCount weightCs weightPmask weightWidth weightMask laneWidth blockSize block : ℕ)
    (weightTree checkpointBound checkpointPositive checkpointNegative : Lean.RArray ℕ) : Bool :=
  let fullBlockCount := featureCount / blockSize
  let isFull := Nat.blt block fullBlockCount
  let count := Bool.rec (featureCount % blockSize) blockSize isFull
  let cursor := Bool.rec (Nat.mul fullBlockCount blockSize) (Nat.mul block blockSize) isFull
  rhsWeightLanesEqCheck
    (rhsExpectedWeightRangeLanes weightCs weightPmask weightWidth weightMask laneWidth weightTree
      count cursor)
    (rhsWeightCheckpointAt checkpointBound checkpointPositive checkpointNegative block)

/-- Merge a consecutive range of proposed source checkpoints. -/
noncomputable def rhsSourceWeightCheckpointFold
    (bound positive negative : Lean.RArray ℕ) : ℕ → ℕ → RhsWeightLanes
  | 0, _ => { bound := 0, positive := 0, negative := 0 }
  | count + 1, block =>
      rhsWeightLanesMerge (rhsWeightCheckpointAt bound positive negative block)
        (rhsSourceWeightCheckpointFold bound positive negative count block.succ)

/-- Merge a consecutive range of proposed expected-weight checkpoints. -/
noncomputable def rhsExpectedWeightCheckpointFold
    (bound positive negative : Lean.RArray ℕ) : ℕ → ℕ → RhsWeightLanes
  | 0, _ => { bound := 0, positive := 0, negative := 0 }
  | count + 1, block =>
      rhsExpectedWeightLanesMerge (rhsWeightCheckpointAt bound positive negative block)
        (rhsExpectedWeightCheckpointFold bound positive negative count block.succ)

/-- Check carry freedom and signed equality after the independently verified blocks are merged. -/
noncomputable def rhsWeightCheckpointBalanceCheck
    (laneWidth sourceFullBlockCount expectedFullBlockCount : ℕ)
    (sourceBound sourcePositive sourceNegative expectedBound expectedPositive expectedNegative :
      Lean.RArray ℕ) : Bool :=
  let source := rhsWeightLanesMerge
    (rhsSourceWeightCheckpointFold sourceBound sourcePositive sourceNegative
      sourceFullBlockCount 0)
    (rhsWeightCheckpointAt sourceBound sourcePositive sourceNegative sourceFullBlockCount)
  let expected := rhsExpectedWeightLanesMerge
    (rhsExpectedWeightCheckpointFold expectedBound expectedPositive expectedNegative
      expectedFullBlockCount 0)
    (rhsWeightCheckpointAt expectedBound expectedPositive expectedNegative
      expectedFullBlockCount)
  Bool.and' (Nat.blt (Nat.add source.bound expected.bound) (Nat.pow 2 laneWidth))
    (Nat.beq (Nat.add source.positive expected.negative)
      (Nat.add source.negative expected.positive))

/-- Check that every feature signature in a consecutive range is in bounds. -/
noncomputable def rhsFeatureSignatureRangeCheck
    (signatureCount featureEnc lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis feature ↦
      Bool.rec false (inductionHypothesis feature.succ)
        (Nat.blt (rhsFeatureSignature (rhsFeatureField featureEnc feature)) signatureCount))
    (Nat.sub upper lower) lower

/-- Check a consecutive range of packed sparse RHS-transform keys. -/
noncomputable def rhsKeysRangeCheck
    (groupCount signatureCount keyEnc lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis entry ↦
      let field := keyField keyEnc entry
      Bool.rec false (inductionHypothesis entry.succ)
        (Bool.and' (Nat.blt (keyGroup field) groupCount)
          (Nat.blt (keyTarget field) signatureCount)))
    (Nat.sub upper lower) lower

/-- Check a consecutive range of group rows in the sparse RHS location index. -/
noncomputable def rhsLocationIndexRangeCheck
    (signatureCount entryCount locationCs locationPmask keyEnc : ℕ)
    (locationTree : Lean.RArray ℕ) (lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ groupHypothesis group ↦
      Bool.rec false (groupHypothesis group.succ)
        (Nat.rec (motive := fun _ ↦ ℕ → Bool)
          (fun _ ↦ true)
          (fun _ targetHypothesis target ↦
            let location := treeAt locationCs locationPmask 16 65535 locationTree
              (Nat.add (Nat.mul group signatureCount) target)
            let key := keyField keyEnc (Nat.sub location 1)
            let valid := Bool.rec
              (Bool.and' (Nat.ble location entryCount)
                (Bool.and' (Nat.beq (keyGroup key) group)
                  (Nat.beq (keyTarget key) target)))
              true (Nat.beq location 0)
            Bool.rec false (targetHypothesis target.succ) valid)
          signatureCount 0))
    (Nat.sub upper lower) lower

/-- Check all sparse locations queried by the smaller-side contraction of two RHS groups. -/
noncomputable def rhsSupportPairCheck
    (signatureCount featureEnc groupEnc locationCs locationPmask : ℕ)
    (locationTree : Lean.RArray ℕ) (left right : ℕ) : Bool :=
  let leftField := groupField groupEnc left
  let rightField := groupField groupEnc right
  let useLeft := Nat.ble (groupSize leftField) (groupSize rightField)
  let sourceField := Bool.rec rightField leftField useLeft
  let transformGroup := Bool.rec left right useLeft
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis cursor ↦
      let featureField := rhsFeatureField featureEnc cursor
      let target := rhsFeatureSignature featureField
      Bool.rec false (inductionHypothesis cursor.succ)
        (Nat.blt 0 (treeAt locationCs locationPmask 16 65535 locationTree
          (Nat.add (Nat.mul transformGroup signatureCount) target))))
    (groupSize sourceField) (groupStart sourceField)

/-- Check every smaller-side sparse-support query made by one RHS row. -/
noncomputable def rhsSupportRowCheck
    (groupCount signatureCount featureEnc groupEnc locationCs locationPmask : ℕ)
    (locationTree : Lean.RArray ℕ) (left : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis right ↦
      Bool.rec false (inductionHypothesis right.succ)
        (rhsSupportPairCheck signatureCount featureEnc groupEnc locationCs locationPmask
          locationTree left right))
    (Nat.sub groupCount left) left

/-- Boundary value of the cleared radial factor at radial degree zero. -/
noncomputable def rhsRadialBoundary (dimension epsilonDenominator q : ℕ) : ℕ :=
  Nat.mul
    (Nat.mul (Nat.pow epsilonDenominator (Nat.sub (Nat.add (Nat.mul 2 dimension) 1) q))
      (Nat.pow (Nat.sub epsilonDenominator 1) q))
    (descFactorialFold (Nat.add (Nat.mul 2 dimension) 1)
      (Nat.sub (Nat.add (Nat.mul 2 dimension) 1) q))

/-- Check one stored radial-factor entry by its boundary value or local recurrence. -/
noncomputable def rhsRadialEntryCheck
    (dimension epsilonDenominator radialDimension radialCs radialPmask radialWidth radialMask
      index : ℕ) (radialTree : Lean.RArray ℕ) : Bool :=
  let q := index / radialDimension
  let e := index % radialDimension
  let value := treeAt radialCs radialPmask radialWidth radialMask radialTree index
  Bool.rec true
    (Bool.rec
      (Nat.beq
        (Nat.add (Nat.mul epsilonDenominator value)
          (Nat.mul (Nat.mul epsilonDenominator q)
            (treeAt radialCs radialPmask radialWidth radialMask radialTree
              (Nat.add (Nat.mul (Nat.add q 1) radialDimension) (Nat.sub e 1)))))
        (Nat.mul (Nat.add epsilonDenominator 1)
          (treeAt radialCs radialPmask radialWidth radialMask radialTree
            (Nat.add (Nat.mul q radialDimension) (Nat.sub e 1)))))
      (Nat.beq value (rhsRadialBoundary dimension epsilonDenominator q))
      (Nat.beq e 0))
    (Bool.and' (Nat.ble (Nat.sub dimension 1) q)
      (Nat.ble (Nat.add q e) (Nat.add (Nat.mul 2 dimension) 1)))

/-- Check a consecutive range of stored radial-factor recurrence entries. -/
noncomputable def rhsRadialCheck
    (dimension epsilonDenominator radialDimension radialCs radialPmask radialWidth radialMask
      lower upper : ℕ) (radialTree : Lean.RArray ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis index ↦
      Bool.rec false (inductionHypothesis index.succ)
        (rhsRadialEntryCheck dimension epsilonDenominator radialDimension radialCs radialPmask
          radialWidth radialMask index radialTree))
    (Nat.sub upper lower) lower

/-- Low predecessor-moment lane of one unordered signature pair. -/
noncomputable def rhsMomentPred
    (pairCs pairPmask pairWidth pairMask outMask : ℕ)
    (pairTree : Lean.RArray ℕ) (left right : ℕ) : ℕ :=
  Nat.land
    (treeAt pairCs pairPmask pairWidth pairMask pairTree (triIdx left right)) outMask

/-- Direct signed predecessor-moment transform of one RHS group at one target signature. -/
noncomputable def rhsTransformValue
    (featureEnc groupEnc weightCs weightPmask weightWidth weightMask pairCs pairPmask pairWidth
      pairMask outMask : ℕ)
    (weightTree pairTree : Lean.RArray ℕ) (group target : ℕ) : ℕ :=
  let groupField := groupField groupEnc group
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
    (fun _ positive negative ↦ signedEncode positive negative)
    (fun _ inductionHypothesis cursor positive negative ↦
      let featureField := rhsFeatureField featureEnc cursor
      let weight := treeAt weightCs weightPmask weightWidth weightMask weightTree cursor
      let term := Nat.mul (signedMagnitude weight)
        (rhsMomentPred pairCs pairPmask pairWidth pairMask outMask pairTree target
          (rhsFeatureSignature featureField))
      Bool.rec
        (inductionHypothesis cursor.succ positive (Nat.add negative term))
        (inductionHypothesis cursor.succ (Nat.add positive term) negative)
        (Nat.beq (signedSign weight) 0))
    (groupSize groupField) (groupStart groupField) 0 0

/-- Check a consecutive range of stored sparse RHS transform entries. -/
noncomputable def rhsTransformCheck
    (transformCs transformPmask transformWidth transformMask featureEnc groupEnc keyEnc weightCs
      weightPmask weightWidth weightMask pairCs pairPmask pairWidth pairMask outMask : ℕ)
    (transformTree weightTree pairTree : Lean.RArray ℕ) (lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis entry ↦
      let key := keyField keyEnc entry
      Bool.rec false (inductionHypothesis entry.succ)
        (Nat.beq (treeAt transformCs transformPmask transformWidth transformMask
          transformTree entry)
          (rhsTransformValue featureEnc groupEnc weightCs weightPmask weightWidth weightMask pairCs
            pairPmask pairWidth pairMask outMask weightTree pairTree (keyGroup key)
            (keyTarget key))))
    (Nat.sub upper lower) lower

/-- Stored signed RHS transform through a one-based location table. -/
noncomputable def rhsTransformAt
    (signatureCount locationCs locationPmask transformCs transformPmask transformWidth
      transformMask : ℕ) (locationTree transformTree : Lean.RArray ℕ)
    (group target : ℕ) : ℕ :=
  let location := treeAt locationCs locationPmask 16 65535 locationTree
    (Nat.add (Nat.mul group signatureCount) target)
  treeAt transformCs transformPmask transformWidth transformMask transformTree
    (Nat.sub location 1)

/-- Sparse contraction between two RHS degree groups. -/
noncomputable def rhsContractionValue
    (signatureCount featureEnc groupEnc locationCs locationPmask transformCs transformPmask
      transformWidth transformMask weightCs weightPmask weightWidth weightMask : ℕ)
    (locationTree transformTree weightTree : Lean.RArray ℕ) (left right : ℕ) : ℕ :=
  let leftField := groupField groupEnc left
  let rightField := groupField groupEnc right
  let useLeft := Nat.ble (groupSize leftField) (groupSize rightField)
  let sourceField := Bool.rec rightField leftField useLeft
  let transformGroup := Bool.rec left right useLeft
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
    (fun _ positive negative ↦ signedEncode positive negative)
    (fun _ inductionHypothesis cursor positive negative ↦
      let featureField := rhsFeatureField featureEnc cursor
      let weight := treeAt weightCs weightPmask weightWidth weightMask weightTree cursor
      let transform := rhsTransformAt signatureCount locationCs locationPmask transformCs
        transformPmask transformWidth transformMask locationTree transformTree transformGroup
        (rhsFeatureSignature featureField)
      let term := Nat.mul (signedMagnitude weight) (signedMagnitude transform)
      Bool.rec
        (inductionHypothesis cursor.succ positive (Nat.add negative term))
        (inductionHypothesis cursor.succ (Nat.add positive term) negative)
        (Nat.beq (signedSign weight) (signedSign transform)))
    (groupSize sourceField) (groupStart sourceField) 0 0

/-- One signed upper-triangular RHS group row. -/
noncomputable def rhsRowValue
    (dimension groupCount signatureCount radialDimension featureEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask weightCs weightPmask
      weightWidth weightMask radialCs radialPmask radialWidth radialMask : ℕ)
    (locationTree transformTree weightTree radialTree : Lean.RArray ℕ) (left : ℕ) : ℕ :=
  let leftField := groupField groupEnc left
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ)
    (fun _ positive negative ↦ signedEncode positive negative)
    (fun _ inductionHypothesis right positive negative ↦
      let rightField := groupField groupEnc right
      let contraction := rhsContractionValue signatureCount featureEnc groupEnc locationCs
        locationPmask transformCs transformPmask transformWidth transformMask weightCs weightPmask
        weightWidth weightMask locationTree transformTree weightTree left right
      let q := Nat.add (Nat.add (Nat.sub dimension 1) (groupLowDegree leftField))
        (groupLowDegree rightField)
      let e := Nat.add (groupHighDegree leftField) (groupHighDegree rightField)
      let radial := treeAt radialCs radialPmask radialWidth radialMask radialTree
        (Nat.add (Nat.mul q radialDimension) e)
      let factor := Bool.rec radial (Nat.mul 2 radial) (Nat.blt left right)
      let term := Nat.mul factor (signedMagnitude contraction)
      Bool.rec
        (inductionHypothesis right.succ positive (Nat.add negative term))
        (inductionHypothesis right.succ (Nat.add positive term) negative)
        (Nat.beq (signedSign contraction) 0))
    (Nat.sub groupCount left) left 0 0

/-- Check a consecutive range of final sparse RHS rows. -/
noncomputable def rhsRowCheck
    (dimension groupCount signatureCount radialDimension featureEnc groupEnc locationCs
      locationPmask transformCs transformPmask transformWidth transformMask rowCs rowPmask rowWidth
      rowMask weightCs weightPmask weightWidth weightMask radialCs radialPmask radialWidth
      radialMask : ℕ)
    (locationTree transformTree rowTree weightTree radialTree : Lean.RArray ℕ)
    (lower upper : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis left ↦
      Bool.rec false (inductionHypothesis left.succ)
        ((Nat.beq (treeAt rowCs rowPmask rowWidth rowMask rowTree left)
            (rhsRowValue dimension groupCount signatureCount radialDimension featureEnc groupEnc
              locationCs locationPmask transformCs transformPmask transformWidth transformMask
              weightCs weightPmask weightWidth weightMask radialCs radialPmask radialWidth
              radialMask locationTree transformTree weightTree radialTree left))
          && (rhsSupportRowCheck groupCount signatureCount featureEnc groupEnc locationCs locationPmask
            locationTree left)))
    (Nat.sub upper lower) lower

end cert246Data
end

/- PrimeGapsCert.Gap246.Kernel.MomentBound -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # First-order predecessor-moment bounds

This module is deliberately separate from the shared moment kernel.  Only the final
certificate imports it, so changing the bound check does not invalidate the ladder,
LHS, or RHS numerical modules.
-/


namespace cert246Data

/-- The two requested moments reconstructed from independently packed nilpotent levels. -/
noncomputable def nilMomentPairLevels (outWidth dimension maxLevel sigEnc : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (s t : ℕ) : ℕ :=
  let count := Nat.add (sigCount (sigField sigEnc s)) (sigCount (sigField sigEnc t))
  let levels := Nat.succ (Nat.min count maxLevel)
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
    (fun _ accumulator ↦ accumulator)
    (fun _ inductionHypothesis level accumulator ↦
      inductionHypothesis (Nat.succ level)
        (Bool.rec accumulator
          (Nat.add accumulator (Nat.mul
            (nilLevelAt shifts pmasks widths masks trees level (triIdx s t))
            (Nat.add (Nat.choose (Nat.sub dimension 1) level)
              (Nat.shiftLeft (Nat.choose dimension level) outWidth))))
          (Nat.ble count (Nat.mul 2 level))))
    levels 0 0

/-- The two requested moments packed into `outW`-bit lanes, reconstructed from the
nilpotent powers by the binomial theorem. -/
noncomputable def nilMomentPair (tri cs pmask w mask outW dimension maxLevel sigEnc : ℕ)
    (tree : Lean.RArray ℕ) (s t : ℕ) : ℕ :=
  let count := Nat.add (sigCount (sigField sigEnc s)) (sigCount (sigField sigEnc t))
  let levels := Nat.succ (Nat.min count maxLevel)
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
    (fun _ acc ↦ acc)
    (fun _ ih level acc ↦
      ih (Nat.succ level)
        (Bool.rec acc
          (let value := treeAt cs pmask w mask tree
              (Nat.add (Nat.mul level tri) (triIdx s t))
            let coefficient := Nat.add (Nat.choose (Nat.sub dimension 1) level)
              (Nat.shiftLeft (Nat.choose dimension level) outW)
            Nat.add acc (Nat.mul value coefficient))
          (Nat.ble count (Nat.mul 2 level))))
    levels 0 0

/-- Check a row range of the packed final dimension and predecessor-dimension table. -/
noncomputable def nilResultCheck (tri cs pmask w mask outW pairCs pairPm pairW pairMask
    dimension maxLevel sigEnc : ℕ) (tree resultTree : Lean.RArray ℕ)
    (tLo tHi idx0 : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ ↦ true)
    (fun _ ihT t idx cur ↦
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool)
        (fun _ idx' cur' ↦ ihT (Nat.succ t) idx' cur')
        (fun _ ihS s idx' cur' ↦
          Bool.rec false
            (ihS (Nat.succ s) (Nat.succ idx')
              (Bool.rec
                (Nat.shiftRight cur' pairW)
                (resultTree.get (Nat.shiftRight (Nat.succ idx') pairCs))
                (Nat.beq (Nat.land idx' pairPm) pairPm)))
            (Nat.beq (Nat.land cur' pairMask)
              (nilMomentPair tri cs pmask w mask outW dimension maxLevel sigEnc tree s t)))
        (Nat.succ t) 0 idx cur)
    (Nat.sub tHi tLo) tLo idx0
    (Nat.shiftRight (resultTree.get (Nat.shiftRight idx0 pairCs))
      (Nat.mul pairW (Nat.land idx0 pairPm)))

/-- One requested moment reconstructed from independently packed nilpotent levels. -/
noncomputable def nilMomentValueLevels (dimension maxLevel sigEnc : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (s t : ℕ) : ℕ :=
  let count := Nat.add (sigCount (sigField sigEnc s)) (sigCount (sigField sigEnc t))
  let levels := Nat.succ (Nat.min count maxLevel)
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
    (fun _ accumulator ↦ accumulator)
    (fun _ inductionHypothesis level accumulator ↦
      inductionHypothesis (Nat.succ level)
        (Bool.rec accumulator
          (Nat.add accumulator (Nat.mul
            (nilLevelAt shifts pmasks widths masks trees level (triIdx s t))
            (Nat.choose dimension level)))
          (Nat.ble count (Nat.mul 2 level))))
    levels 0 0

/-- The binomial coefficient `Nat.choose dimension level`, folded from the multiplicative
recurrence with `Nat.rec` over `Nat.mul`, `Nat.sub` and `Nat.div`.  The bridge to
`Nat.choose` is `binomial_eq_choose`. -/
noncomputable def binomial (dimension level : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 1
    (fun cursor value ↦ Nat.div (Nat.mul value (Nat.sub dimension cursor)) (Nat.succ cursor))
    level

/-- Check the packed coefficient table `coeffT`: for every level up to `maxLevel`, the
128-bit field of that level holds `binomial (dimension - 1) level` in its low 64 bits and
`binomial dimension level` in its high 64 bits. -/
noncomputable def coeffCheck (dimension maxLevel coeffT : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ true)
    (fun _ inductionHypothesis level ↦
      let field := Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
        340282366920938463463374607431768211455
      Bool.rec false (inductionHypothesis (Nat.succ level))
        ((Nat.beq (Nat.land field 18446744073709551615)
            (binomial (Nat.sub dimension 1) level))
          && (Nat.beq (Nat.shiftRight field 64) (binomial dimension level))))
    (Nat.succ maxLevel) 0

/-- Reconstruct the packed pair and predecessor component from independently packed levels,
reading each level's two binomial coefficients from the packed table `coeffT`. -/
noncomputable def nilMomentPairPredLevels
    (outWidth coeffT maxLevel sigEnc : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (s t : ℕ) : ℕ × ℕ :=
  let count := Nat.add (sigCount (sigField sigEnc s)) (sigCount (sigField sigEnc t))
  let levels := Nat.succ (Bool.rec maxLevel count (Nat.ble count maxLevel))
  Nat.rec (motive := fun _ ↦ ℕ → ℕ × ℕ → ℕ × ℕ)
    (fun _ state ↦ state)
    (fun _ inductionHypothesis level state ↦
      let value := nilLevelAt shifts pmasks widths masks trees level (triIdx s t)
      let field := Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
        340282366920938463463374607431768211455
      let predecessorCoefficient := Nat.land field 18446744073709551615
      let packedCoefficient := Nat.add predecessorCoefficient
        (Nat.shiftLeft (Nat.shiftRight field 64) outWidth)
      inductionHypothesis (Nat.succ level)
        (Bool.rec state
          (Nat.add state.1 (Nat.mul value packedCoefficient),
            Nat.add state.2 (Nat.mul value predecessorCoefficient))
          (Nat.ble count (Nat.mul 2 level))))
    levels 0 (0, 0)

/-- Check final rows and the predecessor bound from independently packed levels. -/
noncomputable def nilResultBoundLevelsCheck
    (outWidth pairCs pairPmask pairWidth pairMask coeffT maxLevel sigEnc : ℕ)
    (shifts pmasks widths masks : Lean.RArray ℕ)
    (trees : Lean.RArray (Lean.RArray ℕ)) (resultTree : Lean.RArray ℕ)
    (tLo tHi idx0 : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ ↦ true)
    (fun _ inductionHypothesis t idx current ↦
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → Bool)
        (fun _ index' current' ↦ inductionHypothesis (Nat.succ t) index' current')
        (fun _ rowHypothesis s index' current' ↦
          let reconstructed := nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
            shifts pmasks widths masks trees s t
          let checked := Bool.and' (Nat.beq (Nat.land current' pairMask) reconstructed.1)
            (Nat.blt reconstructed.2 (Nat.shiftLeft 1 outWidth))
          Bool.rec false
            (rowHypothesis (Nat.succ s) (Nat.succ index')
              (Bool.rec
                (Nat.shiftRight current' pairWidth)
                (resultTree.get (Nat.shiftRight (Nat.succ index') pairCs))
                (Nat.beq (Nat.land index' pairPmask) pairPmask)))
            checked)
        (Nat.succ t) 0 idx current)
    (Nat.sub tHi tLo) tLo idx0
    (Nat.shiftRight (resultTree.get (Nat.shiftRight idx0 pairCs))
      (Nat.mul pairWidth (Nat.land idx0 pairPmask)))

end cert246Data

end

/- PrimeGapsCert.Gap246.Kernel.RHSFormula -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/





/-! # Mathematical radial formula for the packed RHS soundness proof -/


open scoped Nat

namespace cert246Data

/-- Direct cleared radial factor with all mathematical parameters explicit. -/
noncomputable def rhsRadialFormula (dimension epsilonDenominator q e : ℕ) : ℕ :=
  epsilonDenominator ^ (2 * dimension + 1 - (q + e)) *
    (epsilonDenominator - 1) ^ q *
      ∑ m ∈ Finset.range (e + 1),
        e.choose m * 2 ^ (e - m) * (epsilonDenominator - 1) ^ m * m ! *
          Nat.descFactorial (2 * dimension + 1) (2 * dimension + 1 - (m + q))

end cert246Data
end


