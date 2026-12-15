-- Prove2me | Definitions.hex_d3.hex_28.Def_NCTBatch196
-- name    : NCTBatch196
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:43:47.106423+00:00
-- url     : https://prove2.me/theorems/d328d05d-4dc2-5c4d-b93b-812b2f1ecc77
-- title:
--   A padded strategy for the seeded test
-- statement:
--   The measurement family of the original strategy extends to the questions of the padded test. The construction identifies the outcomes corresponding to each original question.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/PaddedStrategy.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.LineRepresentative, MIPRE.Background.QLD.BinaryBlocks, MIPRE.Background.QLD.SeededLinePrograms, MIPRE.Background.QLD.PauliStagePrograms, MIPRE.Background.QLD.TypeEncoding.

import Definitions.hex_dc.hex_30.Def_NCTBatch191
import Definitions.hex_a6.hex_09.Def_NCTBatch045
import Definitions.hex_ed.hex_dc.Def_NCTBatch105
import Definitions.hex_10.hex_86.Def_NCTBatch093
import Definitions.hex_fc.hex_da.Def_NCTBatch121
import Definitions.hex_c5.hex_38.Def_NCTBatch195
import Definitions.hex_7c.hex_69.Def_NCTBatch111
import Definitions.hex_82.hex_47.Def_NCTBatch100

/- MIPRE.Background.QLD.LineRepresentative -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The executable representative is the Pauli sampler's canonical point

This bridge identifies the uniform Shoup program with the actual `canonLin`
used by both axis and diagonal question maps, including the zero direction.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL
open Introspection.LineProgram SAT

theorem representative_eq_canonLin {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (u v : Fin n → F) : representative u v = CL.canonLin (Submodule.span F {v}) u := by
  by_cases hv : ∃ j, v j ≠ 0
  · rw [representative_nonzero u v hv, LIDT.Adapter.rep_eq hv]
  · have hz : v = 0 := by
      funext j
      exact not_not.mp fun h => hv ⟨j, h⟩
    subst v
    simp only [representative, smul_zero, sub_zero]
    have h := CL.sub_canonLin_mem (Submodule.span F {(0 : Fin n → F)}) u
    have he : u - CL.canonLin (Submodule.span F {(0 : Fin n → F)}) u = 0 := by
      simpa using h
    exact sub_eq_zero.mp he

/-- The actual total polynomial-time program computes the canonical base point
used in the seeded axis and diagonal Pauli questions. -/
theorem lineRepresentativeProg_canonLin (k : ℕ) (hk : 1 ≤ k) {n : ℕ}
    (u v : Fin n → (shoupBinField k hk).carrier) :
    lineRepresentativeProg (Cost.unary k, (shoupBinField k hk).vecBits u,
      (shoupBinField k hk).vecBits v) =
      (shoupBinField k hk).vecBits (CL.canonLin
        (Submodule.span (shoupBinField k hk).carrier {v}) u) := by
  rw [lineRepresentativeProg_correct, representative_eq_canonLin]

end MIPRE.QLD.PauliCL
end

end

/- MIPRE.Background.QLD.BinaryBlocks -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The sampler's actual numbered binary field blocks

The fixed block programs convert exactly between the numbered binary vector
used by `binaryPresentation` and canonical Shoup field rows in the fixed order
`uX`, `uZ`, seed, direction, `rX`, `rZ`. The field basis is the effective
self-dual normal basis, not the computational polynomial basis.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL
open Cost SAT LowDegree.BinaryLinear Introspection.BinaryBlock
set_option linter.unusedSectionVars false

/-- Canonical field rows in the explicit ambient coordinate order. -/
def numberedRows {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier) : List BitStr :=
  List.ofFn (fun i => E.toBits (x ((coordNumbering m).symm i)))

theorem numberedRows_length {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier) :
    (numberedRows E x).length = 3 * m + 3 := List.length_ofFn

theorem numberedRows_getD {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier)
    (c : Coord m) :
    (numberedRows E x).getD (coordNumbering m c).val [] = E.toBits (x c) := by
  simp only [numberedRows, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    (coordNumbering m c).isLt, dite_true, Option.getD_some, Fin.eta,
    Equiv.symm_apply_apply]

theorem numberedRows_eq_vecBits {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier) :
    numberedRows E x = E.vecBits (fun i => x ((coordNumbering m).symm i)) := by
  simp only [numberedRows, BinField.vecBits, List.map_ofFn, Function.comp_def]

/-- Exact list order for an arbitrary binary basis: coordinate-major, followed
by the basis bits of that coordinate. -/
theorem binaryVectorEquiv_bits {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {m k : ℕ} [NeZero m]
    (b : Module.Basis (Fin k) (ZMod 2) F) (x : Coord m → F) :
    CL.toBits (binaryVectorEquiv b x) =
      (List.ofFn (fun i : Fin (3 * m + 3) =>
        vectorBits (b.equivFun (x ((coordNumbering m).symm i))))).flatten := by
  unfold CL.toBits vectorBits
  rw [CL.ofFn_eq_flatten_blocks]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he := binaryVectorEquiv_apply b x ((coordNumbering m).symm i) j
  simp only [binaryCoordEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.apply_symm_apply, Equiv.refl_apply] at he
  rw [he]
  rfl

/-- The executable encoder produces the exact numbered CL bit vector. -/
theorem encodeBlocksProg_numberedRows (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {m : ℕ} [NeZero m] (x : Coord m → (shoupBinField k hk).carrier) :
    encodeBlocksProg (unary k, numberedRows (shoupBinField k hk) x) =
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x) := by
  rw [numberedRows_eq_vecBits, encodeBlocksProg_correct k hk hodd, binaryVectorEquiv_bits]

/-- The executable decoder returns the exact canonical field row at each
numbered coordinate of the self-dual downsized vector. -/
theorem decodeBlocksProg_binaryVector (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {m : ℕ} [NeZero m] (x : Coord m → (shoupBinField k hk).carrier) :
    decodeBlocksProg (unary (3 * m + 3), unary k,
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x)) =
      numberedRows (shoupBinField k hk) x := by
  rw [binaryVectorEquiv_bits, decodeBlocksProg_correct k hk hodd, numberedRows_eq_vecBits]

/-- A full-length raw CL bit string is interpreted by the actual inverse
binary coordinate map; no assumption that its bits are polynomial coordinates
is made. -/
theorem decodeBlocksProg_ofBits (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {m : ℕ} [NeZero m] (z : BitStr) (hz : z.length = (3 * m + 3) * k) :
    decodeBlocksProg (unary (3 * m + 3), unary k, z) =
      numberedRows (shoupBinField k hk)
        ((binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd)).symm
          (CL.ofBits ((3 * m + 3) * k) z)) := by
  have he := decodeBlocksProg_binaryVector k hk hodd
    ((binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd)).symm
      (CL.ofBits ((3 * m + 3) * k) z))
  simpa only [LinearEquiv.apply_symm_apply, CL.toBits_ofBits hz] using he

end MIPRE.QLD.PauliCL
end

end

/- MIPRE.Background.QLD.SeededLinePrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Correctness of the executable seeded Pauli line stages

The fixed axis and diagonal programs compute the precise canonical maps in the
explicit-selector CL presentation. The legacy forms also identify their output
with the original QLD line maps after the proved seed permutation.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL
open Introspection.SeedProgram Introspection.SeededLineProgram SAT

theorem axisRepresentativeProg_canonLin (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (s : (shoupBinField k hk).carrier)
    (u : Fin (2 ^ j) → (shoupBinField k hk).carrier) :
    axisRepresentativeProg ((Cost.unary k, Cost.unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits u) =
      (shoupBinField k hk).vecBits (CL.canonLin (Submodule.span
        (shoupBinField k hk).carrier {Pi.single (selector (shoupBinField k hk) j hj s) 1}) u) := by
  rw [axisRepresentativeProg_correct k hk j hj s u, LIDT.Adapter.rep_single]
  apply congrArg (shoupBinField k hk).vecBits
  funext i
  by_cases hi : i = selector (shoupBinField k hk) j hj s
  · simp [hi]
  · simp [hi]

theorem diagonalRepresentativeProg_canonLin (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (s : (shoupBinField k hk).carrier)
    (u v : Fin (2 ^ j) → (shoupBinField k hk).carrier) :
    let v' := fun i => if i < selector (shoupBinField k hk) j hj s then 0 else v i
    diagonalRepresentativeProg ((Cost.unary k, Cost.unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits u, (shoupBinField k hk).vecBits v) =
      ((shoupBinField k hk).vecBits
          (CL.canonLin (Submodule.span (shoupBinField k hk).carrier {v'}) u),
        (shoupBinField k hk).vecBits v') := by
  rw [diagonalRepresentativeProg_correct k hk j hj s u v, representative_eq_canonLin]

/-- The seed change is the same permutation used to prove the exact existing
QLD sampled law, so the executable axis stage computes its actual line map. -/
theorem axisRepresentativeProg_legacy (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (s : (shoupBinField k hk).carrier)
    (u : Fin (2 ^ j) → (shoupBinField k hk).carrier) :
    axisRepresentativeProg ((Cost.unary k, Cost.unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits u) =
      (shoupBinField k hk).vecBits (LIDT.CL.rep
        (Pi.single (LIDT.CL.chi (ExplicitSeed.dyadic_divides (shoupBinField k hk) j hj)
          (ExplicitSeed.seedPermutation (shoupBinField k hk) s)) 1) u) := by
  rw [ExplicitSeed.chi_seedPermutation (shoupBinField k hk) j hj _ s]
  exact axisRepresentativeProg_canonLin k hk j hj s u

/-- This includes the all-zero selected direction: the point then remains
unchanged, exactly as in the existing QLD diagonal sampler. -/
theorem diagonalRepresentativeProg_legacy (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (s : (shoupBinField k hk).carrier)
    (u v : Fin (2 ^ j) → (shoupBinField k hk).carrier) :
    let i := LIDT.CL.chi (ExplicitSeed.dyadic_divides (shoupBinField k hk) j hj)
      (ExplicitSeed.seedPermutation (shoupBinField k hk) s)
    let v' := LIDT.CL.zeroBelow i v
    diagonalRepresentativeProg ((Cost.unary k, Cost.unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits u, (shoupBinField k hk).vecBits v) =
      ((shoupBinField k hk).vecBits (LIDT.CL.rep v' u), (shoupBinField k hk).vecBits v') := by
  dsimp only
  rw [ExplicitSeed.chi_seedPermutation (shoupBinField k hk) j hj _ s]
  rw [diagonalRepresentativeProg_canonLin k hk j hj s u v]
  rfl

end MIPRE.QLD.PauliCL
end

end

/- MIPRE.Background.QLD.PauliStagePrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Correctness of every executable Pauli stage

These identities cover all twenty-six types and arbitrary prefix vectors.
The executable diagonal stage consumes the prefix direction itself, as
required by `mapOfPrefix`, rather than applying the selector a second time.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL
open Cost SAT Introspection.PauliStageProgram Introspection.SeedProgram
open Introspection.SeededLineProgram Introspection.LineProgram

def programTag : Ty → Tag
  | .point W => (0, W == .Z)
  | .aline W => (1, W == .Z)
  | .dline W => (2, W == .Z)
  | .pauli W => (3, W == .Z)
  | _ => (4, false)

def fieldEncoding {k m : ℕ} (E : BinField k) (x : Coord m → E.carrier) : Fields :=
  (E.vecBits (fun i => x (.point .X i)), E.vecBits (fun i => x (.point .Z i)),
    E.toBits (x .seed), E.vecBits (fun i => x (.direction i)),
    E.toBits (x (.scalar .X)), E.toBits (x (.scalar .Z)))

def stageInput (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (T : Ty)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) : Input :=
  ((unary k, unary j, unary (2 ^ j)), programTag T,
    fieldEncoding (shoupBinField k hk) u, fieldEncoding (shoupBinField k hk) x)

theorem stageOne_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (T : Ty)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    stageOne (stageInput k hk j T u x) =
      fieldEncoding (shoupBinField k hk) (seedMap T x) := by
  cases T <;> (try cases ‹Bas›) <;>
    simp only [fieldEncoding, seedMap, CL.RegLinear.id_apply, CL.RegLinear.zero_apply]
  all_goals
    simp [stageOne, pack, isKind, kind, zeroPoint, zeroField, dimension, fieldWidth,
      seed, vector, stageInput, programTag, fieldEncoding, shoupZeroProg_correct k hk,
      CL.proj_apply, seedSet, BinField.vecBits, Function.comp_def]

theorem stageTwo_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) (T : Ty)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    stageTwo (stageInput k hk j T u x) =
      fieldEncoding (shoupBinField k hk)
        (ExplicitSeed.secondMap (selector (shoupBinField k hk) j hj) T (u .seed) x) := by
  cases T <;> (try cases ‹Bas›) <;>
    simp only [fieldEncoding, ExplicitSeed.secondMap, directionMap_apply, CL.RegLinear.zero_apply]
  all_goals
    simp [stageTwo, pack, isKind, kind, zeroPoint, zeroField, dimension, fieldWidth,
      seed, vector, prefixData, direction, selectorWidth, stageInput, programTag,
      fieldEncoding, shoupZeroProg_correct k hk, selectedDirectionProg_correct k hk j hj]
  all_goals simp [BinField.vecBits]

theorem stageThree_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) (T : Ty)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    stageThree (stageInput k hk j T u x) =
      fieldEncoding (shoupBinField k hk)
        (ExplicitSeed.finalMap (selector (shoupBinField k hk) j hj) T
          (u .seed) (fun i => u (.direction i)) x) := by
  cases T <;> (try cases ‹Bas›) <;>
    simp only [fieldEncoding, ExplicitSeed.finalMap, pointMap_apply,
      CL.RegLinear.id_apply, CL.RegLinear.zero_apply]
  all_goals
    simp [stageThree, pointFields, fullFields, zeros, pack, isKind, kind, zeroPoint,
      zeroField, dimension, fieldWidth, seed, vector, prefixData, direction, selectorWidth,
      basis, finalPoint, selectedPoint, pointX, pointZ, scalarX, scalarZ,
      stageInput, programTag, fieldEncoding, shoupZeroProg_correct k hk,
      axisRepresentativeProg_canonLin k hk j hj, lineRepresentativeProg_correct k hk,
      representative_eq_canonLin]
  all_goals simp [finalSet, seedSet, directionSet, BinField.vecBits,
    Function.comp_def]

section StageMaps
variable {F : Type*} [Field F] {m : ℕ}

theorem presentation_mapOfPrefix_one (χ : F → Fin m) (T : Ty) (u x : Coord m → F) :
    (ExplicitSeed.presentation χ T).mapOfPrefix 0 u x = seedMap T x := rfl

theorem presentation_mapOfPrefix_two (χ : F → Fin m) (T : Ty) (u x : Coord m → F) :
    (ExplicitSeed.presentation χ T).mapOfPrefix 1 u x =
      ExplicitSeed.secondMap χ T (u .seed) x := by
  change ExplicitSeed.secondMap χ T (CL.proj (seedSet m) u .seed) x = _
  have hs : CL.proj (seedSet m) u .seed = u .seed := by simp [CL.proj_apply, seedSet]
  rw [hs]

theorem presentation_mapOfPrefix_three (χ : F → Fin m) (T : Ty) (u x : Coord m → F) :
    (ExplicitSeed.presentation χ T).mapOfPrefix 2 u x =
      ExplicitSeed.finalMap χ T (u .seed) (fun i => u (.direction i)) x := by
  change ExplicitSeed.finalMap χ T (CL.proj (seedSet m) u .seed)
    (fun i => CL.proj (directionSet m) (CL.proj (seedSet m)ᶜ u) (.direction i)) x = _
  have hs : CL.proj (seedSet m) u .seed = u .seed := by simp [CL.proj_apply, seedSet]
  have hd : (fun i => CL.proj (directionSet m) (CL.proj (seedSet m)ᶜ u) (.direction i)) =
      (fun i => u (.direction i)) := by
    funext i
    simp [CL.proj_apply, seedSet, directionSet]
  rw [hs, hd]
end StageMaps

/-- The linear-query compiler is correct on every prefix, including prefixes
that are not attained by the preceding stages. -/
theorem linear_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) (T : Ty)
    (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    linear (r, stageInput k hk j T u x) =
      fieldEncoding (shoupBinField k hk)
        ((ExplicitSeed.presentation (selector (shoupBinField k hk) j hj) T).mapOfPrefix
          (r - 1) u x) := by
  interval_cases r
  · rw [linear_one, show 1 - 1 = 0 by rfl, presentation_mapOfPrefix_one]
    exact stageOne_correct k hk j T u x
  · rw [linear_two, show 2 - 1 = 1 by rfl, presentation_mapOfPrefix_two]
    exact stageTwo_correct k hk j hj T u x
  · rw [linear_three, show 3 - 1 = 2 by rfl, presentation_mapOfPrefix_three]
    exact stageThree_correct k hk j hj T u x

theorem zeros_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (T : Ty)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    zeros (stageInput k hk j T u x) = fieldEncoding (m := 2 ^ j) (shoupBinField k hk) 0 := by
  simp [zeros, pack, zeroPoint, zeroField, dimension, fieldWidth, stageInput,
    fieldEncoding, shoupZeroProg_correct k hk, BinField.vecBits]

theorem withPrefix_fieldEncoding (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (T : Ty)
    (u v x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    withPrefix (stageInput k hk j T u x, fieldEncoding (shoupBinField k hk) v) =
      stageInput k hk j T v x := rfl

section MarginalAssembly
variable {k m : ℕ} (E : BinField k) (χ : E.carrier → Fin m) (T : Ty)
  (x : Coord m → E.carrier)

theorem presentation_truncate_one :
    ((ExplicitSeed.presentation χ T).truncate 1).eval x = seedMap T x := by
  simp [ExplicitSeed.presentation, CL.CLFun.truncate, CL.CLFun.eval]

/-- The first two registers are assembled in their actual ambient positions. -/
theorem assemble_firstTwo :
    assemble (fieldEncoding E (seedMap T x),
      fieldEncoding E (ExplicitSeed.secondMap χ T (seedMap T x .seed) x),
      fieldEncoding (m := m) E 0) =
      fieldEncoding E (((ExplicitSeed.presentation χ T).truncate 2).eval x) := by
  cases T <;> (try cases ‹Bas›) <;>
    simp only [ExplicitSeed.presentation, CL.CLFun.truncate, CL.CLFun.eval,
      fieldEncoding, seedMap, ExplicitSeed.secondMap, CL.RegLinear.zero_apply,
      CL.RegLinear.id_apply, directionMap_apply, Pi.add_apply, Pi.zero_apply]
  all_goals simp [assemble, pack, pointX, pointZ, seed, direction, scalarX, scalarZ,
    CL.proj_apply, seedSet, BinField.vecBits, Function.comp_def]

/-- The last stage uses both fields of the actual first-two-stage prefix. -/
theorem assemble_allThree :
    let p := ((ExplicitSeed.presentation χ T).truncate 2).eval x
    assemble (fieldEncoding E p, fieldEncoding E p,
      fieldEncoding E (ExplicitSeed.finalMap χ T (p .seed) (fun i => p (.direction i)) x)) =
      fieldEncoding E ((ExplicitSeed.presentation χ T).eval x) := by
  dsimp only
  cases T <;> (try cases ‹Bas›) <;>
    simp only [ExplicitSeed.presentation, CL.CLFun.truncate, CL.CLFun.eval,
      fieldEncoding, seedMap, ExplicitSeed.secondMap, ExplicitSeed.finalMap,
      CL.RegLinear.zero_apply, CL.RegLinear.id_apply, directionMap_apply, pointMap_apply,
      Pi.add_apply, Pi.zero_apply]
  all_goals simp [assemble, pack, pointX, pointZ, seed, direction, scalarX, scalarZ,
    CL.proj_apply, seedSet, directionSet, finalSet, BinField.vecBits, Function.comp_def]
end MarginalAssembly

theorem firstTwo_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) (T : Ty)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    firstTwo (stageInput k hk j T u x) =
      fieldEncoding (shoupBinField k hk)
        (((ExplicitSeed.presentation (selector (shoupBinField k hk) j hj) T).truncate 2).eval x) := by
  change assemble (stageOne (stageInput k hk j T u x),
    stageTwo (withPrefix (stageInput k hk j T u x, stageOne (stageInput k hk j T u x))),
    zeros (stageInput k hk j T u x)) = _
  rw [stageOne_correct, withPrefix_fieldEncoding, stageTwo_correct k hk j hj,
    zeros_correct]
  exact assemble_firstTwo _ _ _ _

theorem allThree_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) (T : Ty)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    allThree (stageInput k hk j T u x) =
      fieldEncoding (shoupBinField k hk)
        ((ExplicitSeed.presentation (selector (shoupBinField k hk) j hj) T).eval x) := by
  change assemble (firstTwo (stageInput k hk j T u x), firstTwo (stageInput k hk j T u x),
    stageThree (withPrefix (stageInput k hk j T u x, firstTwo (stageInput k hk j T u x)))) = _
  rw [firstTwo_correct k hk j hj, withPrefix_fieldEncoding, stageThree_correct k hk j hj]
  exact assemble_allThree _ _ _ _

/-- Every legal marginal query is computed by the fixed executable router. -/
theorem marginal_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) (T : Ty)
    (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    marginal (r, stageInput k hk j T u x) =
      fieldEncoding (shoupBinField k hk)
        (((ExplicitSeed.presentation (selector (shoupBinField k hk) j hj) T).truncate r).eval x) := by
  interval_cases r
  · rw [marginal_one, presentation_truncate_one]
    exact stageOne_correct k hk j T u x
  · rw [marginal_two]
    exact firstTwo_correct k hk j hj T u x
  · rw [marginal_three, CL.CLFun.truncate_self]
    exact allThree_correct k hk j hj T u x

end MIPRE.QLD.PauliCL
end

end

/- MIPRE.Background.QLD.TypeEncoding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Faithful type labels and the finite Pauli branch decoder

Only the fixed set of twenty-six question types is tabulated. Field elements,
dimensions, seeds and answers are handled by uniform programs.
-/

noncomputable section
namespace MIPRE.QLD
open Cost Cost.PolyTimeFun CL.Detyping.Program

instance : SizedEncoding Ty where
  encode t := encode (Fintype.equivFin Ty t).val
  decode d := (decode d : Option ℕ).bind fun i =>
    if h : i < Fintype.card Ty then some ((Fintype.equivFin Ty).symm ⟨i, h⟩) else none
  decode_encode t := by simp [SizedEncoding.decode_encode]

namespace PauliCL

def typeTable : PolyTimeFun Data Data :=
  finiteTable (fun d => ((decode d : Option Ty).map
    (fun t => encode (programTag t))).getD .nil)
    ((Finset.univ.image (encode : Ty → Data)).toList)

theorem typeTable_encode (t : Ty) : typeTable (encode t) = encode (programTag t) := by
  rw [typeTable, finiteTable_apply_of_mem _ _ _ (by simp)]
  simp [SizedEncoding.decode_encode]

def typeTag : PolyTimeFun Data Introspection.PauliStageProgram.Tag :=
  ((readNat.comp treeHead).pair (rawTruthProg.comp treeTail)).comp typeTable

theorem typeTag_encode (t : Ty) : typeTag (encode t) = programTag t := by
  simp only [typeTag, comp_apply, pair_apply, typeTable_encode]
  rcases programTag t with ⟨a, b⟩
  simp only [encode_prod, treeHead_cons, treeTail_cons, readNat_encode,
    rawTruthProg_encode_bool]

end PauliCL
end MIPRE.QLD
end

end

/- MIPRE.Background.QLD.PauliBranchPrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Faithful finite routing of the Pauli decision rules

Only the fixed twenty-six types are tabulated. The route retains orientation,
basis and actual Magic Square indices. Equal-type consistency is selected only
for equal types, and every edge selects a substantive rule rather than the
off-graph default. Field computations remain uniform programs supplied by the
caller; this finite dispatcher never tabulates field elements or answers.
-/

noncomputable section
namespace MIPRE.QLD.PauliBranchProgram
open Cost Cost.PolyTimeFun SAT

/-- Rule number, orientation reversal, primary index, secondary index.
Rules zero through seven are consistency and the seven rules of `pairTest`;
eight is its unconditional off-graph fallback. -/
abbrev Route := ℕ × Bool × ℕ × ℕ

def basisIndex : Bas → ℕ
  | .X => 0
  | .Z => 1

def pairRoute : Ty → Ty → Route
  | .point W, .aline W' => if W = W' then (1, false, basisIndex W, 0) else (8, false, 0, 0)
  | .aline W', .point W => if W = W' then (1, true, basisIndex W, 0) else (8, false, 0, 0)
  | .point W, .dline W' => if W = W' then (2, false, basisIndex W, 0) else (8, false, 0, 0)
  | .dline W', .point W => if W = W' then (2, true, basisIndex W, 0) else (8, false, 0, 0)
  | .point W, .pauli W' => if W = W' then (3, false, basisIndex W, 0) else (8, false, 0, 0)
  | .pauli W', .point W => if W = W' then (3, true, basisIndex W, 0) else (8, false, 0, 0)
  | .pairB W, .pair => (4, false, basisIndex W, 0)
  | .pair, .pairB W => (4, true, basisIndex W, 0)
  | .point W, .pairB W' => if W = W' then (5, false, basisIndex W, 0) else (8, false, 0, 0)
  | .pairB W', .point W => if W = W' then (5, true, basisIndex W, 0) else (8, false, 0, 0)
  | .con i, .var j => (6, false, i.val, j.val)
  | .var j, .con i => (6, true, i.val, j.val)
  | .point W, .var j => (7, false, basisIndex W, j.val)
  | .var j, .point W => (7, true, basisIndex W, j.val)
  | _, _ => (8, false, 0, 0)

def route (T U : Ty) : Route :=
  if T = U then (0, false, 0, 0) else pairRoute T U

def routeProg : PolyTimeFun (Ty × Ty) Route :=
  finiteFunction (fun p => route p.1 p.2)

@[simp] theorem routeProg_apply (T U : Ty) : routeProg (T, U) = route T U := rfl

theorem consistency_iff (T U : Ty) : (route T U).1 = 0 ↔ T = U := by
  revert T U
  decide

theorem route_lt_nine (T U : Ty) : (route T U).1 < 9 := by
  revert T U
  decide

theorem route_con_var (i : Fin LCS.MagicSquare.layout.r)
    (j : Fin LCS.MagicSquare.layout.s) :
    route (.con i) (.var j) = (6, false, i.val, j.val) := by
  simp [route, pairRoute]

/-- The first eight supplied Boolean checks have the order of the route
numbers. The finite fallback is `true`, exactly as in `pairTest`. -/
def selectProg : PolyTimeFun (Route × List Bool) Bool :=
  (ArrayProg.getD true).comp ((fst.comp fst).pair snd)

theorem selectProg_apply (r : Route) (checks : List Bool) :
    selectProg (r, checks) = checks.getD r.1 true := rfl

/-- Put the distinguished point, half-pair or constraint on the left before
calling the corresponding uniform field/bit check. -/
def orientProg {α : Type*} [SizedEncoding α] : PolyTimeFun (Bool × α × α) (α × α) :=
  ite fst ((snd.comp snd).pair (fst.comp snd))
    ((fst.comp snd).pair (snd.comp snd))

theorem orientProg_apply {α : Type*} [SizedEncoding α] (swap : Bool) (a b : α) :
    orientProg (swap, a, b) = if swap then (b, a) else (a, b) := rfl

/-- Reject either malformed payload before using the selected Boolean rule. -/
def formatGuard : PolyTimeFun (Bool × Bool × Bool) Bool :=
  ite fst (ite (fst.comp snd) (snd.comp snd) (const false)) (const false)

theorem formatGuard_apply (ha hb result : Bool) :
    formatGuard (ha, hb, result) = (ha && hb && result) := by
  cases ha <;> cases hb <;> rfl

end MIPRE.QLD.PauliBranchProgram
end

end

/- MIPRE.Background.QLD.PaddedStrategy -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The padded strategy for the seeded low individual degree test

Stage 4 of the Pauli basis test's analysis (`lem:qld-global-setup`, `lem:qld-global-success`)
assembles the padded point and line measurements of `lem:qld-padded-points` and
`lem:qld-padded-lines` into a strategy for the seeded test `clGame` at parameters
`(q, 4m, d, 1)`, and shows that it succeeds with probability `1 - O(δ_combine + δ_Q + md/q)`.
This file defines the strategy and bounds its conditional failure at each of the seeded test's
question pairs by an agreement defect of the measurements it is built from; the averages over the
verifier's samples, and the value bound, are in `PaddedValue.lean`.

## The model, and why the strategy is a family of POVMs

The strategy lives in the expanded model `M.reg (Anc F m)` of stage 2: each player's measurements
are elements of `Matrix (Anc F m) (Anc F m) R` over the player's algebra `R` (the player's own
algebra and the expansion's ancilla, register outer). There is no register for the combining
coefficients: it was inert in every padded measurement. The point measurement is the *sandwich*
`M^Z_b M^X_a M^Z_b` of the hatted point measurements (`POVMIn.sand`), coarse-grained along
`(a, b) ↦ α a + β b`; its line measurements are the padded line measurements `padLineMats`,
averaged over the raw directions. Both are POVMs --- the point elements are coarse-grainings of Gram
elements `(X_a Z_b)⋆ (X_a Z_b)`, the line elements averages of pasted sandwiches --- and neither is
projective, so the strategy is a family of POVMs, and one Halmos dilation at the end makes it the
projective strategy the soundness theorem takes. The dilated point measurement of
`lem:qld-padded-points` is not used: every bound of stage 3 is stated for the sandwich itself
(`combined_points_pts`, `padded_lines_consistency`).

## In a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The strategy of each player is
`padStrat hm hm4 hS` for a projective family `S : Question F m → POVMIn (Answer F m d) R` (the
design's `padStratIn`; the cited names `padStrat`, `padPt`, `padPtPair`, `padLinePOVM`, `lineMeas`
are the model versions), the conditional failures are those of any bipartite model whose algebras
are the two players' `Matrix (Anc F m) (Anc F m) _` (in particular `M.reg (Anc F m)`), and
polynomial separation holds in any bipartite model. The model forms of the matrix helpers `POVM.ofPosSemidef`,
`POVM.avgOn` and the support lemmas of coarse-grainings are `POVMIn.ofNonneg`, `POVMIn.avgOn`,
`POVMIn.map_congr_of_support`, `POVMIn.map_op_eq_zero_of_forall_ne` and `POVMIn.map_const_op`
below.

## A function of the question

The seeded test asks for a measurement per *question*, while `padLineMats` is indexed by the
*data* `⟨pt, s, raw⟩` a sample generates the question from. A line question carries the canonical
base point `u₀` of the line, the seed, and for a diagonal line the truncated direction `v'`; the
strategy answers it with the padded line measurement at the data `⟨u₀, s, raw⟩`, **averaged over
the raw directions that produce the question** (`rawFiber`). Two things make this the right
choice. The decider reads the answer polynomial at the parameter of the sampled point relative to
`u₀`, and moving the data's point to the sampled point along the line does not change the padded
line measurement (`pasteLine_subPair_padShift`), so what the decider reads is `padLineMats` at the
sample's own data, coarse-grained by evaluation at the sample's point --- exactly the quantity
`lem:qld-padded-lines` controls (`lineMeas_map_eval_mats`). And the sample distribution averages
uniformly over the raw direction, so by linearity of the Born rule the strategy's failure at a
question is the average of the per-sample quantities.
-/

noncomputable section

namespace MIPRE

/-! ## POVMs in a `⋆`-algebra from nonnegative families, uniform averages, and supports

The model forms of `POVM.ofPosSemidef`, `POVM.avgOn` and three facts about coarse-grainings
(`MIPRE/Foundations/POVMMix.lean`), which the padded strategy needs in a player's algebra. -/

namespace POVMIn

open Finset

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R] {A : Type*}
  [Fintype A]

/-- **A POVM from a family of nonnegative elements summing to one**, in a star-ordered ring: a
nonnegative element is self-adjoint. -/
def ofNonneg (E : A → R) (hpos : ∀ a, 0 ≤ E a) (hsum : ∑ a, E a = 1) : POVMIn A R where
  mats a := ⟨E a, IsSelfAdjoint.of_nonneg (hpos a)⟩
  nonneg a := Subtype.coe_le_coe.mp (hpos a)
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum

@[simp] theorem ofNonneg_op (E : A → R) (hpos : ∀ a, 0 ≤ E a) (hsum : ∑ a, E a = 1) (a : A) :
    (ofNonneg E hpos hsum).op a = E a := rfl

/-- An outcome outside the range of the relabelling carries the zero element. -/
theorem map_op_eq_zero_of_forall_ne {B : Type*} [Fintype B] [DecidableEq B] (f : A → B)
    (M : POVMIn A R) {b : B} (h : ∀ a, f a ≠ b) : (M.map f).op b = 0 := by
  rw [map_op]
  exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (h a)

/-- Two relabellings that agree on the support of a POVM relabel it the same way. -/
theorem map_congr_of_support {B : Type*} [Fintype B] [DecidableEq B] {f g : A → B}
    (M : POVMIn A R) (h : ∀ a, M.op a ≠ 0 → f a = g a) : M.map f = M.map g :=
  ext' fun b => by
    rw [map_op, map_op, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : M.op a = 0
    · rw [ha]
      simp
    · rw [h a ha]

/-- Forgetting the outcome altogether gives the identity. -/
theorem map_const_op (M : POVMIn A R) : (M.map fun _ => ()).op () = 1 := by
  rw [map_op, Finset.filter_true_of_mem fun _ _ => rfl, sum_op]

variable [Algebra ℂ R] [StarModule ℂ R] [DecidableEq A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The uniform average of POVMs over a finset**, defaulting to the deterministic answer `a₀`
when the finset is empty. -/
def avgOn (T : Finset ι) (Q : ι → POVMIn A R) (a₀ : A) : POVMIn A R :=
  if hT : T.Nonempty then mix (unifOn T) (unifOn_nonneg T) (sum_unifOn T hT) Q else dirac a₀

/-- The elements of a uniform average over a nonempty finset. -/
theorem avgOn_op {T : Finset ι} (hT : T.Nonempty) (Q : ι → POVMIn A R) (a₀ a : A) :
    (avgOn T Q a₀).op a = (((T.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i ∈ T, (Q i).op a := by
  rw [avgOn, dif_pos hT, mix_op, Finset.smul_sum]
  have hz : ∀ i ∈ (univ : Finset ι), i ∉ T → ((unifOn T i : ℝ) : ℂ) • (Q i).op a = 0 :=
    fun i _ hi => by rw [unifOn, if_neg hi, Complex.ofReal_zero, zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ T) hz]
  exact Finset.sum_congr rfl fun i hi => by rw [unifOn, if_pos hi]

end POVMIn

end MIPRE

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LIDT.CL
open scoped Kronecker ComplexOrder MatrixOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {hm : m ∣ Fintype.card F} {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
  [StarModule ℂ R] [PartialOrder R] [StarOrderedRing R] [StarProper R]

/-! ## The padded point measurement -/

/-- The sandwich `M^Z_b M^X_a M^Z_b` of the hatted point measurements at the `X` and `Z` blocks of
a padded point, as a POVM in the register's matrices over the player's algebra, with outcomes the
pairs `(a, b)`. -/
def padPtPair {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (u : Point F (4 * m)) : POVMIn (F × F) (Matrix (Anc F m) (Anc F m) R) :=
  POVMIn.sand (isPVM_hatMats hS .X (xBlk u)) (isPVM_hatMats hS .Z (zBlk u))

@[simp] theorem padPtPair_mats {S : Question F m → POVMIn (Answer F m d) R}
    (hS : ∀ q, IsPVMIn (S q).op) (u : Point F (4 * m)) (r : F × F) :
    (padPtPair hS u).op r = sand (hatMats S .X (xBlk u)) (hatMats S .Z (zBlk u)) r :=
  rfl

/-- The combining coefficients' reading of a pair outcome at a padded point:
`(a, b) ↦ α a + β b`. -/
def padComb (u : Point F (4 * m)) (r : F × F) : F := alph u * r.1 + bet u * r.2

/-- **The padded point measurement**: the sandwich read through the combining coefficients, the
strategy's answer to a point question as a POVM with outcomes in `F`. -/
def padPt {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (u : Point F (4 * m)) : POVMIn F (Matrix (Anc F m) (Anc F m) R) :=
  (padPtPair hS u).map (padComb u)

theorem padPt_mats {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (u : Point F (4 * m)) (a : F) :
    (padPt hS u).op a
      = ptComb (sand (hatMats S .X (xBlk u)) (hatMats S .Z (zBlk u))) (alph u) (bet u) a := by
  rw [padPt, POVMIn.map_op, ptComb]
  rfl

/-! ## The padded line measurements, as POVMs -/

variable (hm4 : 4 * m ∣ Fintype.card F)

/-- `padLineMats`, bundled as a POVM in the register's matrices over the player's algebra. -/
def padLinePOVM (ty : CL.Ty) (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (P : LPData F (4 * m)) : POVMIn (LinePoly F (m * d + 1)) (Matrix (Anc F m) (Anc F m) R) :=
  POVMIn.ofNonneg (padLineMats hm4 ty PX PZ S P) (posSemidef_padLineMats hm4 ty PX PZ hS P)
    (sum_padLineMats hm4 ty PX PZ hS P)

@[simp] theorem padLinePOVM_mats (ty : CL.Ty) (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (P : LPData F (4 * m)) (f : LinePoly F (m * d + 1)) :
    (padLinePOVM hm4 ty PX PZ hS P).op f = padLineMats hm4 ty PX PZ S P f := rfl

variable (hm)

/-- The presentation of a line type on side `W`: the diagonal one for `dline`, the axis-parallel
one otherwise. -/
def presOf (ty : CL.Ty) (W : Bas) : LinePres F m hm W :=
  match ty with
  | .dline => dPres hm W
  | _ => aPres hm W

theorem factorsX_presOf (ty : CL.Ty) : FactorsX (presOf hm ty .X) := by
  cases ty
  · exact factorsX_aPres
  · exact factorsX_aPres
  · exact factorsX_dPres

theorem factorsZ_presOf (ty : CL.Ty) : FactorsZ (presOf hm ty .Z) := by
  cases ty
  · exact factorsZ_aPres
  · exact factorsZ_aPres
  · exact factorsZ_dPres

theorem presOf_base_eq (ty : CL.Ty) (W : Bas) (c : Content F m) :
    (presOf hm ty W).base c = CL.rep ((presOf hm ty W).dir c) (c.pt W) := by
  cases ty
  · exact aPres_base_eq hm W c
  · exact aPres_base_eq hm W c
  · exact dPres_base_eq hm W c

theorem presOf_dir_ofLPX (ty : CL.Ty) (hty : ty ≠ .point) (D : LPData F m) (u : Point F m) :
    (presOf hm ty .X).dir (ofLPX D u) = D.dir hm ty := by
  cases ty
  · exact absurd rfl hty
  · exact aPres_dir_ofLPX hm D u
  · exact dPres_dir_ofLPX hm D u

theorem presOf_dir_ofLPZ (ty : CL.Ty) (hty : ty ≠ .point) (D : LPData F m) (u : Point F m) :
    (presOf hm ty .Z).dir (ofLPZ D u) = D.dir hm ty := by
  cases ty
  · exact absurd rfl hty
  · exact aPres_dir_ofLPZ hm D u
  · exact dPres_dir_ofLPZ hm D u

/-- **The line measurement of the padded strategy**: the padded line POVM at the data
`⟨u₀, s, raw⟩`, averaged over the raw directions in `T`. -/
def lineMeas (ty : CL.Ty) {S : Question F m → POVMIn (Answer F m d) R}
    (hS : ∀ q, IsPVMIn (S q).op) (u₀ : Point F (4 * m)) (s : F)
    (T : Finset (Point F (4 * m))) :
    POVMIn (LinePoly F (m * d + 1)) (Matrix (Anc F m) (Anc F m) R) :=
  POVMIn.avgOn T
    (fun raw => padLinePOVM hm4 ty (presOf hm ty .X) (presOf hm ty .Z) hS ⟨u₀, s, raw⟩) 0

theorem lineMeas_mats (ty : CL.Ty) {S : Question F m → POVMIn (Answer F m d) R}
    (hS : ∀ q, IsPVMIn (S q).op) (u₀ : Point F (4 * m)) (s : F)
    {T : Finset (Point F (4 * m))} (hT : T.Nonempty) (f : LinePoly F (m * d + 1)) :
    (lineMeas hm hm4 ty hS u₀ s T).op f
      = (((T.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ raw ∈ T,
          padLineMats hm4 ty (presOf hm ty .X) (presOf hm ty .Z) S ⟨u₀, s, raw⟩ f := by
  rw [lineMeas, POVMIn.avgOn_op hT]
  rfl

/-- The raw directions a sample with seed `s` can carry so that its diagonal question shows the
truncated direction `v'`. -/
def rawFiber (s : F) (v' : Point F (4 * m)) : Finset (Point F (4 * m)) :=
  univ.filter fun raw => zeroBelow (chi hm4 s) raw = v'

omit [Algebra (ZMod 2) F] in
theorem mem_rawFiber {s : F} {v' raw : Point F (4 * m)} :
    raw ∈ rawFiber hm4 s v' ↔ zeroBelow (chi hm4 s) raw = v' := by
  rw [rawFiber, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-! ## The questions of a sample -/

/-- The direction of the line of type `ty` a seed and raw direction describe; `0` for the point
type. -/
def lineDir (ty : CL.Ty) (s : F) (raw : Point F (4 * m)) : Point F (4 * m) :=
  match ty with
  | .point => 0
  | .aline => Pi.single (chi hm4 s) 1
  | .dline => zeroBelow (chi hm4 s) raw

omit [DecidableEq F] [Algebra (ZMod 2) F] in
theorem LPData.dir_eq_lineDir (ty : CL.Ty) (u : Point F (4 * m)) (s : F)
    (raw : Point F (4 * m)) :
    (⟨u, s, raw⟩ : LPData F (4 * m)).dir hm4 ty = lineDir hm4 ty s raw := by
  cases ty <;> rfl

/-- The raw directions the strategy averages over at the line question of type `ty` a sample with
seed `s` and raw direction `raw` generates: all of them for an axis-parallel line, the fibre of
the truncated direction for a diagonal one. -/
def rawSet (ty : CL.Ty) (s : F) (raw : Point F (4 * m)) : Finset (Point F (4 * m)) :=
  match ty with
  | .dline => rawFiber hm4 s (zeroBelow (chi hm4 s) raw)
  | _ => univ

omit [Algebra (ZMod 2) F] in
theorem rawSet_nonempty (ty : CL.Ty) (s : F) (raw : Point F (4 * m)) :
    (rawSet hm4 ty s raw).Nonempty := by
  cases ty
  · exact ⟨raw, mem_univ _⟩
  · exact ⟨raw, mem_univ _⟩
  · exact ⟨raw, (mem_rawFiber hm4).mpr rfl⟩

omit [Algebra (ZMod 2) F] in
/-- Every raw direction the strategy averages over describes the sample's line. -/
theorem lineDir_of_mem_rawSet (ty : CL.Ty) {s : F} {raw raw' : Point F (4 * m)}
    (h : raw' ∈ rawSet hm4 ty s raw) : lineDir hm4 ty s raw' = lineDir hm4 ty s raw := by
  cases ty
  · rfl
  · rfl
  · exact (mem_rawFiber hm4).mp h

/-- The line question of type `ty` the sample `(u, s, raw)` generates, as the seeded test
computes it. -/
def lineQ (ty : CL.Ty) (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) :
    CL.Question F (4 * m) :=
  (⟨ty, ty, u, s, raw⟩ : CL.Sample F (4 * m)).question hm4 ty

omit [DecidableEq F] [Algebra (ZMod 2) F] in
theorem lineQ_point (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) :
    lineQ hm4 .point u s raw = .point u := rfl

omit [DecidableEq F] [Algebra (ZMod 2) F] in
theorem lineQ_aline (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) :
    lineQ hm4 .aline u s raw = .aline (CL.rep (lineDir hm4 .aline s raw) u) s := rfl

omit [DecidableEq F] [Algebra (ZMod 2) F] in
theorem lineQ_dline (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) :
    lineQ hm4 .dline u s raw
      = .dline (CL.rep (lineDir hm4 .dline s raw) u) s (lineDir hm4 .dline s raw) := rfl

/-- The parameter of the sample's point on the line it generates. -/
def lineTau (ty : CL.Ty) (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) : F :=
  CL.lineParam (CL.rep (lineDir hm4 ty s raw) u) (lineDir hm4 ty s raw) u

/-- **The strategy's line data, moved to the sample's point along the line, is the sample's own
data**, for every raw direction the strategy averages over. -/
theorem padShift_lineData (ty : CL.Ty) (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m))
    {raw' : Point F (4 * m)} (h : raw' ∈ rawSet hm4 ty s raw) :
    padShift hm4 ty (lineTau hm4 ty u s raw) ⟨CL.rep (lineDir hm4 ty s raw) u, s, raw'⟩
      = ⟨u, s, raw'⟩ := by
  rw [padShift, LPData.dir_eq_lineDir, lineDir_of_mem_rawSet hm4 ty h]
  show (⟨CL.rep (lineDir hm4 ty s raw) u + lineTau hm4 ty u s raw • lineDir hm4 ty s raw, s,
    raw'⟩ : LPData F (4 * m)) = ⟨u, s, raw'⟩
  rw [lineTau, rep_add_lineParam_smul]

/-! ## The strategy -/

/-- The answer a padded line outcome is read as, at an axis-parallel line question: the polynomial
resized to degree `d`. On the support of a legally supported strategy this loses nothing
(`padLineMats_aline_eq_zero_of_not_degLE`). -/
def alineAns (f : LinePoly F (m * d + 1)) : CL.Answer F (4 * m) d 1 :=
  .apolys fun _ => padLine d f

/-- The answer a padded line outcome is read as, at a diagonal line question: the polynomial
resized to degree `4 m d`, which loses nothing since `m d + 1 ≤ 4 m d`. -/
def dlineAns (f : LinePoly F (m * d + 1)) : CL.Answer F (4 * m) d 1 :=
  .dpolys fun _ => padLine (4 * m * d) f

/-- The answer map of a line type. -/
def lineAns (ty : CL.Ty) (f : LinePoly F (m * d + 1)) : CL.Answer F (4 * m) d 1 :=
  match ty with
  | .dline => dlineAns f
  | _ => alineAns f

/-- The value a line answer takes at the parameter `t`; a point answer reads as `0`. -/
def rdEval (t : F) : CL.Answer F (4 * m) d 1 → F
  | .apolys p => (p 0).eval t
  | .dpolys p => (p 0).eval t
  | _ => 0

/-- **The padded strategy** of one player, as a family of POVMs in the register's matrices over
the player's algebra, indexed by the seeded test's questions at `(q, 4m, d, 1)` (the design's
`padStratIn`). -/
def padStrat {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op) :
    CL.Question F (4 * m) → POVMIn (CL.Answer F (4 * m) d 1) (Matrix (Anc F m) (Anc F m) R)
  | .point u => (padPt hS u).map fun a => .values fun _ => a
  | .aline u₀ s => (lineMeas hm hm4 .aline hS u₀ s univ).map (lineAns .aline)
  | .dline u₀ s v' => (lineMeas hm hm4 .dline hS u₀ s (rawFiber hm4 s v')).map (lineAns .dline)

theorem padStrat_point {S : Question F m → POVMIn (Answer F m d) R}
    (hS : ∀ q, IsPVMIn (S q).op) (u : Point F (4 * m)) :
    padStrat hm hm4 hS (.point u) = (padPt hS u).map fun a => .values fun _ => a := rfl

theorem padStrat_lineQ (ty : CL.Ty) (hty : ty ≠ .point)
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) :
    padStrat hm hm4 hS (lineQ hm4 ty u s raw)
      = (lineMeas hm hm4 ty hS (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw)).map
          (lineAns ty) := by
  cases ty
  · exact absurd rfl hty
  · rfl
  · rfl

/-! ## The support of the strategy's answers -/

theorem exists_of_padStrat_point_mats_ne_zero {S : Question F m → POVMIn (Answer F m d) R}
    (hS : ∀ q, IsPVMIn (S q).op) (u : Point F (4 * m))
    {a : CL.Answer F (4 * m) d 1} (h : (padStrat hm hm4 hS (.point u)).op a ≠ 0) :
    ∃ c : F, a = .values fun _ => c := by
  by_contra hne
  exact h (POVMIn.map_op_eq_zero_of_forall_ne _ _ fun c hc => hne ⟨c, hc.symm⟩)

theorem exists_of_padStrat_lineQ_mats_ne_zero (ty : CL.Ty) (hty : ty ≠ .point)
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) {a : CL.Answer F (4 * m) d 1}
    (h : (padStrat hm hm4 hS (lineQ hm4 ty u s raw)).op a ≠ 0) :
    ∃ f, a = lineAns ty f := by
  rw [padStrat_lineQ hm hm4 ty hty] at h
  by_contra hne
  exact h (POVMIn.map_op_eq_zero_of_forall_ne _ _ fun f hf => hne ⟨f, hf.symm⟩)

omit [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] [NeZero m] in
/-- Resizing to the degree bound a polynomial already satisfies does not change its values. -/
theorem eval_padLine_of_degLE {k n : ℕ} {f : LinePoly F k} (hf : DegLE f n) (t : F) :
    (padLine n f).eval t = f.eval t := by
  classical
  have hterm : ∀ j : ℕ, (if h : j < n + 1 then (padLine n f) ⟨j, h⟩ else 0)
      = (if h : j < k + 1 then f ⟨j, h⟩ else 0) := by
    intro j
    by_cases hn : j < n + 1
    · rw [dif_pos hn]
      rfl
    · rw [dif_neg hn]
      by_cases hk : j < k + 1
      · rw [dif_pos hk]
        exact (hf ⟨j, hk⟩ (by simpa using not_lt.mp hn)).symm
      · rw [dif_neg hk]
  have hzero : ∀ j, ¬ j < n + 1 →
      (if h : j < k + 1 then f ⟨j, h⟩ else 0) * t ^ j = 0 := by
    intro j hn
    by_cases hk : j < k + 1
    · rw [dif_pos hk, hf ⟨j, hk⟩ (by simpa using not_lt.mp hn), zero_mul]
    · rw [dif_neg hk, zero_mul]
  have hzero' : ∀ j, ¬ j < k + 1 →
      (if h : j < k + 1 then f ⟨j, h⟩ else 0) * t ^ j = 0 := by
    intro j hk
    rw [dif_neg hk, zero_mul]
  rw [linePoly_eval_eq_range, linePoly_eval_eq_range]
  simp only [hterm]
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left (n + 1) (k + 1)))
      fun j _ hj => hzero j (by simpa using hj),
    Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right (n + 1) (k + 1)))
      fun j _ hj => hzero' j (by simpa using hj)]

/-- On an axis-parallel line, the strategy's line measurement has no element off `DegLE _ d`. -/
theorem lineMeas_aline_mats_eq_zero_of_not_degLE (hd : 1 ≤ d)
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (hleg : LegalSupport S) (u₀ : Point F (4 * m)) (s : F) (T : Finset (Point F (4 * m)))
    {f : LinePoly F (m * d + 1)} (hf : ¬ DegLE f d) :
    (lineMeas hm hm4 .aline hS u₀ s T).op f = 0 := by
  by_cases hT : T.Nonempty
  · rw [lineMeas_mats hm hm4 .aline hS u₀ s hT, Finset.sum_eq_zero, smul_zero]
    intro raw _
    exact padLineMats_aline_eq_zero_of_not_degLE hm4 hd hleg _ hf
  · rw [lineMeas, POVMIn.avgOn, dif_neg hT, POVMIn.dirac_op, if_neg]
    rintro rfl
    exact hf degLE_zero

/-- **Reading the strategy's line answer at a parameter is reading the line measurement there**:
the resizing in `lineAns` is invisible on the support. -/
theorem padStrat_lineQ_map_rdEval (ty : CL.Ty) (hty : ty ≠ .point) (hd : 1 ≤ d)
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (hleg : LegalSupport S) (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) (t : F) :
    (padStrat hm hm4 hS (lineQ hm4 ty u s raw)).map (rdEval t)
      = (lineMeas hm hm4 ty hS (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw)).map
          fun f => LinePoly.eval f t := by
  rw [padStrat_lineQ hm hm4 ty hty, POVMIn.map_map]
  cases ty
  · exact absurd rfl hty
  · refine POVMIn.map_congr_of_support _ fun f hf => ?_
    have hdeg : DegLE f d := by
      by_contra h
      exact hf (lineMeas_aline_mats_eq_zero_of_not_degLE hm hm4 hd hS hleg _ _ _ h)
    exact eval_padLine_of_degLE hdeg t
  · refine POVMIn.map_congr_of_support _ fun f _ => ?_
    show (padLine (4 * m * d) f).eval t = f.eval t
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    exact eval_padLine (by nlinarith) f t

/-- The strategy's point answer, read back as a field element, is the padded point measurement. -/
theorem padStrat_point_map_toValue {S : Question F m → POVMIn (Answer F m d) R}
    (hS : ∀ q, IsPVMIn (S q).op) (u : Point F (4 * m)) :
    (padStrat hm hm4 hS (.point u)).map CL.Answer.toValue = padPt hS u := by
  rw [padStrat_point, POVMIn.map_map]
  exact POVMIn.map_id _

/-! ## The line measurement read at the sampled point

`sum_filter_padLineMats` reads the padded line measurement at the parameter of a point of the
padded line as the pasted line measurement, at the data's *own* point, coarse-grained by the
combining map at the *shifted* point. The strategy's line data carries the canonical base point of
the line, while `lem:qld-padded-lines` is stated at the sample's point; the two are reconciled by
the invariance of the pasted line measurement under moving the padded point along the padded
line, which holds because each block of the padded point either moves along its own subline or
does not move at all (`xBlk_dir_sub`, `zBlk_dir_sub`). -/

section ShiftInvariance

variable {S : Question F m → POVMIn (Answer F m d) R}

/-- The `X` line measurement of the pair of sublines is unchanged by the padded shift. -/
theorem lineMats_pairCX_padShift (ty : CL.Ty) (PX : LinePres F m hm .X) (hfacX : FactorsX PX)
    (hdirX : ∀ (D : LPData F m) (u : Point F m), PX.dir (ofLPX D u) = D.dir hm ty) (tau : F)
    (P : LPData F (4 * m)) (e : SubRand F m) :
    PX.lineMats d S (pairCX (subPair hm4 hm ty (padShift hm4 ty tau P) e))
      = PX.lineMats d S (pairCX (subPair hm4 hm ty P e)) := by
  have hL : PX.lineMats d S (pairCX (subPair hm4 hm ty (padShift hm4 ty tau P) e))
      = PX.lineMats d S (ofLPX (subX hm4 hm (padShift hm4 ty tau P) e.1)
          (subZ hm4 hm ty P e.2).pt) :=
    lineMats_ofLPX hfacX (ofLPX (subX hm4 hm (padShift hm4 ty tau P) e.1)
      (subZ hm4 hm ty P e.2).pt) (subZ hm4 hm ty (padShift hm4 ty tau P) e.2).pt
  rw [hL, subX_padShift]
  show PX.lineMats d S (ofLPX ⟨xBlk (padShift hm4 ty tau P).pt, (subX hm4 hm P e.1).s,
    (subX hm4 hm P e.1).raw⟩ (subZ hm4 hm ty P e.2).pt)
    = PX.lineMats d S (ofLPX (subX hm4 hm P e.1) (subZ hm4 hm ty P e.2).pt)
  rcases xBlk_dir_sub hm4 hm ty P e.1 with h | h
  · have hc : ofLPX (⟨xBlk (padShift hm4 ty tau P).pt, (subX hm4 hm P e.1).s,
        (subX hm4 hm P e.1).raw⟩ : LPData F m) (subZ hm4 hm ty P e.2).pt
        = Content.shiftAlong .X PX.dir tau (ofLPX (subX hm4 hm P e.1) (subZ hm4 hm ty P e.2).pt) :=
            by
      rw [Content.shiftAlong_eq, hdirX]
      show (⟨xBlk (padShift hm4 ty tau P).pt, _, _, _, 0, 0⟩ : Content F m)
        = ⟨(subX hm4 hm P e.1).pt + tau • (subX hm4 hm P e.1).dir hm ty, _, _, _, 0, 0⟩
      rw [padShift_pt, xBlk_add_smul, h, subX_pt]
      rfl
    rw [hc, LinePres.lineMats_shiftAlong]
  · have hpt : xBlk (padShift hm4 ty tau P).pt = (subX hm4 hm P e.1).pt := by
      rw [padShift_pt, xBlk_add_smul, h, smul_zero, add_zero, subX_pt]
    rw [hpt]

/-- The `Z` line measurement of the pair of sublines is unchanged by the padded shift. -/
theorem lineMats_pairCZ_padShift (ty : CL.Ty) (PZ : LinePres F m hm .Z) (hfacZ : FactorsZ PZ)
    (hdirZ : ∀ (D : LPData F m) (u : Point F m), PZ.dir (ofLPZ D u) = D.dir hm ty) (tau : F)
    (P : LPData F (4 * m)) (e : SubRand F m) :
    PZ.lineMats d S (pairCZ (subPair hm4 hm ty (padShift hm4 ty tau P) e))
      = PZ.lineMats d S (pairCZ (subPair hm4 hm ty P e)) := by
  have hL : PZ.lineMats d S (pairCZ (subPair hm4 hm ty (padShift hm4 ty tau P) e))
      = PZ.lineMats d S (ofLPZ (subZ hm4 hm ty (padShift hm4 ty tau P) e.2)
          (subX hm4 hm P e.1).pt) :=
    lineMats_ofLPZ hfacZ (ofLPZ (subZ hm4 hm ty (padShift hm4 ty tau P) e.2)
      (subX hm4 hm P e.1).pt) (subX hm4 hm (padShift hm4 ty tau P) e.1).pt
  rw [hL, subZ_padShift]
  show PZ.lineMats d S (ofLPZ ⟨zBlk (padShift hm4 ty tau P).pt, (subZ hm4 hm ty P e.2).s,
    (subZ hm4 hm ty P e.2).raw⟩ (subX hm4 hm P e.1).pt)
    = PZ.lineMats d S (ofLPZ (subZ hm4 hm ty P e.2) (subX hm4 hm P e.1).pt)
  rcases zBlk_dir_sub hm4 hm ty P e.2 with h | h
  · have hc : ofLPZ (⟨zBlk (padShift hm4 ty tau P).pt, (subZ hm4 hm ty P e.2).s,
        (subZ hm4 hm ty P e.2).raw⟩ : LPData F m) (subX hm4 hm P e.1).pt
        = Content.shiftAlong .Z PZ.dir tau (ofLPZ (subZ hm4 hm ty P e.2) (subX hm4 hm P e.1).pt) :=
            by
      rw [Content.shiftAlong_eq, hdirZ]
      show (⟨_, zBlk (padShift hm4 ty tau P).pt, _, _, 0, 0⟩ : Content F m)
        = ⟨_, (subZ hm4 hm ty P e.2).pt + tau • (subZ hm4 hm ty P e.2).dir hm ty, _, _, 0, 0⟩
      rw [padShift_pt, zBlk_add_smul, h, subZ_pt]
      rfl
    rw [hc, LinePres.lineMats_shiftAlong]
  · have hpt : zBlk (padShift hm4 ty tau P).pt = (subZ hm4 hm ty P e.2).pt := by
      rw [padShift_pt, zBlk_add_smul, h, smul_zero, add_zero, subZ_pt]
    rw [hpt]

/-- **The pasted line measurement is unchanged by moving the padded point along the padded
line.** -/
theorem pasteLine_subPair_padShift (ty : CL.Ty) (PX : LinePres F m hm .X) (PZ : LinePres F m hm .Z)
    (hfacX : FactorsX PX) (hfacZ : FactorsZ PZ)
    (hdirX : ∀ (D : LPData F m) (u : Point F m), PX.dir (ofLPX D u) = D.dir hm ty)
    (hdirZ : ∀ (D : LPData F m) (u : Point F m), PZ.dir (ofLPZ D u) = D.dir hm ty) (tau : F)
    (P : LPData F (4 * m)) (e : SubRand F m) (q : LinePoly F (m * d) × LinePoly F (m * d)) :
    pasteLine PX PZ d S (pairCX (subPair hm4 hm ty (padShift hm4 ty tau P) e))
        (pairCZ (subPair hm4 hm ty (padShift hm4 ty tau P) e)) q
      = pasteLine PX PZ d S (pairCX (subPair hm4 hm ty P e)) (pairCZ (subPair hm4 hm ty P e)) q :=
          by
  rw [pasteLine, pasteLine, lineMats_pairCX_padShift hm hm4 ty PX hfacX hdirX,
    lineMats_pairCZ_padShift hm hm4 ty PZ hfacZ hdirZ]

/-- **The padded line measurement read at the parameter of a point of the padded line is the
average over the fresh randomness of the pasted line measurement at that point, coarse-grained by
the combining map there.** -/
theorem sum_filter_padLineMats_eq_lineComb (ty : CL.Ty) (PX : LinePres F m hm .X)
    (PZ : LinePres F m hm .Z) (hfacX : FactorsX PX) (hfacZ : FactorsZ PZ)
    (hbaseX : ∀ c : Content F m, PX.base c = CL.rep (PX.dir c) (c.pt .X))
    (hdirX : ∀ (D : LPData F m) (u : Point F m), PX.dir (ofLPX D u) = D.dir hm ty)
    (hbaseZ : ∀ c : Content F m, PZ.base c = CL.rep (PZ.dir c) (c.pt .Z))
    (hdirZ : ∀ (D : LPData F m) (u : Point F m), PZ.dir (ofLPZ D u) = D.dir hm ty)
    (P : LPData F (4 * m)) (tau a : F) :
    ∑ f ∈ univ.filter fun f : LinePoly F (m * d + 1) => LinePoly.eval f tau = a,
        padLineMats hm4 ty PX PZ S P f
      = (((Fintype.card (SubRand F m) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ e : SubRand F m,
          lineComb PX PZ d S (pairCX (subPair hm4 hm ty (padShift hm4 ty tau P) e))
            (pairCZ (subPair hm4 hm ty (padShift hm4 ty tau P) e))
            (alph (padShift hm4 ty tau P).pt) (bet (padShift hm4 ty tau P).pt) a := by
  rw [sum_filter_padLineMats hm4 ty PX PZ hbaseX hdirX hbaseZ hdirZ P tau a]
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  rw [lineComb]
  exact Finset.sum_congr rfl fun q _ =>
    (pasteLine_subPair_padShift hm hm4 ty PX PZ hfacX hfacZ hdirX hdirZ tau P e q).symm

end ShiftInvariance

/-- **The strategy's line measurement, read at the parameter of the sample's point, is the
average over the raw directions and the fresh randomness of the pasted line measurement at the
sample's own data, coarse-grained by the combining map at the sample's point.** This is the
quantity `lem:qld-padded-lines` controls. -/
theorem lineMeas_map_eval_mats (ty : CL.Ty) (hty : ty ≠ .point)
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) (a : F) :
    ((lineMeas hm hm4 ty hS (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw)).map
        fun f => LinePoly.eval f (lineTau hm4 ty u s raw)).op a
      = ((((rawSet hm4 ty s raw).card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ raw' ∈ rawSet hm4 ty s raw,
          (((Fintype.card (SubRand F m) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ e : SubRand F m,
            lineComb (presOf hm ty .X) (presOf hm ty .Z) d S
              (pairCX (subPair hm4 hm ty ⟨u, s, raw'⟩ e))
              (pairCZ (subPair hm4 hm ty ⟨u, s, raw'⟩ e))
              (alph u) (bet u) a := by
  rw [POVMIn.map_op]
  simp only [lineMeas_mats hm hm4 ty hS _ s (rawSet_nonempty hm4 ty s raw)]
  rw [← Finset.smul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun raw' hraw' => ?_)
  rw [sum_filter_padLineMats_eq_lineComb hm hm4 ty _ _ (factorsX_presOf hm ty) (factorsZ_presOf hm
      ty)
    (presOf_base_eq hm ty .X) (presOf_dir_ofLPX hm ty hty) (presOf_base_eq hm ty .Z)
    (presOf_dir_ofLPZ hm ty hty) ⟨_, s, raw'⟩ _ a, padShift_lineData hm4 ty u s raw hraw']

/-! ## The conditional failures of the strategy, question pair by question pair -/

section Fail

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [Ring ℬ]
  [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]
  {PA : Question F m → POVMIn (Answer F m d) 𝒜} {PB : Question F m → POVMIn (Answer F m d) ℬ}
  (hPA : ∀ q, IsPVMIn (PA q).op) (hPB : ∀ q, IsPVMIn (PB q).op)
  (N : BipartiteModel 𝒞 (Matrix (Anc F m) (Anc F m) 𝒜) (Matrix (Anc F m) (Anc F m) ℬ))

/-- A line answer read at the parameter of the sampled point, against the point answer there: the
decider accepts. -/
theorem accepts_lineQ_point (ty : CL.Ty) (hty : ty ≠ .point) (u : Point F (4 * m)) (s : F)
    (raw : Point F (4 * m)) (f : LinePoly F (m * d + 1)) (c : F)
    (h : rdEval (lineTau hm4 ty u s raw) (lineAns ty f) = c) :
    CL.accepts hm4 (lineQ hm4 ty u s raw) (.point u) (lineAns ty f) (CL.Answer.values fun _ => c) =
    true := by
  have hon : ∃ t, u = CL.rep (lineDir hm4 ty s raw) u + t • lineDir hm4 ty s raw :=
    ⟨lineTau hm4 ty u s raw, (rep_add_lineParam_smul _ u).symm⟩
  cases ty
  · exact absurd rfl hty
  · simp only [lineQ_aline, lineAns, alineAns, CL.accepts, CL.Question.fmtOk, CL.subtests,
      Bool.true_and, CL.lineVsPoint, decide_eq_true_eq]
    exact ⟨hon, fun _ => h⟩
  · simp only [lineQ_dline, lineAns, dlineAns, CL.accepts, CL.Question.fmtOk, CL.subtests,
      Bool.true_and, CL.lineVsPoint, decide_eq_true_eq]
    exact ⟨hon, fun _ => h⟩

/-- The same with the players exchanged. -/
theorem accepts_point_lineQ (ty : CL.Ty) (hty : ty ≠ .point) (u : Point F (4 * m)) (s : F)
    (raw : Point F (4 * m)) (f : LinePoly F (m * d + 1)) (c : F)
    (h : c = rdEval (lineTau hm4 ty u s raw) (lineAns ty f)) :
    CL.accepts hm4 (.point u) (lineQ hm4 ty u s raw) (CL.Answer.values fun _ => c) (lineAns ty f) =
    true := by
  have hon : ∃ t, u = CL.rep (lineDir hm4 ty s raw) u + t • lineDir hm4 ty s raw :=
    ⟨lineTau hm4 ty u s raw, (rep_add_lineParam_smul _ u).symm⟩
  cases ty
  · exact absurd rfl hty
  · simp only [lineQ_aline, lineAns, alineAns, CL.accepts, CL.Question.fmtOk, CL.subtests,
      Bool.true_and, CL.lineVsPoint, decide_eq_true_eq]
    exact ⟨hon, fun _ => h.symm⟩
  · simp only [lineQ_dline, lineAns, dlineAns, CL.accepts, CL.Question.fmtOk, CL.subtests,
      Bool.true_and, CL.lineVsPoint, decide_eq_true_eq]
    exact ⟨hon, fun _ => h.symm⟩

omit [Algebra (ZMod 2) F] in
theorem accepts_point_self (u : Point F (4 * m)) (a : Fin 1 → F) :
    CL.accepts (d := d) hm4 (.point u) (.point u) (CL.Answer.values a) (CL.Answer.values a)
      = true := by
  simp [CL.accepts, CL.Question.fmtOk, CL.subtests]

omit [Algebra (ZMod 2) F] in
theorem accepts_lineQ_lineQ_self (ty : CL.Ty) (hty : ty ≠ .point) (u : Point F (4 * m)) (s : F)
    (raw : Point F (4 * m)) (f : LinePoly F (m * d + 1)) :
    CL.accepts hm4 (lineQ hm4 ty u s raw) (lineQ hm4 ty u s raw) (lineAns ty f) (lineAns ty f)
      = true := by
  cases ty
  · exact absurd rfl hty
  · simp [lineQ_aline, lineAns, alineAns, CL.accepts, CL.Question.fmtOk, CL.subtests]
  · simp [lineQ_dline, lineAns, dlineAns, CL.accepts, CL.Question.fmtOk, CL.subtests]

/-- **The first player's line against the second player's point**: the conditional failure is at
most the disagreement of the first player's line measurement read at the sample's point with the
second player's padded point measurement. -/
theorem condFail_lineQ_point_le (ty : CL.Ty) (hty : ty ≠ .point) (hd : 1 ≤ d)
    (hlegA : LegalSupport PA) (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) :
    N.condFail (clGame (d := d) (ldc := 1) hm4) (padStrat hm hm4 hPA) (padStrat hm hm4 hPB)
        (lineQ hm4 ty u s raw) (.point u)
      ≤ 1 - ∑ a, N.bornProb
          (((lineMeas hm hm4 ty hPA (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw)).map
            fun f => LinePoly.eval f (lineTau hm4 ty u s raw)).op a)
          ((padPt hPB u).op a) := by
  rw [← padStrat_lineQ_map_rdEval hm hm4 ty hty hd hPA hlegA u s raw,
    ← padStrat_point_map_toValue hm hm4 hPB u]
  refine N.condFail_le_one_sub_sum_bornProb_map _ _ fun a b ha hb hab => ?_
  obtain ⟨f, rfl⟩ := exists_of_padStrat_lineQ_mats_ne_zero hm hm4 ty hty hPA u s raw ha
  obtain ⟨c, rfl⟩ := exists_of_padStrat_point_mats_ne_zero hm hm4 hPB u hb
  exact accepts_lineQ_point hm4 ty hty u s raw f c hab

/-- **The first player's point against the second player's line.** -/
theorem condFail_point_lineQ_le (ty : CL.Ty) (hty : ty ≠ .point) (hd : 1 ≤ d)
    (hlegB : LegalSupport PB) (u : Point F (4 * m)) (s : F) (raw : Point F (4 * m)) :
    N.condFail (clGame (d := d) (ldc := 1) hm4) (padStrat hm hm4 hPA) (padStrat hm hm4 hPB)
        (.point u) (lineQ hm4 ty u s raw)
      ≤ 1 - ∑ a, N.bornProb ((padPt hPA u).op a)
          (((lineMeas hm hm4 ty hPB (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw)).map
            fun f => LinePoly.eval f (lineTau hm4 ty u s raw)).op a) := by
  rw [← padStrat_lineQ_map_rdEval hm hm4 ty hty hd hPB hlegB u s raw,
    ← padStrat_point_map_toValue hm hm4 hPA u]
  refine N.condFail_le_one_sub_sum_bornProb_map _ _ fun a b ha hb hab => ?_
  obtain ⟨c, rfl⟩ := exists_of_padStrat_point_mats_ne_zero hm hm4 hPA u ha
  obtain ⟨f, rfl⟩ := exists_of_padStrat_lineQ_mats_ne_zero hm hm4 ty hty hPB u s raw hb
  exact accepts_point_lineQ hm4 ty hty u s raw f c hab

/-- **Identical points**: the conditional failure is at most the disagreement of the two padded
point measurements. -/
theorem condFail_point_point_le (u : Point F (4 * m)) :
    N.condFail (clGame (d := d) (ldc := 1) hm4) (padStrat hm hm4 hPA) (padStrat hm hm4 hPB)
        (.point u) (.point u)
      ≤ 1 - ∑ a, N.bornProb ((padPt hPA u).op a) ((padPt hPB u).op a) := by
  rw [← padStrat_point_map_toValue hm hm4 hPA u, ← padStrat_point_map_toValue hm hm4 hPB u]
  refine N.condFail_le_one_sub_sum_bornProb_map _ _ fun a b ha hb hab => ?_
  obtain ⟨c, rfl⟩ := exists_of_padStrat_point_mats_ne_zero hm hm4 hPA u ha
  obtain ⟨c', rfl⟩ := exists_of_padStrat_point_mats_ne_zero hm hm4 hPB u hb
  have hc : c = c' := hab
  subst hc
  exact accepts_point_self (d := d) hm4 u _

/-- **Identical lines**: the conditional failure is at most the disagreement of the two line
measurements, outcome polynomial by outcome polynomial. -/
theorem condFail_lineQ_lineQ_le (ty : CL.Ty) (hty : ty ≠ .point) (u : Point F (4 * m)) (s : F)
    (raw : Point F (4 * m)) :
    N.condFail (clGame (d := d) (ldc := 1) hm4) (padStrat hm hm4 hPA) (padStrat hm hm4 hPB)
        (lineQ hm4 ty u s raw) (lineQ hm4 ty u s raw)
      ≤ 1 - ∑ f, N.bornProb
          ((lineMeas hm hm4 ty hPA (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw)).op f)
          ((lineMeas hm hm4 ty hPB (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw)).op
            f) := by
  refine le_trans (N.condFail_le_one_sub_sum_bornProb_diag fun a ha _ => ?_) ?_
  · obtain ⟨f, rfl⟩ := exists_of_padStrat_lineQ_mats_ne_zero hm hm4 ty hty hPA u s raw ha
    exact accepts_lineQ_lineQ_self hm4 ty hty u s raw f
  · rw [padStrat_lineQ hm hm4 ty hty hPA, padStrat_lineQ hm hm4 ty hty hPB]
    have := N.sum_bornProb_le_map
      (lineMeas hm hm4 ty hPA (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw))
      (lineMeas hm hm4 ty hPB (CL.rep (lineDir hm4 ty s raw) u) s (rawSet hm4 ty s raw))
      (lineAns ty)
    linarith

/-- **The two cross type pairs are always accepted**: the strategy answers in the right format, and
the decider checks nothing else. -/
theorem condFail_aline_dline_le (hN : ‖N.ψ‖ = 1) (u : Point F (4 * m)) (s : F)
    (raw : Point F (4 * m)) (u' : Point F (4 * m)) (s' : F) (raw' : Point F (4 * m)) :
    N.condFail (clGame (d := d) (ldc := 1) hm4) (padStrat hm hm4 hPA) (padStrat hm hm4 hPB)
        (lineQ hm4 .aline u s raw) (lineQ hm4 .dline u' s' raw') ≤ 0 := by
  refine le_trans (N.condFail_le_one_sub_sum_bornProb_map (fun _ => ()) (fun _ => ())
    fun a b ha hb _ => ?_) ?_
  · obtain ⟨f, rfl⟩ := exists_of_padStrat_lineQ_mats_ne_zero hm hm4 .aline (by decide) hPA u s raw
      ha
    obtain ⟨g, rfl⟩ := exists_of_padStrat_lineQ_mats_ne_zero hm hm4 .dline (by decide) hPB u' s'
        raw' hb
    rfl
  · rw [Fintype.sum_unique, POVMIn.map_const_op, POVMIn.map_const_op, N.bornProb_one_one hN]
    norm_num

theorem condFail_dline_aline_le (hN : ‖N.ψ‖ = 1) (u : Point F (4 * m)) (s : F)
    (raw : Point F (4 * m)) (u' : Point F (4 * m)) (s' : F) (raw' : Point F (4 * m)) :
    N.condFail (clGame (d := d) (ldc := 1) hm4) (padStrat hm hm4 hPA) (padStrat hm hm4 hPB)
        (lineQ hm4 .dline u s raw) (lineQ hm4 .aline u' s' raw') ≤ 0 := by
  refine le_trans (N.condFail_le_one_sub_sum_bornProb_map (fun _ => ()) (fun _ => ())
    fun a b ha hb _ => ?_) ?_
  · obtain ⟨f, rfl⟩ := exists_of_padStrat_lineQ_mats_ne_zero hm hm4 .dline (by decide) hPA u s raw
      ha
    obtain ⟨g, rfl⟩ := exists_of_padStrat_lineQ_mats_ne_zero hm hm4 .aline (by decide) hPB u' s'
        raw' hb
    rfl
  · rw [Fintype.sum_unique, POVMIn.map_const_op, POVMIn.map_const_op, N.bornProb_one_one hN]
    norm_num

end Fail

/-! ## Polynomial separation

Two distinct line polynomials of degree at most `n` agree at at most `n` parameters
(`card_agree_linePoly_le`), so the disagreement of two polynomial-valued measurements is at most
their disagreement when both are read at a uniformly random parameter, plus `n / q`. This is the
paper's argument for the identical-line subtest. -/

section Separation

variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']

omit [Algebra (ZMod 2) F] [NeZero m] in
/-- **Polynomial separation**, in any bipartite model. -/
theorem one_sub_sum_bornProb_le_avg_eval {n : ℕ} {N : BipartiteModel 𝒞' 𝒜' ℬ'} (hN : ‖N.ψ‖ = 1)
    (LA : POVMIn (LinePoly F n) 𝒜') (LB : POVMIn (LinePoly F n) ℬ') :
    1 - ∑ f, N.bornProb (LA.op f) (LB.op f)
      ≤ (Fintype.card F : ℝ)⁻¹ * ∑ t : F, (1 - ∑ a : F,
          N.bornProb ((LA.map fun f => LinePoly.eval f t).op a)
            ((LB.map fun f => LinePoly.eval f t).op a))
        + (n : ℝ) / Fintype.card F := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  set b : LinePoly F n → LinePoly F n → ℝ := fun f g =>
    N.bornProb (LA.op f) (LB.op g) with hb
  have hb0 : ∀ f g, 0 ≤ b f g := fun f g =>
    N.bornProb_nonneg (LA.op_nonneg f) (LB.op_nonneg g)
  have hb1 : ∑ f, ∑ g, b f g = 1 := N.sum_bornProb hN LA LB
  -- the per-parameter identity
  have hsplit : ∀ t : F, ∑ a : F,
      N.bornProb ((LA.map fun f => LinePoly.eval f t).op a)
        ((LB.map fun f => LinePoly.eval f t).op a)
      = ∑ f, b f f + ∑ f, ∑ g,
          (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g := by
    intro t
    rw [N.sum_bornProb_map, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hterm : ∀ g, (if LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g
        = (if f = g then (1 : ℝ) else 0) * b f g
          + (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g := by
      intro g
      by_cases hfg : f = g
      · subst hfg
        simp
      · simp [hfg]
    rw [Finset.sum_congr rfl fun g _ => hterm g, Finset.sum_add_distrib]
    congr 1
    simp [Finset.sum_ite_eq]
  -- the collision count
  have hcoll : ∀ f g : LinePoly F n,
      ∑ t : F, (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) ≤ n := by
    intro f g
    by_cases hfg : f = g
    · simp [hfg]
    · rw [Finset.sum_boole]
      have h1 : (univ.filter fun t : F => f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t)
          = univ.filter fun t : F => LinePoly.eval f t = LinePoly.eval g t :=
        Finset.filter_congr fun t _ => ⟨fun h => h.2, fun h => ⟨hfg, h⟩⟩
      rw [h1]
      exact_mod_cast card_agree_linePoly_le hfg
  have hrest : ∑ t : F, ∑ f, ∑ g,
      (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g ≤ n := by
    rw [Finset.sum_comm]
    calc ∑ f, ∑ t : F, ∑ g,
          (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g
        = ∑ f, ∑ g, (∑ t : F,
            (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0)) * b f g := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ f, ∑ g, (n : ℝ) * b f g :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ =>
            mul_le_mul_of_nonneg_right (hcoll f g) (hb0 f g)
      _ = n := by
          simp only [← Finset.mul_sum]
          rw [hb1, mul_one]
  have hsum : (Fintype.card F : ℝ) * (1 - ∑ f, b f f)
      = ∑ t : F, (1 - ∑ a : F,
          N.bornProb ((LA.map fun f => LinePoly.eval f t).op a)
            ((LB.map fun f => LinePoly.eval f t).op a))
        + ∑ t : F, ∑ f, ∑ g,
          (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g := by
    simp only [hsplit]
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun t _ => show (1 - (∑ f, b f f + ∑ f, ∑ g,
        (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g)
        + ∑ f, ∑ g, (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g)
        = 1 - ∑ f, b f f by ring]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmain : 1 - ∑ f, b f f
      = (Fintype.card F : ℝ)⁻¹ * ((∑ t : F, (1 - ∑ a : F,
          N.bornProb ((LA.map fun f => LinePoly.eval f t).op a)
            ((LB.map fun f => LinePoly.eval f t).op a)))
        + ∑ t : F, ∑ f, ∑ g,
          (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g) := by
    rw [← hsum, inv_mul_cancel_left₀ hq.ne']
  rw [hmain, mul_add]
  have hlast : (Fintype.card F : ℝ)⁻¹ * ∑ t : F, ∑ f, ∑ g,
      (if f ≠ g ∧ LinePoly.eval f t = LinePoly.eval g t then (1 : ℝ) else 0) * b f g
        ≤ (n : ℝ) / Fintype.card F := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hrest (inv_nonneg.mpr hq.le)
  linarith

end Separation

end MIPRE.QLD

end

end


