-- Prove2me | Definitions.hex_5a.hex_01.Def_NCTBatch221
-- name    : NCTBatch221
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:49:00.201719+00:00
-- url     : https://prove2.me/theorems/5a01a5af-827f-54bc-bf0e-011291b7b26b
-- title:
--   Bit programs for the Pauli questions
-- statement:
--   The Boolean description of the Pauli queries respects the required symmetries. The executable routines compute the corresponding binary questions and labels.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/PauliBinaryPrograms.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.PauliBooleanSymmetry.

import Definitions.hex_ed.hex_65.Def_NCTBatch211
import Definitions.hex_e1.hex_ae.Def_NCTBatch206

/- MIPRE.Background.QLD.PauliBooleanSymmetry -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Orientation symmetry of the actual Pauli decision program -/

noncomputable section
namespace MIPRE.QLD.PauliBooleanProgram
open Cost Cost.PolyTimeFun

def swapInput (input : Input) : Input := (input.1, input.2.2, input.2.1)

theorem route_kind_symm (T U : Ty) :
    (PauliBranchProgram.route U T).1 = (PauliBranchProgram.route T U).1 := by
  revert T U
  decide

theorem route_metadata_symm (T U : Ty) :
    (PauliBranchProgram.route U T).2.2 = (PauliBranchProgram.route T U).2.2 := by
  revert T U
  decide

theorem route_flip (T U : Ty) (h0 : 0 < (PauliBranchProgram.route T U).1)
    (h8 : (PauliBranchProgram.route T U).1 < 8) :
    (PauliBranchProgram.route U T).2.1 = !(PauliBranchProgram.route T U).2.1 := by
  revert T U
  decide

theorem route_kind_swap (input : Input) : (route (swapInput input)).1 = (route input).1 :=
  route_kind_symm _ _

theorem basis_swap (input : Input) : basis (swapInput input) = basis input :=
  congrArg Prod.fst (route_metadata_symm _ _)

theorem oriented_swap (input : Input) (h0 : 0 < (route input).1) (h8 : (route input).1 < 8) :
    oriented (swapInput input) = oriented input := by
  rcases input with ⟨p, ⟨T, x, a⟩, ⟨U, y, b⟩⟩
  have hf := route_flip T U h0 h8
  simp only [oriented, comp_apply, pair_apply, fst_apply, snd_apply,
    route, endpointTypes, endpoints, swapInput, PauliBranchProgram.routeProg_apply,
    PauliBranchProgram.orientProg_apply, hf]
  cases (PauliBranchProgram.route T U).2.1 <;> rfl

theorem checks_swap (input : Input) (h0 : 0 < (route input).1) (h8 : (route input).1 < 8) :
    checks (swapInput input) = checks input := by
  have ho := oriented_swap input h0 h8
  have hb := basis_swap input
  have hp : params (swapInput input) = params input := rfl
  simp only [checks, cons_apply, const_apply, consistency, axisCheck, diagonalCheck,
    tableCheck, pairCheck, probeCheck, magicCheck, magicProbeCheck,
    ap₂_apply, comp_apply, pair_apply, leftParser, rightParser, leftRows, rightRows,
    leftBits, rightBits, leftFields, rightFields, leftValue, leftBit, rightBit,
    gamma, probe, point, origin, scalar, axis, width, dim, magicMetadata, magicTypes,
    leftParity, left, right, fst_apply, snd_apply, ho, hb, hp]

theorem parsers_swap (input : Input) (h0 : 0 < (route input).1) (h8 : (route input).1 < 8) :
    leftParser (swapInput input) = leftParser input ∧
      rightParser (swapInput input) = rightParser input := by
  have ho := oriented_swap input h0 h8
  have hp : params (swapInput input) = params input := rfl
  simp only [leftParser, rightParser, comp_apply, pair_apply, leftBits, rightBits,
    left, right, width, dim, fst_apply, snd_apply, ho, hp, const_apply]
  trivial

theorem program_swap_handled (input : Input)
    (h0 : 0 < (route input).1) (h8 : (route input).1 < 8) :
    program (swapInput input) = program input := by
  have hp := parsers_swap input h0 h8
  simp only [program, comp_apply, pair_apply, fst_apply,
    PauliBranchProgram.formatGuard_apply, PauliBranchProgram.selectProg_apply,
    hp.1, hp.2, checks_swap input h0 h8, route_kind_swap]

def Forward (T U : Ty) : Prop :=
  (∃ W, T = .point W ∧ U = .aline W) ∨
  (∃ W, T = .point W ∧ U = .dline W) ∨
  (∃ W, T = .point W ∧ U = .pauli W) ∨
  (∃ W, T = .pairB W ∧ U = .pair) ∨
  (∃ W, T = .point W ∧ U = .pairB W) ∨
  (∃ i v, T = .con i ∧ U = .var v) ∨
  (∃ W v, T = .point W ∧ U = .var v)

theorem forward_or_reverse (T U : Ty) (h0 : 0 < (PauliBranchProgram.route T U).1)
    (h8 : (PauliBranchProgram.route T U).1 < 8) : Forward T U ∨ Forward U T := by
  unfold Forward
  revert T U
  decide

theorem route_default_unhandled (T U : Ty) (h : (PauliBranchProgram.route T U).1 = 8) :
    handled T U = false := by
  revert T U
  decide

end MIPRE.QLD.PauliBooleanProgram
end

end

/- MIPRE.Background.QLD.PauliBinaryPrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # From raw self-dual Pauli question bits to the actual decision program

The executable block decoder converts every binary coordinate to its canonical
Shoup representation and unpacks the fixed coordinate order. The resulting
typed payloads are then passed to the uniform Boolean decision program.
-/

noncomputable section
namespace MIPRE.QLD.PauliBinaryProgram
open Cost Cost.PolyTimeFun SAT PauliCL Introspection.PauliStageProgram
  Introspection.BinaryBlock

def coordinateCount : PolyTimeFun Parameters Unary :=
  let m := snd.comp snd
  ap₂ append m (ap₂ append m (ap₂ append m (const (unary 3))))

theorem coordinateCount_apply (k j m : Unary) :
    coordinateCount (k, j, m) = unary (3 * m.length + 3) := by
  have hm : m = unary m.length := (unary_length m).symm
  simp only [coordinateCount, ap₂_apply, comp_apply, append_apply,
    snd_apply, const_apply]
  rw [hm]
  simp only [unary, ← List.replicate_add, List.length_replicate]
  congr 1
  omega

def fieldsProg : PolyTimeFun (Parameters × BitStr) Fields :=
  let rows := decodeBlocksProg.comp ((coordinateCount.comp fst).pair
    ((fst.comp fst).pair snd))
  unpackRows.comp ((snd.comp (snd.comp fst)).pair rows)

theorem fieldsProg_binaryVector (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) [NeZero m] (x : Coord m → (shoupBinField k hk).carrier) :
    fieldsProg ((unary k, unary j, unary m),
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x)) =
      fieldEncoding (shoupBinField k hk) x := by
  simp only [fieldsProg, comp_apply, pair_apply, fst_apply, snd_apply,
    coordinateCount_apply, length_unary, decodeBlocksProg_binaryVector k hk hodd,
    unpackRows_numberedRows]

/-- Every full-length bit string has exactly its inverse-basis field meaning. -/
theorem fieldsProg_ofBits (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) [NeZero m] (bs : BitStr) (hbs : bs.length = (3 * m + 3) * k) :
    fieldsProg ((unary k, unary j, unary m), bs) =
      fieldEncoding (shoupBinField k hk)
        ((binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd)).symm
          (CL.ofBits ((3 * m + 3) * k) bs)) := by
  simp only [fieldsProg, comp_apply, pair_apply, fst_apply, snd_apply,
    coordinateCount_apply, length_unary, decodeBlocksProg_ofBits k hk hodd bs hbs,
    unpackRows_numberedRows]

abbrev Payload := Ty × BitStr × BitStr
abbrev Input := Parameters × Payload × Payload

def endpointProg : PolyTimeFun (Parameters × Payload) PauliBooleanProgram.Payload :=
  (fst.comp snd).pair
    ((fieldsProg.comp (fst.pair (fst.comp (snd.comp snd)))).pair (snd.comp (snd.comp snd)))

def booleanInput : PolyTimeFun Input PauliBooleanProgram.Input :=
  fst.pair ((endpointProg.comp (fst.pair (fst.comp snd))).pair
    (endpointProg.comp (fst.pair (snd.comp snd))))

def program : PolyTimeFun Input Bool := PauliBooleanProgram.program.comp booleanInput

theorem booleanInput_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) [NeZero m] (T U : Ty)
    (x y : Coord m → (shoupBinField k hk).carrier) (a b : BitStr) :
    booleanInput ((unary k, unary j, unary m),
      (T, CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x), a),
      (U, CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) y), b)) =
      ((unary k, unary j, unary m),
        (T, fieldEncoding (shoupBinField k hk) x, a),
        (U, fieldEncoding (shoupBinField k hk) y, b)) := by
  simp only [booleanInput, endpointProg, comp_apply, pair_apply, fst_apply, snd_apply,
    fieldsProg_binaryVector k hk hodd]

end MIPRE.QLD.PauliBinaryProgram
end

end


