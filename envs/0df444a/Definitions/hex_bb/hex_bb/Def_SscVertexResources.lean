-- Prove2me | Definitions.hex_bb.hex_bb.Def_SscVertexResources
-- name    : SscVertexResources
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:17.037752+00:00
-- url     : https://prove2.me/theorems/bbbbeb98-a32c-52f0-a6b6-58e7fff7dfbc
-- title:
--   Polynomial bounds for the Boolean entry evaluator
-- statement:
--   A single coefficient polynomial bounds the full entry program. Each gate extends the list of wire values by one bit.

import Definitions.hex_a3.hex_49.Def_SscUnaryResources
import Definitions.hex_f6.hex_1b.Def_SscGateProgram

namespace Ssc.D1.VertexResources

open Ssc.WordCode Ssc.WordCode.Block Ssc.WordCode.Resources Ssc.D1.VertexProgram

theorem fieldPoly (src dst : Reg) (a : src≠dst) (b : src≠unaryFlag) (c : dst≠unaryFlag) :
    Poly (readN src dst a b c) := unary_poly _ _ _ a b c
theorem fieldStable (src dst : Reg) (a : src≠dst) (b : src≠unaryFlag) (c : dst≠unaryFlag) :
    Stable (readN src dst a b c) := unary_stable _ _ _ a b c

theorem rowPrefixPoly : Poly rowPrefix :=
  poly_seq (fieldPoly _ _ _ _ _) (poly_seq
    (times_poly _ _ _ (fieldPoly _ _ _ _ _) (fieldStable _ _ _ _ _))
    (poly_seq (fieldPoly _ _ _ _ _) poly_skip))
theorem rowPrefixStable : Stable rowPrefix :=
  growth_seq (fieldStable _ _ _ _ _) (growth_seq (times_stable _ _ _ (fieldStable _ _ _ _ _))
    (growth_seq (fieldStable _ _ _ _ _) stable_skip))
theorem skipRowPoly : Poly skipRow := poly_seq rowPrefixPoly (times_poly _ _ _
  (poly_seq (tail_poly _) (tail_poly _)) (growth_seq (tail_stable _) (tail_stable _)))
theorem skipRowStable : Stable skipRow := growth_seq rowPrefixStable
  (times_stable _ _ _ (growth_seq (tail_stable _) (tail_stable _)))

theorem headerFieldsPoly : Poly headerFields :=
  poly_seq (fieldPoly _ _ _ _ _) (poly_seq (fieldPoly _ _ _ _ _) (poly_seq (fieldPoly _ _ _ _ _)
    (poly_seq (fieldPoly _ _ _ _ _) (poly_seq (fieldPoly _ _ _ _ _) (poly_seq (fieldPoly _ _ _ _ _) poly_skip)))))
theorem headerPoly : Poly header :=
  poly_seq headerFieldsPoly (poly_seq (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _)
    (poly_seq (append_poly _ _) poly_skip))) (times_poly _ _ _ skipRowPoly skipRowStable))

theorem indexPoly : Poly rowIndex := pair_poly _ (fieldPoly _ _ _ _ _)
  (poly_seq (fieldPoly _ _ _ _ _) (append_poly _ _))

theorem headPoly (a b : Reg) : Poly (saveHead a b) := branch_poly _ (bit_poly _ _) (bit_poly _ _) (bit_poly _ _)
theorem headStable (a b : Reg) : Stable (saveHead a b) := branch_growth _ (bit_stable _ _) (bit_stable _ _) (bit_stable _ _)

theorem argsPoly : Poly readArgs := poly_seq (clear_poly _) (poly_seq (clear_poly _)
  (poly_seq (drain_poly _ _ _ _ _ (push_poly _ _) (push_poly _ _) (push_growth _ _) (push_growth _ _))
    (poly_seq (headPoly _ _) (poly_seq (move_poly _ _ _) poly_skip))))

theorem selectPoly : Poly selectedRow := poly_seq (assign_poly _ _)
  (poly_seq (times_poly _ _ _ skipRowPoly skipRowStable) (poly_seq rowPrefixPoly
    (poly_seq (clear_poly _) (poly_seq (times_poly _ _ _ (pair_poly _ (push_poly _ _) (push_poly _ _))
      (pair_growth _ (push_growth _ _) (push_growth _ _))) (poly_seq (clear_poly _) (poly_seq (move_poly _ _ _) poly_skip))))))

theorem wirePoly (d : Reg) : Poly (getWire d) := poly_seq (fieldPoly _ _ _ _ _) (poly_seq (assign_poly _ _)
  (poly_seq (times_poly _ _ _ (tail_poly _) (tail_stable _)) (poly_seq (headPoly _ _) poly_skip)))
theorem wireStable (d : Reg) : Stable (getWire d) := growth_seq (fieldStable _ _ _ _ _) (growth_seq (assign_stable _ _)
  (growth_seq (times_stable _ _ _ (tail_stable _)) (growth_seq (headStable _ _) stable_skip)))

theorem combinePoly (b : Bool) : Poly (combine b) := by
  cases b
  · exact branch_poly _ (bit_poly _ _) (bit_poly _ _) (assign_poly _ _)
  · exact branch_poly _ (assign_poly _ _) (assign_poly _ _) (bit_poly _ _)
theorem combineStable (b : Bool) : Stable (combine b) := by
  cases b
  · exact branch_growth _ (bit_stable _ _) (bit_stable _ _) (assign_stable _ _)
  · exact branch_growth _ (assign_stable _ _) (assign_stable _ _) (bit_stable _ _)

theorem binaryPoly (b : Bool) : Poly (readBinary b) := poly_seq (wirePoly _) (poly_seq (wirePoly _)
  (poly_seq (combinePoly b) poly_skip))
theorem binaryStable (b : Bool) : Stable (readBinary b) := growth_seq (wireStable _) (growth_seq (wireStable _)
  (growth_seq (combineStable b) stable_skip))

theorem opPoly : Poly VertexProof.opCode := pair_poly _ (pair_poly _ (pair_poly _ (bit_poly _ _) (bit_poly _ _))
  (poly_seq (wirePoly _) (branch_poly _ (bit_poly _ _) (bit_poly _ _) (bit_poly _ _))))
  (pair_poly _ (binaryPoly false) (binaryPoly true))
theorem opStable : Stable VertexProof.opCode := pair_growth _ (pair_growth _ (pair_growth _ (bit_stable _ _) (bit_stable _ _))
  (growth_seq (wireStable _) (branch_growth _ (bit_stable _ _) (bit_stable _ _) (bit_stable _ _))))
  (pair_growth _ (binaryStable false) (binaryStable true))

private def BitResult (c : Code) (j : Reg) := ∀ s, (c.proc.result s j).length=1

private theorem afterBits (a : Code) {b : Code} {j : Reg} (hb : BitResult b j) : BitResult (seq a b) j :=
  fun s => hb (a.proc.result s)

private theorem writeBit (d : Reg) (x : Bool) : BitResult (storeBit d x) d := by
  intro s
  simp [VertexProof.storeRun]

private theorem branchBit (src : Reg) {a b c : Code} {j : Reg}
    (ha : BitResult a j) (hb : BitResult b j) (hc : BitResult c j) : BitResult (branch src a b c) j := by
  intro s
  cases h : s src with
  | nil => simpa only [Block.branch,Proc.branch_result,h,Proc.choose] using ha s
  | cons val xs => cases val
                   · simpa only [Block.branch,Proc.branch_result,h,Proc.choose] using hb s
                   · simpa only [Block.branch,Proc.branch_result,h,Proc.choose] using hc s

private theorem pairBit (src : Reg) {a b : Code} {j : Reg} (ha : BitResult a j) (hb : BitResult b j) :
    BitResult (readPair src a b) j := branchBit _ (afterBits _ ha) (afterBits _ ha) (afterBits _ hb)

private theorem wireBit (dst : Reg) : BitResult (getWire dst) dst := by
  intro s
  let t := (readN description index_).proc.result s
  let u := (Block.assign suffix wires).proc.result t
  let y := (times index_ (Block.tail suffix)).proc.result u
  change ((saveHead suffix dst).proc.result y dst).length=1
  simp [(VertexProof.zeroHead suffix dst y).1]

private theorem binaryBit (b : Bool) : BitResult (readBinary b) outBit := by
  intro s
  let u := (getWire rightValue).proc.result ((getWire leftValue).proc.result s)
  change ((combine b).proc.result u outBit).length=1
  have right : (u rightValue).length=1 := wireBit rightValue _
  cases h : u leftValue with
  | nil => cases b <;> simp [combine,Block.branch,Proc.choose,h,VertexProof.storeRun,Block.assign,right]
  | cons val xs => cases b <;> cases val <;> simp [combine,Block.branch,Proc.choose,h,VertexProof.storeRun,Block.assign,right]

private theorem opBit : BitResult VertexProof.opCode outBit := pairBit _
  (pairBit _ (pairBit _ (writeBit _ _) (writeBit _ _))
    (afterBits _ (branchBit _ (writeBit _ _) (writeBit _ _) (writeBit _ _))))
  (pairBit _ (binaryBit false) (binaryBit true))

theorem gateGrowth : Growth gate 1 := by
  intro n s hn hs
  let out := VertexProof.opCode.proc.result s
  have current : Fits out n := opStable n s hn hs
  have unit : (out outBit).length=1 := opBit s
  change Fits (Function.update out wires (out wires++out outBit)) (n+1)
  apply fits_update (fits_mono current (by omega))
  simp [unit,current wires]

theorem gatePoly : Poly gate := poly_seq opPoly (append_poly _ _)
theorem circuitPoly : Poly circuit := poly_seq (fieldPoly _ _ _ _ _) (times_poly _ _ _ gatePoly gateGrowth)

theorem consumePoly (expected val : Bool) : Poly (consumeBit expected val) := by
  unfold consumeBit; split
  · exact tail_poly _
  · exact poly_seq (tail_poly _) (bit_poly _ _)
theorem consumeStable (expected val : Bool) : Stable (consumeBit expected val) := by
  unfold consumeBit; split
  · exact tail_stable _
  · exact growth_seq (tail_stable _) (bit_stable _ _)
theorem equalityPoly (b : Bool) : Poly (allValue b) := poly_seq (bit_poly _ _) (poly_seq (assign_poly _ _)
  (poly_seq (times_poly _ _ _ (branch_poly _ poly_skip (consumePoly b false) (consumePoly b true))
    (branch_growth _ stable_skip (consumeStable b false) (consumeStable b true))) poly_skip))

theorem writePoly : Poly writeOutput := by
  let tailBlock := series [Block.tail prec,times prec (Block.push input false),
    branch outBit (Block.push input false) (Block.push input false) (Block.push input true)]
  have h : Poly tailBlock := poly_seq (tail_poly _) (poly_seq (times_poly _ _ _ (push_poly _ _) (push_growth _ _))
    (poly_seq (branch_poly _ (push_poly _ _) (push_poly _ _) (push_poly _ _)) poly_skip))
  exact poly_seq (clear_poly _) (branch_poly _ poly_skip h h)

/-- One coefficient polynomial bounds the execution for every input, also for malformed queries. -/
theorem evaluatorPoly : PolyProc evaluator := poly_seq headerPoly (poly_seq indexPoly (poly_seq argsPoly (poly_seq selectPoly
  (poly_seq (pair_poly _ (branch_poly _ (bit_poly _ _) (equalityPoly false) (equalityPoly true)) circuitPoly)
    (poly_seq writePoly poly_skip)))))

end Ssc.D1.VertexResources


