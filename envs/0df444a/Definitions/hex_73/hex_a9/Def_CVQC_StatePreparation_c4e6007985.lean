-- Prove2me | Definitions.hex_73.hex_a9.Def_CVQC_StatePreparation_c4e6007985
-- name    : CVQC_StatePreparation_c4e6007985
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T21:02:35.28894+00:00
-- url     : https://prove2.me/theorems/73a96ac0-6173-501d-9739-6d81b819df7d
-- title:
--   Source gate compilation and short native readout
-- statement:
--   - **Source Gate Compiler.** The metadata shared by every source gate in the exact real compiler.
--   - **HN Short Readout.** A second register shorter than nine bits can only score on the group item. This also handles a strategy with an empty second readout.
--
--   The corresponding formal source files are [Lem_QSampVerif_SourceGateCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceGateCompiler.lean), [Lem_QSampVerif_HNShortReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNShortReadout.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_SourceGateCompiler.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_26.hex_4d.Def_CVQC_StatePreparation_20e234b2c0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_SourceGateCompiler


set_option autoImplicit false

namespace QSampVerif.SourceGateCompiler

open QAlgorithms.Complexity RealCompilerLayout TicketWordAssembly

/-- The metadata shared by every source gate in the exact real compiler. -/
def header (n bits : ℕ) (tCode : Str) : Str := tup [unary n, unary bits, tCode]

/-- One normalized source record, paired with the shared compiler metadata. -/
def request {n : ℕ} (bits : ℕ) (tCode : Str) (g : Instr n) : Str :=
  tup [header n bits tCode, SourceGateRecords.gateRecord g]

private theorem cvqcPrivate1_readThree_polytime :
    ∃ f : Fin 3 → Str → Str, (∀ j, PolyTimeComputable (f j)) ∧
      ∀ (x y z : Str) (j : Fin 3), f j (tup [x, y, z]) = ![x, y, z] j := by
  obtain ⟨f₀, h₀, hs₀⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨f₁, h₁, hs₁⟩ := TupleFieldEmitter.extractField_polytime 1
  obtain ⟨f₂, h₂, hs₂⟩ := TupleFieldEmitter.extractField_polytime 2
  refine ⟨![f₀, f₁, f₂], ?_, ?_⟩
  · intro j
    fin_cases j <;> assumption
  · intro x y z j
    fin_cases j
    · exact hs₀ [] rfl x (tup [y, z])
    · have ht : tup [x, y, z] = tup [x] ++ selfDelim y ++ tup [z] := by simp [tup, List.append_assoc]
      simpa [ht] using hs₁ [x] rfl y (tup [z])
    · have ht : tup [x, y, z] = tup [x, y] ++ selfDelim z ++ [] := by simp [tup, List.append_assoc]
      simpa [ht] using hs₂ [x, y] rfl z []

private structure cvqcPrivate1_Fields where
  headerField : Fin 3 → Str → Str
  gateField : Fin 3 → Str → Str
  headerTime : ∀ j, PolyTimeComputable (headerField j)
  gateTime : ∀ j, PolyTimeComputable (gateField j)
  headerSpec : ∀ (n bits : ℕ) (tCode gate : Str) (j : Fin 3),
    headerField j (tup [header n bits tCode, gate]) = ![unary n, unary bits, tCode] j
  gateSpec : ∀ (param : Str) (op i k : ℕ) (j : Fin 3),
    gateField j (tup [param, SourceGateRecords.record op i k]) = ![unary op, unary i, unary k] j

private theorem cvqcPrivate1_fields_nonempty : Nonempty cvqcPrivate1_Fields := by
  obtain ⟨pick, hPick, hp⟩ := cvqcPrivate1_readThree_polytime
  obtain ⟨readHeader, hHeader, hh⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨readGate, hGate, hg⟩ := TupleFieldEmitter.extractField_polytime 1
  refine ⟨⟨fun j => pick j ∘ readHeader, fun j => pick j ∘ readGate,
    fun j => (hPick j).comp hHeader, fun j => (hPick j).comp hGate, ?_, ?_⟩⟩
  · intro n bits tCode gate j
    have hCode : tup [header n bits tCode, gate] = tup [] ++ selfDelim (header n bits tCode) ++ tup [gate] := rfl
    change pick j (readHeader (tup [header n bits tCode, gate])) = _
    rw [hCode, hh [] rfl, header, hp]
  · intro param op i k j
    have hCode : tup [param, SourceGateRecords.record op i k] =
        tup [param] ++ selfDelim (SourceGateRecords.record op i k) ++ [] := by simp [tup]
    change pick j (readGate (tup [param, SourceGateRecords.record op i k])) = _
    rw [hCode, hg [param] rfl, SourceGateRecords.record, hp]

private def cvqcPrivate1_terminate (F : Str → Str) : Str → Str := affineField 1 0 ∘ F

private theorem cvqcPrivate1_terminate_polytime {f : Str → Str} (hf : PolyTimeComputable f) : PolyTimeComputable (cvqcPrivate1_terminate f) :=
  (affineField_polytime 1 0).comp hf

private theorem cvqcPrivate1_terminate_spec {f : Str → Str} {w : Str} {n : ℕ} (h : f w = unary n) :
    cvqcPrivate1_terminate f w = encNat n := by
  change affineField 1 0 (f w) = _
  rw [h, affineField_spec, Nat.one_mul, Nat.add_zero]

private def cvqcPrivate1_scaleBits := StringTransducers.rewriteBits [] [] (fun _ => unary 3)

private theorem cvqcPrivate1_scaleBits_spec (bits : ℕ) : cvqcPrivate1_scaleBits (unary bits) = unary (3 * bits) := by
  induction bits with
  | zero => rfl
  | succ bits ih =>
    change (unary (bits + 1)).flatMap (fun _ => unary 3) ++ [] = unary (3 * (bits + 1))
    rw [List.append_nil]
    change unary 3 ++ (unary bits).flatMap (fun _ => unary 3) = _
    have hTail : (unary bits).flatMap (fun _ => unary 3) = unary (3 * bits) := by
      simpa [cvqcPrivate1_scaleBits, StringTransducers.rewriteBits] using ih
    rw [hTail, Nat.mul_succ, Nat.add_comm (3 * bits)]
    exact (List.replicate_add 3 (3 * bits) true).symm

private def cvqcPrivate1_workspace (F : cvqcPrivate1_Fields) (offset : ℕ) :=
  affineField 1 offset ∘ (fun w => F.headerField 0 w ++ cvqcPrivate1_scaleBits (F.headerField 1 w))

private theorem cvqcPrivate1_workspace_polytime (F : cvqcPrivate1_Fields) (offset : ℕ) : PolyTimeComputable (cvqcPrivate1_workspace F offset) := by
  have hs : PolyTimeComputable cvqcPrivate1_scaleBits := StringTransducers.rewriteBits_polytime ..
  exact (affineField_polytime 1 offset).comp ((F.headerTime 0).append (hs.comp (F.headerTime 1)))

private theorem cvqcPrivate1_workspace_spec (F : cvqcPrivate1_Fields) (offset n bits : ℕ) (tCode gate : Str) :
    cvqcPrivate1_workspace F offset (tup [header n bits tCode, gate]) = encNat (n + 3 * bits + offset) := by
  change affineField 1 offset (F.headerField 0 (tup [header n bits tCode, gate]) ++
    cvqcPrivate1_scaleBits (F.headerField 1 (tup [header n bits tCode, gate]))) = _
  rw [F.headerSpec, F.headerSpec]
  change affineField 1 offset (unary n ++ cvqcPrivate1_scaleBits (unary bits)) = _
  rw [cvqcPrivate1_scaleBits_spec, show unary n ++ unary (3 * bits) = unary (n + 3 * bits) from (List.replicate_add ..).symm,
    affineField_spec, Nat.one_mul]

private def cvqcPrivate1_wireTriple {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin n where
  toFun := ![a, b, c]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

private theorem cvqcPrivate1_phaseWord_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    (RealInstr.czWord (0 : Fin 3) 1 2 ++ RealInstr.cxWord 0 1 2).map (RealInstr.embed wire) =
      RealInstr.czWord (wire 0) (wire 1) (wire 2) ++ RealInstr.cxWord (wire 0) (wire 1) (wire 2) := rfl

private theorem cvqcPrivate1_flipWord_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    (RealInstr.xWord (0 : Fin 3) 1 2).map (RealInstr.embed wire) = RealInstr.xWord (wire 0) (wire 1) (wire 2) := rfl

private theorem cvqcPrivate1_cnotWord_map {n : ℕ} (wire : Fin 3 ↪ Fin n) :
    (RealInstr.cxWord (0 : Fin 3) 1 2).map (RealInstr.embed wire) = RealInstr.cxWord (wire 0) (wire 1) (wire 2) := rfl

private theorem cvqcPrivate1_zero_spec (n bits : ℕ) : (ambientZero n bits).val = n + 3 * bits + 7 := by
  simp only [ambientZero_val]
  omega

private theorem cvqcPrivate1_spare_spec (n bits : ℕ) : (ambientSpare n bits).val = n + 3 * bits + 8 := by
  simp only [ambientSpare_val]
  omega

private theorem cvqcPrivate1_hCode_polytime (F : cvqcPrivate1_Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i : Fin n),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.h i)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.h i)) := by
  let f := (fun w : Str => false :: w) ∘ cvqcPrivate1_terminate (F.gateField 1)
  have hTag : PolyTimeComputable (fun w : Str => false :: w) := StringTransducers.prepend_polytime [false]
  refine ⟨f, hTag.comp (cvqcPrivate1_terminate_polytime (F.gateTime 1)), fun n bits tWord i => ?_⟩
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.h i)
  have hWire : F.gateField 1 w = unary i.val := F.gateSpec _ 0 i.val 0 1
  change false :: cvqcPrivate1_terminate (F.gateField 1) w = _
  rw [cvqcPrivate1_terminate_spec hWire]
  simp [compileRealInstr, PhysicalEmitter.encodeWord, PhysicalEmitter.encodeGate]

private theorem cvqcPrivate1_sCode_polytime (F : cvqcPrivate1_Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i : Fin n),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.s i)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.s i)) := by
  let field : Fin 3 → Str → Str := ![cvqcPrivate1_terminate (F.gateField 1), cvqcPrivate1_terminate (F.headerField 0), cvqcPrivate1_workspace F 8]
  have hField (j : Fin 3) : PolyTimeComputable (field j) := by
    fin_cases j
    · exact cvqcPrivate1_terminate_polytime (F.gateTime 1)
    · exact cvqcPrivate1_terminate_polytime (F.headerTime 0)
    · exact cvqcPrivate1_workspace_polytime F 8
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime field hField
    (RealInstr.czWord (0 : Fin 3) 1 2 ++ RealInstr.cxWord 0 1 2)
  refine ⟨f, hf, fun n bits tWord i => ?_⟩
  let wires := cvqcPrivate1_wireTriple (ambientData n bits i) (ambientPhase n bits) (ambientSpare n bits)
    (ambientData_ne_phase n bits i) (ambientData_ne_spare n bits i) (ambientPhase_ne_spare n bits)
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.s i)
  have hFields (j : Fin 3) : field j w = encNat (wires j).val := by
    fin_cases j
    · exact cvqcPrivate1_terminate_spec (show F.gateField 1 w = unary i.val from F.gateSpec _ 1 i.val 0 1)
    · exact cvqcPrivate1_terminate_spec (show F.headerField 0 w = unary n from F.headerSpec _ _ _ _ 0)
    · change cvqcPrivate1_workspace F 8 (tup [header n bits (PhysicalEmitter.encodeWord tWord), _]) = encNat (ambientSpare n bits).val
      rw [cvqcPrivate1_workspace_spec, cvqcPrivate1_spare_spec]
  rw [hs w _ wires hFields, cvqcPrivate1_phaseWord_map]
  rfl

private theorem cvqcPrivate1_xCode_polytime (F : cvqcPrivate1_Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i : Fin n),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.x i)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.x i)) := by
  let field : Fin 3 → Str → Str := ![cvqcPrivate1_terminate (F.gateField 1), cvqcPrivate1_workspace F 7, cvqcPrivate1_workspace F 8]
  have hField (j : Fin 3) : PolyTimeComputable (field j) := by
    fin_cases j
    · exact cvqcPrivate1_terminate_polytime (F.gateTime 1)
    · exact cvqcPrivate1_workspace_polytime F 7
    · exact cvqcPrivate1_workspace_polytime F 8
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime field hField (RealInstr.xWord (0 : Fin 3) 1 2)
  refine ⟨f, hf, fun n bits tWord i => ?_⟩
  have hZero : ambientData n bits i ≠ ambientZero n bits :=
    fun e => ambientData_not_mem_blank n bits i (e ▸ ambientZero_mem_blank n bits)
  let wires := cvqcPrivate1_wireTriple (ambientData n bits i) (ambientZero n bits) (ambientSpare n bits)
    hZero (ambientData_ne_spare n bits i) (ambientZero_ne_spare n bits)
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.x i)
  have hFields (j : Fin 3) : field j w = encNat (wires j).val := by
    fin_cases j
    · exact cvqcPrivate1_terminate_spec (show F.gateField 1 w = unary i.val from F.gateSpec _ 3 i.val 0 1)
    · change cvqcPrivate1_workspace F 7 (tup [header n bits (PhysicalEmitter.encodeWord tWord), _]) = encNat (ambientZero n bits).val
      rw [cvqcPrivate1_workspace_spec, cvqcPrivate1_zero_spec]
    · change cvqcPrivate1_workspace F 8 (tup [header n bits (PhysicalEmitter.encodeWord tWord), _]) = encNat (ambientSpare n bits).val
      rw [cvqcPrivate1_workspace_spec, cvqcPrivate1_spare_spec]
  rw [hs w _ wires hFields, cvqcPrivate1_flipWord_map]
  rfl

private theorem cvqcPrivate1_cnotCode_polytime (F : cvqcPrivate1_Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i j : Fin n) (h : i ≠ j),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.cnot i j h)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.cnot i j h)) := by
  let field : Fin 3 → Str → Str := ![cvqcPrivate1_terminate (F.gateField 1), cvqcPrivate1_terminate (F.gateField 2), cvqcPrivate1_workspace F 8]
  have hField (j : Fin 3) : PolyTimeComputable (field j) := by
    fin_cases j
    · exact cvqcPrivate1_terminate_polytime (F.gateTime 1)
    · exact cvqcPrivate1_terminate_polytime (F.gateTime 2)
    · exact cvqcPrivate1_workspace_polytime F 8
  obtain ⟨f, hf, hs⟩ := fixedWordFromWires_polytime field hField (RealInstr.cxWord (0 : Fin 3) 1 2)
  refine ⟨f, hf, fun n bits tWord i j h => ?_⟩
  let wires := cvqcPrivate1_wireTriple (ambientData n bits i) (ambientData n bits j) (ambientSpare n bits)
    ((ambientData n bits).injective.ne h) (ambientData_ne_spare n bits i) (ambientData_ne_spare n bits j)
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.cnot i j h)
  have hFields (k : Fin 3) : field k w = encNat (wires k).val := by
    fin_cases k
    · exact cvqcPrivate1_terminate_spec (show F.gateField 1 w = unary i.val from F.gateSpec _ 4 i.val j.val 1)
    · exact cvqcPrivate1_terminate_spec (show F.gateField 2 w = unary j.val from F.gateSpec _ 4 i.val j.val 2)
    · change cvqcPrivate1_workspace F 8 (tup [header n bits (PhysicalEmitter.encodeWord tWord), _]) = encNat (ambientSpare n bits).val
      rw [cvqcPrivate1_workspace_spec, cvqcPrivate1_spare_spec]
  rw [hs w _ wires hFields, cvqcPrivate1_cnotWord_map]
  rfl

private theorem cvqcPrivate1_tCode_polytime (F : cvqcPrivate1_Fields) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (i : Fin n),
      f (request bits (PhysicalEmitter.encodeWord tWord) (.t i)) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord (.t i)) := by
  obtain ⟨relocate, hr, hs⟩ := DynamicWirePlacement.relocateWord_polytime
  let nField := cvqcPrivate1_terminate (F.headerField 0)
  let bField := cvqcPrivate1_terminate (F.headerField 1)
  let iField := cvqcPrivate1_terminate (F.gateField 1)
  let tField := F.headerField 2
  let input (w : Str) := nField w ++ (bField w ++ (iField w ++ tField w))
  have hInput : PolyTimeComputable input := (cvqcPrivate1_terminate_polytime (F.headerTime 0)).append
    ((cvqcPrivate1_terminate_polytime (F.headerTime 1)).append ((cvqcPrivate1_terminate_polytime (F.gateTime 1)).append (F.headerTime 2)))
  refine ⟨relocate ∘ input, hr.comp hInput, fun n bits tWord i => ?_⟩
  let w := request bits (PhysicalEmitter.encodeWord tWord) (.t i)
  have hN : nField w = encNat n := cvqcPrivate1_terminate_spec (show F.headerField 0 w = unary n from F.headerSpec _ _ _ _ 0)
  have hB : bField w = encNat bits := cvqcPrivate1_terminate_spec (show F.headerField 1 w = unary bits from F.headerSpec _ _ _ _ 1)
  have hI : iField w = encNat i.val := cvqcPrivate1_terminate_spec (show F.gateField 1 w = unary i.val from F.gateSpec _ 2 i.val 0 1)
  have hT : tField w = PhysicalEmitter.encodeWord tWord := F.headerSpec _ _ _ _ 2
  change relocate (nField w ++ (bField w ++ (iField w ++ tField w))) = _
  rw [hN, hB, hI, hT]
  exact hs n bits i tWord

private theorem cvqcPrivate1_pack_polytime (fields : List (Str → Str)) (hField : ∀ f ∈ fields, PolyTimeComputable f) :
    PolyTimeComputable (fun w => tup (fields.map fun f => f w)) := by
  induction fields with
  | nil =>
    have hEmpty : StringTransducers.rewriteBits [] [] (fun _ => []) = fun _ => [] := by
      funext w
      simp [StringTransducers.rewriteBits]
    have h := StringTransducers.rewriteBits_polytime ([] : Str) [] (fun _ => [])
    rw [hEmpty] at h
    exact h
  | cons f fields ih =>
    have hFirst := StringTransducers.selfDelim_polytime.comp (hField f List.mem_cons_self)
    have hTail := ih (fun g hg => hField g (List.mem_cons_of_mem _ hg))
    exact hFirst.append hTail

private theorem cvqcPrivate1_selectFive_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (a b c d e : Str) (tag : Fin 5), f (encNat tag.val ++ tup [a, b, c, d, e]) = ![a, b, c, d, e] tag := by
  obtain ⟨f, hf, hs⟩ := TupleFieldEmitter.extractFieldWithIndex_polytime 4
  refine ⟨f, hf, fun a b c d e tag => ?_⟩
  fin_cases tag
  · simpa [tup, List.append_assoc] using hs [] (by decide) a (tup [b, c, d, e])
  · simpa [tup, List.append_assoc] using hs [a] (by simp) b (tup [c, d, e])
  · simpa [tup, List.append_assoc] using hs [a, b] (by simp) c (tup [d, e])
  · simpa [tup, List.append_assoc] using hs [a, b, c] (by simp) d (tup [e])
  · simpa [tup, List.append_assoc] using hs [a, b, c, d] (by simp) e []

/-- Compile each published source instruction at arbitrary register width and ticket
precision, using the provided local T word. -/
theorem compileGate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n bits : ℕ) (tWord : List (RealInstr (width bits))) (g : Instr n),
      f (request bits (PhysicalEmitter.encodeWord tWord) g) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord g) := by
  obtain ⟨F⟩ := cvqcPrivate1_fields_nonempty
  obtain ⟨h, hh, hs⟩ := cvqcPrivate1_hCode_polytime F
  obtain ⟨s, hS, ss⟩ := cvqcPrivate1_sCode_polytime F
  obtain ⟨t, hT, ts⟩ := cvqcPrivate1_tCode_polytime F
  obtain ⟨x, hX, xs⟩ := cvqcPrivate1_xCode_polytime F
  obtain ⟨cx, hCX, cxs⟩ := cvqcPrivate1_cnotCode_polytime F
  obtain ⟨choose, hChoose, hc⟩ := cvqcPrivate1_selectFive_polytime
  let opcode := cvqcPrivate1_terminate (F.gateField 0)
  let pack (w : Str) := tup [h w, s w, t w, x w, cx w]
  have hOpcode : PolyTimeComputable opcode := cvqcPrivate1_terminate_polytime (F.gateTime 0)
  have hPack : PolyTimeComputable pack := cvqcPrivate1_pack_polytime [h, s, t, x, cx] (by simp [hh, hS, hT, hX, hCX])
  refine ⟨choose ∘ (fun w => opcode w ++ pack w), hChoose.comp (hOpcode.append hPack), fun n bits tWord g => ?_⟩
  let w := request bits (PhysicalEmitter.encodeWord tWord) g
  change choose (opcode w ++ tup [h w, s w, t w, x w, cx w]) = _
  cases g with
  | h i =>
    have hop : opcode w = encNat 0 := cvqcPrivate1_terminate_spec (F.gateSpec _ 0 i.val 0 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 0).trans (hs n bits tWord i)
  | s i =>
    have hop : opcode w = encNat 1 := cvqcPrivate1_terminate_spec (F.gateSpec _ 1 i.val 0 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 1).trans (ss n bits tWord i)
  | t i =>
    have hop : opcode w = encNat 2 := cvqcPrivate1_terminate_spec (F.gateSpec _ 2 i.val 0 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 2).trans (ts n bits tWord i)
  | x i =>
    have hop : opcode w = encNat 3 := cvqcPrivate1_terminate_spec (F.gateSpec _ 3 i.val 0 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 3).trans (xs n bits tWord i)
  | cnot i j hNe =>
    have hop : opcode w = encNat 4 := cvqcPrivate1_terminate_spec (F.gateSpec _ 4 i.val j.val 0)
    rw [hop]
    exact (hc (h w) (s w) (t w) (x w) (cx w) 4).trans (cxs n bits tWord i j hNe)

private def cvqcPrivate1_removeDelimiter := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])

private theorem cvqcPrivate1_removeDelimiter_spec (n : ℕ) : cvqcPrivate1_removeDelimiter (encNat n) = unary n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: cvqcPrivate1_removeDelimiter (encNat n) = true :: unary n
    rw [ih]

/-- Compile the shared header, including the complete amplified T approximation, directly
from the verifier's published input. -/
theorem header_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) =
      header C.n (targetTicketBits lam C) (PhysicalEmitter.encodeWord (amplifiedTWord (targetTicketBits lam C))) := by
  obtain ⟨readWidth, hWidth, hw⟩ := UniformTargetCode.inputWidth_polytime
  obtain ⟨readBits, hBits, hb⟩ := TicketPrecisionEmitter.targetTicketBits_polytime
  obtain ⟨amp, hAmp, ha⟩ := TicketReflectionSerializer.effectiveAmplifiedCode_polytime
  let w := cvqcPrivate1_removeDelimiter ∘ readWidth
  let b := cvqcPrivate1_removeDelimiter ∘ readBits
  let t := amp ∘ b
  have hRemove : PolyTimeComputable cvqcPrivate1_removeDelimiter := StringTransducers.rewriteBits_polytime ..
  have hpW : PolyTimeComputable w := hRemove.comp hWidth
  have hpB : PolyTimeComputable b := hRemove.comp hBits
  have hpT : PolyTimeComputable t := hAmp.comp hpB
  have hp := cvqcPrivate1_pack_polytime [w, b, t] (by simp [hpW, hpB, hpT])
  refine ⟨fun input => tup [w input, b input, t input], hp, fun lam C => ?_⟩
  have hBitsLower : 3 ≤ targetTicketBits lam C := by unfold targetTicketBits realCompilerTicketBits; omega
  have hW : w (commonInput lam C) = unary C.n := by
    change cvqcPrivate1_removeDelimiter (readWidth (commonInput lam C)) = _
    rw [hw, cvqcPrivate1_removeDelimiter_spec]
  have hB : b (commonInput lam C) = unary (targetTicketBits lam C) := by
    change cvqcPrivate1_removeDelimiter (readBits (commonInput lam C)) = _
    rw [hb, cvqcPrivate1_removeDelimiter_spec]
  have hT : t (commonInput lam C) = PhysicalEmitter.encodeWord (amplifiedTWord (targetTicketBits lam C)) := by
    change amp (b (commonInput lam C)) = _
    rw [hB, ha _ hBitsLower]
  change tup [w (commonInput lam C), b (commonInput lam C), t (commonInput lam C)] = _
  rw [hW, hB, hT, header]

end QSampVerif.SourceGateCompiler

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNShortReadout


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

theorem fixedTrial_score_short_readout {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (h : second.outW.length < T.second.answerBits) :
    (T.questionSet width decode).testScore S κ L first second ψ = 0 := by
  have hReject (a : Str) (r : Qubits second.outW.length) : T.acceptsReport a (List.ofFn r) = false := by
    simp [Trial.acceptsReport, Trial.accepts, Nat.not_le.mpr h]
  rw [fixedTrial_score_expand (decode := decode)]
  simp only [fixedTrialBranchScore, hReject, Bool.false_eq_true, if_false, Finset.sum_const_zero, mul_zero]

private theorem cvqcPrivate2_wrappedMixed_answerBits (w : Axis) (axes : Fin 9 → Axis) (c b : Bool) :
    (wrapConsistency (mixedBasis w axes) c b).second.answerBits = 9 := by
  cases c <;> cases b <;> rfl

theorem sourceTrial_second_answerBits_of_nonGroup (c : SourceTestCoins) (h : c.item ≠ 0) :
    (sourceTrial c).second.answerBits = 9 := by
  unfold sourceTrial cliffordTrial
  rw [if_neg h]
  split
  · rfl
  · split
    · rfl
    · split
      · exact cvqcPrivate2_wrappedMixed_answerBits _ _ _ _
      · split
        · rfl
        · exact cvqcPrivate2_wrappedMixed_answerBits _ _ _ _

/-- A second register shorter than nine bits can only score on the group
item. This also handles a strategy with an empty second readout. -/
theorem sampledCliffordScore_short_readout {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder) (h : second.outW.length < 9) :
    sampledCliffordScore S κ L (bits + 120) first second ψ decode ≤
      (1 / 6 + ((2 : ℝ) ^ bits)⁻¹) * bornWeight ψ := by
  let f (i : Fin 6) (_ _ : Bool) : ℝ := if i = 0 then bornWeight ψ else 0
  have hPoint (c : SourceTestCoins) :
      ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ ≤
        f c.item c.pairing c.component := by
    by_cases hc : c.item = 0
    · simpa only [f, hc, if_true] using
        ((sourceTrial c).questionSet _ decode).testScore_bounds S κ L first second ψ |>.2
    · have hz := fixedTrial_score_short_readout (sourceTrial c) S κ L (Question.frameWidth 9) first second ψ decode
        (by rwa [sourceTrial_second_answerBits_of_nonGroup c hc])
      simp [f, hc, hz]
  have hid : idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode ≤ bornWeight ψ / 6 := by
    unfold idealCliffordScore
    calc
      _ ≤ (Fintype.card SourceTestCoins : ℝ)⁻¹ * ∑ c : SourceTestCoins, f c.item c.pairing c.component :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hPoint c) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = _ := by
        rw [cliffordMainCoins_mean, Fin.sum_univ_six]
        simp [f]
        ring
  have hSample := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first second ψ decode)).2
  linarith

end QSampVerif.HNTest

end


