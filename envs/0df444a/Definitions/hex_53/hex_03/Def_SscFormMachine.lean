-- Prove2me | Definitions.hex_53.hex_03.Def_SscFormMachine
-- name    : SscFormMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:57.907599+00:00
-- url     : https://prove2.me/theorems/53038427-ac0f-5ec7-b6d4-469f246a8133
-- title:
--   A streaming evaluator for packet port forms
-- statement:
--   The word program reads a list of address-coefficient pairs and adds the coefficients whose incident bits are set.

import Definitions.hex_a7.hex_b4.Def_SscWordInstructions
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec

namespace Ssc.D1.FormMachine

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def header : List WordOp := [⟨BinaryWord.unaryValue,7,0,0⟩,⟨BinaryWord.unaryRest,0,0,0⟩,⟨BinaryWord.copy,4,3,3⟩]
def row : List WordOp := [⟨BinaryWord.unaryValue,5,0,0⟩,⟨BinaryWord.unaryRest,0,0,0⟩,⟨BinaryWord.atIndex,6,1,5⟩,
  ⟨BinaryWord.take,5,0,2⟩,⟨BinaryWord.drop,0,0,2⟩]

def adding {v} (K : Kernel v) (b : Bool) : Block (v+32) := if b then call K (.ring .add 4 4 5) else skip

def step {v} (K : Kernel v) := seq (words K row) (WordArithmetic.select (publicPort v 6) (adding K))

theorem safe {v} (K : Kernel v) : publicPort v 7∉(step K).writes := by
  simp [step,seq,WordArithmetic.select,branch,adding,skip,wordWrites,callWrites,dest,row] <;> decide

def loop {v} (K : Kernel v) := times (publicPort v 7) (step K) (safe K)
def program {v} (K : Kernel v) := seq (words K header) (loop K)

private theorem stepStable {v} (K : Kernel v) : Stable (step K) := by
  have r : Stable (words K row) := wordStable K row (by
    intro x hx; simp [row] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact BinaryWord.valueStable
    · exact BinaryWord.restStable
    · exact BinaryWord.indexStable
    · exact WordChunk.stable
    · exact BinaryWord.dropStable)
  have a (b : Bool) : Stable (adding K b) := by
    cases b
    · exact stable_skip
    · exact KernelIterations.ringStable K .add 4 4 5
  exact growth_seq r (WordArithmetic.selectGrowth _ _ a)

theorem stable {v} (K : Kernel v) : Stable (program K) := by
  have h : Stable (words K header) := wordStable K header (by
    intro x hx; simp [header] at hx; rcases hx with rfl|rfl|rfl
    · exact BinaryWord.valueStable
    · exact BinaryWord.restStable
    · exact assign_stable _ _)
  exact growth_seq h (times_stable _ _ (safe K) (stepStable K))

theorem polynomial {v} (K : Kernel v) : Poly (program K) := by
  have a (b : Bool) : Poly (adding K b) := by
    cases b
    · exact poly_skip
    · exact callPoly K (.ring .add 4 4 5)
  have stepP : Poly (step K) := poly_seq (WordPlan.polynomial K _) (WordArithmetic.selectPoly _ _ a)
  exact poly_seq (WordPlan.polynomial K _) (times_poly _ _ (safe K) stepP (stepStable K))

theorem countWord (n : ℕ) (rest y : List Bool) :
    BinaryWord.unaryValue.eval (TapeCodec.natural.write n++rest) y=List.replicate n true := by
  simp [BinaryWord.unaryValue,TapeCodec.natural,List.append_assoc,PackedNat.splitCode]

theorem restWord (n : ℕ) (rest y : List Bool) :
    BinaryWord.unaryRest.eval (TapeCodec.natural.write n++rest) y=rest := by
  simp [BinaryWord.unaryRest,TapeCodec.natural,List.append_assoc,PackedNat.splitCode]

theorem headerView (v : View) (n : ℕ) (rest : List Bool) (raw : v 0=TapeCodec.natural.write n++rest) :
    let t := simulate header v
    t 0=rest ∧ t 7=List.replicate n true ∧ t 4=v 3 := by
  simp (disch := decide) [simulate,header,WordOp.eval,BinaryWord.copy,raw,countWord,restWord,Function.update_of_ne]

theorem rowView (v : View) (j : ℕ) (value tail : List Bool) (raw : v 0=TapeCodec.natural.write j++(value++tail))
    (width : (v 2).length=value.length) :
    let t := simulate row v
    t 0=tail ∧ t 5=value ∧ t 6=[(v 1)[j]?.getD false] := by
  simp (disch := decide) [simulate,row,WordOp.eval,BinaryWord.atIndex,BinaryWord.take,BinaryWord.drop,raw,countWord,restWord,
    width,WordChunk.readPrefix,List.drop_append_length,Function.update_of_ne]

end Ssc.D1.FormMachine


