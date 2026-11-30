-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Aux.polyTime_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:22:42.290883+00:00
-- url     : https://prove2.me/submissions/4a8f8722-a927-4d7f-8cd1-a3cfcbd66f1a

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Mathlib.Computability.TuringMachine.Computable
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString




/-! Owner: fork TOOLS. Clib-level polynomial time of the mission's framing primitives,
and the bridge from Clib to the mission's `PolyTime` (Mathlib TM2). STATEMENTS ARE FIXED. -/

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem polyTime_of_tidy {f : Bits → Bits} (h : ComputableTidilyInPolyTime f encBits encBits) :
    PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)

theorem polyTime_comp {f g : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => g (f x)) :=
  Turing.TM2ComputableInPolyTime.comp_of_polytime hf.some hg.some

theorem polyTime_tee {f : Bits → Bits} (hf : PolyTime f) : PolyTime (fun x => x ++ f x) := by
  obtain ⟨h⟩ := Turing.TM2ComputableInPolyTime.tee hf.some
  exact ⟨{ h with outputsFun := fun a => h.outputsFun a }⟩

def TOOLS_readUnaryImpl (b : Bits) : Option (ℕ × Bits) :=
  if decide (b.idxOf false < b.length) then some (b.idxOf false, b.drop (b.idxOf false + 1)) else none

theorem TOOLS_readUnary_eq (b : Bits) : readUnary b = TOOLS_readUnaryImpl b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a
    · simp [readUnary, TOOLS_readUnaryImpl]
    · simp only [readUnary, ih, TOOLS_readUnaryImpl]
      by_cases h : b.idxOf false < b.length
      · simp [h]
      · simp [h]

theorem readUnary_ptime :
    ComputableTidilyInPolyTime readUnary encBits (encOption (encPair encUnary encBits)) := by
  have : readUnary = TOOLS_readUnaryImpl := funext TOOLS_readUnary_eq
  rw [this]
  unfold TOOLS_readUnaryImpl
  have hl : ComputableTidilyInPolyTime (fun b : Bits => b) encBits (encList encBool) := bitsToList
  have hi : ComputableTidilyInPolyTime (fun b : Bits => b.idxOf false) encBits encUnary :=
    idxOfWithInput hl (const false)
  refine ite' (unary_lt' hi length_bits) ?_ (const none)
  refine (optionSome _).comp (hi.prod ?_)
  refine bitsDropWithInput id' ?_
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hi


theorem frame_ptime : ComputableTidilyInPolyTime frame encBits encBits := by
  unfold frame
  refine bitsAppend (bitsAppend ((bitsReplicate true).comp length_bits) (const [false])) id'

def TOOLS_readFrameImpl (b : Bits) : Option (Bits × Bits) :=
  (readUnary b).elim none (fun p => if decide (p.1 ≤ p.2.length) then some (p.2.take p.1, p.2.drop p.1) else none)

theorem TOOLS_readFrame_eq (b : Bits) : readFrame b = TOOLS_readFrameImpl b := by
  unfold readFrame TOOLS_readFrameImpl
  rcases readUnary b with _ | ⟨n, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : n ≤ rest.length <;> simp [h]

theorem readFrame_ptime :
    ComputableTidilyInPolyTime readFrame encBits (encOption (encPair encBits encBits)) := by
  have : readFrame = TOOLS_readFrameImpl := funext TOOLS_readFrame_eq
  rw [this]
  unfold TOOLS_readFrameImpl
  refine optionElimWithInput readUnary_ptime (const none) ?_
  have hn : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.1)
      (encPair encBits (encPair encUnary encBits)) encUnary := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := (snd _ _).snd'
  refine ite' (unary_le' hn (length_bits.comp hr)) ?_ (const none)
  exact (optionSome _).comp ((bitsTakeWithInput hr hn).prod (bitsDropWithInput hr hn))

def TOOLS_readFramesStep (k : ℕ) (p : Bits × (Bits × Bits)) : Option (List Bits × Bits) :=
  (readFrames k p.2.2).elim none (fun q => some (p.2.1 :: q.1, q.2))

theorem TOOLS_readFrames_succ_eq (k : ℕ) (b : Bits) :
    readFrames (k + 1) b = (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) := by
  simp only [readFrames, TOOLS_readFramesStep]
  rcases readFrame b with _ | ⟨a, rest⟩
  · rfl
  · simp only [Option.elim_some]
    cases h : readFrames k rest <;> simp [h]

theorem readFrames_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (readFrames k) encBits
      (encOption (encPair (encList encBits) encBits)) := by
  induction k with
  | zero =>
    have : readFrames 0 = fun b => some ([], b) := funext fun _ => rfl
    rw [this]
    exact (optionSome _).comp ((const []).prod id')
  | succ k ih =>
    have : readFrames (k + 1) = fun b => (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) :=
      funext (TOOLS_readFrames_succ_eq k)
    rw [this]
    refine optionElimWithInput readFrame_ptime (const none) ?_
    unfold TOOLS_readFramesStep
    have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
        (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
    refine optionElimWithInput (ih.comp hr) (const none) ?_
    have ha : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.1.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (fst _ _).snd'.fst'
    have has : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        (encList encBits) := (snd _ _).fst'
    have ht : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.2)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (snd _ _).snd'
    exact (optionSome _).comp ((cons' ha has).prod ht)

theorem tupleCode_ptime : ComputableTidilyInPolyTime tupleCode (encList encBits) encBits := by
  unfold tupleCode
  exact bitsFlatten (map frame_ptime)

theorem natCode_ptime : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  exact frame_ptime.comp natBits

theorem TOOLS_bitsNat_eq_ofBits (b : Bits) : bitsNat b = ofBits b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    simp only [bitsNat, ofBits, List.foldr_cons] at *
    rw [ih]; cases a <;> simp [Nat.bit] <;> omega

theorem bitsNat_ptime : ComputableTidilyInPolyTime bitsNat encBits encNat := by
  have : bitsNat = ofBits := funext TOOLS_bitsNat_eq_ofBits
  rw [this]; exact bitsToNat

def TOOLS_readNatImpl (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if decide ((bitsNat p.1).bits = p.1) then some (bitsNat p.1, p.2) else none)

theorem TOOLS_readNat_eq (b : Bits) : readNat b = TOOLS_readNatImpl b := by
  unfold readNat TOOLS_readNatImpl
  rcases readFrame b with _ | ⟨pl, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : (bitsNat pl).bits = pl <;> simp [h]

theorem readNat_ptime :
    ComputableTidilyInPolyTime readNat encBits (encOption (encPair encNat encBits)) := by
  have : readNat = TOOLS_readNatImpl := funext TOOLS_readNat_eq
  rw [this]
  unfold TOOLS_readNatImpl
  refine optionElimWithInput readFrame_ptime (const none) ?_
  have hp : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
  have hn := bitsNat_ptime.comp hp
  refine ite' (decide_eq' (natBits.comp hn) hp) ?_ (const none)
  exact (optionSome _).comp (hn.prod hr)

end AMRangeAvoid.Characterization.Clib



namespace AMRangeAvoid.Characterization.Aux.TOOLS
open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem readUnary_rep (n : ℕ) (v : Bits) :
    readUnary (List.replicate n true ++ false :: v) = some (n, v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, readUnary, ih]

theorem readFrame_frame_append (u v : Bits) : readFrame (frame u ++ v) = some (u, v) := by
  unfold readFrame frame
  have : List.replicate u.length true ++ [false] ++ u ++ v =
      List.replicate u.length true ++ false :: (u ++ v) := by simp
  rw [this, readUnary_rep]
  simp

def unframeFirst (c : Bits) : Bits := (readFrame c).elim [] (fun p => p.1)

def reframe (c : Bits) : Bits := (readFrame c).elim [] (fun p => frame p.1 ++ frame p.2)

def reframe2 (c : Bits) : Bits :=
  (readFrame c).elim [] (fun p => (readFrame p.2).elim [] (fun q => frame q.1 ++ frame q.2))

theorem unframeFirst_ptime : ComputableTidilyInPolyTime unframeFirst encBits encBits := by
  unfold unframeFirst
  exact optionElimWithInput readFrame_ptime (const []) ((snd _ _).fst')

theorem reframe_ptime : ComputableTidilyInPolyTime reframe encBits encBits := by
  unfold reframe
  exact optionElimWithInput readFrame_ptime (const [])
    (bitsAppend (frame_ptime.comp (snd _ _).fst') (frame_ptime.comp (snd _ _).snd'))

theorem reframe2_ptime : ComputableTidilyInPolyTime reframe2 encBits encBits := by
  unfold reframe2
  refine optionElimWithInput readFrame_ptime (const []) ?_
  exact optionElimWithInput (readFrame_ptime.comp (snd _ _).snd') (const [])
    (bitsAppend (frame_ptime.comp (snd _ _).fst') (frame_ptime.comp (snd _ _).snd'))

end AMRangeAvoid.Characterization.Aux.TOOLS

namespace AMRangeAvoid.Characterization.Aux
open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib Aux.TOOLS

theorem TOOLS_polyTime_pair {a b : Bits → Bits} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime (fun x => tupleCode [a x, b x]) := by
  have hA : PolyTime (fun c => a (unframeFirst c)) := polyTime_comp (polyTime_of_tidy unframeFirst_ptime) ha
  have hB : PolyTime (fun c => b (unframeFirst c)) := polyTime_comp (polyTime_of_tidy unframeFirst_ptime) hb
  have h1 : PolyTime frame := polyTime_of_tidy frame_ptime
  have h2 := polyTime_comp h1 (polyTime_tee hA)
  have h3 := polyTime_comp h2 (polyTime_of_tidy reframe_ptime)
  have h4 := polyTime_comp h3 (polyTime_tee hB)
  have h5 := polyTime_comp h4 (polyTime_of_tidy reframe2_ptime)
  convert h5 using 1
  funext x
  have e1 : unframeFirst (frame x) = x := by
    simpa [unframeFirst] using congrArg (fun o => Option.elim o [] (fun p => p.1))
      (readFrame_frame_append x [])
  have e2 : reframe (frame x ++ a x) = frame x ++ frame (a x) := by
    simp [reframe, readFrame_frame_append]
  have e3 : unframeFirst (frame x ++ frame (a x)) = x := by
    simp [unframeFirst, readFrame_frame_append]
  have e4 : reframe2 (frame x ++ frame (a x) ++ b x) = frame (a x) ++ frame (b x) := by
    rw [List.append_assoc]
    simp [reframe2, readFrame_frame_append]
  simp only [e1, e2, e3, e4, tupleCode]
  simp

end AMRangeAvoid.Characterization.Aux


open AMRangeAvoid.Characterization in
theorem solution {a b : Bits → Bits} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime (fun x => tupleCode [a x, b x]) :=
  AMRangeAvoid.Characterization.Aux.TOOLS_polyTime_pair ha hb
