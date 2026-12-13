-- Prove2me | Definitions.hex_1e.hex_d0.Def_DSubmissionAdaptiveNativeExplicitChartRepresentative
-- name    : DSubmissionAdaptiveNativeExplicitChartRepresentative
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:00:48.508819+00:00
-- url     : https://prove2.me/theorems/1ed0d4b6-8430-51ec-9e6e-1d5cf763ba46
-- title:
--   D module Submission.AdaptiveNative.ExplicitChartRepresentative
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_fa.hex_1f.Def_DSubmissionAdaptiveNativeAdaptiveProductChart
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Connect the verified letter-tape program to the product chart -/

namespace AdaptiveDFT.ExplicitChartRepresentative

open AdaptiveProductChart AdaptiveLabelFrames ExplicitChartRepresentativeRAM
open OAI.PowerSaving OAI.PowerSaving.RAM Finset
open scoped BigOperators

noncomputable section

def blockTape {a : ℕ} (z : Block a) : Tape ℕ := ⟨a, fun i => (z i).val⟩

theorem letterWord_lt {a : ℕ} (j : Letter a) : Preparation.letterWord j < a+2 := by
  rcases j with _ | (_ | u)
  · simp [Preparation.letterWord]
  · simp [Preparation.letterWord]
  · simp only [Preparation.letterWord]
    have := u.isLt
    omega

theorem blockTape_look {a : ℕ} (z : Block a) (u : Fin a) :
    (blockTape z).look u.val 0 = (z u).val := by
  rw [Tape.look_of_lt _ _ u.isLt]
  rfl

theorem blockTape_bits {a : ℕ} (z : Block a) : bitTape (blockTape z) := by
  intro i hi
  rw [blockTape_look z ⟨i,hi⟩]
  exact Nat.le_of_lt_succ (z ⟨i,hi⟩).val_lt

theorem sum_agrees {a : ℕ} (z : Block a) :
    (prefixSum (blockTape z) a : Bit) = ∑ i, z i := by
  rw [prefixSum, ← Fin.sum_univ_eq_sum_range]
  push_cast
  simp [blockTape_look]

theorem raw_agrees {a : ℕ} (z : Block a) (j : Letter a) :
    raw (blockTape z) (prefixSum (blockTape z) a) (Preparation.letterWord j) =
      (rawMask z j).val := by
  rcases j with _ | (_ | u)
  · change prefixSum (blockTape z) a % 2 = (∑ i, z i).val
    rw [← ZMod.val_natCast, sum_agrees]
  · simp [raw, rawMask, blockTape, Preparation.letterWord, ZMod.val_zero]
  · have h : u.val + 1 < a + 1 := Nat.add_lt_add_right u.isLt _
    simp [raw, rawMask, blockTape, Preparation.letterWord, h, Tape.look, u.isLt]

/-- Numeric RAM addresses agree with the physical letter encoding.
Casting the returned bit into the chart field gives the exact inverse
coordinate reader, including the cases at letter zero and letter q-1. -/
theorem mask_agrees {a : ℕ} (z : Block a) (o j : Letter a) :
    (mask (Preparation.letterWord o) (blockTape z)).look (Preparation.letterWord j) 0 =
      (omitMask o z j).val := by
  have hj : Preparation.letterWord j < (blockTape z).len + 2 := letterWord_lt j
  rw [mask, Tape.look_tab, if_pos hj]
  change (raw (blockTape z) (prefixSum (blockTape z) a) (Preparation.letterWord j) +
    raw (blockTape z) (prefixSum (blockTape z) a) (Preparation.letterWord o)) % 2 =
    (rawMask z j + rawMask z o).val
  rw [raw_agrees, raw_agrees, ← ZMod.val_natCast]
  simp only [Nat.cast_add, ZMod.natCast_zmod_val]

/-- The charged verifier program supplies the star reader's output for
every letter, so the chart can select its ordered prefix and suffix
coordinates from the same prepared tape. -/
theorem compile_chart {a : ℕ} (z : Block a) (anchor omitted : Letter a)
    (j : StarIndex anchor omitted) :
    let r := run compile (Preparation.letterWord omitted, blockTape z)
    r.val.look (Preparation.letterWord j.val) 0 = (readStar anchor omitted z j).val ∧
    r.work ≤ 350*(a+3) ∧ r.peak ≤ a+6 ∧ r.valid := by
  have h := compile_ok (Preparation.letterWord omitted) (blockTape z)
    (blockTape_bits z) (letterWord_lt omitted)
  dsimp only
  exact ⟨by rw [h.result, mask_agrees]; rfl, h.time, h.bound, h.valid⟩

/-- The common second-coordinate correction needs just the bit for
letter zero. The anchor term vanishes by even parity, and the omitted
letter is zero by construction. -/
theorem star_second {a : ℕ} (ha : Even a) (z : Block a) (anchor omitted : Letter a) :
    (∑ j : StarIndex anchor omitted, readStar anchor omitted z j *
      (nonzeroBit anchor + nonzeroBit j.val)) = omitMask omitted z none := by
  let m := omitMask omitted z
  let f (j : Letter a) := m j * (nonzeroBit anchor + nonzeroBit j)
  have hfill (j : Letter a) : (if j ≠ anchor ∧ j ≠ omitted then f j else 0) = f j := by
    by_cases ha : j = anchor
    · subst j
      simp [f, CharTwo.add_self_eq_zero]
    by_cases ho : j = omitted
    · subst j
      simp [f, m, omit_zero]
    simp [ha, ho]
  have hsum : (∑ j : StarIndex anchor omitted, f j.val) = ∑ j, f j := by
    have h : (∑ j : StarIndex anchor omitted, f j.val) =
        ∑ j ∈ univ.filter (fun j : Letter a => j ≠ anchor ∧ j ≠ omitted), f j :=
      (Finset.sum_subtype _ (fun j => by simp) f).symm
    rw [h, Finset.sum_filter]
    exact sum_congr rfl (fun j _ => hfill j)
  have he : ∑ j, m j = 0 := omit_even ha omitted z
  have hnon : (∑ j : Option (Fin a), m (some j)) = m none := by
    rw [Fintype.sum_option] at he
    calc
      _ = (∑ j : Option (Fin a), m (some j)) + m none + m none := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [add_comm (∑ j : Option (Fin a), m (some j)) (m none), he, zero_add]
  change (∑ j : StarIndex anchor omitted, f j.val) = m none
  rw [hsum]
  simp only [f, mul_add, sum_add_distrib, ← sum_mul, he, zero_mul, zero_add]
  rw [Fintype.sum_option]
  simp [nonzeroBit, hnon]

def adjusted {L a : ℕ} (A : Anchors L a) (x : Ambient L a) (i : Fin L) : Block a :=
  fun u => x (some (some (i,u))) + x none * letterBit (A i) u

def chartBlocks {L a : ℕ} (A o : Anchors L a) (x : Ambient L a) : Blocks.T :=
  ⟨L, fun i => (Preparation.letterWord (o i), blockTape (adjusted A x i))⟩

def chartTags {L a n : ℕ} {A o : Anchors L a} (order : Fin n → LocalTag A o) :
    Tape (ℕ × ℕ) :=
  ⟨n, fun i => ((order i).1.val, Preparation.letterWord (order i).2.val)⟩

theorem chartBlockAt {L a : ℕ} (A o : Anchors L a) (x : Ambient L a) (i : Fin L) :
    (chartBlocks A o x).look i.val (0,Tape.empty ℕ) =
      (Preparation.letterWord (o i), blockTape (adjusted A x i)) :=
  Tape.look_of_lt _ _ i.isLt

theorem chartBlocks_bits {L a : ℕ} (A o : Anchors L a) (x : Ambient L a) :
    ∀ i < (chartBlocks A o x).len,
      let e := (chartBlocks A o x).look i (0,Tape.empty ℕ)
      e.2.len = a ∧ bitTape e.2 ∧ e.1 < a+2 := by
  intro i hi
  rw [chartBlockAt A o x ⟨i,hi⟩]
  exact ⟨rfl, blockTape_bits _, letterWord_lt _⟩

/-- With its tags and anchor-adjusted input supplied, the inverse chart
reads the requested star coordinates and both common-plane bits. -/
theorem read_coordinates_ok {L a n : ℕ} (ha : Even a) (A o : Anchors L a)
    (x : Ambient L a) (order : Fin n → LocalTag A o) :
    (run ExplicitChartReadRAM.read
      (((x none).val, (x (some none) + x none * label A (some none)).val),
        (chartBlocks A o x, chartTags order))).OK
      (((coordinates A o x none).val, (coordinates A o x (some none)).val),
        ⟨n, fun i => (coordinates A o x (some (some (order i)))).val⟩)
      (500*(L+1)*(a+3) + 120*(n+1)) (L+a+n+6) := by
  let s := x (some none) + x none * label A (some none)
  let b := chartBlocks A o x
  let l := chartTags order
  let bank := ExplicitChartReadRAM.representatives b
  have bitAt (i : Fin L) (j : Letter a) :
      (bank.look i.val (Tape.empty ℕ)).look (Preparation.letterWord j) 0 =
        (omitMask (o i) (adjusted A x i) j).val := by
    have h : i.val < b.len := i.isLt
    simp only [bank, ExplicitChartReadRAM.representatives, Tape.look_tab, if_pos h]
    rw [chartBlockAt A o x i]
    exact mask_agrees _ _ _
  have second :
      ExplicitChartReadRAM.correction s.val bank L = (coordinates A o x (some none)).val := by
    rw [ExplicitChartReadRAM.correction, ← ZMod.val_natCast]
    congr 1
    change (↑(s.val + ∑ i ∈ range L, ExplicitChartReadRAM.firstBit bank i) : Bit) =
      x (some none) + (x none * label A (some none) +
        ∑ i, ∑ j : StarIndex (A i) (o i), readStar (A i) (o i) (adjusted A x i) j *
          (nonzeroBit (A i) + nonzeroBit j.val))
    simp only [star_second ha, Nat.cast_add, ZMod.natCast_zmod_val]
    rw [← Fin.sum_univ_eq_sum_range]
    push_cast
    have h (i : Fin L) :
        (ExplicitChartReadRAM.firstBit bank i.val : Bit) = omitMask (o i) (adjusted A x i) none := by
      change (↑((bank.look i.val (Tape.empty ℕ)).look (Preparation.letterWord (none : Letter a)) 0) :
        Bit) = _
      rw [bitAt, ZMod.natCast_zmod_val]
    simp only [h, s, add_assoc]
  have stars : Tape.tab n (ExplicitChartReadRAM.readStar bank l) =
      (⟨n, fun i => (coordinates A o x (some (some (order i)))).val⟩ : Tape ℕ) := by
    unfold Tape.tab
    congr 1
    funext i
    have hl : l.look i.val (0,0) =
        ((order i).1.val, Preparation.letterWord (order i).2.val) :=
      Tape.look_of_lt _ _ i.isLt
    simp only [ExplicitChartReadRAM.readStar, hl]
    exact bitAt (order i).1 (order i).2.val
  have h := ExplicitChartReadRAM.read_ok (x none).val s.val b l a s.val_lt (chartBlocks_bits A o x)
  change (run ExplicitChartReadRAM.read (((x none).val,s.val),(b,l))).OK
    (((x none).val, ExplicitChartReadRAM.correction s.val bank L),
      Tape.tab n (ExplicitChartReadRAM.readStar bank l))
    (500*(L+1)*(a+3) + 120*(n+1)) (L+a+n+6) at h
  rw [second, stars] at h
  exact h

open AdaptiveLabelFrames.RAM (layout pack)

/-- Read a physical ambient coordinate by its numbered address. -/
theorem packedAt {L a : ℕ} (x : Ambient L a) (i : Fin (L*a+1+1)) :
    (pack (layout L a) x).look i.val 0 = (x (layout L a i)).val := by
  rw [Tape.look_of_lt _ _ i.isLt]
  rfl

/-- Packed physical vectors contain binary words. -/
theorem packedBits {L a : ℕ} (x : Ambient L a) : bitTape (pack (layout L a) x) := by
  intro i hi
  rw [packedAt x ⟨i,hi⟩]
  exact Nat.le_of_lt_succ (x _).val_lt

/-- The first physical bit is the common head coefficient. -/
theorem atHead {L a : ℕ} (x : Ambient L a) :
    (pack (layout L a) x).look 0 0 = (x none).val :=
  packedAt x 0

/-- The second physical bit is the other common-plane coefficient. -/
theorem atSecond {L a : ℕ} (x : Ambient L a) :
    (pack (layout L a) x).look 1 0 = (x (some none)).val := by
  let i : Fin (L*a+1+1) := (0 : Fin (L*a+1)).succ
  have h : layout L a i = some none := by
    simp only [i, layout, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
      Option.map_some, finSuccEquiv_zero, Option.map_none]
  exact (packedAt x i).trans (congrArg (fun j => (x j).val) h)

/-- Locate a physical letter-block coefficient in the flattened vector. -/
theorem atBlock {L a : ℕ} (x : Ambient L a) (i : Fin L) (j : Fin a) :
    (pack (layout L a) x).look (2+(i.val*a+j.val)) 0 = (x (some (some (i,j)))).val := by
  let k := (finProdFinEquiv (i,j)).succ.succ
  have h : layout L a k = some (some (i,j)) := by
    simp only [k, layout, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
      Option.map_some, Equiv.symm_apply_apply]
  have addr : k.val = 2+(i.val*a+j.val) := by
    change j.val+a*i.val+1+1 = _
    rw [Nat.mul_comm a]
    omega
  rw [← addr, packedAt, h]

theorem packedBlocks_eq {L a : ℕ} (A o : Anchors L a) (x : Ambient L a) :
    ExplicitChartReadRAM.packedBlocks a (pack (layout L a) x) (pack (layout L a) (label A))
      (Preparation.letters o) = chartBlocks A o x := by
  unfold ExplicitChartReadRAM.packedBlocks chartBlocks Tape.tab
  congr 1
  funext i
  change Fin L at i
  have ho : (Preparation.letters o).look i.val 0 = Preparation.letterWord (o i) :=
    Tape.look_of_lt _ _ i.isLt
  simp only [ho]
  congr 1
  unfold blockTape
  congr 1
  funext j
  rw [ExplicitChartReadRAM.adjustedBit, atBlock, atBlock, atHead, ← ZMod.val_natCast]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  rfl

/-- The physical input is a flat tape in the same order used by the
label-frame compiler. Published bounds include anchor subtraction,
omitted-letter representatives, and gathering all the requested coordinates. -/
theorem read_packed_coordinates_ok {L a n : ℕ} (ha : Even a) (A o : Anchors L a)
    (x : Ambient L a) (order : Fin n → LocalTag A o) :
    (run ExplicitChartReadRAM.readPacked
      (a, pack (layout L a) x, pack (layout L a) (label A), Preparation.letters o, chartTags order)).OK
      (((coordinates A o x none).val, (coordinates A o x (some none)).val),
        ⟨n, fun i => (coordinates A o x (some (some (order i)))).val⟩)
      (1000*(L+1)*(a+3) + 120*(n+1)) (L*a+2+L+a+n+10) := by
  let u := pack (layout L a) x
  let v := pack (layout L a) (label A)
  have hs : ExplicitChartReadRAM.adjustedBit u v 1 =
      (x (some none) + x none * label A (some none)).val := by
    simp only [u, v, ExplicitChartReadRAM.adjustedBit, atSecond, atHead, ← ZMod.val_natCast,
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have ho : ∀ i < (Preparation.letters o).len, (Preparation.letters o).look i 0 < a+2 := by
    intro i hi
    rw [Tape.look_of_lt _ _ hi]
    exact letterWord_lt _
  have h := ExplicitChartReadRAM.readPacked_ok a u v (Preparation.letters o) (chartTags order)
    (by show L*a+1+1 = L*a+2; omega) rfl (packedBits x) (packedBits (label A)) ho
  let s := (x (some none) + x none * label A (some none)).val
  let b := chartBlocks A o x
  let l := chartTags order
  have hp := ExplicitChartReadRAM.read_ok (x none).val s b l a
    (ZMod.val_lt _) (chartBlocks_bits A o x)
  have he := (read_coordinates_ok ha A o x order).result
  have hbank : ExplicitChartReadRAM.packedBlocks a u v (Preparation.letters o) = b :=
    packedBlocks_eq A o x
  rw [hbank, atHead, hs] at h
  change (run ExplicitChartReadRAM.readPacked (a,u,v,Preparation.letters o,l)).OK
    (((x none).val, ExplicitChartReadRAM.correction s (ExplicitChartReadRAM.representatives b) b.len),
      Tape.tab l.len (ExplicitChartReadRAM.readStar (ExplicitChartReadRAM.representatives b) l))
    (1000*(L+1)*(a+3) + 120*(n+1)) (u.len+L+a+n+10) at h
  rw [← hp.result, he] at h
  have hpeak : u.len+L+a+n+10 = L*a+2+L+a+n+10 := rfl
  simpa only [hpeak] using h

open OAI.PowerSaving.RAM.Ty

abbrev FromLetters := p Preparation.Input (p (Ty.a w) (p (Ty.a w) ExplicitChartReadRAM.Tags))

def anchorBits : Prog false FromLetters (Ty.a w) :=
  .comp (.atom .fst) (.comp Preparation.prepare (.atom .fst))

def prepareReader : Prog false FromLetters ExplicitChartReadRAM.Raw :=
  .fork (.comp (.atom .fst) (.atom .fst))
    (.fork (.comp (.atom .snd) (.atom .fst))
      (.fork anchorBits (.comp (.atom .snd) (.atom .snd))))

/-- Start with the numeric anchor letters and a packed physical vector. -/
def readFromLetters : Prog false FromLetters ExplicitChartReadRAM.Output :=
  .comp prepareReader ExplicitChartReadRAM.readPacked

theorem read_from_letters_ok {L a n : ℕ} (ha : Even a) (A o : Anchors L a)
    (x : Ambient L a) (order : Fin n → LocalTag A o) :
    (run readFromLetters
      ((a,Preparation.letters A),pack (layout L a) x,Preparation.letters o,chartTags order)).OK
      (((coordinates A o x none).val, (coordinates A o x (some none)).val),
        ⟨n, fun i => (coordinates A o x (some (some (order i)))).val⟩)
      (1000*(L+1)*(a+3) + 120*(n+1) + 480*(2+L*a+L+1) + 30)
      (max (Preparation.wordBound a L) (L*a+2+L+a+n+10)) := by
  let u := pack (layout L a) x
  let v := pack (layout L a) (label A)
  let l := (Preparation.letters o, chartTags order)
  let arg : FromLetters.T := ((a,Preparation.letters A),u,l)
  let cap := max (Preparation.wordBound a L) (L*a+2+L+a+n+10)
  have hword : Preparation.wordBound a L ≤ cap := le_max_left _ _
  have hread : L*a+2+L+a+n+10 ≤ cap := le_max_right _ _
  have hbits := (Preparation.label_ok ha A).mono le_rfl hword
  let makeAnchor : Prog false Preparation.Input (Ty.a w) :=
    .comp Preparation.prepare (.atom .fst)
  have hproj : (run makeAnchor (a,Preparation.letters A)).OK v (480*(2+L*a+L+1)+2) cap :=
    (hbits.pass (f := fun z => Bill.one z.1) (Bill.one_ok v cap)).pay (t := 1) (Nat.zero_le cap)
  have hload : (run anchorBits arg).OK v (480*(2+L*a+L+1)+4) cap := by
    have hh := ((Bill.one_ok (a,Preparation.letters A) cap).pass (f := run makeAnchor) hproj).pay
      (t := 1) (Nat.zero_le cap)
    exact hh.mono (by omega) le_rfl
  have hf : (run (.comp (.atom .fst) (.atom .fst) : Prog false FromLetters w) arg).OK a 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hu : (run (.comp (.atom .snd) (.atom .fst) : Prog false FromLetters (Ty.a w)) arg).OK u 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hl : (run (.comp (.atom .snd) (.atom .snd) : Prog false FromLetters _) arg).OK l 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, Code.run, Atom.run, Bill.pass, Bill.pay, Bill.one]
  have hpair {X Y : Type} {f : Bill X} {g : Bill Y} {x : X} {y : Y} {s t : ℕ}
      (hf : f.OK x s cap) (hg : g.OK y t cap) :
      (f.pass fun x => g.pass fun y => Bill.one (x,y)).OK (x,y) (s+(t+1)) cap :=
    hf.pass (hg.pass (Bill.one_ok _ cap))
  have hp : (run prepareReader arg).OK (a,u,v,l) (480*(2+L*a+L+1)+16) cap := by
    have hh := hpair hf (hpair hu (hpair hload hl))
    exact hh.mono (by omega) le_rfl
  have h := (read_packed_coordinates_ok ha A o x order).mono le_rfl hread
  have hh := (hp.pass (f := run ExplicitChartReadRAM.readPacked) h).pay (t := 1) (Nat.zero_le cap)
  exact hh.mono (by omega) le_rfl

end
end AdaptiveDFT.ExplicitChartRepresentative


