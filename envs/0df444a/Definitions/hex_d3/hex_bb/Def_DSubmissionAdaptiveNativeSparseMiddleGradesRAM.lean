-- Prove2me | Definitions.hex_d3.hex_bb.Def_DSubmissionAdaptiveNativeSparseMiddleGradesRAM
-- name    : DSubmissionAdaptiveNativeSparseMiddleGradesRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:02:22.22545+00:00
-- url     : https://prove2.me/theorems/d3bb3104-f826-5399-a792-5bbbdf1f4144
-- title:
--   D module Submission.AdaptiveNative.SparseMiddleGradesRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Mathlib.Combinatorics.Colex

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Constructing packed subset grades in scalar/index RAM

Pascal's recurrence appends the preceding smaller grade with a new high bit
to each current grade. Each stage visits exactly one cell per subset.
-/

namespace AdaptiveDFT.SparseMiddleGradesRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
noncomputable section

/-- The physical order of one grade, with the lower block first. -/
def subsets : ℕ → ℕ → List (Finset ℕ)
  | 0, 0 => [∅]
  | 0, _ + 1 => []
  | k+1, 0 => subsets k 0
  | k+1, r+1 => subsets k (r+1) ++ (subsets k r).map (insert k)

theorem mem_subsets (k r : ℕ) (s : Finset ℕ) :
    s ∈ subsets k r ↔ s ⊆ range k ∧ s.card = r := by
  induction k generalizing r s with
  | zero =>
    cases r <;> simp [subsets]
    rintro rfl
    simp
  | succ k ih =>
    cases r with
    | zero =>
      rw [subsets, ih]
      simp only [Finset.card_eq_zero]
      constructor <;> rintro ⟨_,rfl⟩ <;> simp
    | succ r =>
      simp only [subsets, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨hs,hr⟩ | ⟨v,⟨hv,hr⟩,rfl⟩)
        · exact ⟨hs.trans (Finset.range_mono (by omega)),hr⟩
        · have hk : k ∉ v := fun h => (Nat.lt_irrefl k) (mem_range.mp (hv h))
          exact ⟨Finset.insert_subset (by simp) (hv.trans (Finset.range_mono (by omega))),
            by rw [Finset.card_insert_of_notMem hk, hr]⟩
      · rintro ⟨hs,hr⟩
        by_cases hk : k ∈ s
        · right
          refine ⟨s.erase k,⟨?_,by rw [Finset.card_erase_of_mem hk, hr]; omega⟩,
            Finset.insert_erase hk⟩
          intro v hv
          have hh := Finset.mem_erase.mp hv
          have hlt := mem_range.mp (hs hh.2)
          exact mem_range.mpr (by omega)
        · left
          refine ⟨?_,hr⟩
          intro v hv
          have hne : v ≠ k := fun h => hk (h ▸ hv)
          have hlt := mem_range.mp (hs hv)
          exact mem_range.mpr (by omega)

theorem subsets_length (k r : ℕ) : (subsets k r).length = k.choose r := by
  induction k generalizing r with
  | zero => cases r <;> simp [subsets]
  | succ k ih =>
    cases r <;> simp [subsets, ih, Nat.choose_succ_succ, add_comm]

theorem subsets_nodup (k r : ℕ) : (subsets k r).Nodup := by
  have hlen : (subsets k r).length = (subsets k r).dedup.length := by
    have ht : (subsets k r).toFinset = (range k).powersetCard r := by
      ext s; simp [mem_subsets]
    have hn := congrArg Finset.card ht
    simpa only [List.card_toFinset, Finset.card_powersetCard, Finset.card_range, subsets_length] using hn.symm
  have hsub : (subsets k r).dedup.Sublist (subsets k r) := List.dedup_sublist _
  have heq : (subsets k r).dedup = subsets k r := hsub.eq_of_length (by rw [hlen])
  exact heq ▸ List.nodup_dedup _

def encode (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2^i

theorem encode_lt {k : ℕ} {s : Finset ℕ} (hs : s ⊆ range k) : encode s < 2^k := by
  have hsum : (∑ i ∈ range k, 2^i : ℕ) + 1 = 2^k := by
    clear hs s
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (2:ℕ)^i) hs (by simp)
  unfold encode
  omega

def masks (k r : ℕ) := (subsets k r).map encode

theorem masks_nodup (k r : ℕ) : (masks k r).Nodup :=
  (subsets_nodup k r).map (Finset.geomSum_injective (by decide : 2 ≤ 2))

theorem masks_length (k r : ℕ) : (masks k r).length = k.choose r := by
  simp [masks, subsets_length]

theorem masks_succ (k r : ℕ) :
    masks (k+1) r = masks k r ++
      (if r = 0 then [] else (masks k (r-1)).map (fun x => 2^k+x)) := by
  cases r with
  | zero => simp [masks, subsets]
  | succ r =>
    simp only [masks, subsets, List.map_append, List.map_map, Nat.add_one_ne_zero,
      ite_false, Nat.add_sub_cancel]
    congr 1
    apply List.map_congr_left
    intro s hs
    have hk : k ∉ s := fun h => (Nat.lt_irrefl k) (mem_range.mp (((mem_subsets k r s).mp hs).1 h))
    simp [encode, hk, Function.comp_apply]

def tape (xs : List ℕ) : Tape ℕ := Tape.tab xs.length (fun i => xs[i]?.getD 0)
def grade (k r : ℕ) := tape (masks k r)
def levels (k : ℕ) := Tape.tab (k+1) (grade k)

/-- Singleton masks, in grade order, are precisely the query strides. -/
theorem stride_grade (k : ℕ) : grade k 1 = Tape.tab k (fun j => 2^j) := by
  have emptyGrade (m : ℕ) : subsets m 0 = [∅] := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [subsets] using ih
  have h (m : ℕ) : masks m 1 = (List.range m).map (fun j => 2^j) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change ((subsets m 1 ++ (subsets m 0).map (insert m)).map encode) = _
      rw [List.map_append, show (subsets m 1).map encode = masks m 1 from rfl,
        ih, emptyGrade m, List.range_succ, List.map_append]
      simp [encode]
  rw [grade,h]
  apply Tape.ext_look (by simp [tape]) 0
  intro i hi
  have hi' : i < k := by simpa [tape] using hi
  rw [tape, Tape.look_tab, Tape.look_tab]
  simp [hi']

theorem grade_len (k r : ℕ) : (grade k r).len = k.choose r := masks_length k r

theorem grade_bound (k r i : ℕ) : (grade k r).look i 0 < 2^k := by
  by_cases h : i < (masks k r).length
  · change (tape (masks k r)).look i 0 < _
    rw [tape, Tape.look_tab, if_pos h, List.getElem?_eq_getElem h]
    have hm := List.getElem_mem (l := masks k r) (n := i) h
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hm
    simpa [← he] using encode_lt (((mem_subsets k r s).mp hs).1)
  · rw [Tape.look_of_le _ _ (by exact Nat.le_of_not_gt h)]
    positivity

theorem grade_unique (k r : ℕ) (i : ℕ) (hi : i < (grade k r).len)
    (j : ℕ) (hj : j < (grade k r).len) (he : (grade k r).look i 0 = (grade k r).look j 0) :
    i = j := by
  change i < (masks k r).length at hi
  change j < (masks k r).length at hj
  have h2 := (List.Nodup.get_inj_iff (masks_nodup k r) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)).mp
    (by simpa [grade,tape,Tape.look_tab,hi,hj] using he)
  exact congrArg Fin.val h2

theorem grade_empty (k r : ℕ) (hr : k < r) : grade k r = Tape.empty ℕ := by
  apply Tape.ext_look (by rw [grade_len, Nat.choose_eq_zero_of_lt hr]; rfl) 0
  intro i hi
  rw [grade_len, Nat.choose_eq_zero_of_lt hr] at hi
  omega

theorem levels_at (k r : ℕ) : (levels k).look r (Tape.empty ℕ) = grade k r := by
  by_cases hr : r < k+1
  · simp [levels,Tape.look_tab,hr]
  · simp [levels,Tape.look_tab,hr,grade_empty k r (by omega)]

def op {t : Ty} (f : NOp) (x y : Prog false t w) : Prog false t w :=
  .comp (.fork x y) (.atom (.int f))
def get {s t : Ty} (v : Prog false s (a t)) (i : Prog false s w) : Prog false s t :=
  .comp (.fork v i) (.atom .look)

abbrev Blocks := p w (p (a w) (a w))

def low : Prog false Blocks (a w) := .comp (.atom .snd) (.atom .fst)
def high : Prog false Blocks (a w) := .comp (.atom .snd) (.atom .snd)
def loSize : Prog false Blocks w := .comp low (.atom .len)
def size : Prog false Blocks w := op .add loSize (.comp high (.atom .len))

def entry : Prog false (p Blocks w) w :=
  .ifz (op .lt (.atom .snd) (.comp (.atom .fst) loSize))
    (op .add (.comp (.atom .fst) (.atom .fst))
      (get (.comp (.atom .fst) high) (op .sub (.atom .snd) (.comp (.atom .fst) loSize))))
    (get (.comp (.atom .fst) low) (.atom .snd))

/-- Concatenate the two subgrades and set the new bit in the second one. -/
def join : Prog false Blocks (a w) := .tab size entry

def joined (s : ℕ) (a b : Tape ℕ) := Tape.tab (a.len+b.len) fun i =>
  if i<a.len then a.look i 0 else s+b.look (i-a.len) 0

theorem join_ok (s : ℕ) (a b : Tape ℕ) (B : ℕ) (hb : ∀ i, b.look i 0 ≤ B) :
    (run join (s,a,b)).OK (joined s a b)
      (64*(a.len+b.len+1)) (a.len+b.len+s+B+2) := by
  let cap := a.len+b.len+s+B+2
  have hr (i : ℕ) (hi : i < a.len+b.len) : (run entry ((s,a,b),i)).OK
      (if i<a.len then a.look i 0 else s+b.look (i-a.len) 0) 56 cap := by
    have hg := hb (i-a.len)
    by_cases h : i<a.len <;> refine ⟨?_,?_,?_,?_⟩ <;>
      simp [entry,loSize,low,high,op,get,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,
        Bill.pass,Bill.pay,Ty.blank,h,cap] <;> omega
  have hl : (run size (s,a,b)).OK (a.len+b.len) 16 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [size,loSize,low,high,op,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay,cap]
    omega
  have ht := Bill.tab_ok (fun _ => 56) (a.len+b.len) cap 0 (by dsimp [cap]; omega) hr
  exact ((hl.pass ht).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

theorem joined_tape (s : ℕ) (xs ys : List ℕ) :
    joined s (tape xs) (tape ys) = tape (xs ++ ys.map (s+·)) := by
  apply Tape.ext_look (by simp [joined,tape]) 0
  intro i hi
  have hil : i < xs.length + ys.length := hi
  by_cases hx : i < xs.length
  · simp [joined,tape,Tape.look_tab,hx,hil]
  · have hy : i-xs.length < ys.length := by omega
    simp [joined,tape,Tape.look_tab,hx,hy,hil,List.getElem_append_right (by omega : xs.length ≤ i)]

def previous (k r : ℕ) := if r = 0 then Tape.empty ℕ else grade k (r-1)

theorem join_grade (k r : ℕ) :
    joined (2^k) (grade k r) (previous k r) = grade (k+1) r := by
  unfold grade previous
  rw [masks_succ]
  by_cases h : r = 0
  · simp only [h, ite_true, List.append_nil]
    exact (joined_tape (2^k) (masks k 0) []).trans (by simp)
  · simp only [h, ite_false, grade]
    exact joined_tape _ _ _

abbrev State := p w (a (a w))
abbrev GradeInput := p State w

def allGrades : Prog false GradeInput (a (a w)) := .comp (.atom .fst) (.atom .snd)
def prev : Prog false GradeInput (a w) :=
  .ifz (.atom .snd) (get allGrades (.comp allGrades (.atom .len)))
    (get allGrades (op .sub (.atom .snd) (.atom (.lit 1))))
def selectBlocks : Prog false GradeInput Blocks :=
  .fork (.comp (.atom .fst) (.atom .fst)) (.fork (get allGrades (.atom .snd)) prev)
def width : Prog false State w := op .add (.comp (.atom .snd) (.atom .len)) (.atom (.lit 1))

/-- All grades for the next bit are tabulated from the two predecessor banks. -/
def extend : Prog false State (a (a w)) := .tab width (.comp selectBlocks join)

theorem extend_ok (k : ℕ) : (run extend (2^k,levels k)).OK (levels (k+1))
    (192*(2^(k+1)+k+3)) (4*2^(k+1)+k+4) := by
  let cap := 4*2^(k+1)+k+4
  have hr (r : ℕ) (hr : r < k+2) : (run (.comp selectBlocks join) ((2^k, levels k),r)).OK
      (grade (k+1) r) (110*((k+1).choose r + 1)) cap := by
    have hp : (run selectBlocks ((2^k, levels k),r)).OK (2^k, grade k r, previous k r) 40 cap := by
      have hlen : (levels k).len = k+1 := rfl
      by_cases hz : r = 0 <;> refine ⟨?_,?_,?_,?_⟩ <;>
        simp [selectBlocks,allGrades,prev,get,op,previous,Code.run,Atom.run,NOp.run,
          Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank,hz,hlen,levels_at,cap] <;> first | rfl | omega
    have hlen : (grade k r).len + (previous k r).len = (k+1).choose r := by
      have he := congrArg Tape.len (join_grade k r)
      exact he.trans (grade_len (k+1) r)
    have hb (i : ℕ) : (previous k r).look i 0 ≤ 2^k := by
      by_cases hz : r=0
      · simp [previous,hz,Tape.look,Tape.empty]
      · simpa [previous,hz] using (grade_bound k (r-1) i).le
    have hj := join_ok (2^k) (grade k r) (previous k r) (2^k) hb
    rw [join_grade, hlen] at hj
    have hj' := hj.mono le_rfl (show (k+1).choose r + 2^k + 2^k + 2 ≤ cap by
      have hh := Nat.choose_le_two_pow (k+1) r
      dsimp [cap]
      rw [pow_succ] at *
      omega)
    exact ((hp.pass hj').pay (t:=1) (Nat.zero_le cap)).mono (by omega) le_rfl
  have ht := Bill.tab_ok (fun r => 110*((k+1).choose r+1)) (k+2) cap (Tape.empty ℕ)
    (by dsimp [cap]; omega) hr
  have hn : (run width (2^k,levels k)).OK (k+2) 9 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [width,levels,op,Code.run,Atom.run,NOp.run,Bill.pass,Bill.pay,Bill.one,Bill.word,cap]
    omega
  apply ((hn.pass ht).pay (t:=1) (Nat.zero_le cap)).mono _ le_rfl
  simp only [Nat.mul_add,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,Nat.mul_one,Nat.sum_range_choose]
  norm_cast
  omega

theorem levels_zero : levels 0 = Tape.tab 1 (fun _ => Tape.tab 1 (fun _ => 0)) := by
  refine Tape.ext_look ?_ (Tape.empty ℕ) ?_
  · rfl
  intro i hi
  have : i = 0 := by change i < 1 at hi; omega
  subst i
  refine Tape.ext_look ?_ 0 ?_
  · rfl
  intro j hj
  have : j = 0 := by change j < 1 at hj; omega
  subst j
  rfl

def seed : Prog false w State :=
  .fork (.atom (.lit 1)) (.tab (.atom (.lit 1)) (.tab (.atom (.lit 1)) (.atom (.lit 0))))
theorem seed_ok (m cap : ℕ) (hcap : 1 ≤ cap) :
    (run seed m).OK (1,levels 0) 32 cap := by
  rw [levels_zero]
  refine ⟨?_,?_,?_,?_⟩
  · apply Prod.ext
    · rfl
    · refine Tape.ext_look ?_ (Tape.empty ℕ) ?_
      · rfl
      intro i hi
      have : i=0 := by change i<1 at hi; omega
      subst i
      refine Tape.ext_look ?_ 0 ?_
      · rfl
      intro j hj
      have : j=0 := by change j<1 at hj; omega
      subst j
      rfl
  · change 19 ≤ 32
    decide
  · simpa [seed,Code.run,Atom.run,Bill.tab,Bill.sow,Bill.steps,Bill.pass,Bill.pay,Bill.one,Bill.word]
      using hcap
  · simp [seed,Code.run,Atom.run,Bill.tab,Bill.sow,Bill.steps,Bill.pass,Bill.pay,Bill.one,Bill.word]

def advance : Prog false State State :=
  .fork (op .mul (.atom .fst) (.atom (.lit 2))) extend
def curr : Prog false (p w (p w State)) State := .comp (.atom .snd) (.atom .snd)

/-- Retain the address-space size with the packed masks from the same loop. -/
def buildWithSize : Prog false w State := .loop (.atom .id) seed (.comp curr advance)

/-- Build the packed masks of every grade from the universe width alone. -/
def build : Prog false w (a (a w)) := .comp buildWithSize (.atom .snd)

theorem sum_pow_succ (n : ℕ) : (∑ i ∈ range n, 2^(i+1) : ℕ) + 2 = 2*2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

theorem buildWithSize_ok (m : ℕ) : (run buildWithSize m).OK (2^m,levels m)
    (1498 * (2^m + 1)) (4*2^m+m+4) := by
  let cap := 4*2^m + m + 4
  let spec (i : ℕ) : State.T := (2^i, levels i)
  let body (i : ℕ) (v : State.T) := run (.comp curr advance) (m,i,v)
  have hb (i : ℕ) (hi : i < m) :
      (body i (spec i)).OK (spec (i+1)) (700*2^(i+1)) cap := by
    have hp : 2^(i+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) hi
    have hs : (run (op .mul (.atom .fst) (.atom (.lit 2)) : Prog false State w) (spec i)).OK
        (2^(i+1)) 6 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [op,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,
        Bill.pass,Bill.pay,spec,pow_succ,cap]
      rw [pow_succ] at hp
      omega
    have he := (extend_ok i).mono le_rfl (show 4*2^(i+1)+i+4 ≤ cap by dsimp [cap]; omega)
    have ha := hs.pass (f := fun x => (run extend (spec i)).pass (fun y => Bill.one (x,y)))
      (he.pass (Bill.one_ok (spec (i+1)) cap))
    have hc : (run curr (m,i,spec i)).OK (spec i) 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [curr,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hh := (hc.pass (f := run advance) ha).pay (t:=1) (Nat.zero_le cap)
    have hg : i < 2^i := Nat.lt_two_pow_self
    exact hh.mono (by rw [pow_succ]; omega) le_rfl
  have hh := Bill.native_steps_ok (v := spec) (f := body) (fun i => 700*2^(i+1)) m cap
    (by dsimp [cap]; omega) hb
  have hs := seed_ok m cap (by dsimp [cap]; omega)
  let loopVal (n : ℕ) := (run seed m).pass (fun x => Bill.steps x body n)
  have hlo := ((Bill.one_ok m cap).pass (f := loopVal) (hs.pass hh)).pay (t:=1) (Nat.zero_le cap)
  apply hlo.mono _ le_rfl
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Nat.mul_one]
  norm_cast
  have hg : m < 2^m := Nat.lt_two_pow_self
  have hs := sum_pow_succ m
  omega

theorem build_ok (m : ℕ) : (run build m).OK (levels m)
    (1500 * (2^m + 1)) (4*2^m+m+4) := by
  have h : 1498*(2^m+1)+2 ≤ 1500*(2^m+1) := by
    generalize 2^m = N
    omega
  exact (((buildWithSize_ok m).pass (f := fun x => Bill.one x.2) (Bill.one_ok _ _)).pay
    (t := 1) (Nat.zero_le _)).mono h le_rfl

end
end AdaptiveDFT.SparseMiddleGradesRAM


