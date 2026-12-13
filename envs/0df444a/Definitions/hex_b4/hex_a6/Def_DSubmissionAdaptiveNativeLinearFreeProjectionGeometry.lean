-- Prove2me | Definitions.hex_b4.hex_a6.Def_DSubmissionAdaptiveNativeLinearFreeProjectionGeometry
-- name    : DSubmissionAdaptiveNativeLinearFreeProjectionGeometry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:24:12.595965+00:00
-- url     : https://prove2.me/theorems/b4a6d4f6-8891-5c90-8f6f-28454a69ba68
-- title:
--   D module Submission.AdaptiveNative.LinearFreeProjectionGeometry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_12.hex_49.Def_DSubmissionAdaptiveNativeLinearFreeEndpointBanksRAM
import Definitions.hex_dd.hex_ae.Def_DSubmissionAdaptiveNativeLinearChargedDescriptorsRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Physical projections of opposite-colour endpoints

The support mask uses ambient coordinate numbers. Digits of every packed
word are read most significant first. Woven member IDs recover the common
outside letters and the opposite local coset colours at the selected ranks.
-/
namespace AdaptiveDFT.LinearFreeProjectionGeometry
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearChargedMembersRAM (weave fixedCount selected)
open ChargedFrameWordsRAM (digit)
open AdaptiveLinearCover (Bits Tuple cosetLabel)
open LinearCoverLiveSpectrumRAM (active)
open LinearCosetDifferenceRAM (livePivots livePivots_least)
open LinearCoverScoreRAM (difference)
open LinearChartDescriptorRAM (word)
open LinearFreeMembersRAM (Words Z endpoint)
open LinearFreeProjectionRAM (entry target)
open FlatLabelConvolutionRAM (pack)
noncomputable section

theorem digit_self (q n x : ℕ) : digit q (n+1) x n=x%q := by simp [digit]
theorem digit_prev {i n : ℕ} (q x : ℕ) (hi : i<n) : digit q (n+1) x i=digit q n (x/q) i := by
  dsimp only [digit]
  rw [Nat.div_div_eq_div_mul,show n+1-1-i=(n-1-i)+1 by omega,pow_succ']
theorem counts {i L : ℕ} (m : ℕ) (hi : i≤L) :
    fixedCount m i≤fixedCount m L ∧ i-fixedCount m i≤L-fixedCount m L := by
  induction L with
  | zero => simp [Nat.eq_zero_of_le_zero hi]
  | succ n ih =>
    by_cases e : i=n+1
    · subst i; simp
    · obtain ⟨a,b⟩ := ih (by omega)
      have hf := LinearChargedMembersRAM.fixedCount_le m n
      rw [fixedCount]; split <;> omega

theorem rank_inside {i L : ℕ} (m : ℕ) (hi : i<L) (hd : selected m i≠0) :
    fixedCount m i<fixedCount m L := by
  have h := (counts m (show i+1≤L by omega)).1
  simpa [fixedCount,hd] using h
theorem rank_outside {i L : ℕ} (m : ℕ) (hi : i<L) (hd : selected m i=0) :
    i-fixedCount m i<L-fixedCount m L := by
  have h := (counts m (show i+1≤L by omega)).2
  have hc := LinearChargedMembersRAM.fixedCount_le m i
  simp only [fixedCount,hd,ite_true] at h; omega

theorem weave_digit (q m L g u i : ℕ) (hiq : 0<q) (hi : i<L) :
    digit q L (weave q m L g u) i =
      if selected m i=0 then digit q (L-fixedCount m L) u (i-fixedCount m i)
      else digit q (fixedCount m L) g (fixedCount m i) := by
  induction L generalizing g u with
  | zero => omega
  | succ n ih =>
    have hc := LinearChargedMembersRAM.fixedCount_le m n
    by_cases last : i=n
    · subst i
      by_cases h : selected m n=0
      · rw [digit_self,weave,if_pos h,if_pos h,fixedCount,if_pos h,
          show n+1-fixedCount m n=(n-fixedCount m n)+1 by omega,digit_self]
        simp
      · simp [digit_self,weave,h,fixedCount]
    · have hi' : i<n := by omega
      rw [digit_prev q _ hi',weave,fixedCount]
      by_cases h : selected m n=0
      · simp only [h,ite_true,Nat.mul_add_div hiq,Nat.div_eq_of_lt (Nat.mod_lt _ hiq),Nat.add_zero,ih _ _ hi']
        by_cases hd : selected m i=0
        · simp only [hd,ite_true]
          rw [show n+1-fixedCount m n=(n-fixedCount m n)+1 by omega,digit_prev _ _ (rank_outside m hi' hd)]
        · simp [hd]
      · simp only [h,ite_false,Nat.mul_add_div hiq,Nat.div_eq_of_lt (Nat.mod_lt _ hiq),Nat.add_zero,ih _ _ hi']
        by_cases hd : selected m i=0
        · simp [hd]
        · simp only [hd,ite_false]; rw [digit_prev _ _ (rank_inside m hi' hd)]

theorem join_digit (q : ℕ) (v : Tape ℕ) (n i : ℕ) (hq : 0<q) (hi : i<n)
    (hv : ∀ j<n,v.look j 0<q) :
    digit q n (LinearFreeCosetWordsRAM.join q v n) i=v.look i 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i; simp [digit_self,LinearFreeCosetWordsRAM.join,Nat.mod_eq_of_lt (hv n (by omega))]
    · rw [digit_prev q _ (by omega),LinearFreeCosetWordsRAM.join,Nat.mul_add_div hq,
        Nat.div_eq_of_lt (hv n (by omega)),Nat.add_zero]
      exact ih (by omega) (fun j hj => hv j (by omega))

def code {b : ℕ} (x : Bits (Fin b)) := word (difference x) b
theorem binary {b : ℕ} (x : Bits (Fin b)) : LinearChartDescriptorRAM.Binary (difference x) := by
  intro i hi
  rw [Tape.look_of_lt _ _ hi]
  exact (x ⟨i,hi⟩).val_lt
theorem code_bound {b : ℕ} (x : Bits (Fin b)) : code x<2^b :=
  LinearChartDescriptorRAM.word_lt (binary x) le_rfl
theorem code_injective {b : ℕ} : Function.Injective (@code b) := by
  intro x y h
  funext j
  have hread (z : Bits (Fin b)) : LinearPhysicalChartCorrectness.bit (code z) j=z j := by
    rw [code,LinearChartDescriptorRAM.word_bit (n:=b) (binary z) le_rfl j,Tape.look_of_lt _ _ j.isLt]
    exact ZMod.natCast_zmod_val (z j)
  rw [←hread x,h, hread y]

theorem mask_count (L s g : ℕ) (hg : g<L.choose s) :
    fixedCount ((SparseMiddleGradesRAM.grade L s).look g 0) L=s := by
  open SparseMiddleGradesRAM in
    have h : g<(masks L s).length := by rwa [masks_length]
    obtain ⟨D,hD,he⟩ := List.mem_map.mp (List.getElem_mem (l:=masks L s) (n:=g) h)
    obtain ⟨hsub,hcard⟩ := (mem_subsets L s D).mp hD
    simp [SparseMiddleGradesRAM.grade,tape,Tape.look_tab,h,←he,LinearChargedDescriptorsRAM.fixedCount_encode,
      inter_eq_left.mpr hsub,hcard]

variable {s k : ℕ}
abbrev Round (s k : ℕ) := Fin (AdaptiveLinearCondition.roundBudget (k+1) s)
def members (j : Round s k) (hj : (active j).Nonempty) (L mask fixed : ℕ) (c : Bits (Fin s)) (dst : Bool) :=
  endpoint dst (2^(k+1)) L mask fixed (pack s c) (Z j hj)
def localLabel (j : Round s k) (hj : (active j).Nonempty) (c : Bits (Fin s))
    (u : Bits (Fin (s*k))) (dst : Bool) : Tuple s (k+1) :=
  let p := livePivots (active j) hj
  cosetLabel (AdaptiveLinearCondition.forms (active j)) p (if dst then c+1 else c) (LinearCosetDifferenceOrder.coordinates p u)

theorem member_entry (j : Round s k) (hj : (active j).Nonempty) (L mask fixed : ℕ) (hm : fixedCount mask L=s)
    (c : Bits (Fin s)) (u : Bits (Fin (s*k))) (dst : Bool) (i : Fin L) :
    entry (members j hj L mask fixed c dst) i.val (pack (s*k) u) =
      if z : selected mask i.val=0 then digit (2^(k+1)) (L-s) fixed (i.val-fixedCount mask i.val)
      else code (localLabel j hj c u dst ⟨fixedCount mask i.val,(rank_inside mask i.isLt z).trans_le hm.le⟩) := by
  let q := 2^(k+1)
  let digits : Tape ℕ := ⟨s,fun l => code (localLabel j hj c u dst l)⟩
  let x := weave q mask L (LinearFreeCosetWordsRAM.join q digits s) fixed
  have hrow : (members j hj L mask fixed c dst).look (pack (s*k) u) (0,Tape.empty _)=
      (x,Tape.tab L (digit q L x)) :=
    LinearFreeMembersRAM.read_member j hj L mask fixed c u dst
  have ht (l : ℕ) (hl : l<s) : digits.look l 0=code (localLabel j hj c u dst ⟨l,hl⟩) :=
    Tape.look_of_lt digits 0 hl
  rw [entry,hrow,Tape.look_tab,if_pos i.isLt]
  rw [show x=weave q mask L (LinearFreeCosetWordsRAM.join q digits s) fixed from rfl,
    weave_digit q mask L _ fixed i.val (Nat.two_pow_pos _) i.isLt]
  conv_lhs => rw [hm]
  by_cases h : selected mask i.val=0
  · simp [h,q]
  · have hl : fixedCount mask i.val<s := (rank_inside mask i.isLt h).trans_le hm.le
    simp only [h,ite_false,dite_false]
    rw [join_digit q digits s _ (Nat.two_pow_pos _) hl (fun l hl => (ht l hl).symm ▸ code_bound _),ht _ hl]

theorem member_length (j : Round s k) (hj : (active j).Nonempty) (L mask fixed : ℕ) (c : Bits (Fin s)) (dst : Bool) :
    (members j hj L mask fixed c dst).len=2^(s*k) := rfl

theorem row_number {n i : ℕ} (hi : i<2^n) : ∃ u,pack n u=i := by
  obtain ⟨u,hu⟩ := (FlatLabelConvolutionRAM.packEquiv n).surjective ⟨i,hi⟩
  exact ⟨u,congrArg Fin.val hu⟩

theorem opposite_entry (j : Round s k) (hj : (active j).Nonempty) (L mask fixed : ℕ) (hm : fixedCount mask L=s)
    (c : Bits (Fin s)) (u v : Bits (Fin (s*k))) (i : Fin L) (hin : selected mask i.val≠0) :
    entry (members j hj L mask fixed c false) i (pack (s*k) u) ≠
      entry (members j hj L mask fixed c true) i (pack (s*k) v) := by
  rw [member_entry j hj L mask fixed hm,member_entry j hj L mask fixed hm]
  simp only [hin]
  exact fun he => AdaptiveLinearCover.opposite_ne _ _ (livePivots_least (active j) hj).1 c _ _ _ (code_injective he)

theorem entry_bound (j : Round s k) (hj : (active j).Nonempty) (L mask fixed : ℕ) (hm : fixedCount mask L=s)
    (c : Bits (Fin s)) (u : Bits (Fin (s*k))) (dst : Bool) (i : Fin L) :
    entry (members j hj L mask fixed c dst) i (pack (s*k) u) < 2^(k+1) := by
  rw [member_entry j hj L mask fixed hm]
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact code_bound _

/-- At a selected coordinate, every member of the source coset is omitted
by the target projection. At all other coordinates the projection is a
singleton. Both cases produce actual witnesses. -/
theorem proper (j : Round s k) (hj : (active j).Nonempty) (L mask fixed : ℕ) (hm : fixedCount mask L=s)
    (c : Bits (Fin s)) : LinearFreeChartNumbering.Proper L (2^(k+1)) (members j hj L mask fixed c true) := by
  let T := members j hj L mask fixed c true
  let S := members j hj L mask fixed c false
  let z := pack (s*k) 0
  have hz : z<T.len := FlatLabelConvolutionRAM.pack_lt _ _
  intro i hi
  let t : Fin L := ⟨i,hi⟩
  have hb := entry_bound j hj L mask fixed hm c 0 true t
  refine ⟨⟨entry T i z,hb,mem_image.mpr ⟨z,mem_range.mpr hz,rfl⟩⟩,?_⟩
  by_cases h : selected mask i=0
  · let y := if entry T i z=0 then 1 else 0
    have hn : y≠entry T i z := by
      by_cases he : entry T i z=0
      · simp [y,he]
      · simp [y,he,Ne.symm he]
    have hq : 1<2^(k+1) := Nat.one_lt_pow (by omega) (by decide)
    refine ⟨y,by dsimp only [y]; split <;> omega,?_⟩
    intro hy
    obtain ⟨r,hr,he⟩ := mem_image.mp hy
    have hr' : r<2^(s*k) := mem_range.mp hr
    obtain ⟨u,rfl⟩ := row_number hr'
    have hu := member_entry j hj L mask fixed hm c u true t
    have h0 := member_entry j hj L mask fixed hm c 0 true t
    dsimp only [t] at hu h0
    simp only [h,dif_pos] at hu h0
    exact hn (he.symm.trans (hu.trans h0.symm))
  · refine ⟨entry S i z,entry_bound j hj L mask fixed hm c 0 false t,?_⟩
    intro hy
    obtain ⟨r,hr,he⟩ := mem_image.mp hy
    have hr' : r<2^(s*k) := mem_range.mp hr
    obtain ⟨u,rfl⟩ := row_number hr'
    exact opposite_entry j hj L mask fixed hm c 0 u t h he.symm

/-- A descriptor's support word and colour word are read in their actual
physical numbering. Every occupied emitted support has the promised rank. -/
theorem proper_occupied (L s k g j fixed c : ℕ) (hg : g<L.choose s) (hj : j<LinearFreeDescriptorsRAM.live s k) (hc : c<2^s) :
    let jr : Round s k := ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
    let hjr := (LinearFreeDescriptorsRAM.lt_live_iff jr).1 hj
    let mask := (SparseMiddleGradesRAM.grade L s).look g 0
    LinearFreeChartNumbering.Proper L (2^(k+1)) (endpoint true (2^(k+1)) L mask fixed c (Z jr hjr)) := by
  intro jr hjr mask
  obtain ⟨colour,rfl⟩ := row_number hc
  exact proper jr hjr L mask fixed (mask_count L s g hg) colour


end
end AdaptiveDFT.LinearFreeProjectionGeometry


