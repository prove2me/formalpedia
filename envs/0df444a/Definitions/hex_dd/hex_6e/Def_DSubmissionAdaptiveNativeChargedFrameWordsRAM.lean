-- Prove2me | Definitions.hex_dd.hex_6e.Def_DSubmissionAdaptiveNativeChargedFrameWordsRAM
-- name    : DSubmissionAdaptiveNativeChargedFrameWordsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:53:58.050951+00:00
-- url     : https://prove2.me/theorems/dd6ed6bb-3520-51cf-9a0e-f39321e2d938
-- title:
--   D module Submission.AdaptiveNative.ChargedFrameWordsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_72.hex_81.Def_DSubmissionAdaptiveNativeChargedFrameDirectoryRAM
import Definitions.hex_dd.hex_ae.Def_DSubmissionAdaptiveNativeLinearChargedDescriptorsRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Decode charged member numbers for the frame planner

The equality-rectangle compiler emits ambient radix labels. This adapter
keeps their numbers and expands the letters in the same most-significant
coordinate order used by the frame constructors.
-/

namespace AdaptiveDFT.ChargedFrameWordsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveLabelFrames (Letter)
open AdaptiveLabelFrames.Preparation (letterWord)
open AdaptiveProductChart (Anchors)
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
noncomputable section

abbrev Members := Ty.a w
abbrev Config := p (p w w) Members
abbrev Label := p (p w w) w
abbrev Digit := p Label w

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def op {s : Ty} (o : NOp) (c d : Prog false s w) := (c.fork d).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def len {s u : Ty} (c : Prog false s (Ty.a u)) := c.comp (.atom .len)
def powerArgs : Prog false Digit (p w w) :=
  (snd (fst (.atom .fst))).fork
    (op .sub (op .sub (fst (fst (.atom .fst))) (lit 1)) (.atom .snd))
def letter : Prog false Digit w :=
  op .mod (op .div (snd (.atom .fst)) (powerArgs.comp LinearCoverInitialRAM.power)) (snd (fst (.atom .fst)))
def row : Prog false Label (p w Members) :=
  (Code.atom .snd).fork (.tab (fst (.atom .fst)) letter)
def select : Prog false (p Config w) Label :=
  (fst (.atom .fst)).fork (((snd (.atom .fst)).fork (.atom .snd)).comp (.atom .look))

def compile : Prog false Config ChargedFrameBanksRAM.Words := .tab (len (.atom .snd)) (select.comp row)

def digit (q L label j : ℕ) := (label/q^(L-1-j))%q
def decoded (q L : ℕ) (M : Tape ℕ) : ChargedFrameBanksRAM.Words.T :=
  Tape.tab M.len fun i => let label := M.look i 0; (label,Tape.tab L (digit q L label))

def letterOf (a x : ℕ) : Letter a :=
  if x=0 then none else if h : x-1<a then some (some ⟨x-1,h⟩) else some none

theorem letterOf_exact {a x : ℕ} (hx : x<a+2) : letterWord (letterOf a x) = x := by
  unfold letterOf
  split
  · simp_all [letterWord]
  · split <;> simp only [letterWord] <;> omega

def anchors (a L label : ℕ) : Anchors L a := fun j => letterOf a (digit (a+2) L label j.val)

theorem decoded_words (a L : ℕ) (M : Tape ℕ) :
    decoded (a+2) L M = ChargedFrameBanksRAM.words
      (fun i : Fin M.len => anchors a L (M.look i.val 0)) (fun i => M.look i.val 0) := by
  let Y := ChargedFrameBanksRAM.words
    (fun i : Fin M.len => anchors a L (M.look i.val 0)) (fun i => M.look i.val 0)
  change decoded (a+2) L M=Y
  apply Tape.ext_look (by rfl) (0,Tape.empty ℕ)
  intro i hi
  change i<M.len at hi
  rw [decoded,Tape.look_tab,if_pos hi,Tape.look_of_lt Y (0,Tape.empty ℕ) hi]
  change (M.look i 0,Tape.tab L (digit (a+2) L (M.look i 0))) =
    (M.look i 0,AdaptiveLabelFrames.Preparation.letters (anchors a L (M.look i 0)))
  apply congrArg (Prod.mk (M.look i 0))
  let Z := AdaptiveLabelFrames.Preparation.letters (anchors a L (M.look i 0))
  change Tape.tab L (digit (a+2) L (M.look i 0))=Z
  apply Tape.ext_look (by rfl) 0
  intro j hj
  change j<L at hj
  rw [Tape.look_tab,if_pos hj,Tape.look_of_lt Z 0 hj]
  exact (letterOf_exact (Nat.mod_lt _ (by omega))).symm

def cap (q L : ℕ) (M : Tape ℕ) := q^L+q+L+M.len+5

theorem compile_ok (q L : ℕ) (M : Tape ℕ) (hq : 0<q) (hM : ∀ i<M.len, M.look i 0<q^L) :
    (run compile ((L,q),M)).OK (decoded q L M) (100*(M.len+1)*(L+1)^2) (cap q L M) := by
  let N := cap q L M
  let C : Config.T := ((L,q),M)
  have hL : L≤N := by unfold N cap; omega
  have hqN : q≤N := by unfold N cap; omega
  have hP : q^L≤N := by unfold N cap; omega
  have h1 : 1≤N := by unfold N cap; omega
  have hlen : M.len≤N := by unfold N cap; omega
  have hl : (run (len (.atom .snd) : Prog false Config w) C).OK M.len 3 N := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,C,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hlen]
  have hh (i : ℕ) (hi : i<M.len) : (run (select.comp row) (C,i)).OK
      ((M.look i 0),Tape.tab L (digit q L (M.look i 0))) (95*(L+1)^2) N := by
    let x := M.look i 0
    let U : Label.T := ((L,q),x)
    have hx : x≤N := (hM i hi).le.trans hP
    have hs : (run select (C,i)).OK U 15 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [select,fst,snd,C,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank]
    have hn : (run (.atom .snd : Prog false Label w) U).OK x 1 N := Bill.one_ok _ _
    have hv : (run (fst (.atom .fst) : Prog false Label w) U).OK L 3 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hD (j : ℕ) (_hj : j<L) : (run letter (U,j)).OK (digit q L x j) (20*(L+1)+60) N := by
      let e := L-1-j
      have he : e≤L := by dsimp [e]; omega
      have hpar : (run powerArgs (U,j)).OK (q,e) 35 N := by
        refine ⟨rfl,?_,?_,?_⟩ <;>
          simp [powerArgs,fst,snd,op,lit,U,Code.run,Atom.run,NOp.run,Bill.one,Bill.pass,Bill.pay,Bill.word,h1]
        all_goals omega
      have hp := seq hpar (LinearCoverInitialRAM.power_ok q e N hq (he.trans hL)
        ((Nat.pow_le_pow_right hq he).trans hP))
      have hxR : (run (snd (.atom .fst) : Prog false Digit w) (U,j)).OK x 3 N := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [U,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      have hqR : (run (snd (fst (.atom .fst)) : Prog false Digit w) (U,j)).OK q 5 N := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [U,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      have hdiv := (pair hxR hp).pass (f:=NOp.run .div) (Bill.word_ok ((Nat.div_le_self x (q^e)).trans hx))
      have hdiv' : (run (op .div (snd (.atom .fst)) (powerArgs.comp LinearCoverInitialRAM.power)) (U,j)).OK
          (x/q^e) (20*(e+1)+42) N := by
        exact (hdiv.pay (t:=1) (Nat.zero_le N)).mono (by omega) le_rfl
      have hmod := (pair hdiv' hqR).pass
        (f:=NOp.run .mod) (Bill.word_ok ((Nat.mod_lt (x/q^e) hq).le.trans hqN))
      exact (hmod.pay (t:=1) (Nat.zero_le N)).mono (by omega) le_rfl
    have htab := tabulate (fst (.atom .fst)) letter U L 3 (20*(L+1)+60) N _ hL hv hD
    exact (seq hs (pair hn htab)).mono (by ring_nf; omega) le_rfl
  exact (tabulate (len (.atom .snd)) (select.comp row) C M.len 3 (95*(L+1)^2) N _ hlen hl hh).mono
    (by ring_nf; omega) le_rfl

abbrev DirectoryInput := p ChargedFrameDirectoryRAM.Parameters Members

def wordArgs : Prog false DirectoryInput Config :=
  let params := fst (.atom .fst)
  ((fst params).fork (op .add (snd params) (lit 2))).fork (.atom .snd)

/-- Decode the members of one charged rectangle and produce its endpoint
tables in the source or destination layout expected by the executor. -/
def directory (dst : Bool) : Prog false DirectoryInput (Ty.a (ChargedFrameDirectoryRAM.Group dst)) :=
  ((Code.atom .fst).fork (wordArgs.comp compile)).comp (ChargedFrameDirectoryRAM.compile dst)

theorem directory_ok (L a m f : ℕ) (ha : Even a) (M : Tape ℕ) (dst : Bool)
    (hM : ∀ i<M.len, M.look i 0<(a+2)^L) :
    (run (directory dst) (((L,a),m,f),M)).OK
      (ChargedFrameDirectoryRAM.directory ha (fun i : Fin M.len => anchors a L (M.look i.val 0))
        (fun i => M.look i.val 0) m f dst)
      (100*(M.len+1)*(L+1)^2+ChargedFrameDirectoryRAM.Work L a M.len m f+40)
      (max (cap (a+2) L M) (ChargedFrameDirectoryRAM.Cap L a M.len m f)) := by
  let C := max (cap (a+2) L M) (ChargedFrameDirectoryRAM.Cap L a M.len m f)
  let U : DirectoryInput.T := (((L,a),m,f),M)
  have hc : cap (a+2) L M≤C := le_max_left _ _
  have hd : ChargedFrameDirectoryRAM.Cap L a M.len m f≤C := le_max_right _ _
  have hq : a+2≤C := (by unfold cap; omega : a+2≤cap (a+2) L M).trans hc
  have hargs : (run wordArgs U).OK ((L,a+2),M) 30 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [wordArgs,op,lit,fst,snd,U,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hq]
  have hl := (compile_ok (a+2) L M (by omega) hM).mono le_rfl hc
  rw [decoded_words] at hl
  have hp : (run (.atom .fst : Prog false DirectoryInput ChargedFrameDirectoryRAM.Parameters) U).OK
      ((L,a),m,f) 1 C := Bill.one_ok _ _
  have hD := (ChargedFrameDirectoryRAM.compile_ok ha
    (fun i : Fin M.len => anchors a L (M.look i.val 0)) (fun i => M.look i.val 0) m f dst).mono le_rfl hd
  exact (seq (pair hp (seq hargs hl)) hD).mono (by omega) le_rfl

theorem members_bounded (a L t i : ℕ) :
    let M := LinearChargedDescriptorsRAM.members (a+2) L t i
    ∀ j<M.len, M.look j 0<(a+2)^L := by
  intro M j hj
  change j<(a+2)^(L-t) at hj
  simp only [M,LinearChargedDescriptorsRAM.members,Tape.look_tab,if_pos hj]
  exact LinearChargedMembersRAM.weave_lt _ _ _ _ _ (by omega)

end
end AdaptiveDFT.ChargedFrameWordsRAM


