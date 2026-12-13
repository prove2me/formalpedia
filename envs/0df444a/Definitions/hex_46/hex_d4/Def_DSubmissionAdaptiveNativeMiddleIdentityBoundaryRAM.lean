-- Prove2me | Definitions.hex_46.hex_d4.Def_DSubmissionAdaptiveNativeMiddleIdentityBoundaryRAM
-- name    : DSubmissionAdaptiveNativeMiddleIdentityBoundaryRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:17:50.248194+00:00
-- url     : https://prove2.me/theorems/46d483ea-7083-5cb4-8962-b3a9bf3ffeaa
-- title:
--   D module Submission.AdaptiveNative.MiddleIdentityBoundaryRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_d3.hex_bb.Def_DSubmissionAdaptiveNativeSparseMiddleGradesRAM
import Definitions.hex_13.hex_07.Def_DSubmissionAdaptiveNativeSparseMiddleRoutingRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The identity-query part of a physical middle-grade boundary

The final query (index `m` among `m+1` queries) toggles one grade bit and
preserves every occupied physical row. The RAM resolves all source ranks
once, then gathers row references for every label. Missing matches point
to one shared zero row of the full physical width.
-/

namespace AdaptiveDFT.MiddleIdentityBoundaryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open MiddleGradeInjectionRAM SparseMiddleGradesRAM SparseMiddleRoutingRAM
noncomputable section

def fst {s a b : Ty} (f : Prog false s (p a b)) := Code.comp f (.atom .fst)
def snd {s a b : Ty} (f : Prog false s (p a b)) := Code.comp f (.atom .snd)
def op {s : Ty} (n : NOp) (f g : Prog false s w) := Code.comp (.fork f g) (.atom (.int n))
def get {s t : Ty} (f : Prog false s (a t)) (g : Prog false s w) := Code.comp (.fork f g) (.atom .look)
def len {s t : Ty} (f : Prog false s (a t)) := Code.comp f (.atom .len)

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

abbrev Masks := p ChartInput (a w)
def sourceRanks : Prog false Masks (a w) :=
  .tab (len (snd (.atom .fst))) (op .add (.atom .snd) (.atom (.lit 1)))
def stride : Prog false Masks w := op .div (fst (.atom .fst)) (.atom (.lit 2))
def prepareRanks : Prog false Masks (a w) :=
  .comp (.fork stride (.fork (.atom .snd) (.fork (.comp (.atom .fst) scatter) sourceRanks))) lane

def ranks (n : ℕ) (S D : Tape ℕ) :=
  Tape.tab D.len fun i => (directory n S).look (neighbor (D.look i 0) (n/2)) 0

/-- The final-query rank tape is shared across all labels and coordinates. -/
theorem prepareRanks_ok (n : ℕ) (S D : Tape ℕ) (hd : ∀ i < D.len, D.look i 0 ≤ n) :
    (run prepareRanks ((n,S),D)).OK (ranks n S D)
      (160*(D.len+1)+55*(S.len+1)+n) (3*n+S.len+D.len+5) := by
  let x : Masks.T := ((n,S),D)
  let cap := 3*n+S.len+D.len+5
  let src := Tape.tab S.len fun i => i+1
  have hc := (scatter_ok n S).mono le_rfl (show _ ≤ cap by dsimp [cap]; omega)
  have hch := seq (f:=(.atom .fst : Prog false Masks ChartInput)) (x:=x) (Bill.one_ok (n,S) cap) hc
  have hr (i : ℕ) (hi : i<S.len) :
      (run (op .add (.atom .snd) (.atom (.lit 1)) : Prog false (p Masks w) w) (x,i)).OK (i+1) 6 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pay,Bill.pass,cap]
    omega
  have hb := Bill.tab_ok (fun _ => 6) S.len cap 0 (by dsimp [cap]; omega) hr
  have hl : (run (len (snd (.atom .fst)) : Prog false Masks w) x).OK S.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [x,len,snd,Code.run,Atom.run,Bill.word,Bill.one,Bill.pay,Bill.pass,cap]
    omega
  have hs : (run sourceRanks x).OK src (18*(S.len+1)) cap :=
    ((hl.pass hb).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have hstride : (run stride x).OK (n/2) 11 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [stride,op,fst,x,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pay,Bill.pass,cap]
    omega
  have hp := pair hstride (pair (f:=(.atom .snd : Prog false Masks (a w))) (x:=x) (Bill.one_ok D cap) (pair hch hs))
  have hLane := lane_ok w (n/2) D (directory n S) src n hd (directory_le n S)
  have hval : Tape.tab D.len (laneValue (t:=w) (n/2) D (directory n S) src) = ranks n S D := by
    apply congrArg (Tape.tab D.len)
    funext i
    let j := (directory n S).look (neighbor (D.look i 0) (n/2)) 0
    change (if j=0 then 0 else src.look (j-1) 0) = j
    have hj : j ≤ S.len := directory_le n S _
    by_cases h : j=0
    · simp [h]
    · simp only [if_neg h,src,Tape.look_tab,if_pos (show j-1<S.len by omega)]
      omega
  rw [hval] at hLane
  exact (seq hp (hLane.mono le_rfl (by dsimp [src,cap]; omega))).mono (by omega) le_rfl

abbrev Row (cl : Paint) := a (c cl)
abbrev Label (cl : Paint) := a (Row cl)
abbrev Spec (cl : Paint) := p (a w) (Row cl)
abbrev Gather (cl : Paint) (t : Ty) := p (Spec cl) t

def readRow {cl : Paint} : Prog false (p (Gather cl (Label cl)) w) (Row cl) :=
  let rank := get (fst (fst (.atom .fst))) (.atom .snd)
  .ifz rank (snd (fst (.atom .fst)))
    (get (snd (.atom .fst)) (op .sub rank (.atom (.lit 1))))
def gatherLabel {cl : Paint} : Prog false (Gather cl (Label cl)) (Label cl) :=
  .tab (len (fst (.atom .fst))) readRow
def packet {cl : Paint} : Prog false (p (Gather cl (Bank cl)) w) (Gather cl (Label cl)) :=
  .fork (fst (.atom .fst)) (get (snd (.atom .fst)) (.atom .snd))
def gatherBank (cl : Paint) : Prog false (Gather cl (Bank cl)) (Bank cl) :=
  .tab (len (.atom .snd)) (.comp packet gatherLabel)

def zeroRow (v : ℕ) := Tape.tab v fun _ => (0:ℂ)
def image (P : Tape ℕ) (v : ℕ) (U : Data) : Data :=
  Tape.tab U.len fun l => Tape.tab P.len fun i =>
    let j := P.look i 0
    if j=0 then zeroRow v else (U.look l (Tape.empty _)).look (j-1) (Tape.empty _)

theorem gatherBank_ok (cl : Paint) (P : Tape ℕ) (v : ℕ) (U : Data) (bound cap : ℕ)
    (hP : ∀ i < P.len, P.look i 0 ≤ bound) (hc : P.len+U.len+bound+2 ≤ cap) :
    (run (gatherBank cl) ((P,zeroRow v),U)).OK (image P v U) (96*(U.len+1)*(P.len+1)) cap := by
  let cfg : (Spec cl).T := (P,zeroRow v)
  have labelOk (X : Tape (Tape ℂ)) : (run gatherLabel (cfg,X)).OK (Tape.tab P.len fun i =>
      if P.look i 0=0 then zeroRow v else X.look (P.look i 0-1) (Tape.empty _)) (68*(P.len+1)) cap := by
    have cell (i : ℕ) (hi : i < P.len) : (run (readRow (cl:=cl)) ((cfg,X),i)).OK
        (if P.look i 0=0 then zeroRow v else X.look (P.look i 0-1) (Tape.empty _)) 52 cap := by
      have hr := hP i hi
      by_cases h : P.look i 0=0 <;> refine ⟨?_,?_,?_,?_⟩ <;>
        simp [readRow,cfg,fst,snd,get,op,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pay,Bill.pass,Ty.blank,h]
      omega
    have hb := Bill.tab_ok (fun _ => 52) P.len cap (Tape.empty ℂ) (by omega) cell
    have hl : (run (len (fst (.atom .fst)) : Prog false (Gather cl (Label cl)) w) (cfg,X)).OK P.len 5 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,fst,cfg,Code.run,Atom.run,Bill.word,Bill.one,Bill.pay,Bill.pass]
      omega
    exact ((hl.pass hb).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have ha (i : ℕ) : (run (packet (cl:=cl)) ((cfg,U),i)).OK (cfg,U.look i (Tape.empty _)) 16 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> norm_num [packet,fst,snd,get,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hlab (i : ℕ) (_ : i < U.len) := seq (ha i) (labelOk _)
  have ht := Bill.tab_ok (fun _ => 16+68*(P.len+1)+1) U.len cap (Tape.empty _) (by omega) hlab
  have hl : (run (len (.atom .snd) : Prog false (Gather cl (Bank cl)) w) (cfg,U)).OK U.len 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,cfg,Code.run,Atom.run,Bill.word,Bill.one,Bill.pay,Bill.pass]
    omega
  exact ((hl.pass ht).pay (t:=1) (Nat.zero_le cap)).mono (by simp; ring_nf; omega) le_rfl

abbrev Input (cl : Paint) := p Masks (p w (Bank cl))

/-- The identity query needs no recursive port, and its physical row contents never move. -/
def identityPart (cl : Paint) : Prog false (Input cl) (Bank cl) :=
  let zero : Prog false (Input cl) (Row cl) := .tab (fst (.atom .snd)) (.atom (.cz cl))
  .comp (.fork (.fork (.comp (.atom .fst) prepareRanks) zero) (snd (.atom .snd))) (gatherBank cl)

theorem identityPart_ok (cl : Paint) (m src dst v : ℕ) (U : Data) :
    let k := m+1
    let n : ℕ := 2^k
    let S := grade k src
    let D := grade k dst
    (run (identityPart cl) (((n,S),D),v,U)).OK (image (ranks n S D) v U)
      (n+55*(S.len+1)+160*(D.len+1)+96*(U.len+1)*(D.len+1)+8*(v+1)+16)
      (3*n+S.len+D.len+U.len+v+8) := by
  intro k n S D
  let x : (Input cl).T := (((n,S),D),v,U)
  let cap : ℕ := 3*n+S.len+D.len+U.len+v+8
  have hm := (prepareRanks_ok n S D (fun i _ => (grade_bound k dst i).le)).mono le_rfl (show 3*n+S.len+D.len+5 ≤ cap by dsimp [cap]; omega)
  have hr := seq (f:=(.atom .fst : Prog false (Input cl) Masks)) (x:=x) (Bill.one_ok ((n,S),D) cap) hm
  let zero : Prog false (Input cl) (Row cl) := .tab (fst (.atom .snd)) (.atom (.cz cl))
  have hb := Bill.tab_ok (fun _ => 1) v cap (0:ℂ) (by dsimp [cap]; omega)
    (fun (i : ℕ) (_ : i<v) => (show ((Code.atom (.cz cl) : Prog false (p (Input cl) w) (c cl)).run () (x,i)).OK (0:ℂ) 1 cap from Bill.one_ok _ _))
  have hzlen : (run (fst (.atom .snd) : Prog false (Input cl) w) x).OK v 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,x,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hz : (run zero x).OK (zeroRow v) (8*(v+1)) cap := ((hzlen.pass hb).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have hu : (run (snd (.atom .snd) : Prog false (Input cl) (Bank cl)) x).OK U 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,x,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hix (i : ℕ) (hi : i < (ranks n S D).len) : (ranks n S D).look i 0 ≤ S.len := by
    change i < D.len at hi
    simp only [ranks,Tape.look_tab,if_pos hi]
    exact directory_le ..
  have hg := gatherBank_ok cl (ranks n S D) v U S.len cap hix (by change D.len+U.len+S.len+2 ≤ cap; dsimp [cap]; omega)
  exact (seq (pair (pair hr hz) hu) hg).mono (by dsimp only [ranks,Tape.len_tab]; omega) le_rfl

/-- The closed program's mathematical output is a full rectangular bank, including
the full-width zeros at unmatched destinations. Source and destination may be in
either order. -/
theorem image_rectangular {n v W : ℕ} {S D : Tape ℕ} {U : Data}
    (hU : Rectangular W S.len v U) :
    Rectangular W D.len v (image (ranks n S D) v U) := by
  refine ⟨hU.1,fun l hl => ?_⟩
  have hl' : l < U.len := hU.1.symm ▸ hl
  simp only [image,Tape.look_tab,if_pos hl',Tape.len_tab,ranks,true_and]
  intro i hi
  simp only [if_pos hi]
  let j := (directory n S).look (neighbor (D.look i 0) (n/2)) 0
  change (if j=0 then zeroRow v else (U.look l (Tape.empty _)).look (j-1) (Tape.empty _)).len = v
  by_cases h : j=0
  · rw [if_pos h]
    rfl
  · rw [if_neg h]
    have hj : j ≤ S.len := directory_le n S _
    exact (hU.2 l hl).2 (j-1) (by omega)

/-- The physical read at every occupied address is precisely the contribution
of the last (identity) query. The remaining queries do not appear in this sum. -/
theorem identity_entry (cl : Paint) (m src dst v : ℕ) (U : Data) (l i x : ℕ)
    (hl : l < U.len) (hi : i < (grade (m+1) dst).len) (hx : x < v) :
    let k := m+1
    let S := grade k src
    let D := grade k dst
    let Y := image (ranks (2^k) S D) v U
    ((Y.look l (Tape.empty _)).look i (Tape.empty _)).look x 0 =
      ∑ a ∈ range S.len, if S.look a 0 = neighbor (D.look i 0) (2^m)
        then (((U.look l (Tape.empty _)).look a (Tape.empty _)).look x 0) else 0 := by
  intro k S D Y
  let n : ℕ := 2^k
  let X := U.look l (Tape.empty _)
  let vals := Tape.tab S.len fun a => (X.look a (Tape.empty _)).look x 0
  let j := (directory n S).look (neighbor (D.look i 0) (2^m)) 0
  have hstride : n/2 = 2^m := by dsimp [n,k]; rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
  have hj : j ≤ S.len := directory_le n S _
  change i < D.len at hi
  have hrank : (ranks n S D).look i 0 = j := by
    simp only [ranks,Tape.look_tab,if_pos hi,hstride,j]
  have hread : ((Y.look l (Tape.empty _)).look i (Tape.empty _)).look x 0 =
      laneValue (t:=c cl) (2^m) D (directory n S) vals i := by
    dsimp only [Y,image]
    rw [Tape.look_tab,if_pos hl,Tape.look_tab,if_pos (show i < (ranks n S D).len from hi),hrank]
    change (if j=0 then zeroRow v else X.look (j-1) (Tape.empty _)).look x 0 =
      if j=0 then 0 else vals.look (j-1) 0
    by_cases h : j=0
    · simp [h,zeroRow,Tape.look_tab,hx]
    · simp only [if_neg h,vals,Tape.look_tab,if_pos (show j-1 < S.len by omega)]
  rw [hread,laneValue_eq_incidence cl n _ S D vals i (fun a _ => grade_bound k src a) (grade_unique k src)]
  apply sum_congr rfl
  intro a ha
  simp only [vals,Tape.look_tab,if_pos (mem_range.mp ha),X]

/-- Pointwise matrix semantics for the actual closed RAM result. -/
theorem run_identity_entry (cl : Paint) (m src dst v : ℕ) (U : Data) (l i x : ℕ)
    (hl : l < U.len) (hi : i < (grade (m+1) dst).len) (hx : x < v) :
    let k := m+1
    let S := grade k src
    let D := grade k dst
    let Y := (run (identityPart cl) (((2^k,S),D),v,U)).val
    ((Y.look l (Tape.empty _)).look i (Tape.empty _)).look x 0 =
      ∑ a ∈ range S.len, if S.look a 0 = neighbor (D.look i 0) (2^m)
        then (((U.look l (Tape.empty _)).look a (Tape.empty _)).look x 0) else 0 := by
  dsimp only
  rw [(identityPart_ok cl m src dst v U).result]
  exact identity_entry cl m src dst v U l i x hl hi hx

end
end AdaptiveDFT.MiddleIdentityBoundaryRAM


