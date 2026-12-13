-- Prove2me | Definitions.hex_76.hex_03.Def_DSubmissionAdaptiveNativeQueryGradeDirectoryRAM
-- name    : DSubmissionAdaptiveNativeQueryGradeDirectoryRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:08:46.748068+00:00
-- url     : https://prove2.me/theorems/76033a65-8ac3-5c24-98de-a18cb4b4e8f6
-- title:
--   D module Submission.AdaptiveNative.QueryGradeDirectoryRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d3.hex_bb.Def_DSubmissionAdaptiveNativeSparseMiddleGradesRAM
import Definitions.hex_13.hex_07.Def_DSubmissionAdaptiveNativeSparseMiddleRoutingRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Query directories for a grade boundary

Scatter the source mask ranks once. All real queries and the identity
query read this directory, using their respective bit strides. Each
destination entry holds a one-based source row rank, or zero if there
is no match.
-/

namespace AdaptiveDFT.QueryGradeDirectoryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open SparseMiddleRoutingRAM SparseMiddleGradesRAM
noncomputable section

abbrev Configuration := p ChartInput (p (a w) (a w))
abbrev Prepared := p (p (a w) (a w)) (p (a w) (a w))

def fst {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .snd)
def len {s u : Ty} (f : Prog false s (a u)) := Code.comp f (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork f i) (.atom .look)
def increment {s : Ty} : Prog false (p s w) w :=
  .comp (.fork (.atom .snd) (.atom (.lit 1))) (.atom (.int .add))
def sequence : Prog false Configuration (a w) :=
  .tab (len (snd (.atom .fst))) increment
def prepare : Prog false Configuration Prepared :=
  .fork (.atom .snd) (.fork (.comp (.atom .fst) scatter) sequence)
def queryArgs : Prog false (p Prepared w) (LaneInput w) :=
  .fork (get (snd (fst (.atom .fst))) (.atom .snd))
    (.fork (fst (fst (.atom .fst))) (snd (.atom .fst)))
def buildPrepared : Prog false Prepared (a (a w)) :=
  .tab (len (snd (.atom .fst))) (.comp queryArgs lane)

/-- Construct the entire rectangular rank table, sharing the source directory. -/
def build : Prog false Configuration (a (a w)) := .comp prepare buildPrepared

def ranks (n s : ℕ) (S D : Tape ℕ) : Tape ℕ :=
  Tape.tab D.len fun i => (directory n S).look (neighbor (D.look i 0) s) 0
def table (n : ℕ) (S D Q : Tape ℕ) : Tape (Tape ℕ) :=
  Tape.tab Q.len fun j => ranks n (Q.look j 0) S D

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

theorem build_ok (n : ℕ) (S D Q : Tape ℕ)
    (hD : ∀ i < D.len, D.look i 0 ≤ n) (hQ : ∀ j < Q.len, Q.look j 0 ≤ n) :
    (run build ((n,S),D,Q)).OK (table n S D Q)
      (n + 65*(S.len+1) + 180*(Q.len+1)*(D.len+1))
      (2*n+S.len+D.len+Q.len+6) := by
  let cap := 2*n+S.len+D.len+Q.len+6
  let u : Configuration.T := ((n,S),D,Q)
  let d := directory n S
  let src := Tape.tab S.len fun i => i+1
  let v : Prepared.T := ((D,Q),d,src)
  have hscatter := (scatter_ok n S).mono le_rfl (show max n (S.len+1) ≤ cap by simp [cap]; omega)
  have hdir := seq (f := (.atom .fst : Prog false Configuration ChartInput))
    (x := u) (Bill.one_ok (n,S) cap) hscatter
  have hindex (i : ℕ) (_ : i < S.len) :
      (run (increment (s := Configuration)) (u,i)).OK (i+1) 6 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [increment, run, Code.run, Atom.run, NOp.run, Bill.one, Bill.word, Bill.pass, Bill.pay]
    dsimp [cap]
    omega
  have hsrc := Bill.tab_ok (fun _ => 6) S.len cap 0 (by dsimp [cap]; omega) hindex
  have hS : (run (len (snd (.atom .fst)) : Prog false Configuration w) u).OK S.len 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, snd, u, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay, cap]
    omega
  have hseq : (run sequence u).OK src (18*(S.len+1)) cap := by
    have h := (hS.pass (f := fun n => Bill.tab n 0 fun i => run increment (u,i)) hsrc).pay
      (t := 1) (Nat.zero_le cap)
    exact h.mono (by simp; omega) le_rfl
  have hp : (run prepare u).OK v (n+50*(S.len+1)+10) cap :=
    (pair (f := .atom .snd) (x := u) (Bill.one_ok (D,Q) cap) (pair hdir hseq)).mono (by omega) le_rfl
  have oneQuery (j : ℕ) (hj : j < Q.len) :
      (run (.comp queryArgs (lane (t := w))) (v,j)).OK (ranks n (Q.look j 0) S D)
          (160*(D.len+1)) cap := by
    let s := Q.look j 0
    have hs := hQ j hj
    have ha : (run queryArgs (v,j)).OK (s,D,d,src) 22 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [queryArgs, get, fst, snd, v, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hLane := lane_ok w s D d src n hD (directory_le n S)
    have hread : Tape.tab D.len (laneValue (t := w) s D d src) = ranks n s S D := by
      congr 1
      funext i
      let k := d.look (neighbor (D.look i 0) s) 0
      have hk : k ≤ S.len := directory_le n S _
      change (if k = 0 then 0 else src.look (k-1) 0) = k
      by_cases hz : k = 0
      · simp [hz]
      · simp only [if_neg hz, src, Tape.look_tab, if_pos (show k-1<S.len by omega)]
        omega
    rw [hread] at hLane
    exact (seq ha (hLane.mono le_rfl (by dsimp [src,cap]; omega))).mono (by omega) le_rfl
  have hQlen : (run (len (snd (.atom .fst)) : Prog false Prepared w) v).OK Q.len 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, snd, v, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay, cap]
    omega
  have ht := Bill.tab_ok (fun _ => 160*(D.len+1)) Q.len cap (Tape.empty ℕ)
    (by dsimp [cap]; omega) oneQuery
  let fill (q : ℕ) := Bill.tab q (Tape.empty ℕ) fun j => run (.comp queryArgs (lane (t := w))) (v,j)
  have hs : (run buildPrepared v).OK (table n S D Q) (170*(Q.len+1)*(D.len+1)) cap :=
    ((hQlen.pass (f := fill) ht).pay (t := 1) (Nat.zero_le cap)).mono (by simp; nlinarith) le_rfl
  exact (seq hp hs).mono (by nlinarith) le_rfl

theorem ranks_hit (k src dst : ℕ) (s i j : ℕ) (hi : i < (grade k dst).len)
    (hj : j < (grade k src).len)
    (h : (grade k src).look j 0 = neighbor ((grade k dst).look i 0) s) :
    (ranks (2^k) s (grade k src) (grade k dst)).look i 0 = j+1 := by
  rw [ranks, Tape.look_tab, if_pos hi, ← h]
  exact directory_hit _ hj (grade_bound k src j) (fun a ha he => grade_unique k src a ha j hj he)

theorem ranks_miss (k src dst : ℕ) (s i : ℕ) (hi : i < (grade k dst).len)
    (h : ∀ j < (grade k src).len, (grade k src).look j 0 ≠ neighbor ((grade k dst).look i 0) s) :
    (ranks (2^k) s (grade k src) (grade k dst)).look i 0 = 0 := by
  rw [ranks, Tape.look_tab, if_pos hi]
  exact directory_miss _ h

abbrev FromGrades := p State (p w w)
def masks : Prog false FromGrades (a (a w)) := snd (.atom .fst)
def toConfiguration : Prog false FromGrades Configuration :=
  .fork (.fork (fst (.atom .fst)) (get masks (fst (.atom .snd))))
    (.fork (get masks (snd (.atom .snd))) (get masks (.atom (.lit 1))))

/-- Build rank tapes from the prepared grades. The singleton grade
supplies all query strides in order. -/
def fromGrades : Prog false FromGrades (a (a w)) := .comp toConfiguration build

def strideTape (k : ℕ) := Tape.tab k (fun j => 2^j)

theorem fromGrades_ok (k src dst : ℕ) (hk : 0 < k) (hs : src ≤ k) (hd : dst ≤ k) :
    (run fromGrades ((2^k,levels k),src,dst)).OK
      (table (2^k) (grade k src) (grade k dst) (strideTape k))
      (2^k + 65*((grade k src).len+1) + 180*(k+1)*((grade k dst).len+1)+50)
      (2*2^k+(grade k src).len+(grade k dst).len+k+6) := by
  let cap := 2*2^k+(grade k src).len+(grade k dst).len+k+6
  let x : FromGrades.T := ((2^k,levels k),src,dst)
  have look_grade (r : ℕ) (hr : r ≤ k) : (levels k).look r (Tape.empty ℕ) = grade k r := by
    rw [levels, Tape.look_tab, if_pos (show r < k+1 by omega)]
  have hcfg : (run toConfiguration x).OK ((2^k,grade k src),grade k dst,strideTape k) 45 cap := by
    have h1 := look_grade src hs
    have h2 := look_grade dst hd
    have h3 := (look_grade 1 hk).trans (stride_grade k)
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [toConfiguration, masks, get, fst, snd, x, run, Code.run, Atom.run, Ty.blank,
        Bill.one, Bill.word, Bill.pass, Bill.pay, h1, h2, h3, strideTape]
    dsimp [cap]
    omega
  have hr : ∀ j < (strideTape k).len, (strideTape k).look j 0 ≤ 2^k := by
    intro j hj
    have hj' : j < k := hj
    rw [strideTape, Tape.look_tab, if_pos hj']
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hj')
  have h := build_ok (2^k) (grade k src) (grade k dst) (strideTape k)
    (fun i _ => (grade_bound k dst i).le) hr
  exact (seq hcfg h).mono (by dsimp [strideTape]; omega) le_rfl

end
end AdaptiveDFT.QueryGradeDirectoryRAM


