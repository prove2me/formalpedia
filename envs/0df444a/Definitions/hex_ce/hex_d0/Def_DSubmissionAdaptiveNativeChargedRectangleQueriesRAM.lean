-- Prove2me | Definitions.hex_ce.hex_d0.Def_DSubmissionAdaptiveNativeChargedRectangleQueriesRAM
-- name    : DSubmissionAdaptiveNativeChargedRectangleQueriesRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:09:30.144855+00:00
-- url     : https://prove2.me/theorems/ced0be43-bba6-5ec9-9062-424bbb4eb0e5
-- title:
--   D module Submission.AdaptiveNative.ChargedRectangleQueriesRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_c5.hex_c9.Def_DSubmissionAdaptiveNativeChargedRectangleSourceRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger
import Definitions.hex_76.hex_03.Def_DSubmissionAdaptiveNativeQueryGradeDirectoryRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Execute the charged rectangle's real queries

Each query gathers its source labels into common coordinates, then
bundles exactly the matched rows. Tabulation shares the global input
bank and retains one bank of common images per query for readout.
-/

namespace AdaptiveDFT.ChargedRectangleQueriesRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort Signal)
open MiddleGradeInjectionRAM (Bank Data)
noncomputable section

abbrev Query := p LinearBundleRAM.Args (p (a w) (a ChargedRectangleSourceRAM.Descriptor))
abbrev Shared := p w (Bank .left)
abbrev One := p Shared Query
abbrev Input := p Shared (a Query)
abbrev QueryImages := a (a Signal)

def fst {s u v : Ty} (x : Code false ChildPort s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Code false ChildPort s (p u v)) := Code.comp x (.atom .snd)
def len {s u : Ty} (x : Code false ChildPort s (a u)) := Code.comp x (.atom .len)
def get {s u : Ty} (x : Code false ChildPort s (a u)) (i : Code false ChildPort s w) :=
  Code.comp (.fork x i) (.atom .look)

def packSource : Code false ChildPort One ChargedRectangleSourceRAM.Input :=
  .fork (.fork (fst (.atom .fst)) (fst (snd (.atom .snd))))
    (.fork (snd (snd (.atom .snd))) (snd (.atom .fst)))

/-- One real query, with paid bundles placed after the common source sum. -/
def one : Code false ChildPort One (a Signal) :=
  .comp (.fork (fst (.atom .snd)) (.comp packSource (.importClosed ChargedRectangleSourceRAM.source)))
    ChargedRectangleBundlesRAM.execute

def selectQuery : Code false ChildPort (p Input w) One :=
  .fork (fst (.atom .fst)) (get (snd (.atom .fst)) (.atom .snd))

def execute : Code false ChildPort Input QueryImages :=
  .tab (len (.atom .snd)) (.comp selectQuery one)

def atQuery (Q : (a Query).T) (j : ℕ) := Q.look j Query.blank

def inputImage (V : ℕ) (U : Data) (q : Query.T) :=
  ChargedRectangleSourceRAM.image V q.2.1 q.2.2 U

def queryImage (h : Handler ChildPort) (f V : ℕ) (U : Data) (q : Query.T) :=
  Tape.tab q.2.1.len (ChargedRectangleBundlesRAM.result h q.1.1 f (inputImage V U q))

def childWork (h : Handler ChildPort) (f V : ℕ) (U : Data) (q : Query.T) :=
  ∑ i ∈ range q.2.1.len, ChargedRectangleBundlesRAM.childWork h q.1.1 f (inputImage V U q) i

def localWork (V : ℕ) (q : Query.T) :=
  440*(q.2.1.len+1)*(V+1)*(q.2.2.len+1)+1500*(q.2.1.len+1)*(V+1)+40

/-- Shape and integer bounds supplied by the charged-query planner. -/
structure IndexFits (f V n cap : ℕ) (q : Query.T) : Prop where
  flags_nonempty : 0 < q.1.1.len
  flags_bound : q.1.1.len ≤ cap
  bits : q.1.2 = f*q.1.1.len
  volume : V = 2^(f*q.1.1.len)
  cap_bound : V+n+q.2.1.len+q.2.2.len+8 ≤ cap
  ranks_bound : ∀ i < q.2.1.len, q.2.1.look i 0 ≤ n

structure Fits (h : Handler ChildPort) (f V n cap : ℕ) (U : Data) (q : Query.T) : Prop
    extends IndexFits f V n cap q where
  child_bound : ∀ i < q.2.1.len,
    let X := inputImage V U q
    ∀ b < ChargedRectangleBundlesRAM.visitCount q.1.1 f X i,
      (ChargedRectangleBundlesRAM.visit h q.1.1 f X i b).valid ∧
      (ChargedRectangleBundlesRAM.visit h q.1.1 f X i b).peak ≤ cap

theorem seq {s t u : Ty} {h : Handler ChildPort}
    {f : Code false ChildPort s t} {g : Code false ChildPort t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h y).OK z l cap) : ((f.comp g).run h x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {h : Handler ChildPort}
    {f : Code false ChildPort s t} {g : Code false ChildPort s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap)
    (hg : (g.run h x).OK z l cap) : ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

theorem one_ok (h : Handler ChildPort) (f V n cap : ℕ) (U : Data) (q : Query.T)
    (hq : Fits h f V n cap U q) :
    (one.run h ((V,U),q)).OK (queryImage h f V U q) (localWork V q + childWork h f V U q) cap := by
  let x : One.T := ((V,U),q)
  let args : ChargedRectangleSourceRAM.Input.T := ((V,q.2.1),q.2.2,U)
  let X := inputImage V U q
  have hp : (packSource.run h x).OK args 24 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [packSource, fst, snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hprep := (ChargedRectangleSourceRAM.source_ok V n q.2.1 q.2.2 U hq.ranks_bound).mono
    le_rfl hq.cap_bound
  have hs := seq hp (g := .importClosed ChargedRectangleSourceRAM.source)
    (hprep.pay (t := 1) (Nat.zero_le cap))
  have hargs : ((fst (.atom .snd) : Code false ChildPort One LinearBundleRAM.Args).run h x).OK
      q.1 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have h1 : 2^(f*q.1.1.len)+4 ≤ cap := by rw [← hq.volume]; have := hq.cap_bound; omega
  have h2 : X.len ≤ cap := by change q.2.1.len ≤ cap; have := hq.cap_bound; omega
  have h3 (i : ℕ) (hi : i < X.len) :
      (ChargedRectangleBundlesRAM.lane X i).2.len = 2^(f*q.1.1.len) :=
    (ChargedRectangleSourceRAM.image_width V q.2.1 q.2.2 U i hi).trans hq.volume
  have hb := ChargedRectangleBundlesRAM.execute_ok h q.1.1 f cap X hq.flags_nonempty
    hq.flags_bound h1 h2 h3 hq.child_bound
  have hcall : (ChargedRectangleBundlesRAM.execute.run h (q.1,X)).OK
      (queryImage h f V U q)
      (1500*(q.2.1.len+1)*(V+1)+childWork h f V U q) cap := by
    rw [← hq.volume] at hb
    have he : (q.1.1, f*q.1.1.len) = q.1 := Prod.ext rfl hq.bits.symm
    rw [he] at hb
    exact hb
  exact (seq (pair hargs hs) hcall).mono (by unfold localWork; omega) le_rfl

/-- The only child costs are the bills for the occupied fibers of the
prepared common rows. No query bank is evaluated twice. -/
theorem execute_ok (h : Handler ChildPort) (f V n cap : ℕ) (U : Data) (Q : (a Query).T)
    (hQ : Q.len ≤ cap) (hfit : ∀ j < Q.len, Fits h f V n cap U (atQuery Q j)) :
    (execute.run h ((V,U),Q)).OK (Tape.tab Q.len fun j => queryImage h f V U (atQuery Q j))
      (30*(Q.len+1)+∑ j ∈ range Q.len, (localWork V (atQuery Q j)+childWork h f V U (atQuery Q j))) cap := by
  let x : Input.T := ((V,U),Q)
  have hrow (j : ℕ) (hj : j < Q.len) : ((selectQuery.comp one).run h (x,j)).OK
      (queryImage h f V U (atQuery Q j)) (18+(localWork V (atQuery Q j)+childWork h f V U (atQuery Q j))) cap := by
    have hp : (selectQuery.run h (x,j)).OK ((V,U),atQuery Q j) 17 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [selectQuery, fst, snd, get, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    exact (seq hp (one_ok h f V n cap U _ (hfit j hj))).mono (by omega) le_rfl
  have hn : ((len (.atom .snd) : Code false ChildPort Input w).run h x).OK Q.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, x, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay, hQ]
  let loop (q : ℕ) := Bill.tab q (Tape.empty (Tape ℂ)) (fun j => (selectQuery.comp one).run h (x,j))
  have ht := Bill.tab_ok (fun j => 18+(localWork V (atQuery Q j)+childWork h f V U (atQuery Q j)))
    Q.len cap (Tape.empty (Tape ℂ)) hQ hrow
  apply ((hn.pass (f := loop) ht).pay (t := 1) (Nat.zero_le cap)).mono _ le_rfl
  simp only [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul]
  omega

def matched (R : Tape ℕ) := (range R.len).filter fun i => 0 < R.look i 0

theorem emitted_calls (f V : ℕ) (U : Data) (q : Query.T) :
    ∑ i ∈ range q.2.1.len,
        ChargedRectangleBundlesRAM.visitCount q.1.1 f (inputImage V U q) i =
      (matched q.2.1).card * LinearBundleRAM.childCount q.1.1 f := by
  unfold matched
  rw [← Nat.nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro i hi
  unfold ChargedRectangleBundlesRAM.visitCount inputImage
  rw [ChargedRectangleSourceRAM.image_rank V q.2.1 q.2.2 U i (mem_range.mp hi)]
  split <;> simp_all

/-- The paid branch sees exactly the combinatorial match count when its
rank tape comes from the actual grade directory. -/
theorem emitted_grade_calls (up : Bool) {k r j : ℕ} (hj : j < k) (f V : ℕ) (U : Data) (q : Query.T)
    (hr : q.2.1 = QueryGradeDirectoryRAM.ranks (2^k) (2^j)
      (SparseMiddleGradesRAM.grade k (if up then r else r+1))
      (SparseMiddleGradesRAM.grade k (if up then r+1 else r))) :
    ∑ i ∈ range q.2.1.len,
        ChargedRectangleBundlesRAM.visitCount q.1.1 f (inputImage V U q) i =
      (k-1).choose r * LinearBundleRAM.childCount q.1.1 f := by
  rw [emitted_calls]
  congr 1
  unfold matched
  have hl : q.2.1.len = (SparseMiddleGradesRAM.grade k (if up then r+1 else r)).len := by
    rw [hr]
    rfl
  rw [hl]
  refine GradeBankLedger.rank_rows_card up hj q.2.1 ?_
  dsimp only
  intro i hi
  rw [hr, QueryGradeDirectoryRAM.ranks, Tape.look_tab, if_pos hi]

end
end AdaptiveDFT.ChargedRectangleQueriesRAM


