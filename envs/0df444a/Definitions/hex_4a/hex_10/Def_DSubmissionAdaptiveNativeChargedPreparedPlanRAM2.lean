-- Prove2me | Definitions.hex_4a.hex_10.Def_DSubmissionAdaptiveNativeChargedPreparedPlanRAM2
-- name    : DSubmissionAdaptiveNativeChargedPreparedPlanRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:01:04.395969+00:00
-- url     : https://prove2.me/theorems/4a106719-cb86-5547-88f7-92942b42c9ce
-- title:
--   D module Submission.AdaptiveNative.ChargedPreparedPlanRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_dd.hex_6e.Def_DSubmissionAdaptiveNativeChargedFrameWordsRAM
import Definitions.hex_1b.hex_4a.Def_DSubmissionAdaptiveNativeChargedRectangleBoundaryRAM
import Definitions.hex_5f.hex_f0.Def_DSubmissionAdaptiveNativeLinearBundleAxesRAM
import Definitions.hex_12.hex_39.Def_DSubmissionAdaptiveNativeLinearMiddleTraversalSetupRAM2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Compile charged rectangle plans for the physical grade boundary

The source and destination charts of a charged member tape are independent
of grade. Build them once and attach a rank table for each directed grade
pair. The executor receives the actual bit masks of the common Walsh
transforms, and the local label count, grade height, volume and scale.
-/

namespace AdaptiveDFT.ChargedPreparedPlanRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open ChargedRectangleQueriesRAM (Query IndexFits atQuery)
noncomputable section

abbrev GeometryInput := ChargedFrameWordsRAM.DirectoryInput
abbrev Source := a (a ChargedRectangleSourceRAM.Descriptor)
abbrev Maps := ChargedRectangleReadoutRAM.Maps
abbrev Geometry := p (p (p w w) w) (p Source Maps)
abbrev Ranks := a (a w)
abbrev Stage := p Geometry (p (p w w) (p sc Ranks))
abbrev At := p Stage w

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def op {s : Ty} (o : NOp) (c d : Prog false s w) := (c.fork d).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def len {s t : Ty} (c : Prog false s (a t)) := c.comp (.atom .len)

def half (L a m : ℕ) := m+L*a+1

def geometryHeader : Prog false GeometryInput (p (p w w) w) :=
  let sizes := fst (.atom .fst)
  let queries := snd (.atom .fst)
  let H := op .add (op .add (fst queries) (op .mul (fst sizes) (snd sizes))) (lit 1)
  (H.fork (fst queries)).fork (snd queries)

/-- Chart preparation needs only the width parameters and the charged
rectangle's member tape. It can be retained across all grade transitions. -/
def prepare : Prog false GeometryInput Geometry := geometryHeader.fork
  ((ChargedFrameWordsRAM.directory false).fork (ChargedFrameWordsRAM.directory true))

def geometry (L a m f : ℕ) (ha : Even a) (M : Tape ℕ) : Geometry.T :=
  let v := fun i : Fin M.len => ChargedFrameWordsRAM.anchors a L (M.look i.val 0)
  let id := fun i : Fin M.len => M.look i.val 0
  (((half L a m,m),f),ChargedFrameDirectoryRAM.directory ha v id m f false,
    ChargedFrameDirectoryRAM.directory ha v id m f true)

def prepareWork (L a m f : ℕ) (M : Tape ℕ) :=
  2*(100*(M.len+1)*(L+1)^2+ChargedFrameDirectoryRAM.Work L a M.len m f+40)+80

def prepareCap (L a m f : ℕ) (M : Tape ℕ) :=
  max (ChargedFrameWordsRAM.cap (a+2) L M) (ChargedFrameDirectoryRAM.Cap L a M.len m f)+half L a m+2

theorem prepare_ok (L a m f : ℕ) (ha : Even a) (M : Tape ℕ)
    (hM : ∀ i<M.len, M.look i 0<(a+2)^L) :
    (run prepare (((L,a),m,f),M)).OK (geometry L a m f ha M) (prepareWork L a m f M) (prepareCap L a m f M) := by
  let C := prepareCap L a m f M
  have hD : max (ChargedFrameWordsRAM.cap (a+2) L M) (ChargedFrameDirectoryRAM.Cap L a M.len m f)≤C := by
    unfold C prepareCap; omega
  have hH : half L a m≤C := by unfold C prepareCap; omega
  have hh : (run geometryHeader (((L,a),m,f),M)).OK ((half L a m,m),f) 70 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [geometryHeader,fst,snd,op,lit,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    all_goals unfold half at hH; omega
  have hs := (ChargedFrameWordsRAM.directory_ok L a m f ha M false hM).mono le_rfl hD
  have hd := (ChargedFrameWordsRAM.directory_ok L a m f ha M true hM).mono le_rfl hD
  exact (pair hh (pair hs hd)).mono (by unfold prepareWork; omega) le_rfl

def chartBanks : Prog false At (p Source Maps) := snd (fst (.atom .fst))
def header : Prog false At (p (p w w) w) := fst (fst (.atom .fst))
def maskArgs : Prog false At LinearBundleAxesRAM.Args :=
  let Hm := fst header
  Hm.fork ((op .sub (fst Hm) (snd Hm)).fork (.atom .snd))
def rowBits : Prog false At w := op .mul (snd header) (op .mul (lit 2) (fst (fst header)))
def query : Prog false At Query :=
  let j : Prog false At w := .atom .snd
  let ranks := snd (snd (snd (.atom .fst)))
  ((maskArgs.comp LinearBundleAxesRAM.build).fork rowBits).fork
    ((get ranks j).fork (get (fst chartBanks) j))
def numQueries : Prog false Stage w := snd (fst (fst (.atom .fst)))
def memberCount : Prog false Stage w := len (get (fst (snd (.atom .fst))) (lit 0))
def out : Prog false Stage ChargedRectangleBoundaryRAM.OutputPlan :=
  (memberCount.fork (fst (.atom .snd))).fork ((fst (snd (.atom .snd))).fork (snd (snd (.atom .fst))))

/-- Join a cached chart bank to this boundary's rank directory. -/
def emit : Prog false Stage ChargedRectangleBoundaryRAM.Plan := out.fork (.tab numQueries query)

def queryAt (G : Geometry.T) (R : Ranks.T) (j : ℕ) : Query.T :=
  let ((H,m),f) := G.1
  ((LinearBundleAxesRAM.table H m (H-m) j,f*(2*H)),R.look j (Tape.empty _),
    G.2.1.look j (Tape.empty _))

def queries (G : Geometry.T) (R : Ranks.T) := Tape.tab G.1.1.2 (queryAt G R)

def plan (G : Geometry.T) (B V : ℕ) (scale : ℂ) (R : Ranks.T) :=
  ChargedRectangleBoundaryRAM.plan (G.2.1.look 0 (Tape.empty _)).len B V scale G.2.2 (queries G R)

def emitWork (H m : ℕ) := (m+1)*(250*(2*H+1)+130)+60
def emitCap (H m f : ℕ) (n : ℕ) := f*(2*H)+2*H+m+n+10

theorem emit_ok (G : Geometry.T) (B V : ℕ) (scale : ℂ) (R : Ranks.T)
    (hm : G.1.1.2≤G.1.1.1) :
    (run emit (G,(B,V),scale,R)).OK (plan G B V scale R)
      (emitWork G.1.1.1 G.1.1.2) (emitCap G.1.1.1 G.1.1.2 G.1.2 (G.2.1.look 0 (Tape.empty _)).len) := by
  obtain ⟨⟨⟨H,m⟩,f⟩,S,D⟩ := G
  change ℕ at H m f
  change m≤H at hm
  let Y : Geometry.T := (((H,m),f),S,D)
  let U : Stage.T := (Y,(B,V),scale,R)
  let n := (S.look 0 (Tape.empty _)).len
  let C := emitCap H m f n
  have hN : n≤C := by unfold C emitCap; omega
  have h1 : 1≤C := by unfold C emitCap; omega
  have h2 : 2≤C := by unfold C emitCap; omega
  have hC : 2*H+4≤C := by dsimp only [C,emitCap]; omega
  have hvol : f*(2*H)≤C := by dsimp only [C,emitCap]; omega
  have hM : m≤C := by dsimp only [C,emitCap]; omega
  have hcount : (run numQueries U).OK m 7 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [numQueries,fst,snd,U,Y,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hOut : (run out U).OK ((n,B,V),scale,D) 45 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [out,memberCount,fst,snd,len,get,lit,U,Y,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay,Ty.blank]
    exact hN
  have hq (j : ℕ) (_hj : j < m) : (run query (U,j)).OK (queryAt Y R j) (250*(2*H+1)+120) C := by
    have hMask : (run maskArgs (U,j)).OK ((H,m),H-m,j) 35 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;>
        simp [maskArgs,header,op,fst,snd,U,Y,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pass,Bill.pay]
      all_goals unfold C emitCap; omega
    have hbits : (run rowBits (U,j)).OK (f*(2*H)) 32 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;>
        simp [rowBits,header,op,fst,snd,lit,U,Y,Code.run,Atom.run,NOp.run,Bill.word,Bill.one,Bill.pass,Bill.pay,hvol,h2]
      all_goals unfold C emitCap; omega
    have hread : (run ((get (snd (snd (snd (.atom .fst)))) (.atom .snd)).fork
        (get (fst chartBanks) (.atom .snd))) (U,j)).OK
        (R.look j (Tape.empty _),S.look j (Tape.empty _)) 29 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;>
        simp [chartBanks,fst,snd,get,U,Y,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hBuild := (LinearBundleAxesRAM.build_ok H m (H-m) j (Nat.add_sub_of_le hm).le).mono le_rfl hC
    exact (pair (pair (seq hMask hBuild) hbits) hread).mono (by omega) le_rfl
  exact (pair hOut (tabulate numQueries query U m 7 _ C _ hM hcount hq)).mono
    (by unfold emitWork; ring_nf; omega) le_rfl

theorem query_read (G : Geometry.T) (R : Ranks.T) (B V : ℕ) (scale : ℂ) {j : ℕ}
    (hj : j < G.1.1.2) : atQuery (plan G B V scale R).2 j = queryAt G R j := by
  simp [plan,ChargedRectangleBoundaryRAM.plan,queries,atQuery,Tape.look_tab,hj]

theorem local_labels (L a m f : ℕ) (ha : Even a) (M : Tape ℕ) (B V : ℕ) (scale : ℂ)
    (R : Ranks.T) (hm : 0 < m) : (plan (geometry L a m f ha M) B V scale R).1.1.1=M.len := by
  let v := fun i : Fin M.len => ChargedFrameWordsRAM.anchors a L (M.look i.val 0)
  let id := fun i : Fin M.len => M.look i.val 0
  let S := ChargedFrameDirectoryRAM.directory ha v id m f false
  change (S.look 0 (Tape.empty _)).len=M.len
  rw [Tape.look_of_lt S _ (show 0<S.len from hm)]
  rfl

open SparseMiddleGradesRAM (grade grade_len)
open LinearMiddleTraversalSetupRAM (rankTable)

theorem query_fits (L a m f src dst nBits cap : ℕ) (ha : Even a) (M : Tape ℕ) (scale : ℂ)
    {j : ℕ} (hj : j < m) (hbits : m≤nBits)
    (hc : 2*(half L a m)≤cap) (hc' : 2^(f*(2*half L a m))+nBits.choose src+nBits.choose dst+M.len+8≤cap) :
    let V := 2^(f*(2*half L a m))
    let P := plan (geometry L a m f ha M) (nBits.choose dst) V scale (rankTable nBits src dst)
    IndexFits f V (nBits.choose src) cap (atQuery P.2 j) := by
  let H := half L a m
  let R := rankTable nBits src dst
  let G := geometry L a m f ha M
  let V := 2^(f*(2*H))
  let v := fun i : Fin M.len => ChargedFrameWordsRAM.anchors a L (M.look i.val 0)
  let id := fun i : Fin M.len => M.look i.val 0
  let S := ChargedFrameDirectoryRAM.directory ha v id m f false
  have hR : R.look j (Tape.empty _) = QueryGradeDirectoryRAM.ranks (2^nBits) (2^j)
      (grade nBits src) (grade nBits dst) := by
    have hj' : j < nBits := hj.trans_le hbits
    simp [R,rankTable,QueryGradeDirectoryRAM.table,QueryGradeDirectoryRAM.strideTape,Tape.look_tab,hj']
  have hlen : (R.look j (Tape.empty _)).len=nBits.choose dst := by
    rw [hR]; exact grade_len ..
  have hS : (S.look j (Tape.empty _)).len=M.len := by
    rw [Tape.look_of_lt S _ (show j < S.len from hj)]
    rfl
  change IndexFits f V (nBits.choose src) cap (atQuery (plan G (nBits.choose dst) V scale R).2 j)
  rw [query_read G R _ _ scale hj]
  change IndexFits f V _ cap ((LinearBundleAxesRAM.table H m (H-m) j,f*(2*H)),R.look j (Tape.empty _),
    S.look j (Tape.empty _))
  have hH : 0<2*H := by unfold H half; omega
  refine ⟨hH,hc,rfl,rfl,?_,?_⟩
  · change V+_+(R.look j (Tape.empty _)).len+(S.look j (Tape.empty _)).len+8≤cap
    rw [hlen,hS]; exact hc'
  · intro i hi
    change i<(R.look j (Tape.empty _)).len at hi
    change (R.look j (Tape.empty _)).look i 0≤_
    rw [hR] at hi ⊢
    change i<(grade nBits dst).len at hi
    rw [QueryGradeDirectoryRAM.ranks,Tape.look_tab,if_pos hi,←grade_len nBits src]
    exact SparseMiddleRoutingRAM.directory_le ..

end
end AdaptiveDFT.ChargedPreparedPlanRAM


