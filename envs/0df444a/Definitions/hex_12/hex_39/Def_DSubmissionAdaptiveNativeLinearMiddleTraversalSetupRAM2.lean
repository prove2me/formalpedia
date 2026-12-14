-- Prove2me | Definitions.hex_12.hex_39.Def_DSubmissionAdaptiveNativeLinearMiddleTraversalSetupRAM2
-- name    : DSubmissionAdaptiveNativeLinearMiddleTraversalSetupRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:00:24.458521+00:00
-- url     : https://prove2.me/theorems/12390c15-a33f-58d5-8bcf-85b8f1f5d49f
-- title:
--   D module Submission.AdaptiveNative.LinearMiddleTraversalSetupRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a1.hex_c0.Def_DSubmissionAdaptiveNativeLinearMiddleWidthPlanRAM2
import Definitions.hex_1c.hex_c9.Def_DSubmissionAdaptiveNativeAdaptivePreparedStepRAM
import Definitions.hex_76.hex_03.Def_DSubmissionAdaptiveNativeQueryGradeDirectoryRAM
import Definitions.hex_ab.hex_d3.Def_DSubmissionAdaptiveNativeMiddleGaugeTableRAM
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Prepare the shared geometry of a scheduled middle traversal

Each pair of adjacent grades has one table per direction. The last query
in each table is the identity query. The middle complement and the packed
chirp gauge are built once for all blocks, chunks and rectangle plans. -/

namespace AdaptiveDFT.LinearMiddleTraversalSetupRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearMiddleWidthPlanRAM (layout t f arity low tail W B volume slots)
open SparseMiddleGradesRAM (grade levels grade_len)
noncomputable section

abbrev Header := p w FlatMiddleSchedulerRAM.Dims
abbrev Width := LinearMiddleWidthPlanRAM.Output
abbrev State := SparseMiddleGradesRAM.State
abbrev Base := p Width State
abbrev Ranks := a (a w)
abbrev PairBank := a (p Ranks Ranks)
abbrev Context := p Base PairBank
abbrev Params := MiddleGaugeReadoutRAM.Params
abbrev Output := p Header (p Params Context)
abbrev Plans := PreparedRectangleInvoice.Plans

def fst {s u v : Ty} (p : Prog false s (Ty.p u v)) := Code.comp p (.atom .fst)
def snd {s u v : Ty} (p : Prog false s (Ty.p u v)) := Code.comp p (.atom .snd)
def get {s u : Ty} (p : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork p i) (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := Code.comp (.fork f g) (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
theorem seq {s u v : Ty} {f : Prog false s u} {g : Prog false u v} {x : s.T} {y : u.T} {z : v.T}
    {c d p : ℕ} (a : (run f x).OK y c p) (b : (run g y).OK z d p) :
    (run (f.comp g) x).OK z (c+d+1) p := (a.pass b).pay (Nat.zero_le p)
theorem pair {s u v : Ty} {f : Prog false s u} {g : Prog false s v} {x : s.T} {y : u.T} {z : v.T}
    {c d p : ℕ} (a : (run f x).OK y c p) (b : (run g x).OK z d p) :
    (run (f.fork g) x).OK (y,z) (c+(d+1)) p := a.pass (b.pass (Bill.one_ok _ _))

def bits (k : ℕ) := 2*t k
def half (k : ℕ) := arity k/2
def exponent (k : ℕ) := low k/2

def middle : Prog false Width w := fst (fst (.atom .snd))
def bitsArg : Prog false Width w := op .mul (lit 2) middle
def geometry : Prog false Width LinearMiddleWidthPlanRAM.Four := fst (.atom .snd)
def counts : Prog false Width LinearMiddleWidthPlanRAM.Param := fst (snd (.atom .snd))
def split : Prog false Width LinearMiddleWidthPlanRAM.Four := fst (snd (snd (.atom .snd)))
def hdr : Prog false Width Header :=
  .fork (fst (snd split)) (fst (snd (snd (snd (.atom .snd)))))
def geomArg : Prog false Width MiddleGaugeTableRAM.Pair :=
  .fork (op .div (snd (snd (snd geometry))) (lit 2)) (snd (snd counts))
def scalars : Prog false Width (p w w) :=
  .fork middle (op .div (fst split) (lit 2))
def stage : Prog false Width Base := .fork (.atom .id) (bitsArg.comp SparseMiddleGradesRAM.buildWithSize)

abbrev AtRank := p Base w
def queryArgs (down : Bool) : Prog false AtRank QueryGradeDirectoryRAM.FromGrades :=
  let r : Prog false AtRank w := .atom .snd
  let next := op .add r (lit 1)
  .fork (snd (.atom .fst)) (if down then .fork next r else .fork r next)
def rankPair : Prog false AtRank (p Ranks Ranks) :=
  .fork ((queryArgs false).comp QueryGradeDirectoryRAM.fromGrades) ((queryArgs true).comp QueryGradeDirectoryRAM.fromGrades)
def ranks : Prog false Base PairBank := .tab ((.atom .fst : Prog false Base Width).comp middle) rankPair
def compArg : Prog false Base SparseMiddleRoutingRAM.ChartInput :=
  .fork (fst (.atom .snd)) (get (snd (.atom .snd)) ((.atom .fst : Prog false Base Width).comp middle))
def readout : Prog false Base Params :=
  .fork ((.atom .fst : Prog false Base Width).comp scalars) (.fork (compArg.comp MiddleGaugeReadoutRAM.complement)
    ((.atom .fst : Prog false Base Width).comp (geomArg.comp MiddleGaugeTableRAM.compile)))
def assemble : Prog false Base Output :=
  .fork ((.atom .fst : Prog false Base Width).comp hdr) (.fork readout (.fork (.atom .id) ranks))

/-- Reuse a width layout if the caller has already prepared it. -/
def fromWidth : Prog false Width Output := stage.comp assemble

/-- Complete width-only grade, query, complement and gauge setup. -/
def prepare : Prog false w Output := LinearMiddleWidthPlanRAM.plan.comp fromWidth

def rankTable (n src dst : ℕ) := QueryGradeDirectoryRAM.table (2^n) (grade n src) (grade n dst)
  (QueryGradeDirectoryRAM.strideTape n)
def pairBank (n t : ℕ) : PairBank.T :=
  Tape.tab t fun r => (rankTable n r (r+1),rankTable n (r+1) r)
def base (k : ℕ) : Base.T := (layout k,2^(bits k),levels (bits k))
def context (k : ℕ) : Context.T := (base k,pairBank (bits k) (t k))
def header (k : ℕ) : Header.T := (tail k,FlatMiddleSchedulerRAM.dims (W k) (B k) (volume k) (slots k))
def complement (k : ℕ) := MiddleGaugeReadoutRAM.complementTable (2^(bits k)) (grade (bits k) (t k))
def gauge (k : ℕ) := MiddleGaugeTableRAM.table (half k) (f k)
def params (k : ℕ) : Params.T := ((t k,exponent k),complement k,gauge k)
def result (k : ℕ) : Output.T := (header k,params k,context k)

def rankWork (n src dst : ℕ) := 2^n+65*(n.choose src+1)+180*(n+1)*(n.choose dst+1)+50
def rankPairWork (n r : ℕ) := rankWork n r (r+1)+rankWork n (r+1) r+40
def directoryWork (n t : ℕ) := 20+5*t+∑ r ∈ range t, rankPairWork n r
def setupWork (k : ℕ) := 1500*(2^(bits k)+1)+directoryWork (bits k) (t k)+
  100*((bits k).choose (t k)+1)+2^(bits k)+1400*(volume k+1)+200
def setupCap (k : ℕ) := 10*2^(bits k)+bits k+volume k+arity k+low k+25
def work (k : ℕ) := (k+2)^LinearMiddleWidthPlanRAM.workDegree+setupWork k+1
def cap (k : ℕ) := max ((2^k+2)^LinearMiddleWidthPlanRAM.wordDegree) (setupCap k)

theorem half_size (k : ℕ) : 2*half k=arity k := by
  change 2*((2*(LinearMiddleWidthPlanRAM.m k+LinearMiddleWidthPlanRAM.d k-1))/2)=_
  rw [Nat.mul_div_cancel_left _ (by decide)]
  rfl
theorem gauge_width (k : ℕ) : 2*half k*f k=low k := by rw [half_size,Nat.mul_comm]; rfl
theorem exponent_eq (k : ℕ) : exponent k=half k*f k := by
  rw [exponent,←gauge_width]
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
theorem gauge_len (k : ℕ) : (gauge k).len=volume k := by
  rw [gauge,MiddleGaugeTableRAM.table_len,gauge_width]; rfl

theorem rankPair_ok (k r : ℕ) (hr : r<t k) :
    (run rankPair (base k,r)).OK ((pairBank (bits k) (t k)).pos ⟨r,hr⟩)
      (rankPairWork (bits k) r) (setupCap k) := by
  let n := bits k
  let c := setupCap k
  have ht : t k ≤ n := by change t k ≤ 2*t k; omega
  have hn : 0<n := by rw [show n=LinearMiddleWidthPlanRAM.m k+1 from LinearMiddleWidthPlanRAM.twice_t k]; omega
  have hmin : n+4≤c := by dsimp [c,setupCap,n]; generalize (2:ℕ) ^ bits k = size; omega
  have one (down : Bool) : (run ((queryArgs down).comp QueryGradeDirectoryRAM.fromGrades) (base k,r)).OK
      (rankTable n (if down then r+1 else r) (if down then r else r+1))
      (rankWork n (if down then r+1 else r) (if down then r else r+1)+18) c := by
    let src := if down then r+1 else r
    let dst := if down then r else r+1
    have hS : src≤n := by dsimp [src]; split <;> omega
    have hD : dst≤n := by dsimp [dst]; split <;> omega
    have ha : (run (queryArgs down) (base k,r)).OK ((2^n,levels n),src,dst) 16 c := by
      cases down <;> refine ⟨rfl,?_,?_,?_⟩ <;>
        simp [queryArgs,op,snd,lit,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay] <;> omega
    have hb := QueryGradeDirectoryRAM.fromGrades_ok n src dst hn hS hD
    rw [grade_len,grade_len] at hb
    have hcap : 2*2^n+n.choose src+n.choose dst+n+6≤c := by
      have hs := Nat.choose_le_two_pow n src
      have hd := Nat.choose_le_two_pow n dst
      change _≤10*2^n+n+volume k+arity k+low k+25
      omega
    exact (seq ha (hb.mono le_rfl hcap)).mono (by dsimp [rankWork,src,dst]; omega) le_rfl
  exact (pair (one false) (one true)).mono (by dsimp [rankPairWork,n]; omega) le_rfl

theorem ranks_ok (k : ℕ) :
    (run ranks (base k)).OK (pairBank (bits k) (t k)) (directoryWork (bits k) (t k)) (setupCap k) := by
  let n := bits k
  let c := setupCap k
  have ht : t k≤c := by change t k≤10*2^n+2*t k+volume k+arity k+low k+25; generalize (2:ℕ)^n = size; omega
  have hh : (run ((.atom .fst : Prog false Base Width).comp middle) (base k)).OK (t k) 8 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [middle,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hb := Bill.tab_ok (v:=fun r => (rankTable n r (r+1),rankTable n (r+1) r))
    (f:=fun r => run rankPair (base k,r)) (rankPairWork n) (t k) c (p Ranks Ranks).blank ht (fun i hi => rankPair_ok k i hi)
  exact ((hh.pass hb).pay (t:=1) (Nat.zero_le c)).mono (by simp [directoryWork,Finset.sum_add_distrib,n]; omega) le_rfl

theorem fromWidth_ok (k : ℕ) :
    (run fromWidth (layout k)).OK (result k) (setupWork k) (setupCap k) := by
  let n := bits k
  let c := setupCap k
  let T := t k
  let V := volume k
  have hT : T≤n := by change t k≤2*t k; omega
  have hH : half k≤arity k := Nat.div_le_self ..
  have hE : exponent k≤low k := Nat.div_le_self ..
  have hsmall : n+4≤c ∧ T≤c ∧ 2≤c ∧ half k≤c ∧ exponent k≤c := by
    dsimp [c,setupCap,n,T] at *
    generalize (2:ℕ)^(bits k)=size at *
    omega
  have hn : (run bitsArg (layout k)).OK n 12 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [bitsArg,middle,op,fst,lit,Code.run,Atom.run,NOp.run,Bill.one,
      Bill.word,Bill.pass,Bill.pay,layout]
    change 2≤c ∧ 2*t k≤c
    exact ⟨hsmall.2.2.1,(Nat.le_add_right n 4).trans hsmall.1⟩
  have hg := SparseMiddleGradesRAM.buildWithSize_ok n
  have hgrades := seq hn (hg.mono le_rfl (show 4*2^n+n+4≤c by
    change _≤10*2^n+n+volume k+arity k+low k+25
    generalize (2:ℕ)^n = v; omega))
  have hstage := pair (f:=(.atom .id : Prog false Width Width)) (x:=layout k) (Bill.one_ok (layout k) c) hgrades
  have hWidth : (run (.atom .fst : Prog false Base Width) (base k)).OK (layout k) 1 c := Bill.one_ok _ _
  have hHeader : (run hdr (layout k)).OK (header k) 30 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [hdr,split,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hParams : (run scalars (layout k)).OK (T,exponent k) 24 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [scalars,split,middle,op,lit,fst,snd,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay,layout]
    exact ⟨hsmall.2.2.1,hsmall.2.2.2.2⟩
  have hGeom : (run geomArg (layout k)).OK (half k,f k) 28 c := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [geomArg,geometry,counts,op,lit,fst,snd,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay,layout]
    exact ⟨hsmall.2.2.1,hsmall.2.2.2.1⟩
  have hgauge := MiddleGaugeTableRAM.compile_ok (half k) (f k)
  rw [gauge_width] at hgauge
  have hgcap : 2^(low k)+4≤c := by
    change V+4≤10*2^n+n+V+arity k+low k+25
    generalize (2:ℕ)^n=size
    omega
  have hga := seq hWidth (seq hGeom (hgauge.mono le_rfl hgcap))
  have hcompArgs : (run compArg (base k)).OK (2^n,grade n T) 19 c := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [compArg,get,fst,snd,middle,base,layout,Code.run,Atom.run,
      Bill.one,Bill.pass,Bill.pay,Ty.blank]
    refine ⟨rfl,?_⟩
    change (levels n).look T (Tape.empty ℕ)=grade n T
    rw [levels,Tape.look_tab,if_pos (show T<n+1 by omega)]
  have hc := MiddleGaugeReadoutRAM.complement_ok (2^n) (grade n T)
  rw [grade_len] at hc
  have hccap : 2^n+n.choose T+3≤c := by
    have h := Nat.choose_le_two_pow n T
    change _≤10*2^n+n+V+arity k+low k+25
    omega
  have hco := seq hcompArgs (hc.mono le_rfl hccap)
  have hread := pair (seq hWidth hParams) (pair hco hga)
  have hctx := pair (f:=(.atom .id : Prog false Base Base)) (x:=base k) (Bill.one_ok (base k) c) (ranks_ok k)
  exact (seq hstage (pair (seq hWidth hHeader) (pair hread hctx))).mono
    (by dsimp [setupWork,V,T,n,volume]; omega) le_rfl

theorem prepare_ok (k : ℕ) : (run prepare k).OK (result k) (work k) (cap k) :=
  seq ((LinearMiddleWidthPlanRAM.plan_ok k).mono le_rfl (le_max_left _ _))
    ((fromWidth_ok k).mono le_rfl (le_max_right _ _))

/-- The rectangle compiler receives all shared tables and the original width
layout. This adapter installs its two-dimensional plan tape beside the exact
parameters consumed by the normalized grade driver. -/
def complete (rectangles : Prog false Context Plans) : Prog false w AdaptivePreparedStepRAM.Preparation :=
  prepare.comp (.fork (.atom .fst) (.fork ((snd (.atom .snd) : Prog false Output Context).comp rectangles)
    (fst (.atom .snd))))

theorem complete_ok (rectangles : Prog false Context Plans) (k rectWork rectCap : ℕ) (Q : Plans.T)
    (hr : (run rectangles (context k)).OK Q rectWork rectCap) :
    (run (complete rectangles) k).OK (header k,Q,params k) (work k+rectWork+14) (max (cap k) rectCap) := by
  let C := max (cap k) rectCap
  have hs : (run (snd (.atom .snd) : Prog false Output Context) (result k)).OK (context k) 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hp : (run (fst (.atom .snd) : Prog false Output Params) (result k)).OK (params k) 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have h := pair (f:=(.atom .fst : Prog false Output Header)) (x:=result k) (Bill.one_ok (header k) C)
    (pair (seq hs (hr.mono le_rfl (le_max_right _ _))) hp)
  exact (seq ((prepare_ok k).mono le_rfl (le_max_left _ _)) h).mono (by omega) le_rfl

theorem rank_read (k r : ℕ) (hr : r<t k) :
    let A := ((run prepare k).val.2.2.2).look r (p Ranks Ranks).blank
    A.1=rankTable (bits k) r (r+1) ∧ A.2=rankTable (bits k) (r+1) r := by
  rw [(prepare_ok k).result]
  simp [result,context,pairBank,Tape.look_tab,hr]

theorem complement_read (k i : ℕ) (hi : i<B k) :
    let j := ((run prepare k).val.2.1.2.1).look i 0
    j<B k ∧ (grade (bits k) (t k)).look j 0=2^(bits k)-1-(grade (bits k) (t k)).look i 0 := by
  rw [(prepare_ok k).result]
  have hlen : (grade (bits k) (t k)).len=B k := by
    rw [grade_len,show bits k=LinearMiddleWidthPlanRAM.m k+1 from LinearMiddleWidthPlanRAM.twice_t k]
    rfl
  exact (MiddleGaugeReadoutRAM.complement_target (t k) i (hlen ▸ hi)).imp (fun h => hlen ▸ h) id

/-- At large input widths the entire three-fold grade enumeration envelope
fits within the parent signal exponent. -/
theorem grade_bits_fit {k : ℕ} (hk : 64≤k) : 3*bits k≤k := by
  let e := Nat.log 2 k
  let a := 2^(e/3)
  have he : 6≤e := Nat.le_log_of_pow_le (by decide : 1<2) hk
  have ha : 4≤a := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤e/3 by omega)
  have hd : 8*a≤k := by
    have hp := (Nat.pow_le_pow_right (by decide : 0<2) (show 3+e/3≤e by omega)).trans
      (Nat.pow_log_le_self 2 (show k≠0 by omega))
    norm_num [pow_add,a] at hp ⊢
    exact hp
  have hn : bits k=max 3 (a+1)+1 := LinearMiddleWidthPlanRAM.twice_t k
  rw [hn,max_eq_right (by omega)]
  omega

theorem rank_envelope (n src dst : ℕ) : rankWork n src dst ≤ 600*(2^n)^2 := by
  let U := 2^n
  have hn : n+1≤U := Nat.lt_two_pow_self
  have hp : 1≤U := Nat.two_pow_pos _
  have hS : n.choose src≤U := Nat.choose_le_two_pow ..
  have hD : n.choose dst≤U := Nat.choose_le_two_pow ..
  have hsq : U≤U^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right U hp
  calc
    rankWork n src dst ≤ U+65*(U+1)+180*U*(U+1)+50 := by
      unfold rankWork
      gcongr
    _ ≤ 600*U^2 := by nlinarith only [hp,hsq]

theorem setup_linear {k : ℕ} (hk : 64≤k) : setupWork k ≤ 8000*(2^k+1) := by
  let n := bits k
  let U := 2^n
  have hpos : 1≤U := Nat.two_pow_pos _
  have hsmall : t k≤U := (show t k≤n by change t k≤2*t k; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hU₁ : U≤U^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right U hpos
  have hU₂ : U^2≤U^3 := Nat.pow_le_pow_right hpos (by decide)
  have hU₃ : U^3≤2^k := by
    change (2^n)^3≤_
    rw [←pow_mul,Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) (grade_bits_fit hk)
  have hV : volume k≤2^k := Nat.pow_le_pow_right (by decide) (LinearMiddleWidthPlanRAM.low_le k)
  have hB : n.choose (t k)≤U := Nat.choose_le_two_pow ..
  have hr (r : ℕ) : rankPairWork n r ≤ 1240*U^2 := by
    have ha := rank_envelope n r (r+1)
    have hb := rank_envelope n (r+1) r
    change _≤600*U^2 at ha hb
    unfold rankPairWork; omega
  have hsum : (∑ r ∈ range (t k), rankPairWork n r) ≤ 1240*U^3 := calc
    _ ≤ ∑ _i ∈ range (t k), 1240*U^2 := sum_le_sum fun _ _ => hr _
    _ = t k*(1240*U^2) := by simp
    _ ≤ U*(1240*U^2) := Nat.mul_le_mul_right _ hsmall
    _ = _ := by ring
  change 1500*(U+1)+(20+5*t k+∑ r ∈ range (t k), rankPairWork n r)+100*(n.choose (t k)+1)+U+
    1400*(volume k+1)+200≤_
  generalize (2:ℕ)^k = N at *
  omega

theorem words_linear {k : ℕ} (hk : 10800≤k) : setupCap k≤14*2^k+25 := by
  have hbits := grade_bits_fit (show 64≤k by omega)
  have hn : bits k≤k := by omega
  have hsize := Nat.pow_le_pow_right (by decide : 0<2) hn
  have hlow := LinearMiddleWidthPlanRAM.low_le k
  have hV : volume k≤2^k := Nat.pow_le_pow_right (by decide) hlow
  have hK : k≤2^k := Nat.le_of_lt Nat.lt_two_pow_self
  have hf := ((LinearMiddleWidthPlanRAM.active_iff k).1 (LinearMiddleWidthPlanRAM.active_large hk)).2
  have ha : arity k≤k := (Nat.div_pos_iff.mp hf).2.trans (Nat.sub_le ..)
  change 10*2^(bits k)+bits k+volume k+arity k+low k+25≤_
  omega

/-- Width planning, both orientations of all adjacent grade directories,
the complement and the gauge together cost at most a constant per parent
signal entry at all sufficiently large widths. -/
theorem eventually_prepare_linear :
    ∀ᶠ k : ℕ in Filter.atTop, (run prepare k).OK (result k) (8100*(2^k+1)) (cap k) := by
  filter_upwards [LinearMiddleWidthPlanRAM.eventually_plan_linear,Filter.eventually_ge_atTop 64] with k h hk
  have hh := seq (h.mono le_rfl (le_max_left _ _)) ((fromWidth_ok k).mono le_rfl (le_max_right _ _))
  exact hh.mono (by have := setup_linear hk; omega) le_rfl

abbrev Adjacent := p Context (p w w)

/-- Select the already materialized one-based rank table for a directed
adjacent grade pair. -/
def adjacent : Prog false Adjacent Ranks :=
  let src := fst (.atom .snd)
  let dst := snd (.atom .snd)
  let pairs := snd (.atom .fst)
  .ifz (op .lt src dst) (snd (get pairs dst)) (fst (get pairs src))

theorem adjacent_ok (k src dst : ℕ) (hs : src≤t k) (hd : dst≤t k)
    (hedge : src+1=dst ∨ dst+1=src) :
    (run adjacent (context k,src,dst)).OK (rankTable (bits k) src dst) 30 1 := by
  rcases hedge with rfl|rfl
  · have hlt : src<t k := by omega
    refine ⟨?_,?_,?_,?_⟩ <;> simp [adjacent,op,get,fst,snd,context,pairBank,Code.run,Atom.run,NOp.run,
      Ty.blank,Tape.look_tab,hlt,Bill.one,Bill.word,Bill.pass,Bill.pay]
  · have hlt : dst<t k := by omega
    refine ⟨?_,?_,?_,?_⟩ <;> simp [adjacent,op,get,fst,snd,context,pairBank,Code.run,Atom.run,NOp.run,
      Ty.blank,Tape.look_tab,hlt,Bill.one,Bill.word,Bill.pass,Bill.pay]

theorem rank_query (k src dst j : ℕ) (hj : j<bits k) :
    (rankTable (bits k) src dst).look j (Tape.empty ℕ) =
      QueryGradeDirectoryRAM.ranks (2^(bits k)) (2^j) (grade (bits k) src) (grade (bits k) dst) := by
  simp [rankTable,QueryGradeDirectoryRAM.table,QueryGradeDirectoryRAM.strideTape,Tape.look_tab,hj]


end
end AdaptiveDFT.LinearMiddleTraversalSetupRAM


