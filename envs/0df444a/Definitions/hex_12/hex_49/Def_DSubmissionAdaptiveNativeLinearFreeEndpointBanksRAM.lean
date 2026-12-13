-- Prove2me | Definitions.hex_12.hex_49.Def_DSubmissionAdaptiveNativeLinearFreeEndpointBanksRAM
-- name    : DSubmissionAdaptiveNativeLinearFreeEndpointBanksRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:17:34.226297+00:00
-- url     : https://prove2.me/theorems/12498f47-9643-506e-b2ee-84b3b3333a6f
-- title:
--   D module Submission.AdaptiveNative.LinearFreeEndpointBanksRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6e.hex_ab.Def_DSubmissionAdaptiveNativeLinearFreeChartNumbering
import Definitions.hex_a0.hex_c8.Def_DSubmissionAdaptiveNativeFreePreparedPlanRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Compile all physical signed maps for a free rectangle

Both auxiliary banks run once. Each count-bit row contains one alignment map
per spectrum row. Source auxiliary descriptors retain their global labels and
destination auxiliary descriptors address the local convolution result.
-/
namespace AdaptiveDFT.LinearFreeEndpointBanksRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearFreeChartSetupRAM (Plan Bank)
open FreeQueryMixingRAM (Routes Chart)
open FreeRectangleEndpointsRAM (Descriptor)
noncomputable section

abbrev Dims := p (p w w) w
abbrev Powers := Ty.a w
abbrev Cfg := p Dims Powers
abbrev Input := p Dims LinearFreeChartSetupRAM.Output
abbrev Context := p Cfg LinearFreeChartSetupRAM.Output
abbrev Side := p Cfg Bank
abbrev AuxKey := p Cfg Plan
abbrev RouteKey := p Cfg (p w Plan)
abbrev SideOutput := p (Ty.a Descriptor) (Ty.a Routes)
abbrev Output := p FreePreparedPlanRAM.Endpoints FreePreparedPlanRAM.QueryBanks

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def len {s t : Ty} (c : Prog false s (Ty.a t)) := c.comp (.atom .len)
def get {s t : Ty} (c : Prog false s (Ty.a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (c e : Prog false s w) := (c.fork e).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def dims (m n f : ℕ) : Dims.T := ((m,n),f)
def powers (m n : ℕ) := Tape.tab (m+n+2) fun i => 2^i
def cfg (m n f : ℕ) : Cfg.T := (dims m n f,powers m n)
def count : Prog false Dims w := op .add (op .add (fst (.atom .fst)) (snd (.atom .fst))) (lit 2)
def powerRow : Prog false (p Dims w) w := ((lit 2).fork (.atom .snd)).comp LinearCoverInitialRAM.power
def config : Prog false Dims Cfg := (Code.atom .id).fork (.tab count powerRow)
def mw {s : Ty} (G : Prog false s Cfg) := fst (fst (fst G))
def nw {s : Ty} (G : Prog false s Cfg) := snd (fst (fst G))
def fw {s : Ty} (G : Prog false s Cfg) := snd (fst G)
def powAt {s : Ty} (G : Prog false s Cfg) (i : Prog false s w) := get (snd G) i
def auxArg : Prog false AuxKey LinearAuxiliaryChartCompilerRAM.Input :=
  let G : Prog false AuxKey Cfg := .atom .fst
  (((powAt G (mw G)).fork (powAt G (nw G))).fork (fw G)).fork (.atom .snd)
def routeArg (dst : Bool) : Prog false RouteKey LinearCanonicalLabelRAM.RouteIn :=
  let G : Prog false RouteKey Cfg := .atom .fst
  let j := fst (.atom .snd)
  let P := snd (.atom .snd)
  let h := snd P
  let top := op .sub (op .sub (mw G) (lit 1)) j
  let span := powAt G (op .add (mw G) (nw G))
  let comp := powAt G (op .sub (op .add (nw G) (lit 1)) h)
  let geom := ((powAt G j).fork (powAt G top)).fork ((span.fork (powAt G h)).fork (comp.fork (lit dst.toNat)))
  (geom.fork h).fork (((fst P).fork (lit dst.toNat)).fork (fw G))

def auxInput (m n f : ℕ) (P : Plan.T) : LinearAuxiliaryChartCompilerRAM.Input.T := (((2^m,2^n),f),P)
def geom (m n j h : ℕ) (dst : Bool) : LinearPhysicalRouteRAM.Geom.T :=
  ((2^j,2^(m-1-j)),(2^(m+n),2^h),2^(n+1-h),dst.toNat)
def routeInput (m n f j : ℕ) (P : Plan.T) (dst : Bool) : LinearCanonicalLabelRAM.RouteIn.T :=
  ((geom m n j P.2 dst,P.2),(P.1,dst.toNat),f)

def entry : Prog false (p Side w) (p w Plan) := get (snd (.atom .fst)) (.atom .snd)
def auxRow (dst : Bool) : Prog false (p Side w) Descriptor :=
  let key := (fst (.atom .fst)).fork (snd entry)
  (if dst then .atom .snd else fst entry).fork (key.comp (auxArg.comp (LinearAuxiliaryChartCompilerRAM.compile false dst)))
def auxBank (dst : Bool) : Prog false Side (Ty.a Descriptor) := .tab (len (.atom .snd)) (auxRow dst)
def routeRow (dst : Bool) : Prog false (p (p Side w) w) Chart :=
  let X := fst (.atom .fst)
  let j := snd (.atom .fst)
  let P := snd (get (snd X) (.atom .snd))
  ((fst X).fork (j.fork P)).comp ((routeArg dst).comp LinearCanonicalLabelRAM.compile)
def routes (dst : Bool) : Prog false (p Side w) Routes := .tab (len (snd (.atom .fst))) (routeRow dst)
def side (dst : Bool) : Prog false Side SideOutput :=
  (auxBank dst).fork (.tab (mw (.atom .fst)) (routes dst))
def select (dst : Bool) : Prog false Context Side :=
  (.atom .fst : Prog false Context Cfg).fork (if dst then snd (.atom .snd) else fst (.atom .snd))
def reorder : Prog false (p SideOutput SideOutput) Output :=
  ((fst (.atom .fst)).fork (fst (.atom .snd))).fork ((snd (.atom .fst)).fork (snd (.atom .snd)))
def compile : Prog false Input Output :=
  ((Code.comp (.atom .fst) config).fork (.atom .snd)).comp
    ((((select false).comp (side false)).fork ((select true).comp (side true))).comp reorder)

def configWork (m n : ℕ) := 40*(m+n+3)^2
theorem config_ok (m n f cap : ℕ) (hc : m+n+2≤cap) (hpow : 2^(m+n+1)≤cap) :
    (run config (dims m n f)).OK (cfg m n f) (configWork m n) cap := by
  have hlen : (run count (dims m n f)).OK (m+n+2) 20 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [count,dims,op,lit,fst,snd,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.word,Bill.one]
    omega
  have hr (i : ℕ) (hi : i < m+n+2) : (run powerRow (dims m n f,i)).OK (2^i) (20*(m+n+2)+6) cap := by
    have hp := (Nat.pow_le_pow_right (by decide : 0<2) (show i ≤ m+n+1 by omega)).trans hpow
    have arg := pair (s:=p Dims w) (x:=(dims m n f,i)) (f:=lit 2) (g:=.atom .snd)
      (Bill.word_ok (show 2≤cap by omega)) (Bill.one_ok i cap)
    exact (seq arg (LinearCoverInitialRAM.power_ok 2 i cap (by decide) (by omega) hp)).mono (by omega) le_rfl
  have ht := tabulate count powerRow (dims m n f) _ _ _ cap _ hc hlen hr
  exact (pair (f:=(.atom .id : Prog false Dims Dims)) (Bill.one_ok (dims m n f) _) ht).mono
    (by dsimp [configWork]; nlinarith) le_rfl

theorem pow_read {m n i : ℕ} (hi : i < m+n+2) : (powers m n).look i 0=2^i := by
  simp [powers,Tape.look_tab,hi]

theorem auxArg_ok (m n f cap : ℕ) (P : Plan.T) :
    (run auxArg (cfg m n f,P)).OK (auxInput m n f P) 65 cap := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [auxArg,auxInput,cfg,dims,mw,nw,fw,powAt,fst,snd,get,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Ty.blank]
  exact ⟨pow_read (by omega),pow_read (by omega)⟩

theorem routeArg_ok (m n f j cap : ℕ) (P : Plan.T) (dst : Bool)
    (hj : j < m) (hp : P.2≤n+1) (hc : m+n+2≤cap) :
    (run (routeArg dst) (cfg m n f,j,P)).OK (routeInput m n f j P dst) 160 cap := by
  have ph : P.2 < m+n+2 := Nat.lt_of_le_of_lt hp (show n+1 < m+n+2 by omega)
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp [routeArg,routeInput,geom,cfg,dims,mw,nw,fw,powAt,fst,snd,get,op,lit,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,Ty.blank]
  · simp only [pow_read (m:=m) (n:=n) (i:=j) (by omega),pow_read (m:=m) (n:=n) (i:=m-1-j) (by omega),
      pow_read (m:=m) (n:=n) (i:=m+n) (by omega),pow_read (m:=m) (n:=n) (i:=P.2) ph,
      pow_read (m:=m) (n:=n) (i:=n+1-P.2) (by omega),and_self]
  · cases dst <;> simp <;> omega

def lookup (E : Bank.T) (i : ℕ) : (p w Plan).T := E.look i (p w Plan).blank
def endpointTape (E : Bank.T) (dst : Bool) (A : ℕ → Chart.T) := Tape.tab E.len fun i =>
  (if dst then i else (lookup E i).1,A i)
def routeTape (m H : ℕ) (R : ℕ → ℕ → Chart.T) := Tape.tab m fun j => Tape.tab H (R j)

/-- The two per-row proofs come from the fixed, closed chart compilers.
Every valid physical chart has the same auxiliary dimension. -/
structure Valid (m n f : ℕ) (E : Bank.T) (dst : Bool) (A : ℕ → Chart.T) (R : ℕ → ℕ → Chart.T)
    (auxWork routeWork cap : ℕ) : Prop where
  prefixBound : ∀ i<E.len, (lookup E i).2.2≤n+1
  auxiliary : ∀ i<E.len, (run (LinearAuxiliaryChartCompilerRAM.compile false dst)
    (auxInput m n f (lookup E i).2)).OK (A i) auxWork cap
  alignment : ∀ j < m, ∀ i<E.len, (run LinearCanonicalLabelRAM.compile
    (routeInput m n f j (lookup E i).2 dst)).OK (R j i) routeWork cap

set_option maxHeartbeats 1600000 in
theorem side_ok {m n f AW RW C : ℕ} (dst : Bool) (E : Bank.T) (A : ℕ → Chart.T) (R : ℕ → ℕ → Chart.T)
    (hv : Valid m n f E dst A R AW RW C) (hh : E.len≤C) (hd : m+n+2≤C) :
    (run (side dst) (cfg m n f,E)).OK (endpointTape E dst A,routeTape m E.len R)
      ((AW+120)*(E.len+1)+(m+1)*((RW+220)*(E.len+1)+20)+20) C := by
  let X : Side.T := (cfg m n f,E)
  have haux (i : ℕ) (hi : i<E.len) : (run (auxRow dst) (X,i)).OK
      (if dst then i else (lookup E i).1,A i) (AW+110) C := by
    have hg : (run (fst (.atom .fst) : Prog false (p Side w) Cfg) (X,i)).OK (cfg m n f) 3 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hp : (run (snd entry) (X,i)).OK (lookup E i).2 15 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,entry,get,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hidx : (run (if dst then (.atom .snd : Prog false (p Side w) w) else fst entry) (X,i)).OK
        (if dst then i else (lookup E i).1) 15 C := by
      cases dst <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,entry,get,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    exact (pair hidx (seq (pair hg hp) (seq (auxArg_ok m n f C _) (hv.auxiliary i hi)))).mono (by omega) le_rfl
  have hlen : (run (len (.atom .snd) : Prog false Side w) X).OK E.len 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,X,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hh]
  have hauxs := tabulate _ _ X E.len _ _ C _ hh hlen haux
  have hroute (j : ℕ) (hj : j < m) (i : ℕ) (hi : i<E.len) :
      (run (routeRow dst) ((X,j),i)).OK (R j i) (RW+210) C := by
    let Y := (fst (.atom .fst) : Prog false (p (p Side w) w) Side)
    have hg : (run (fst Y) ((X,j),i)).OK (cfg m n f) 6 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [Y,fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    have hjw : (run (snd (.atom .fst) : Prog false (p (p Side w) w) w) ((X,j),i)).OK j 3 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    have hp : (run (snd (get (snd Y) (.atom .snd))) ((X,j),i)).OK (lookup E i).2 17 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [Y,snd,get,fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    exact (seq (pair hg (pair hjw hp)) (seq (routeArg_ok m n f j C _ dst hj (hv.prefixBound i hi) hd)
      (hv.alignment j hj i hi))).mono (by omega) le_rfl
  have hroutes (j : ℕ) (hj : j < m) : (run (routes dst) (X,j)).OK (Tape.tab E.len (R j))
      ((RW+220)*(E.len+1)) C := by
    have hln : (run (len (snd (.atom .fst)) : Prog false (p Side w) w) (X,j)).OK E.len 5 C := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,snd,X,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hh]
    exact (tabulate (len (snd (.atom .fst))) (routeRow dst) (X,j) E.len 5 (RW+210) C (R j) hh hln (hroute j hj)).mono (by nlinarith) le_rfl
  have hm : (run (mw (.atom .fst) : Prog false Side w) X).OK m 8 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [mw,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hall := tabulate _ _ X m _ _ C _ (by omega) hm hroutes
  exact (pair hauxs hall).mono (by nlinarith) le_rfl

def bankWork (m n H K AW RW : ℕ) := configWork m n+
  (AW+120)*(H+K+2)+(m+1)*((RW+220)*(H+K+2)+40)+100

/-- Both endpoint lengths and the count-bit height are charged at each physical
allocation. There is one directory of powers for the complete rectangle. -/
theorem compile_ok {m n f AW RW C : ℕ} (S D : Bank.T) (A B : ℕ → Chart.T) (U V : ℕ → ℕ → Chart.T)
    (hs : Valid m n f S false A U AW RW C) (hd : Valid m n f D true B V AW RW C)
    (hS : S.len≤C) (hD : D.len≤C) (hbits : m+n+2≤C) (hpow : 2^(m+n+1)≤C) :
    (run compile (dims m n f,S,D)).OK
      ((endpointTape S false A,endpointTape D true B),routeTape m S.len U,routeTape m D.len V)
      (bankWork m n S.len D.len AW RW) C := by
  let X : Input.T := (dims m n f,S,D)
  let Y : Context.T := (cfg m n f,S,D)
  have hi := pair (seq (f:=(.atom .fst : Prog false Input Dims)) (x:=X) (Bill.one_ok (dims m n f) C)
    (config_ok m n f C hbits hpow)) (g:=(.atom .snd : Prog false Input LinearFreeChartSetupRAM.Output))
      (Bill.one_ok (S,D) C)
  have sel (dst : Bool) : (run (select dst) Y).OK (cfg m n f,if dst then D else S) 6 C := by
    cases dst <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [select,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hL := seq (sel false) (side_ok false S A U hs hS hbits)
  have hR := seq (sel true) (side_ok true D B V hd hD hbits)
  have ho (l r : SideOutput.T) : (run reorder (l,r)).OK ((l.1,r.1),l.2,r.2) 18 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [reorder,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact (seq hi (seq (pair hL hR) (ho _ _))).mono (by dsimp [bankWork]; nlinarith) le_rfl

open AdaptiveProductChart (Anchors LocalTag Tag)
open LinearAuxiliaryNativeRAM (width)
open LinearCanonicalLabelRAM (Slot slotTag)
open LinearAuxiliaryChartCompilerRAM (tapes physical matrix chart table)
open LinearPhysicalRouteRAM (Shape)
open LinearPhysicalChartsRAM (Layout)

/-- The endpoint data already present in a numbered physical chart, together
with the coordinate proof identifying its first admissible pivot. -/
structure Endpoint (L a stars : ℕ) (dst : Bool) where
  v : Anchors L a
  A : Anchors L a
  o : Anchors L a
  distinct : ∀ i,A i≠o i
  order : Fin stars → LocalTag A o
  slots : Fin (width L a+1) → Slot stars
  basisOrder : Fin (width L a+1) ≃ Tag A o
  reads : ∀ i,slotTag order (slots i)=basisOrder i
  h : ℕ
  pivot : Fin (width L a+1)
  first : LinearChartDescriptorRAM.First (tapes v A o order slots dst).1 h pivot.val

namespace Endpoint
variable {L a stars : ℕ} {dst : Bool}
def plan (e : Endpoint L a stars dst) := physical e.v e.A e.o e.order e.slots e.h
def shape (e : Endpoint L a stars dst) (m j : ℕ) : Shape :=
  let T := tapes e.v e.A e.o e.order e.slots dst
  ⟨LinearChartDescriptorRAM.layout e.h e.pivot T.1 T.2,j,m-1-j,dst⟩
def auxiliary (e : Endpoint L a stars dst) (ha : Even a) (m f : ℕ) :=
  let D := chart ha e.A e.o e.distinct e.basisOrder dst
  table false m f (matrix ha e.v D e.pivot false) (matrix ha e.v D e.pivot true)
theorem h_le (e : Endpoint L a stars dst) : e.h≤width L a+1 := le_trans e.first.1 e.pivot.isLt.le

theorem size (e : Endpoint L a stars dst) (m j : ℕ) :
    (e.shape m j).chart.h+(e.shape m j).chart.r+(e.shape m j).chart.tailBits=width L a := by
  have hh := e.first.1
  have hp := e.pivot.isLt
  have ht : (tapes e.v e.A e.o e.order e.slots dst).1.len=width L a+1 := by cases dst <;> rfl
  simp only [shape,LinearChartDescriptorRAM.layout,ht]
  omega

theorem shape_span (e : Endpoint L a stars dst) {m j : ℕ} (hj : j < m) :
    (e.shape m j).span=2^(m+width L a) := by
  have hl := e.size m j
  change 2^j*(2*(2^(m-1-j)*2^_))=_
  rw [hl,←pow_add,←pow_succ',←pow_add]
  congr 1
  omega

theorem shape_words (e : Endpoint L a stars dst) {m j : ℕ} (hj : j < m) :
    (e.shape m j).words=geom m (width L a) j e.h dst := by
  have hl := e.size m j
  have hs := e.shape_span hj
  change e.h+_+_=width L a at hl
  unfold Shape.words geom
  rw [hs]
  have he : (e.shape m j).complement=2^(width L a+1-e.h) := by
    dsimp only [Shape.complement,Layout.R]
    rw [←pow_add,←pow_succ']
    congr 1
    omega
  rw [he]
  rfl

def volume (m n : ℕ) := 2^(m+n)*2^(m+n)
def routeWork (L a stars m f : ℕ) := let n := width L a
  5000*(volume m n+1)+600*((volume m n)^f+1)+920*(n+2)+4000*(L+1)*(a+3)+600*(stars+1)+110
def routeCap (L a stars m f : ℕ) := let n := width L a; let N := 2^(n+1); let V := volume m n
  (N*N+(n+1)+10+V+N+10)+V^f+N+3*(n+1)+AdaptiveLabelFrames.Preparation.wordBound a L+L*a+L+a+stars+60

theorem auxiliary_ok (e : Endpoint L a stars dst) (ha : Even a) (m f : ℕ) :
    (run (LinearAuxiliaryChartCompilerRAM.compile false dst) (auxInput m (width L a) f e.plan)).OK
      (e.auxiliary ha m f) (LinearAuxiliaryChartCompilerRAM.CompleteWork L a stars m f)
      (LinearAuxiliaryChartCompilerRAM.CompleteCap L a stars m f) :=
  LinearAuxiliaryChartCompilerRAM.compile_ok ha e.v e.A e.o e.distinct e.order e.slots e.basisOrder e.reads
    false dst m f e.h e.pivot e.first

theorem auxiliary_length (e : Endpoint L a stars dst) (ha : Even a) (m f : ℕ) :
    (e.auxiliary ha m f).len=2^(f*(2*(m+width L a))) := by
  unfold auxiliary LinearAuxiliaryChartCompilerRAM.table
  rw [if_neg (by decide : ¬false=true),LinearAuxiliaryEndpointRAM.table,
    AdaptiveSignedRoutingRAM.liftColumns_len]
  change ((2^m*2^width L a)*(2^m*2^width L a))^f=_
  rw [←pow_add,←pow_add,←pow_mul]
  congr 1
  ring

theorem shape_valid (e : Endpoint L a stars dst) (m j : ℕ) : (e.shape m j).chart.Valid := by
  have hflat (g) : LinearChartDescriptorRAM.Binary (LinearCanonicalLabelRAM.flat e.order e.slots g) := by
    intro i hi
    rw [Tape.look_of_lt _ _ hi]
    exact (g (LinearCanonicalLabelRAM.slotTag e.order (e.slots ⟨i,hi⟩))).val_lt
  let T := tapes e.v e.A e.o e.order e.slots dst
  have hT : T.1.len=T.2.len := by unfold T tapes; cases dst <;> rfl
  have h₁ : LinearChartDescriptorRAM.Binary T.1 := by
    unfold T tapes LinearCanonicalLabelRAM.ordered
    cases dst <;> exact hflat _
  have h₂ : LinearChartDescriptorRAM.Binary T.2 := by
    unfold T tapes LinearCanonicalLabelRAM.ordered
    cases dst <;> exact hflat _
  exact LinearChartDescriptorRAM.layout_valid e.first hT h₁ h₂

theorem alignment_length (e : Endpoint L a stars dst) (m f j : ℕ) (hj : j < m) :
    ((e.shape m j).table f).len=2^(f*(2*(m+width L a))) := by
  rw [LinearPhysicalRouteRAM.Shape.table,AdaptiveSignedRoutingRAM.liftColumns_len]
  change ((e.shape m j).span*(e.shape m j).span)^f=_
  rw [e.shape_span hj,←pow_add,←pow_mul]
  congr 1
  ring

theorem alignment_valid (e : Endpoint L a stars dst) (m f j : ℕ) :
    AdaptiveSignedRoutingRAM.bounded ((e.shape m j).table f) ∧
      AdaptiveSignedRoutingRAM.injectiveAddress ((e.shape m j).table f) :=
  LinearPhysicalRouteRAM.table_permutation (e.shape m j) (e.shape_valid m j) f

theorem alignment_ok (e : Endpoint L a stars dst) (ha : Even a) (m f j : ℕ) (hj : j < m) :
    (run LinearCanonicalLabelRAM.compile (routeInput m (width L a) f j e.plan dst)).OK
      ((e.shape m j).table f) (routeWork L a stars m f) (routeCap L a stars m f) := by
  let s := e.shape m j
  have hc := LinearCanonicalLabelRAM.compile_ok ha e.v e.A e.o e.order e.slots dst e.h e.pivot
    j (m-1-j) f e.first
  have hi : routeInput m (width L a) f j e.plan dst=
      ((s.words,e.h),((LinearCanonicalLabelRAM.physical e.v e.A e.o e.order,LinearCanonicalLabelRAM.slotWords e.slots),dst.toNat),f) := by
    rw [e.shape_words hj]; rfl
  rw [hi]
  have hV : s.V=volume m (width L a) := by change (e.shape m j).span*(e.shape m j).span=_; rw [e.shape_span hj]; rfl
  have hD : s.chart.d=width L a+1 := congrArg (·+1) (e.size m j)
  have hN : s.chart.N=2^(width L a+1) := congrArg (2^·) hD
  apply hc.mono
  · have hw := LinearPhysicalRouteRAM.digitWork_le s
    change s.digitWork+600*(s.V^f+1)+_+_+_+_≤_
    dsimp only [routeWork]; rw [hV] at hw ⊢; omega
  · change s.digitPeak+s.V^f+_+_+_+_+_+_+_+_≤_
    rw [Shape.digitPeak,LinearPhysicalChartsRAM.Layout.peak,hN,hD,hV]
    rfl

end Endpoint

open LinearFreeChartNumbering (Proper anchor points order slots basisOrder basisOrder_eq cut)
open AdaptiveLabelFrames (dot gram label unit)

def height {L a : ℕ} (T : LinearFreeMembersRAM.Words.T) (dst : Bool) :=
  if dst then width L a+1-(cut (L:=L) (a:=a) T).val else (cut (L:=L) (a:=a) T).val

def Orthogonal {L a : ℕ} (ha : Even a) (T : LinearFreeMembersRAM.Words.T) (hp : Proper L (a+2) T)
    (dst : Bool) (v : Anchors L a) : Prop :=
  let D := chart ha (anchor L a T false) (anchor L a T true) (LinearFreeChartNumbering.anchor_ne T hp) (basisOrder T hp ha dst) dst
  ∀ j : Fin (width L a+1), j.val<height (L:=L) (a:=a) T dst → dot (gram (label v)) (D (unit j))=0

/-- The pivot witness is mathematical data specifying the output. The
compiled RAM program finds the same pivot by its existing scan. -/
def numberedEndpoint {L a : ℕ} (ha : Even a) (T : LinearFreeMembersRAM.Words.T) (hp : Proper L (a+2) T)
    (dst : Bool) (v : Anchors L a) (ho : Orthogonal ha T hp dst v) : Endpoint L a (points L a T).length dst := by
  let A := anchor L a T false
  let o := anchor L a T true
  let h := height (L:=L) (a:=a) T dst
  let ord := order T hp
  let s := slots T hp ha dst
  let e := basisOrder T hp ha dst
  let X := tapes v A o ord s dst
  have hx : X.1.len=width L a+1 := by cases dst <;> rfl
  have hex := LinearCanonicalLabelRAM.pivot_of_orthogonal ha v A o (LinearFreeChartNumbering.anchor_ne T hp)
    ord s e (basisOrder_eq T hp ha dst) dst h ho
  have hfirst : LinearChartDescriptorRAM.First X.1 h hex.choose := hex.choose_spec
  exact ⟨v,A,o,LinearFreeChartNumbering.anchor_ne T hp,ord,s,e,basisOrder_eq T hp ha dst,h,
    ⟨hex.choose,(show hex.choose<width L a+1 from hfirst.2.1.trans_le hx.le)⟩,hfirst⟩

theorem numbered_plan {L a : ℕ} (ha : Even a) (T : LinearFreeMembersRAM.Words.T) (hp : Proper L (a+2) T)
    (dst : Bool) (v : Anchors L a) (ho : Orthogonal ha T hp dst v) (id : ℕ) :
    LinearFreeChartSetupRAM.plan a (LinearFreeChartSetupRAM.chartData L (a+2) T) dst (id,AdaptiveLabelFrames.Preparation.letters v)=
      (id,(numberedEndpoint ha T hp dst v ho).plan) :=
  LinearFreeChartNumbering.plan_physical T hp ha v id dst

def auxMap {L a stars : ℕ} {dst : Bool} {H : ℕ} (ha : Even a) (m f : ℕ) (e : Fin H → Endpoint L a stars dst) (i : ℕ) :=
  if hi : i<H then (e ⟨i,hi⟩).auxiliary ha m f else Tape.empty _
def routeMap {L a stars : ℕ} {dst : Bool} {H : ℕ} (m f : ℕ) (e : Fin H → Endpoint L a stars dst) (j i : ℕ) :=
  if hi : i<H then ((e ⟨i,hi⟩).shape m j).table f else Tape.empty _

theorem valid_of_physical {L a stars : ℕ} {dst : Bool} (ha : Even a) (m f cap : ℕ) (E : Bank.T)
    (e : Fin E.len → Endpoint L a stars dst) (he : ∀ i : Fin E.len, (lookup E i.val).2=(e i).plan)
    (hc : LinearAuxiliaryChartCompilerRAM.CompleteCap L a stars m f≤cap) (hc' : Endpoint.routeCap L a stars m f≤cap) :
    Valid m (width L a) f E dst (auxMap ha m f e) (routeMap m f e)
      (LinearAuxiliaryChartCompilerRAM.CompleteWork L a stars m f) (Endpoint.routeWork L a stars m f) cap := by
  constructor
  · intro i hi
    rw [he ⟨i,hi⟩]; exact (e ⟨i,hi⟩).h_le
  · intro i hi
    rw [he ⟨i,hi⟩,auxMap,dif_pos hi]
    exact ((e ⟨i,hi⟩).auxiliary_ok ha m f).mono le_rfl hc
  · intro j hj i hi
    rw [he ⟨i,hi⟩,routeMap,dif_pos hi]
    exact ((e ⟨i,hi⟩).alignment_ok ha m f j hj).mono le_rfl hc'

/-- Reading an occupied row of the actual numerical chart-setup bank recovers
the complete input of both fixed chart compilers. -/
theorem numbered_read {L a H : ℕ} (ha : Even a) (T : LinearFreeMembersRAM.Words.T) (hp : Proper L (a+2) T)
    (dst : Bool) (v : Fin H → Anchors L a) (id : Fin H → ℕ) (ho : ∀ i,Orthogonal ha T hp dst (v i)) (i : Fin H) :
    let G := LinearFreeChartSetupRAM.chartData L (a+2) T
    let E := LinearFreeChartSetupRAM.numbered a G dst (ChargedFrameBanksRAM.words v id)
    lookup E i.val=(id i,(numberedEndpoint ha T hp dst (v i) (ho i)).plan) := by
  intro G E
  unfold lookup
  rw [show E.look i.val (p w Plan).blank = _ from (Tape.look_tab H _ i.val _).trans (if_pos i.isLt)]
  rw [Tape.look_of_lt _ _ i.isLt]
  exact numbered_plan ha T hp dst (v i) (ho i) (id i)

def fullCap (L a stars m f H K : ℕ) :=
  LinearAuxiliaryChartCompilerRAM.CompleteCap L a stars m f+Endpoint.routeCap L a stars m f+
    H+K+(m+width L a+2)+2^(m+width L a+1)
def fullWork (L a stars m f H K : ℕ) :=
  bankWork m (width L a) H K (LinearAuxiliaryChartCompilerRAM.CompleteWork L a stars m f)
    (Endpoint.routeWork L a stars m f)

/-- The width and row counts suffice to price all four output banks.
The endpoint witnesses specify the exact matrices and pivot-alignment maps.
They are used only in the proof. -/
theorem physical_ok {L a stars : ℕ} (ha : Even a) (m f : ℕ) (S D : Bank.T)
    (s : Fin S.len → Endpoint L a stars false) (d : Fin D.len → Endpoint L a stars true)
    (hs : ∀ i : Fin S.len,(lookup S i.val).2=(s i).plan)
    (hd : ∀ i : Fin D.len,(lookup D i.val).2=(d i).plan) :
    (run compile (dims m (width L a) f,S,D)).OK
      ((endpointTape S false (auxMap ha m f s),endpointTape D true (auxMap ha m f d)),
       routeTape m S.len (routeMap m f s),routeTape m D.len (routeMap m f d))
      (fullWork L a stars m f S.len D.len) (fullCap L a stars m f S.len D.len) := by
  have pieces (u v r t b p : ℕ) : let C := u+v+r+t+b+p
      u≤C ∧ v≤C ∧ r≤C ∧ t≤C ∧ b≤C ∧ p≤C := by dsimp; omega
  let C := fullCap L a stars m f S.len D.len
  obtain ⟨haC,hrC,hS,hD,hbits,hpow⟩ := pieces (LinearAuxiliaryChartCompilerRAM.CompleteCap L a stars m f)
    (Endpoint.routeCap L a stars m f) S.len D.len (m+width L a+2) (2^(m+width L a+1))
  exact compile_ok S D _ _ _ _ (valid_of_physical ha m f C S s hs haC hrC)
    (valid_of_physical ha m f C D d hd haC hrC) hS hD hbits hpow



end
end AdaptiveDFT.LinearFreeEndpointBanksRAM


