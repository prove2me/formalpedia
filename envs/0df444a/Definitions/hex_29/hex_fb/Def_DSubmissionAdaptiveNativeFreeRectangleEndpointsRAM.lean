-- Prove2me | Definitions.hex_29.hex_fb.Def_DSubmissionAdaptiveNativeFreeRectangleEndpointsRAM
-- name    : DSubmissionAdaptiveNativeFreeRectangleEndpointsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:10:52.037629+00:00
-- url     : https://prove2.me/theorems/29fb91ee-e6d5-5d86-8e2b-e604ced24026
-- title:
--   D module Submission.AdaptiveNative.FreeRectangleEndpointsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_5f.hex_f0.Def_DSubmissionAdaptiveNativeLinearBundleAxesRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Open RAM programs for the two query-independent ends of a free rectangle

Ingress scatters through the supplied forward signed chart and then bundles.
Readout bundles the query-summed row, gathers through the transposed chart,
and applies the rectangle's prepared weight. Both tabulate a label-major
bank once per endpoint and grade. -/

namespace AdaptiveDFT.FreeRectangleEndpointsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM LinearBundleRAM
open MiddleGradeInjectionRAM (Bank Data Rectangular)
noncomputable section

abbrev Chart := a (p w w)
abbrev Descriptor := p w Chart
abbrev Config := p (p (p w w) (p w w)) sc
abbrev Input := p (p Config w) (p (a Descriptor) (Bank .left))
abbrev LabelInput := p (p Config w) (p Chart (a Signal))
abbrev RowInput := p (p Config Chart) Signal
abbrev Program (s t : Ty) := Code false ChildPort s t

def config (H m h f : ℕ) (weight : ℂ) : Config.T := (((H,m),h,f),weight)
def physical (H m h f R : ℕ) (weight : ℂ) (D : Tape Descriptor.T) (X : Data) : Input.T :=
  ((config H m h f weight,R),D,X)

def fst {s x y : Ty} (g : Program s (p x y)) := g.comp (.atom .fst)
def snd {s x y : Ty} (g : Program s (p x y)) := g.comp (.atom .snd)
def len {s t : Ty} (g : Program s (a t)) := g.comp (.atom .len)
def get {s t : Ty} (g : Program s (a t)) (i : Program s w) := (g.fork i).comp (.atom .look)

theorem seq {s t u : Ty} {f : Program s t} {g : Program t u} {h : Handler ChildPort}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap) (hg : (g.run h y).OK z l cap) :
    ((f.comp g).run h x).OK z (k+l+1) cap := (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Program s t} {g : Program s u} {h : Handler ChildPort}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap) (hg : (g.run h x).OK z l cap) :
    ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap := hf.pass (hg.pass (Bill.one_ok _ _))
theorem array {s t : Ty} {f : Program s w} {g : Program (p s w) t} {h : Handler ChildPort}
    {x : s.T} {ys : ℕ → t.T} {n k cap : ℕ} {W : ℕ → ℕ} (hn : n ≤ cap)
    (hf : (f.run h x).OK n k cap) (hg : ∀ i<n, (g.run h (x,i)).OK (ys i) (W i) cap) :
    ((f.tab g).run h x).OK (Tape.tab n ys) (k+3+4*n+∑ i ∈ range n,W i) cap := by
  have ht := Bill.tab_ok W n cap t.blank hn hg
  have hh := (hf.pass (f:=fun l => Bill.tab l t.blank (fun i => g.run h (x,i))) ht).pay (t:=1) (Nat.zero_le cap)
  exact hh.mono (by simp [sum_add_distrib]; omega) le_rfl

def rowChart : Program RowInput Chart := snd (.atom .fst)
def rowConfig : Program RowInput Config := fst (.atom .fst)
def weight : Program (p RowInput w) sc := snd (fst (fst (.atom .fst)))
def entry : Program (p RowInput w) (p w w) := get (.comp (.atom .fst) rowChart) (.atom .snd)
def datum (dst : Bool) : Program (p RowInput w) (c .left) :=
  get (snd (.atom .fst)) (if dst then fst entry else .atom .snd)
def signedDatum (dst : Bool) : Program (p RowInput w) (c .left) :=
  .ifz (snd entry) (datum dst) (.comp (.fork (.atom (.cz .left)) (datum dst)) (.atom (.sub .left)))
def gatherCell : Program (p RowInput w) (c .left) := .comp (.fork weight (signedDatum true)) (.atom (.scale .left))
def scatterCell : Program (p RowInput w) (p w (c .left)) := .fork (fst entry) (signedDatum false)
def permute (dst : Bool) : Program RowInput Signal :=
  if dst then .tab (len rowChart) gatherCell else .sow (len rowChart) (len rowChart) scatterCell

def signed (flip : ℕ) (z : ℂ) : ℂ := if flip=0 then z else -z
def pushed (G : Tape (ℕ×ℕ)) (v : Tape ℂ) (i : ℕ) :=
  let e := G.look i (0,0)
  (e.1,signed e.2 (v.look i 0))
def pulled (G : Tape (ℕ×ℕ)) (v : Tape ℂ) (weight : ℂ) (i : ℕ) :=
  let e := G.look i (0,0)
  weight*signed e.2 (v.look e.1 0)

def reindexed (dst : Bool) (G : Tape (ℕ×ℕ)) (v : Tape ℂ) (weight : ℂ) : Tape ℂ :=
  if dst then Tape.tab G.len (pulled G v weight) else Tape.sow G.len G.len 0 (pushed G v)

theorem reindexed_len (dst : Bool) (G : Tape (ℕ×ℕ)) (v : Tape ℂ) (weight : ℂ) :
    (reindexed dst G v weight).len = G.len := by cases dst <;> simp [reindexed]

/-- On a forward chart permutation the actual scatter writes every source's signed value. -/
theorem ingress_at (G : Tape (ℕ×ℕ)) (v : Tape ℂ) (scale : ℂ)
    (hb : AdaptiveSignedRoutingRAM.bounded G) (hp : AdaptiveSignedRoutingRAM.injectiveAddress G)
    (i : ℕ) (hi : i<G.len) :
    (reindexed false G v scale).look (G.look i (0,0)).1 0 = signed (G.look i (0,0)).2 (v.look i 0) := by
  exact Tape.sow_look_written ((hb i hi).1) hi rfl (fun j hj hjl he => (Nat.ne_of_gt hj) (hp j hjl i hi he))

theorem readout_at (G : Tape (ℕ×ℕ)) (v : Tape ℂ) (scale : ℂ) (i : ℕ) (hi : i<G.len) :
    (reindexed true G v scale).look i 0 = pulled G v scale i := by simp [reindexed,Tape.look_tab,hi]

theorem permute_ok (dst : Bool) (h : Handler ChildPort) (C : Config.T) (G : Tape (ℕ×ℕ)) (v : Tape ℂ)
    (cap : ℕ) (hn : G.len ≤ cap) :
    ((permute dst).run h ((C,G),v)).OK (reindexed dst G v C.2) (120*(G.len+1)) cap := by
  let x : RowInput.T := ((C,G),v)
  have hl : ((len rowChart).run h x).OK G.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [x,len,rowChart,snd,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass,hn]
  cases dst with
  | false =>
    have hc (i : ℕ) (_ : i<G.len) : (scatterCell.run h (x,i)).OK (pushed G v i) 100 cap := by
      by_cases he : (G.look i (0,0)).2=0 <;> refine ⟨?_,?_,?_,?_⟩ <;>
        simp [scatterCell,entry,signedDatum,datum,rowChart,fst,snd,get,x,pushed,signed,Code.run,Atom.run,Ty.blank,Bill.one,Bill.pay,Bill.pass,he]
    have ht := Bill.native_sow_ok (fun _ => 100) G.len G.len cap (0:ℂ) hn hn hc
    exact ((hl.pass (f:= fun n => ((len rowChart).run h x).pass (fun k => Bill.sow n k 0 (fun i => scatterCell.run h (x,i))))
      (hl.pass ht)).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  | true =>
    have hc (i : ℕ) (_ : i<G.len) : (gatherCell.run h (x,i)).OK (pulled G v C.2 i) 100 cap := by
      by_cases he : (G.look i (0,0)).2=0 <;> refine ⟨?_,?_,?_,?_⟩ <;>
        simp [gatherCell,weight,entry,signedDatum,datum,rowChart,fst,snd,get,x,pulled,signed,Code.run,Atom.run,Ty.blank,Bill.one,Bill.pay,Bill.pass,he]
    exact (array hn hl hc).mono (by simp; omega) le_rfl

def routeArgs : Program RowInput LinearBundleAxesRAM.RouteInput :=
  let dims := fst rowConfig
  let Hm := fst dims
  let hf := snd dims
  .fork (.fork Hm (.fork (fst hf) (fst Hm))) (.fork (snd hf) (.atom .snd))
def rowBundle : Program RowInput Signal := .comp routeArgs LinearBundleAxesRAM.route
def carry (g : Program RowInput Signal) : Program RowInput RowInput := .fork (.atom .fst) g

def endpointRow (dst : Bool) : Program RowInput Signal :=
  if dst then (carry rowBundle).comp (permute true) else (carry (permute false)).comp rowBundle

def flags (H m h : ℕ) := LinearBundleAxesRAM.table H m h H
def count (H m h f : ℕ) := childCount (flags H m h) f
def fiberInput (H m h f : ℕ) (v : Tape ℂ) : AdaptiveAxisPassRAM.Input.T :=
  (bitOffsets (selected (flags H m h)) (f*(2*H)),v)
def bundled (handler : Handler ChildPort) (H m h f : ℕ) (v : Tape ℂ) : Tape ℂ :=
  if f*(axes (flags H m h)).card=0 then v else Tape.sow v.len v.len 0 (written handler (fiberInput H m h f v))
def calls (handler : Handler ChildPort) (H m h f : ℕ) (v : Tape ℂ) :=
  ∑ k ∈ range (count H m h f), (children handler (fiberInput H m h f v) k).work
def childOK (handler : Handler ChildPort) (H m h f cap : ℕ) (v : Tape ℂ) :=
  ∀ k < count H m h f, (children handler (fiberInput H m h f v) k).valid ∧
    (children handler (fiberInput H m h f v) k).peak ≤ cap

theorem bundle_ok (handler : Handler ChildPort) (H m h f cap : ℕ) (scale : ℂ) (G : Tape (ℕ×ℕ)) (v : Tape ℂ)
    (hH : 0<H) (hh : m+h≤H) (hv : v.len=2^(f*(2*H))) (hcap : v.len+2*H+4 ≤ cap)
    (hc : childOK handler H m h f cap v) :
    (rowBundle.run handler ((config H m h f scale,G),v)).OK (bundled handler H m h f v)
      (1350*(v.len+1)+250*(2*H+1)+150+calls handler H m h f v) cap := by
  have ha : (routeArgs.run handler ((config H m h f scale,G),v)).OK (((H,m),h,H),f,v) 99 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [routeArgs,rowConfig,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  exact (seq ha (LinearBundleAxesRAM.route_ok handler H m h H f cap v hH hh hv hcap hc)).mono (by dsimp [calls,count,flags,fiberInput]; omega) le_rfl

def bundleRow (dst : Bool) (G : Tape (ℕ×ℕ)) (v : Tape ℂ) (scale : ℂ) :=
  if dst then v else reindexed false G v scale

def rowImage (dst : Bool) (handler : Handler ChildPort) (H m h f : ℕ) (scale : ℂ) (G : Tape (ℕ×ℕ)) (v : Tape ℂ) :=
  let z := bundled handler H m h f (bundleRow dst G v scale)
  if dst then reindexed true G z scale else z

theorem row_ok (dst : Bool) (handler : Handler ChildPort) (H m h f cap : ℕ) (scale : ℂ)
    (G : Tape (ℕ×ℕ)) (v : Tape ℂ) (hH : 0<H) (hh : m+h≤H) (hv : v.len=2^(f*(2*H)))
    (hg : G.len=v.len) (hcap : v.len+2*H+4 ≤ cap)
    (hc : childOK handler H m h f cap (bundleRow dst G v scale)) :
    ((endpointRow dst).run handler ((config H m h f scale,G),v)).OK (rowImage dst handler H m h f scale G v)
      (1600*(v.len+1)+250*(2*H+1)+155+calls handler H m h f (bundleRow dst G v scale)) cap := by
  let C := config H m h f scale
  let u : RowInput.T := ((C,G),v)
  have hi : ((.atom .fst : Program RowInput (p Config Chart)).run handler u).OK (C,G) 1 cap := Bill.one_ok _ _
  cases dst with
  | false =>
    let z := reindexed false G v scale
    have hz : z.len=v.len := (reindexed_len ..).trans hg
    have hs := permute_ok false handler C G v cap (by omega)
    have hb := bundle_ok handler H m h f cap scale G z hH hh (hz.trans hv) (by omega) hc
    exact (seq (pair hi hs) hb).mono (by change _ ≤ _+_+_+calls handler H m h f z; rw [hz]; omega) le_rfl
  | true =>
    have hb := bundle_ok handler H m h f cap scale G v hH hh hv hcap hc
    have hs := permute_ok true handler C G (bundled handler H m h f v) cap (by omega)
    exact (seq (pair hi hb) hs).mono (by change _ ≤ _+_+_+calls handler H m h f v; omega) le_rfl

def pickRow : Program (p LabelInput w) RowInput :=
  let input := .atom .fst
  .fork (.fork (fst (fst input)) (fst (snd input))) (get (snd (snd input)) (.atom .snd))

def labelPhase (dst : Bool) : Program LabelInput (a Signal) :=
  .tab (snd (.atom .fst)) (pickRow.comp (endpointRow dst))

def descriptor : Program (p Input w) Descriptor :=
  get (fst (snd (.atom .fst))) (.atom .snd)

def pickLabel (dst : Bool) : Program (p Input w) LabelInput :=
  let header := fst (.atom .fst)
  let data := snd (snd (.atom .fst))
  .fork header (.fork (snd descriptor) (get data (if dst then .atom .snd else fst descriptor)))

/-- One rectangle endpoint per label and grade. Input and output use
label-major, grade-major, address-major order; destination reads the
query-summed rectangle-local bank and returns weighted local rows. -/
def phase (dst : Bool) : Program Input (Bank .left) :=
  .tab (len (fst (.atom .snd))) ((pickLabel dst).comp (labelPhase dst))

def mapAt (D : Tape Descriptor.T) (e : ℕ) : Tape (ℕ×ℕ) := (D.look e Descriptor.blank).2
def indexAt (dst : Bool) (D : Tape Descriptor.T) (e : ℕ) : ℕ := if dst then e else (D.look e Descriptor.blank).1
def labelAt (dst : Bool) (D : Tape Descriptor.T) (X : Data) (e : ℕ) := X.look (indexAt dst D e) (Tape.empty _)
def dataRow (dst : Bool) (D : Tape Descriptor.T) (X : Data) (e r : ℕ) := (labelAt dst D X e).look r (Tape.empty _)

def image (dst : Bool) (handler : Handler ChildPort) (H m h f R : ℕ) (scale : ℂ) (D : Tape Descriptor.T) (X : Data) : Data :=
  Tape.tab D.len fun e => Tape.tab R fun r => rowImage dst handler H m h f scale (mapAt D e) (dataRow dst D X e r)

def inputToBundle (dst : Bool) (scale : ℂ) (D : Tape Descriptor.T) (X : Data) (e r : ℕ) :=
  bundleRow dst (mapAt D e) (dataRow dst D X e r) scale

def childBills (dst : Bool) (handler : Handler ChildPort) (H m h f R : ℕ) (scale : ℂ)
    (D : Tape Descriptor.T) (X : Data) :=
  ∑ e ∈ range D.len, ∑ r ∈ range R, calls handler H m h f (inputToBundle dst scale D X e r)

def rowWork (V H : ℕ) := 1600*(V+1)+250*(2*H+1)+230

/-- The charged bound explicitly sums all recursive bills on their actual input
rows. The two traversal loops are over rectangle endpoints and grades only. -/
theorem phase_ok (dst : Bool) (handler : Handler ChildPort) (H m h f R W V cap : ℕ)
    (scale : ℂ) (D : Tape Descriptor.T) (X : Data)
    (hH : 0<H) (hh : m+h≤H) (hV : V=2^(f*(2*H))) (shape : Rectangular W R V X)
    (hs : ∀ e<D.len, indexAt dst D e<W ∧ (mapAt D e).len=V)
    (hcap : D.len+R+V+2*H+4≤cap)
    (hc : ∀ e<D.len, ∀ r<R, childOK handler H m h f cap (inputToBundle dst scale D X e r)) :
    ((phase dst).run handler (physical H m h f R scale D X)).OK (image dst handler H m h f R scale D X)
      (D.len*(R*rowWork V H+68)+12+childBills dst handler H m h f R scale D X) cap := by
  let C := config H m h f scale
  let u := physical H m h f R scale D X
  let lbl (e : ℕ) : LabelInput.T := ((C,R),mapAt D e,labelAt dst D X e)
  let row (e r : ℕ) : RowInput.T := ((C,mapAt D e),dataRow dst D X e r)
  let result (e r : ℕ) := rowImage dst handler H m h f scale (mapAt D e) (dataRow dst D X e r)
  let bills (e r : ℕ) := calls handler H m h f (inputToBundle dst scale D X e r)
  have hsel (e : ℕ) : ((pickLabel dst).run handler (u,e)).OK (lbl e) 52 cap := by
    cases dst <;> refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [pickLabel,descriptor,fst,snd,get,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hget (e r : ℕ) : (pickRow.run handler (lbl e,r)).OK (row e r) 38 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [pickRow,fst,snd,get,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hrow (e : ℕ) (he : e<D.len) (r : ℕ) (hr : r<R) :
      ((pickRow.comp (endpointRow dst)).run handler (lbl e,r)).OK (result e r)
        (rowWork V H - 4 + bills e r) cap := by
    have hlen : (dataRow dst D X e r).len = V := (shape.2 _ (hs e he).1).2 r hr
    have hmap := (hs e he).2
    have h := row_ok dst handler H m h f cap scale (mapAt D e) (dataRow dst D X e r) hH hh
      (hlen.trans hV) (hmap.trans hlen.symm) (by omega) (hc e he r hr)
    exact (seq (hget e r) h).mono (by dsimp [bills,inputToBundle,rowWork]; rw [hlen]; omega) le_rfl
  have hlabel (e : ℕ) (he : e<D.len) : ((labelPhase dst).run handler (lbl e)).OK (Tape.tab R (result e))
      (R*rowWork V H+6+∑ r ∈ range R,bills e r) cap := by
    have hl : ((snd (.atom .fst) : Program LabelInput w).run handler (lbl e)).OK R 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    have ht := array (show R≤cap by omega) hl (hrow e he)
    apply ht.mono _ le_rfl
    simp [sum_add_distrib]
    have hf : rowWork V H - 4 + 4 = rowWork V H := by dsimp [rowWork]; omega
    have hm := congrArg (R*·) hf
    rw [Nat.mul_add] at hm
    omega
  have hep (e : ℕ) (he : e<D.len) := seq (hsel e) (hlabel e he)
  have hn : ((len (fst (.atom .snd)) : Program Input w).run handler u).OK D.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [u,physical,len,fst,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass]
    omega
  have ht := array (show D.len≤cap by omega) hn hep
  apply ht.mono _ le_rfl
  simp [childBills,bills,sum_add_distrib]
  ring_nf
  omega

theorem bundled_len (handler : Handler ChildPort) (H m h f : ℕ) (v : Tape ℂ) :
    (bundled handler H m h f v).len = v.len := by unfold bundled; split <;> simp

theorem image_shape (dst : Bool) (handler : Handler ChildPort) (H m h f R W V : ℕ)
    (scale : ℂ) (D : Tape Descriptor.T) (X : Data) (shape : Rectangular W R V X)
    (hs : ∀ e<D.len, indexAt dst D e<W ∧ (mapAt D e).len=V) :
    Rectangular D.len R V (image dst handler H m h f R scale D X) := by
  refine ⟨rfl,?_⟩
  intro e he
  simp only [image,Tape.look_tab,if_pos he,Tape.len_tab,true_and]
  intro r hr
  rw [if_pos hr]
  have hlen := (shape.2 _ (hs e he).1).2 r hr
  cases dst <;> simp [rowImage,bundleRow,bundled_len,reindexed_len,(hs e he).2]

/-- Exact number of recursively occupied cells. For an empty auxiliary
bundle each row is returned without a child call. -/
theorem recursive_volume (H m h f E R : ℕ) (hH : 0<H) (hh : m+h≤H) :
    (E*R*count H m h f) * 2^(f*(2*h)) =
      if f*(2*h)=0 then 0 else E*R*2^(f*(2*H)) := by
  have hc := LinearBundleRAM.recursiveVolume (flags H m h) f (by change 0<2*H; omega)
  have ha := LinearBundleAxesRAM.auxiliary_axes hH hh
  change (axes (flags H m h)).card=2*h at ha
  change childCount (flags H m h) f * 2^(f*(axes (flags H m h)).card) =
    (if f*(axes (flags H m h)).card=0 then 0 else 2^(f*(2*H))) at hc
  rw [ha] at hc
  rw [Nat.mul_assoc]
  unfold count
  rw [hc]
  split <;> simp

/-- The three addresses of a recursive child are the endpoint, grade and spectator fiber. -/
abbrev Visit (E R H m h f : ℕ) := Fin E × Fin R × Fin (count H m h f)

def actualChild (dst : Bool) (H m h f R : ℕ) (scale : ℂ) (D : Tape Descriptor.T)
    (X : Data) (v : Visit D.len R H m h f) : Tape ℂ :=
  gathered (fiberInput H m h f (inputToBundle dst scale D X v.1 v.2.1)) v.2.2

theorem child_bills_eq (dst : Bool) (handler : Handler ChildPort) (H m h f R : ℕ)
    (scale : ℂ) (D : Tape Descriptor.T) (X : Data) :
    childBills dst handler H m h f R scale D X =
      ∑ v : Visit D.len R H m h f, (handler (actualChild dst H m h f R scale D X v)).work := by
  simp only [childBills,calls,Fintype.sum_prod_type,actualChild,children]
  let B (e r k : ℕ) := (handler (gathered (fiberInput H m h f (inputToBundle dst scale D X e r)) k)).work
  change (∑ e ∈ range D.len, ∑ r ∈ range R, ∑ k ∈ range (count H m h f), B e r k) = _
  rw [← Fin.sum_univ_eq_sum_range (fun e => ∑ r ∈ range R, ∑ k ∈ range (count H m h f), B e r k)]
  apply sum_congr rfl; intro e _
  rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ k ∈ range (count H m h f), B e r k)]
  apply sum_congr rfl; intro r _
  exact (Fin.sum_univ_eq_sum_range (B e r) _).symm

theorem visit_count (E R H m h f : ℕ) :
    Fintype.card (Visit E R H m h f) = E*R*count H m h f := by
  simp [Visit,Nat.mul_assoc]

theorem actual_width (dst : Bool) (H m h f R : ℕ) (scale : ℂ) (D : Tape Descriptor.T)
    (X : Data) (v : Visit D.len R H m h f) (hH : 0<H) (hh : m+h≤H) :
    (actualChild dst H m h f R scale D X v).len = 2^(f*(2*h)) :=
  LinearBundleAxesRAM.auxiliary_child hH hh _ _ _

theorem actual_recursive_volume (dst : Bool) (H m h f R : ℕ) (scale : ℂ) (D : Tape Descriptor.T)
    (X : Data) (hH : 0<H) (hh : m+h≤H) :
    (∑ v : Visit D.len R H m h f, (actualChild dst H m h f R scale D X v).len) =
      if f*(2*h)=0 then 0 else D.len*R*2^(f*(2*H)) := by
  simp only [actual_width _ _ _ _ _ _ _ _ _ _ hH hh,sum_const,card_univ,nsmul_eq_mul,visit_count]
  exact recursive_volume H m h f D.len R hH hh

/-- With a positive column count the ordinary endpoint overhead is linear in
the number of materialized address cells and references. -/
theorem local_work_bound (E R H f : ℕ) (hf : 0<f) :
    E*(R*rowWork (2^(f*(2*H))) H+68)+12 ≤ 2200*(E+1)*(R+1)*(2^(f*(2*H))+1) := by
  have hdim : 2*H ≤ f*(2*H) := Nat.le_mul_of_pos_left _ hf
  have hv := hdim.trans (Nat.lt_two_pow_self (n:=f*(2*H))).le
  let V := 2^(f*(2*H))
  have hw : rowWork V H ≤ 2100*(V+1) := by dsimp [rowWork]; change 2*H≤V at hv; omega
  have hrow := Nat.mul_le_mul_left E (Nat.add_le_add_right (Nat.mul_le_mul_left R hw) 68)
  change E*(R*rowWork V H+68)+12 ≤ 2200*(E+1)*(R+1)*(V+1)
  calc _ ≤ E*(R*(2100*(V+1))+68)+12 := Nat.add_le_add_right hrow 12
       _ ≤ _ := by ring_nf; omega

end
end AdaptiveDFT.FreeRectangleEndpointsRAM


