-- Prove2me | Definitions.hex_2b.hex_4a.Def_DSubmissionAdaptiveNativeFreeRectangleBoundaryRAM
-- name    : DSubmissionAdaptiveNativeFreeRectangleBoundaryRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:17:18.704832+00:00
-- url     : https://prove2.me/theorems/2b4a7eff-5a1d-53f3-88a7-0f7edeabcc5c
-- title:
--   D module Submission.AdaptiveNative.FreeRectangleBoundaryRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_29.hex_fb.Def_DSubmissionAdaptiveNativeFreeRectangleEndpointsRAM
import Definitions.hex_03.hex_9b.Def_DSubmissionAdaptiveNativeFreeQueryMixingRAM
import Definitions.hex_6b.hex_82.Def_DSubmissionAdaptiveNativeGradeBankLedger

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # One complete free-rectangle boundary on nested grade banks

The source and destination bundles use the same open child port. The closed
query middle executes between them on the materialized local input bank.
The immutable rectangle plan is shared by the three stages. -/

namespace AdaptiveDFT.FreeRectangleBoundaryRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (ChildPort)
open MiddleGradeInjectionRAM (Bank Data Rectangular)

noncomputable section

abbrev Query := FreeQueryMixingRAM.Query
abbrev MixInput := FreeQueryMixingRAM.Input
abbrev MixPlan := p (p (p w w) w) (p (a sc) (a Query))
abbrev EndpointPlan := p (p FreeRectangleEndpointsRAM.Config w) (a FreeRectangleEndpointsRAM.Descriptor)
abbrev Plan := p EndpointPlan (p MixPlan EndpointPlan)
abbrev Input := p Plan (Bank .left)

def plan (H m hs hd f rin rout ell V : ℕ) (scale : ℂ) (src dst : Tape FreeRectangleEndpointsRAM.Descriptor.T)
    (spectrum : Tape ℂ) (queries : Tape Query.T) : Plan.T :=
  (((FreeRectangleEndpointsRAM.config H m hs f scale,rin),src),(((ell,V),rout),spectrum,queries),((FreeRectangleEndpointsRAM.config H m hd f scale,rout),dst))

def fst {s x y : Ty} (g : FreeRectangleEndpointsRAM.Program s (p x y)) := g.comp (.atom .fst)
def snd {s x y : Ty} (g : FreeRectangleEndpointsRAM.Program s (p x y)) := g.comp (.atom .snd)
def sourcePlan : FreeRectangleEndpointsRAM.Program Input EndpointPlan := fst (.atom .fst)
def destPlan : FreeRectangleEndpointsRAM.Program Input EndpointPlan := snd (snd (.atom .fst))
def mixPlan : FreeRectangleEndpointsRAM.Program Input MixPlan := fst (snd (.atom .fst))
def asEndpoint (dst : Bool) : FreeRectangleEndpointsRAM.Program Input FreeRectangleEndpointsRAM.Input :=
  let which := if dst then destPlan else sourcePlan
  .fork (fst which) (.fork (snd which) (.atom .snd))
def asMiddle : FreeRectangleEndpointsRAM.Program Input MixInput :=
  .fork (fst mixPlan) (.fork (fst (snd mixPlan)) (.fork (snd (snd mixPlan)) (.atom .snd)))
def carry (g : FreeRectangleEndpointsRAM.Program Input (Bank .left)) : FreeRectangleEndpointsRAM.Program Input Input := .fork (.atom .fst) g

def compose (mix : Prog false MixInput (Bank .left)) : FreeRectangleEndpointsRAM.Program Input (Bank .left) :=
  .comp (carry ((asEndpoint false).comp (FreeRectangleEndpointsRAM.phase false)))
    (.comp (carry (asMiddle.comp (.importClosed mix))) ((asEndpoint true).comp (FreeRectangleEndpointsRAM.phase true)))

theorem seq {s t u : Ty} {f : FreeRectangleEndpointsRAM.Program s t} {g : FreeRectangleEndpointsRAM.Program t u} {h : Handler ChildPort}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap) (hg : (g.run h y).OK z l cap) :
    ((f.comp g).run h x).OK z (k+l+1) cap := (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : FreeRectangleEndpointsRAM.Program s t} {g : FreeRectangleEndpointsRAM.Program s u} {h : Handler ChildPort}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap) (hg : (g.run h x).OK z l cap) :
    ((f.fork g).run h x).OK (y,z) (k+(l+1)) cap := hf.pass (hg.pass (Bill.one_ok _ _))
theorem withPlan {g : FreeRectangleEndpointsRAM.Program Input (Bank .left)} {handler : Handler ChildPort}
    {P : Plan.T} {X Y : Data} {k cap : ℕ} (hg : (g.run handler (P,X)).OK Y k cap) :
    ((carry g).run handler (P,X)).OK (P,Y) (k+2) cap := by
  have hh : ((Code.atom .fst : FreeRectangleEndpointsRAM.Program Input Plan).run handler (P,X)).OK P 1 cap := Bill.one_ok _ _
  exact (pair hh hg).mono (by omega) le_rfl

theorem compose_ok (mix : Prog false MixInput (Bank .left)) (handler : Handler ChildPort) (P : Plan.T)
    (X A B Y : Data) (s u d cap : ℕ)
    (hs : ((FreeRectangleEndpointsRAM.phase false).run handler (P.1.1,P.1.2,X)).OK A s cap)
    (hm : (run mix (P.2.1.1,P.2.1.2.1,P.2.1.2.2,A)).OK B u cap)
    (hd : ((FreeRectangleEndpointsRAM.phase true).run handler (P.2.2.1,P.2.2.2,B)).OK Y d cap) :
    ((compose mix).run handler (P,X)).OK Y (s+u+d+140) cap := by
  have hsrc : ((asEndpoint false).run handler (P,X)).OK (P.1.1,P.1.2,X) 30 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [asEndpoint,sourcePlan,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hmid : (asMiddle.run handler (P,A)).OK (P.2.1.1,P.2.1.2.1,P.2.1.2.2,A) 52 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [asMiddle,mixPlan,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hdex : ((asEndpoint true).run handler (P,B)).OK (P.2.2.1,P.2.2.2,B) 36 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [asEndpoint,destPlan,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hi : ((.importClosed mix : FreeRectangleEndpointsRAM.Program MixInput (Bank .left)).run handler
      (P.2.1.1,P.2.1.2.1,P.2.1.2.2,A)).OK B (u+1) cap := hm.pay (Nat.zero_le cap)
  exact (seq (withPlan (seq hsrc hs)) (seq (withPlan (seq hmid hi)) (seq hdex hd))).mono (by omega) le_rfl

/-- The two open bundles surround a single execution of the closed query sum. -/
def execute : FreeRectangleEndpointsRAM.Program Input (Bank .left) := compose FreeQueryMixingRAM.execute

def prepared (handler : Handler ChildPort) (H m hs f rin : ℕ) (scale : ℂ)
    (src : Tape FreeRectangleEndpointsRAM.Descriptor.T) (X : Data) :=
  FreeRectangleEndpointsRAM.image false handler H m hs f rin scale src X

def summed (handler : Handler ChildPort) (H m hs f rin rout ell V : ℕ) (scale : ℂ)
    (src : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data) :=
  FreeQueryMixingRAM.image ell V rout spectrum queries (prepared handler H m hs f rin scale src X)

def image (handler : Handler ChildPort) (H m hs hd f rin rout ell V : ℕ) (scale : ℂ)
    (src dst : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data) :=
  FreeRectangleEndpointsRAM.image true handler H m hd f rout scale dst (summed handler H m hs f rin rout ell V scale src spectrum queries X)

/-- Ordinary operations in both full endpoint banks, the closed middle, and the plan wiring. -/
def ordinary (H V ell nsrc ndst rin rout qcount width : ℕ) :=
  nsrc*(rin*FreeRectangleEndpointsRAM.rowWork V H+68) +
  ndst*(rout*FreeRectangleEndpointsRAM.rowWork V H+68) +
  FreeQueryMixingRAM.Work ell width V rout qcount + 164

def childBills (handler : Handler ChildPort) (H m hs hd f rin rout ell V : ℕ) (scale : ℂ)
    (src dst : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data) :=
  FreeRectangleEndpointsRAM.childBills false handler H m hs f rin scale src X +
  FreeRectangleEndpointsRAM.childBills true handler H m hd f rout scale dst
    (summed handler H m hs f rin rout ell V scale src spectrum queries X)

theorem execute_ok (handler : Handler ChildPort) (H m hs hd f rin rout ell V W cap : ℕ) (scale : ℂ)
    (src dst : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data)
    (hH : 0<H) (hsBound : m+hs≤H) (hdBound : m+hd≤H) (hV : V=2^(f*(2*H))) (hx : Rectangular W rin V X)
    (srcValid : ∀ e<src.len, FreeRectangleEndpointsRAM.indexAt false src e<W ∧ (FreeRectangleEndpointsRAM.mapAt src e).len=V)
    (dstValid : ∀ e<dst.len, FreeRectangleEndpointsRAM.indexAt true dst e<spectrum.len ∧ (FreeRectangleEndpointsRAM.mapAt dst e).len=V)
    (srcCap : src.len+rin+V+2*H+4≤cap) (dstCap : dst.len+rout+V+2*H+4≤cap)
    (queryValid : FreeQueryMixingRAM.Valid spectrum.len V rout rin queries)
    (mixCap : FreeQueryMixingRAM.Enough ell spectrum.len V rout queries.len rin cap)
    (srcChildren : ∀ e<src.len, ∀ r<rin, FreeRectangleEndpointsRAM.childOK handler H m hs f cap
      (FreeRectangleEndpointsRAM.inputToBundle false scale src X e r))
    (dstChildren : ∀ e<dst.len, ∀ r<rout, FreeRectangleEndpointsRAM.childOK handler H m hd f cap
      (FreeRectangleEndpointsRAM.inputToBundle true scale dst (summed handler H m hs f rin rout ell V scale src spectrum queries X) e r)) :
    (execute.run handler (plan H m hs hd f rin rout ell V scale src dst spectrum queries,X)).OK
      (image handler H m hs hd f rin rout ell V scale src dst spectrum queries X)
      (ordinary H V ell src.len dst.len rin rout queries.len spectrum.len +
        childBills handler H m hs hd f rin rout ell V scale src dst spectrum queries X) cap := by
  let A := prepared handler H m hs f rin scale src X
  let B := summed handler H m hs f rin rout ell V scale src spectrum queries X
  let P := plan H m hs hd f rin rout ell V scale src dst spectrum queries
  have hleft := FreeRectangleEndpointsRAM.phase_ok false handler H m hs f rin W V cap scale src X
    hH hsBound hV hx srcValid srcCap srcChildren
  have hmid := FreeQueryMixingRAM.execute_ok ell V rout rin cap spectrum queries A queryValid mixCap
  have hb : Rectangular spectrum.len rout V B := FreeQueryMixingRAM.image_rectangular ell V rout spectrum queries A
  have hright := FreeRectangleEndpointsRAM.phase_ok true handler H m hd f rout spectrum.len V cap scale dst B
    hH hdBound hV hb dstValid dstCap dstChildren
  have done := compose_ok FreeQueryMixingRAM.execute handler P X A B _ _ _ _ cap hleft hmid hright
  apply done.mono _ le_rfl
  unfold ordinary childBills
  dsimp only [B]
  omega

theorem image_shape (handler : Handler ChildPort) (H m hs hd f rin rout ell V : ℕ) (scale : ℂ)
    (src dst : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data)
    (hdst : ∀ e<dst.len, FreeRectangleEndpointsRAM.indexAt true dst e<spectrum.len ∧ (FreeRectangleEndpointsRAM.mapAt dst e).len=V) :
    Rectangular dst.len rout V (image handler H m hs hd f rin rout ell V scale src dst spectrum queries X) :=
  FreeRectangleEndpointsRAM.image_shape true handler H m hd f rout spectrum.len V scale dst _
    (FreeQueryMixingRAM.image_rectangular ell V rout spectrum queries _) hdst

/-- The exported cell reads one signed destination-chart address after all
queries have been summed and the single destination bundle has finished. -/
theorem image_at (handler : Handler ChildPort) (H m hs hd f rin rout ell V : ℕ) (scale : ℂ)
    (src dst : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data)
    (e r x : ℕ) (he : e<dst.len) (hr : r<rout) (hx : x<(FreeRectangleEndpointsRAM.mapAt dst e).len) :
    ((((image handler H m hs hd f rin rout ell V scale src dst spectrum queries X).look e (Tape.empty _)).look r (Tape.empty _)).look x 0) =
      FreeRectangleEndpointsRAM.pulled (FreeRectangleEndpointsRAM.mapAt dst e)
        (FreeRectangleEndpointsRAM.bundled handler H m hd f
          (FreeRectangleEndpointsRAM.dataRow true dst (summed handler H m hs f rin rout ell V scale src spectrum queries X) e r)) scale x := by
  simp only [image,FreeRectangleEndpointsRAM.image,Tape.look_tab,if_pos he,if_pos hr]
  exact FreeRectangleEndpointsRAM.readout_at _ _ _ _ hx

/-- Exact child counts for a complete rectangle. Neither endpoint count depends on query count. -/
theorem visit_count (H m hs hd f rin rout nsrc ndst : ℕ) :
    Fintype.card (FreeRectangleEndpointsRAM.Visit nsrc rin H m hs f ⊕ FreeRectangleEndpointsRAM.Visit ndst rout H m hd f) =
      nsrc*rin*FreeRectangleEndpointsRAM.count H m hs f + ndst*rout*FreeRectangleEndpointsRAM.count H m hd f := by
  rw [Fintype.card_sum,FreeRectangleEndpointsRAM.visit_count,FreeRectangleEndpointsRAM.visit_count]

theorem child_volume (H m hs hd f rin rout nsrc ndst : ℕ) (hH : 0<H) (hs' : m+hs≤H) (hd' : m+hd≤H) :
    nsrc*rin*FreeRectangleEndpointsRAM.count H m hs f * 2^(f*(2*hs)) +
    ndst*rout*FreeRectangleEndpointsRAM.count H m hd f * 2^(f*(2*hd)) =
    (if f*(2*hs)=0 then 0 else nsrc*rin*2^(f*(2*H))) +
    (if f*(2*hd)=0 then 0 else ndst*rout*2^(f*(2*H))) := by
  rw [FreeRectangleEndpointsRAM.recursive_volume _ _ _ _ _ _ hH hs',FreeRectangleEndpointsRAM.recursive_volume _ _ _ _ _ _ hH hd']

abbrev Visit (nsrc ndst rin rout H m hs hd f : ℕ) :=
  FreeRectangleEndpointsRAM.Visit nsrc rin H m hs f ⊕ FreeRectangleEndpointsRAM.Visit ndst rout H m hd f

def childInput (handler : Handler ChildPort) (H m hs hd f rin rout ell V : ℕ) (scale : ℂ)
    (src dst : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data) :
    Visit src.len dst.len rin rout H m hs hd f → Tape ℂ
  | .inl v => FreeRectangleEndpointsRAM.actualChild false H m hs f rin scale src X v
  | .inr v => FreeRectangleEndpointsRAM.actualChild true H m hd f rout scale dst
      (summed handler H m hs f rin rout ell V scale src spectrum queries X) v

theorem bills_eq (handler : Handler ChildPort) (H m hs hd f rin rout ell V : ℕ) (scale : ℂ)
    (src dst : Tape FreeRectangleEndpointsRAM.Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data) :
    childBills handler H m hs hd f rin rout ell V scale src dst spectrum queries X =
      ∑ v : Visit src.len dst.len rin rout H m hs hd f,
        (handler (childInput handler H m hs hd f rin rout ell V scale src dst spectrum queries X v)).work := by
  rw [Fintype.sum_sum_type]
  simp only [childInput,childBills,FreeRectangleEndpointsRAM.child_bills_eq]

theorem ordinary_bound (H ell nsrc ndst rin rout qcount width f : ℕ) (hf : 0<f) :
    let V := 2^(f*(2*H))
    ordinary H V ell nsrc ndst rin rout qcount width ≤
      2200*((nsrc+1)*(rin+1)+(ndst+1)*(rout+1))*(V+1) +
      FreeQueryMixingRAM.Work ell width V rout qcount + 140 := by
  intro V
  have hs := FreeRectangleEndpointsRAM.local_work_bound nsrc rin H f hf
  have hd := FreeRectangleEndpointsRAM.local_work_bound ndst rout H f hf
  change nsrc*(rin*FreeRectangleEndpointsRAM.rowWork V H+68)+12 ≤ 2200*(nsrc+1)*(rin+1)*(V+1) at hs
  change ndst*(rout*FreeRectangleEndpointsRAM.rowWork V H+68)+12 ≤ 2200*(ndst+1)*(rout+1)*(V+1) at hd
  have he : 2200*((nsrc+1)*(rin+1)+(ndst+1)*(rout+1))*(V+1) =
      2200*(nsrc+1)*(rin+1)*(V+1)+2200*(ndst+1)*(rout+1)*(V+1) := by ring
  rw [he]
  unfold ordinary
  omega

/-- The full descending and ascending sweep charges each side of a fixed
rectangle on exactly 2^(2t)-1 grade rows. The factors below count actual fibers. -/
theorem traversal_visits (H m hs hd f t nsrc ndst : ℕ) :
    (∑ r ∈ range t,
      (Fintype.card (Visit nsrc ndst ((2*t).choose (r+1)) ((2*t).choose r) H m hs hd f) +
       Fintype.card (Visit nsrc ndst ((2*t).choose r) ((2*t).choose (r+1)) H m hs hd f))) =
      (nsrc*FreeRectangleEndpointsRAM.count H m hs f + ndst*FreeRectangleEndpointsRAM.count H m hd f) *
        (2^(2*t)-1) := by
  let w := nsrc*FreeRectangleEndpointsRAM.count H m hs f + ndst*FreeRectangleEndpointsRAM.count H m hd f
  have one (r : ℕ) :
      Fintype.card (Visit nsrc ndst ((2*t).choose (r+1)) ((2*t).choose r) H m hs hd f) +
      Fintype.card (Visit nsrc ndst ((2*t).choose r) ((2*t).choose (r+1)) H m hs hd f) =
      w * ((2*t).choose r+(2*t).choose (r+1)) := by
    rw [visit_count,visit_count]
    dsimp [w]
    ring
  simp_rw [one]
  rw [←mul_sum,GradeBankLedger.shared_traversal]

end
end AdaptiveDFT.FreeRectangleBoundaryRAM


