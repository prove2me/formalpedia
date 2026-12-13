-- Prove2me | Definitions.hex_a0.hex_c8.Def_DSubmissionAdaptiveNativeFreePreparedPlanRAM
-- name    : DSubmissionAdaptiveNativeFreePreparedPlanRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:14:13.387751+00:00
-- url     : https://prove2.me/theorems/a0c84721-72ef-5543-8549-350fcb4fbae6
-- title:
--   D module Submission.AdaptiveNative.FreePreparedPlanRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_2b.hex_4a.Def_DSubmissionAdaptiveNativeFreeRectangleBoundaryRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Join cached free charts and spectra to a directed grade plan

Each cached rectangle retains its two auxiliary endpoint banks, both
query-alignment banks, and the first-cover spectrum. Only the rank tapes
and grade heights change between boundaries. Attaching the ranks does not
rebuild a chart or execute a transform.
-/

namespace AdaptiveDFT.FreePreparedPlanRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open FreeRectangleEndpointsRAM (Descriptor)
open FreeQueryMixingRAM (Routes Query)
open PreparedRectangleInvoice (price)
noncomputable section

abbrev Dims := p (p (p w w) (p w w)) (p (p w w) w)
abbrev Endpoints := p (a Descriptor) (a Descriptor)
abbrev QueryBanks := p (a Routes) (a Routes)
abbrev Charts := p Endpoints (p (a sc) QueryBanks)
abbrev Cache := p (p Dims sc) Charts
abbrev Ranks := a (a w)
abbrev Stage := p Cache (p (p w w) Ranks)
abbrev At := p Stage w

def dims (H m hs hd f ell V : ℕ) : Dims.T := (((H,m),hs,hd),(f,ell),V)
def cache (H m hs hd f ell V : ℕ) (scale : ℂ)
    (S D : Tape Descriptor.T) (spectrum : Tape ℂ) (A B : (a Routes).T) : Cache.T :=
  ((dims H m hs hd f ell V,scale),(S,D),spectrum,A,B)

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def get {s t : Ty} (c : Prog false s (a t)) (i : Prog false s w) := (c.fork i).comp (.atom .look)
def sizes : Prog false Stage Dims := fst (fst (.atom .fst))
def charts : Prog false Stage Charts := snd (.atom .fst)
def layers : Prog false Stage w := snd (fst (snd sizes))
def volume : Prog false Stage w := snd (snd sizes)
def columns : Prog false Stage w := fst (fst (snd sizes))
def sourceGrade : Prog false Stage w := fst (fst (.atom .snd))
def targetGrade : Prog false Stage w := snd (fst (.atom .snd))
def weight : Prog false Stage sc := snd (fst (.atom .fst))
def spectrum : Prog false Stage (a sc) := fst (snd charts)
def count : Prog false Stage w := snd (fst (fst sizes))
def query : Prog false At Query :=
  let j : Prog false At w := .atom .snd
  let C := (.atom .fst : Prog false At Stage).comp charts
  let A := snd (snd C)
  (get (snd (snd (.atom .fst))) j).fork ((get (fst A) j).fork (get (snd A) j))
def banks : Prog false Stage (a Query) := .tab count query
def endpoint (dst : Bool) : Prog false Stage FreeRectangleBoundaryRAM.EndpointPlan :=
  let h := if dst then snd (snd (fst sizes)) else fst (snd (fst sizes))
  let P := ((fst (fst sizes)).fork (h.fork columns)).fork weight
  (P.fork (if dst then targetGrade else sourceGrade)).fork
    (if dst then snd (fst charts) else fst (fst charts))
def middle : Prog false Stage FreeRectangleBoundaryRAM.MixPlan :=
  ((layers.fork volume).fork targetGrade).fork (spectrum.fork banks)

def emit : Prog false Stage FreeRectangleBoundaryRAM.Plan :=
  (endpoint false).fork (middle.fork (endpoint true))

def queries (m : ℕ) (R : Ranks.T) (A B : (a Routes).T) :=
  Tape.tab m fun j => (R.look j (Tape.empty _),A.look j (Tape.empty _),B.look j (Tape.empty _))

theorem emit_ok (H m hs hd f ell V rin rout : ℕ) (scale : ℂ)
    (S D : Tape Descriptor.T) (spec : Tape ℂ) (R : Ranks.T) (A B : (a Routes).T) :
    (run emit (cache H m hs hd f ell V scale S D spec A B,(rin,rout),R)).OK
      (FreeRectangleBoundaryRAM.plan H m hs hd f rin rout ell V scale S D spec (queries m R A B))
      (75*(m+1)+200) m := by
  let U : Stage.T := (cache H m hs hd f ell V scale S D spec A B,(rin,rout),R)
  have hcount : (run count U).OK m 11 m := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [count,sizes,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hrow (j : ℕ) (_hj : j < m) : (run query (U,j)).OK
      (R.look j (Tape.empty _),A.look j (Tape.empty _),B.look j (Tape.empty _)) 65 m := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [query,charts,fst,snd,get,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hQ := tabulate count query U m 11 65 m _ le_rfl hcount hrow
  have hl : (run (endpoint false) U).OK ((FreeRectangleEndpointsRAM.config H m hs f scale,rin),S) 80 m := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [endpoint,sizes,charts,columns,sourceGrade,weight,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hr : (run (endpoint true) U).OK ((FreeRectangleEndpointsRAM.config H m hd f scale,rout),D) 80 m := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [endpoint,sizes,charts,columns,targetGrade,weight,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hmb : (run ((layers.fork volume).fork targetGrade) U).OK ((ell,V),rout) 40 m := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [layers,volume,targetGrade,sizes,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hspec : (run spectrum U).OK spec 7 m := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [spectrum,charts,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hS := pair hspec hQ
  exact (pair hl (pair (pair hmb hS) hr)).mono (by omega) le_rfl

open PreparedRectangleInvoice.Free (endpointWidths endpoint_volume widths)

theorem recursive_volume (H m hs hd f rin rout ell : ℕ) (scale : ℂ)
    (S D : Tape Descriptor.T) (spec : Tape ℂ) (Q : Tape Query.T)
    (hH : 0<H) (hS : m+hs≤H) (hD : m+hd≤H) (hf : 0<f) (hsp : 0<hs) (hdp : 0<hd) :
    price (fun u => 2^u) (widths (FreeRectangleBoundaryRAM.plan H m hs hd f rin rout ell
        (2^(f*(2*H))) scale S D spec Q)) =
      (S.len*rin+D.len*rout)*2^(f*(2*H)) := by
  let P := FreeRectangleBoundaryRAM.plan H m hs hd f rin rout ell (2^(f*(2*H))) scale S D spec Q
  change price (fun u => 2^u) (endpointWidths P.1 ++ endpointWidths P.2.2) = _
  simp only [price,List.map_append,List.sum_append]
  change price (fun u => 2^u) (endpointWidths P.1)+price (fun u => 2^u) (endpointWidths P.2.2)=_
  have hp := endpoint_volume P.1 hH hS
  have hq := endpoint_volume P.2.2 hH hD
  change _ = (if f*(2*hs)=0 then 0 else S.len*rin*2^(f*(2*H))) at hp
  change _ = (if f*(2*hd)=0 then 0 else D.len*rout*2^(f*(2*H))) at hq
  rw [hp,hq,if_neg (by positivity : 0<f*(2*hs)).ne',if_neg (by positivity : 0<f*(2*hd)).ne',add_mul]

/-- Each cached free endpoint is paid for exactly once per grade row.
All query masks are inside the shared endpoint visits. -/
theorem traversal_volume (H m hs hd f t ell : ℕ) (scale : ℂ)
    (S D : Tape Descriptor.T) (spec : Tape ℂ) (down up : ℕ → Tape Query.T)
    (hH : 0<H) (hS : m+hs≤H) (hD : m+hd≤H) (hf : 0<f) (hsp : 0<hs) (hdp : 0<hd) :
    let V := 2^(f*(2*H))
    let c := (2*t).choose
    (∑ r ∈ range t,
      (price (fun u => 2^u) (widths (FreeRectangleBoundaryRAM.plan H m hs hd f
         (c (r+1)) (c r) ell V scale S D spec (down r)))+
       price (fun u => 2^u) (widths (FreeRectangleBoundaryRAM.plan H m hs hd f
         (c r) (c (r+1)) ell V scale S D spec (up r))))) =
      (S.len+D.len)*(2^(2*t)-1)*V := by
  intro V c
  have hvol (r₁ r₂ : ℕ) (Q : Tape Query.T) :
      price (fun u => 2^u) (widths (FreeRectangleBoundaryRAM.plan H m hs hd f r₁ r₂ ell V scale S D spec Q)) =
        (S.len*r₁+D.len*r₂)*V := recursive_volume H m hs hd f r₁ r₂ ell scale S D spec Q hH hS hD hf hsp hdp
  simp_rw [hvol]
  calc
    _ = ∑ r ∈ range t, (S.len+D.len)*(c r+c (r+1))*V := by
      apply sum_congr rfl
      intro r _
      ring
    _ = _ := by rw [←sum_mul,←mul_sum,GradeBankLedger.shared_traversal]

end
end AdaptiveDFT.FreePreparedPlanRAM


