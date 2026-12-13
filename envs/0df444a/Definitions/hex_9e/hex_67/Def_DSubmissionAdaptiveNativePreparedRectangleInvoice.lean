-- Prove2me | Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
-- name    : DSubmissionAdaptiveNativePreparedRectangleInvoice
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:25:05.812156+00:00
-- url     : https://prove2.me/theorems/9e670461-374b-5b42-b4ab-932a72814210
-- title:
--   D module Submission.AdaptiveNative.PreparedRectangleInvoice
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_61.hex_3c.Def_DSubmissionAdaptiveNativeLinearBundleLedger

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Extract the recursive invoice from the prepared RAM records

Free records supply a constant width for each endpoint pool. Charged
records supply one width per occupied query, repeated across that query's
matched rows and fibers. The lists in this file are proof witnesses.
The runtime executes the existing rectangle programs directly.
-/

namespace AdaptiveDFT.PreparedRectangleInvoice
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveAxisPassRAM (ChildPort)
open MiddleGradeInjectionRAM (Data Rectangular)
open RectangleCallbackLedgerRAM (AtWidth)
open Finset
noncomputable section

def price (tariff : ℕ → ℕ) (widths : List ℕ) : ℕ := (widths.map tariff).sum

theorem price_append (p : ℕ → ℕ) (x y : List ℕ) :
    price p (x++y) = price p x+price p y := by simp [price]

theorem price_replicate (p : ℕ → ℕ) (n k : ℕ) :
    price p (List.replicate n k) = n*p k := by simp [price]

theorem price_flatMap_range (p : ℕ → ℕ) (f : ℕ → List ℕ) (n : ℕ) :
    price p ((List.range n).flatMap f) = ∑ j ∈ range n, price p (f j) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.flatMap_append,price_append,ih,sum_range_succ]; simp [price]

theorem contract_replicate (h : Handler ChildPort) (p : ℕ → ℕ) (cap n u : ℕ)
    (hAll : ∀ k ∈ List.replicate n u, AtWidth h k (p k) cap) :
    0<n → AtWidth h u (p u) cap :=
  fun hn => hAll u (List.mem_replicate.mpr ⟨hn.ne', rfl⟩)

namespace Free
open FreeRectangleEndpointsRAM (Descriptor count)
open FreeRectangleBoundaryRAM (Query EndpointPlan)

def endpointWidths (P : EndpointPlan.T) : List ℕ :=
  let H := P.1.1.1.1.1
  let m := P.1.1.1.1.2
  let h := P.1.1.1.2.1
  let f := P.1.1.1.2.2
  List.replicate (P.2.len*P.1.2*count H m h f) (f*(2*h))

def widths (P : FreeRectangleBoundaryRAM.Plan.T) : List ℕ :=
  endpointWidths P.1 ++ endpointWidths P.2.2

/-- In a nonempty free endpoint pool, the child fibers tile each
incident grade row exactly once. -/
theorem endpoint_volume (P : EndpointPlan.T) (hH : 0<P.1.1.1.1.1)
    (hspan : P.1.1.1.1.2+P.1.1.1.2.1≤P.1.1.1.1.1) :
    price (fun u => 2^u) (endpointWidths P) =
      if P.1.1.1.2.2*(2*P.1.1.1.2.1)=0 then 0 else
        P.2.len*P.1.2*2^(P.1.1.1.2.2*(2*P.1.1.1.1.1)) := by
  unfold endpointWidths
  rw [price_replicate]
  exact FreeRectangleEndpointsRAM.recursive_volume _ _ _ _ _ _ hH hspan

theorem bill (handler : Handler ChildPort) (H m hs hd f rin rout ell V W cap : ℕ) (scale : ℂ)
    (src dst : Tape Descriptor.T) (spectrum : Tape ℂ) (queries : Tape Query.T) (X : Data)
    (p : ℕ → ℕ)
    (hH : 0<H) (hsBound : m+hs≤H) (hdBound : m+hd≤H) (hV : V=2^(f*(2*H)))
    (hx : Rectangular W rin V X)
    (srcValid : ∀ e<src.len, FreeRectangleEndpointsRAM.indexAt false src e<W ∧ (FreeRectangleEndpointsRAM.mapAt src e).len=V)
    (dstValid : ∀ e<dst.len, FreeRectangleEndpointsRAM.indexAt true dst e<spectrum.len ∧ (FreeRectangleEndpointsRAM.mapAt dst e).len=V)
    (srcCap : src.len+rin+V+2*H+4≤cap) (dstCap : dst.len+rout+V+2*H+4≤cap)
    (queryValid : FreeQueryMixingRAM.Valid spectrum.len V rout rin queries)
    (mixCap : FreeQueryMixingRAM.Enough ell spectrum.len V rout queries.len rin cap)
    (hChild : ∀ u ∈ widths (FreeRectangleBoundaryRAM.plan H m hs hd f rin rout ell V scale
        src dst spectrum queries), AtWidth handler u (p u) cap) :
    let P := FreeRectangleBoundaryRAM.plan H m hs hd f rin rout ell V scale src dst spectrum queries
    (FreeRectangleBoundaryRAM.execute.run handler (P,X)).OK
      (FreeRectangleBoundaryRAM.image handler H m hs hd f rin rout ell V scale src dst spectrum queries X)
      (FreeRectangleBoundaryRAM.ordinary H V ell src.len dst.len rin rout queries.len spectrum.len +
        price p (widths P)) cap := by
  intro P
  change ∀ u ∈ List.replicate (src.len*rin*count H m hs f) (f*(2*hs)) ++
    List.replicate (dst.len*rout*count H m hd f) (f*(2*hd)), AtWidth handler u (p u) cap at hChild
  have hsrc := contract_replicate handler p cap (src.len*rin*count H m hs f) (f*(2*hs))
    (fun u hu => hChild u (List.mem_append_left _ hu))
  have hdst := contract_replicate handler p cap (dst.len*rout*count H m hd f) (f*(2*hd))
    (fun u hu => hChild u (List.mem_append_right _ hu))
  let B := FreeRectangleBoundaryRAM.summed handler H m hs f rin rout ell V scale src spectrum queries X
  have hS := RectangleCallbackLedgerRAM.Free.side false handler H m hs f rin scale src X
    (p (f*(2*hs))) cap hH hsBound hsrc
  have hD := RectangleCallbackLedgerRAM.Free.side true handler H m hd f rout scale dst B
    (p (f*(2*hd))) cap hH hdBound hdst
  have hRun := FreeRectangleBoundaryRAM.execute_ok handler H m hs hd f rin rout ell V W cap scale
     src dst spectrum queries X hH hsBound hdBound hV hx srcValid dstValid srcCap dstCap queryValid mixCap hS.1 hD.1
  apply hRun.mono (Nat.add_le_add_left ?_ _) le_rfl
  unfold FreeRectangleBoundaryRAM.childBills
  change _ ≤ price p (List.replicate (src.len*rin*count H m hs f) (f*(2*hs)) ++
    List.replicate (dst.len*rout*count H m hd f) (f*(2*hd)))
  simp only [price_append,price_replicate]
  exact Nat.add_le_add hS.2 hD.2

end Free

namespace Charged
open ChargedRectangleQueriesRAM (Query IndexFits atQuery)
open RectangleCallbackLedgerRAM.Charged (width visits)

def queryWidths (f : ℕ) (q : Query.T) := List.replicate (visits f q) (width f q)

def widths (f : ℕ) (P : ChargedRectangleBoundaryRAM.Plan.T) : List ℕ :=
  (List.range P.2.len).flatMap fun j => queryWidths f (atQuery P.2 j)

theorem prices (f : ℕ) (P : ChargedRectangleBoundaryRAM.Plan.T) (p : ℕ → ℕ) :
    price p (widths f P) = ∑ j ∈ range P.2.len, price p (queryWidths f (atQuery P.2 j)) :=
  price_flatMap_range ..

/-- In a charged query the recursive volume is one full physical row per
matched edge. Zero-axis bundles execute without a child. -/
theorem query_volume (f : ℕ) (q : Query.T) (hq : 0<q.1.1.len) :
    price (fun u => 2^u) (queryWidths f q) =
      if width f q=0 then 0 else (ChargedRectangleQueriesRAM.matched q.2.1).card*2^(f*q.1.1.len) := by
  rw [queryWidths,price_replicate,visits,Nat.mul_assoc]
  have h := LinearBundleRAM.recursiveVolume q.1.1 f hq
  change LinearBundleRAM.childCount q.1.1 f*2^(width f q) = _ at h
  rw [h]
  split <;> simp_all [width]

theorem bill (handler : Handler ChildPort) (f W B V n cap : ℕ) (scale : ℂ)
    (M : ChargedRectangleReadoutRAM.MapBank) (Q : Tape Query.T) (U : Data)
    (p : ℕ → ℕ) (hCap : W+B+V+Q.len+4 ≤ cap)
    (hFits : ∀ j < Q.len, IndexFits f V n cap (atQuery Q j))
    (hChild : ∀ u ∈ widths f (ChargedRectangleBoundaryRAM.plan W B V scale M Q),
      AtWidth handler u (p u) cap) :
    let P := ChargedRectangleBoundaryRAM.plan W B V scale M Q
    (ChargedRectangleBoundaryRAM.execute.run handler (P,U)).OK
      (ChargedRectangleBoundaryRAM.image handler f W B V scale M Q U)
      (ChargedRectangleBoundaryRAM.localWork W B V Q + price p (widths f P)) cap := by
  intro P
  have hQuery (j : ℕ) (hj : j<Q.len) :
      0<visits f (atQuery Q j) →
        AtWidth handler (width f (atQuery Q j)) (p (width f (atQuery Q j))) cap :=
    contract_replicate handler p cap (visits f (atQuery Q j)) (width f (atQuery Q j))
      (fun u hu => hChild u (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hu⟩))
  have hRun := ChargedRectangleBoundaryRAM.execute_ok handler f W B V n cap scale M Q U hCap
    (fun j hj => ⟨hFits j hj, (RectangleCallbackLedgerRAM.Charged.query handler f V U _ _ cap
      (hFits j hj).flags_nonempty (hQuery j hj)).1⟩)
  apply hRun.mono (Nat.add_le_add_left ?_ _) le_rfl
  change _ ≤ price p ((List.range Q.len).flatMap fun j => queryWidths f (atQuery Q j))
  rw [price_flatMap_range]
  simp only [queryWidths,price_replicate]
  exact RectangleCallbackLedgerRAM.Charged.rectangle handler f V U Q p cap
    (fun j hj => (hFits j hj).flags_nonempty) hQuery

end Charged

/-- The tag and record fields determine the exact shape of the paid visits. -/
def pieceWidths (f : ℕ) (P : PreparedGradeBoundaryRAM.Rect.T) : List ℕ :=
  if P.1=0 then Charged.widths f P.2.1 else Free.widths P.2.2

def boundaryWidths (f : ℕ) (P : PreparedGradeBoundaryRAM.Plan.T) : List ℕ :=
  let Q := P.2.2.2
  (List.range Q.len).flatMap fun i => pieceWidths f (Q.look i PreparedGradeBoundaryRAM.Rect.blank)

theorem boundary_price (f : ℕ) (P : PreparedGradeBoundaryRAM.Plan.T) (p : ℕ → ℕ) :
    price p (boundaryWidths f P) =
      ∑ i ∈ range P.2.2.2.len,
        price p (pieceWidths f (P.2.2.2.look i PreparedGradeBoundaryRAM.Rect.blank)) :=
  price_flatMap_range ..

abbrev Plans := GradeBoundaryLinkRAM.Plans GradeBoundaryLinkRAM.ConcretePlan

/-- Both paid visits at iteration i, in the order used by the grade
traversal. The descending side reads the opposite grade index. -/
def iterationWidths (f t : ℕ) (Q : Plans.T) (i : ℕ) :=
  boundaryWidths f (GradeBoundaryLinkRAM.planAt Q (t-i) (t-i-1)) ++
  boundaryWidths f (GradeBoundaryLinkRAM.planAt Q i (i+1))

def traversalWidths (f t : ℕ) (Q : Plans.T) :=
  (List.range t).flatMap (iterationWidths f t Q)

theorem down_mem (f t : ℕ) (Q : Plans.T) (i : ℕ) (hi : i<t)
    {u : ℕ} (hu : u ∈ boundaryWidths f (GradeBoundaryLinkRAM.planAt Q (t-i) (t-i-1))) :
    u ∈ traversalWidths f t Q :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_append_left _ hu⟩

theorem up_mem (f t : ℕ) (Q : Plans.T) (i : ℕ) (hi : i<t)
    {u : ℕ} (hu : u ∈ boundaryWidths f (GradeBoundaryLinkRAM.planAt Q i (i+1))) :
    u ∈ traversalWidths f t Q :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_append_right _ hu⟩

def childItem (f : ℕ) (p : ℕ → ℕ) (Q : Plans.T) (src dst : ℕ) (_ : Data) (i : ℕ) :=
  price p (pieceWidths f
    ((GradeBoundaryLinkRAM.planAt Q src dst).2.2.2.look i PreparedGradeBoundaryRAM.Rect.blank))

def ordinaryBoundary (P : GradeBoundaryLinkRAM.ConcretePlan.T) (U : Data) (localBill : ℕ → ℕ) :=
  GradeBoundaryLinkRAM.localWork P U + ∑ i ∈ range P.2.2.2.len, localBill i

/-- The traversal's recursive invoice is independent of all intermediate
scalar values. The piece list, grade addresses and loop bound are the
ones read by the concrete executor. -/
theorem traversal_bill (handler : Handler ChildPort) (Q : Plans.T) (f t e W V cap : ℕ)
    (P : Tape ℕ) (G : Tape (ℕ×ℕ)) (U : Data) (localBill : GradeBoundaryLinkRAM.LineItem)
    (p : ℕ → ℕ)
    (hU : U.len=W) (hP : P.len=(2*t).choose t) (hG : G.len=V)
    (hsize : W+P.len+V+2≤cap) (ht : t+2≤cap) (he : t+e+3≤cap)
    (hcap : ∀ r<t, t+r+W+(2*t).choose (r+1)+V+2≤cap)
    (hPlan : ∀ src dst, src≤t → dst≤t → (src+1=dst ∨ dst+1=src) →
      ∀ z : Data, Rectangular W ((2*t).choose src) V z →
        GradeBoundaryLinkRAM.PlanFits handler (GradeBoundaryLinkRAM.planAt Q src dst) z
          ((2*t).choose src) ((2*t).choose dst) W V cap (localBill src dst z) (childItem f p Q src dst z)) :
    let bh := GradeBoundaryLinkRAM.concreteRoute handler Q
    let X := MiddleGaugeReadoutRAM.image 0 1 P G U
    let Y := MiddleGradeTraversalRAM.up .left bh t X t
    let charge (s d : ℕ) (z : Data) := ordinaryBoundary (GradeBoundaryLinkRAM.planAt Q s d) z (localBill s d z)
    (GradeBoundaryLinkRAM.concrete.run handler (Q,((t,e),P,G),U)).OK
      (MiddleGaugeReadoutRAM.image 1 ((2:ℂ)^e/(t.factorial:ℂ)^2) P G Y)
      (17*GradeBoundaryLinkRAM.overhead t W V e P G U Y +
        (∑ i ∈ range t, (charge (t-i) (t-i-1) (MiddleGradeTraversalRAM.down .left bh t X i) +
          charge i (i+1) (MiddleGradeTraversalRAM.up .left bh t X i))) +
        price p (traversalWidths f t Q)) cap := by
  intro bh X Y charge
  have hr := GradeBoundaryLinkRAM.concrete_ok handler Q t e W V cap P G U localBill
    (childItem f p Q) hU hP hG hsize ht he hcap hPlan
  have hEdge (s d : ℕ) (z : Data) :
      GradeBoundaryLinkRAM.invoice (GradeBoundaryLinkRAM.planAt Q s d) z
        (localBill s d z) (childItem f p Q s d z) =
      charge s d z+price p (boundaryWidths f (GradeBoundaryLinkRAM.planAt Q s d)) := by
    rw [boundary_price]
    rfl
  apply hr.mono ?_ le_rfl
  simp_rw [hEdge]
  rw [traversalWidths, price_flatMap_range]
  simp only [iterationWidths, price_append]
  simp only [sum_add_distrib]
  dsimp only [bh,X,Y]
  omega

theorem price_indexed {A : Type*} [AddCommMonoid A] (g : ℕ → A) (widths : List ℕ) :
    (widths.map g).sum = ∑ i ∈ range widths.length, g (widths.getD i 0) := by
  have H : widths.map g = List.ofFn (fun i : Fin widths.length => g widths[i]) := by
    apply List.ext_getElem <;> simp
  rw [H,List.sum_ofFn,sum_range]
  apply sum_congr rfl
  intro i _
  rw [List.getD_eq_getElem widths 0 i.isLt]
  rfl

/-- Use the extracted order directly as the bounded-recursion ledger. -/
def driverLedger (ordinary : ℕ → ℕ) (widths : ℕ → List ℕ)
    (h : ∀ k u, u ∈ widths k → u<k) : AdaptiveRootFreeDriver.Ledger where
  ordinary := ordinary
  count k := (widths k).length
  width k i := (widths k).getD i 0
  descends k i hi := h k _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)

theorem driver_charge (ordinary : ℕ → ℕ) (widths : ℕ → List ℕ)
    (h : ∀ k u, u ∈ widths k → u<k) (p : ℕ → ℕ) (k : ℕ) :
    (driverLedger ordinary widths h).charge p k = ordinary k+price p (widths k) := by
  rw [price,price_indexed]
  rfl

/-- A maximum width and an occupied-cell bound on the emitted list
directly control the recursive driver's normalized axis weight. -/
theorem driver_weight (ordinary : ℕ → ℕ) (widths : ℕ → List ℕ)
    (h : ∀ k u, u ∈ widths k → u<k) {k f m d : ℕ}
    (hf : 0<f) (hd : 0<d) (hpack : 2*m*f≤k)
    (hwidth : ∀ u ∈ widths k, u≤2*d*f) {budget : ℝ} (hb : 0≤budget)
    (hvol : ((widths k).map (fun u => (2:ℝ)^u)).sum≤(2:ℝ)^k*(budget*Real.sqrt m)) :
    let L := driverLedger ordinary widths h
    (∑ i ∈ range (L.count k), L.weight k i) ≤ budget*Real.sqrt (2*(d:ℝ)) := by
  rw [price_indexed] at hvol
  have hlim (i : ℕ) (hi : i ∈ range (widths k).length) : (widths k).getD i 0≤2*d*f := by
    rw [List.getD_eq_getElem _ _ (mem_range.mp hi)]
    exact hwidth _ (List.getElem_mem (mem_range.mp hi))
  simpa only [driverLedger, AdaptiveRootFreeDriver.Ledger.weight, AdaptiveRootFreeDriver.scale,
    Nat.cast_pow, Nat.cast_ofNat] using
      LinearBundleLedger.bundled_axis_sum_le (fun i => (widths k).getD i 0) hf hd hpack hlim hb hvol

end
end AdaptiveDFT.PreparedRectangleInvoice


