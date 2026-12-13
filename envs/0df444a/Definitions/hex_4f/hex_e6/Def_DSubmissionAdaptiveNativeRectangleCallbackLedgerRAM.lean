-- Prove2me | Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
-- name    : DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:23:20.17942+00:00
-- url     : https://prove2.me/theorems/4fe63d4c-2ff6-513b-a002-35be7ed8ec77
-- title:
--   D module Submission.AdaptiveNative.RectangleCallbackLedgerRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Price actual rectangle callbacks by their gathered widths

The free endpoint reuses one pool over its grades and fibers. The charged
query visits a fiber only at an occupied grade edge. The lemmas here
price the actual handler invocations in their RAM work bounds and extract
their validity and word bounds from the canonical child contract.
-/

namespace AdaptiveDFT.RectangleCallbackLedgerRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveAxisPassRAM (ChildPort Signal gathered children)
open AdaptiveRootFreeDriver (output)
open MiddleGradeInjectionRAM (Data)
open Finset
noncomputable section

/-- Rate and correctness of a child at one of the widths in the ledger. -/
def AtWidth (h : Handler ChildPort) (u price cap : ℕ) : Prop :=
  ∀ x : Binary.Bits u → ℂ,
    (h ((Binary.bits u).tape x)).OK (output u x) price cap

def decode (u : ℕ) (X : Tape ℂ) (x : Binary.Bits u) : ℂ :=
  X.look ((Binary.bits u).loc x) 0

theorem tape_decode (u : ℕ) (X : Tape ℂ) (hX : X.len=2^u) :
    X = (Binary.bits u).tape (decode u X) := by
  apply Layout.verify _ _ 0 _ hX
  intro x
  rfl

/-- Any tape with the emitted width satisfies the canonical input
contract, including tapes produced from arbitrary complex data. -/
theorem actual_child {h : Handler ChildPort} {u price cap : ℕ}
    (hw : AtWidth h u price cap) (X : Tape ℂ) (hX : X.len=2^u) :
    (h X).OK (output u (decode u X)) price cap := by
  have ok := hw (decode u X)
  rwa [← tape_decode u X hX] at ok

namespace Free
open FreeRectangleEndpointsRAM (Descriptor flags count fiberInput inputToBundle calls childBills childOK)

theorem side (dst : Bool) (handler : Handler ChildPort) (H m h f R : ℕ)
    (scale : ℂ) (D : Tape Descriptor.T) (X : Data) (price cap : ℕ)
    (hH : 0<H) (hh : m+h≤H)
    (hw : 0<D.len*R*count H m h f → AtWidth handler (f*(2*h)) price cap) :
    (∀ e<D.len, ∀ r<R, childOK handler H m h f cap (inputToBundle dst scale D X e r)) ∧
      childBills dst handler H m h f R scale D X ≤ D.len*R*count H m h f*price := by
  have hAt (e : ℕ) (he : e<D.len) (r : ℕ) (hr : r<R) (b : ℕ) (hb : b<count H m h f) :
      let y := gathered (fiberInput H m h f (inputToBundle dst scale D X e r)) b
      (handler y).OK (output (f*(2*h)) (decode (f*(2*h)) y)) price cap := by
    intro y
    have hd := Nat.mul_pos (Nat.mul_pos (Nat.zero_le e |>.trans_lt he)
      (Nat.zero_le r |>.trans_lt hr)) (Nat.zero_le b |>.trans_lt hb)
    apply actual_child (hw hd) y
    exact LinearBundleAxesRAM.auxiliary_child hH hh _ _ _
  constructor
  · intro e he r hr b hb
    exact ⟨(hAt e he r hr b hb).valid, (hAt e he r hr b hb).bound⟩
  · unfold childBills
    have hB (e : ℕ) (he : e<D.len) (r : ℕ) (hr : r<R) :
        calls handler H m h f (inputToBundle dst scale D X e r) ≤
        count H m h f*price := by
      unfold calls
      calc
        _ ≤ ∑ _b ∈ range (count H m h f), price :=
          sum_le_sum fun b hb => (hAt e he r hr b (mem_range.mp hb)).time
        _ = _ := by simp
    calc
      _ ≤ ∑ _e ∈ range D.len, ∑ _r ∈ range R, count H m h f*price :=
        sum_le_sum fun e he => sum_le_sum fun r hr => hB e (mem_range.mp he) r (mem_range.mp hr)
      _ = _ := by simp [Nat.mul_assoc]

theorem rectangle (handler : Handler ChildPort) (H m hs hd f rin rout ell V : ℕ)
    (scale : ℂ) (source target : Tape Descriptor.T) (spectrum : Tape ℂ)
    (queries : Tape FreeRectangleBoundaryRAM.Query.T) (X : Data)
    (srcPrice dstPrice cap : ℕ) (hH : 0<H) (hsrcH : m+hs≤H) (hdstH : m+hd≤H)
    (hsrc : 0<source.len*rin*count H m hs f → AtWidth handler (f*(2*hs)) srcPrice cap)
    (hdst : 0<target.len*rout*count H m hd f → AtWidth handler (f*(2*hd)) dstPrice cap) :
    FreeRectangleBoundaryRAM.childBills handler H m hs hd f rin rout ell V scale
        source target spectrum queries X ≤
      source.len*rin*count H m hs f*srcPrice + target.len*rout*count H m hd f*dstPrice := by
  unfold FreeRectangleBoundaryRAM.childBills
  exact Nat.add_le_add (side false handler H m hs f rin scale source X srcPrice cap hH hsrcH hsrc).2
    (side true handler H m hd f rout scale target _ dstPrice cap hH hdstH hdst).2

end Free

namespace Charged
open ChargedRectangleQueriesRAM (Query inputImage childWork matched atQuery)

def width (f : ℕ) (q : Query.T) : ℕ := f*(LinearBundleRAM.axes q.1.1).card

def visits (f : ℕ) (q : Query.T) : ℕ :=
  (matched q.2.1).card * LinearBundleRAM.childCount q.1.1 f

theorem query (handler : Handler ChildPort) (f V : ℕ) (X : Data) (q : Query.T)
    (price cap : ℕ) (hq : 0<q.1.1.len) (hw : 0<visits f q → AtWidth handler (width f q) price cap) :
    (∀ i<q.2.1.len, ∀ b<ChargedRectangleBundlesRAM.visitCount q.1.1 f (inputImage V X q) i,
      (ChargedRectangleBundlesRAM.visit handler q.1.1 f (inputImage V X q) i b).valid ∧
      (ChargedRectangleBundlesRAM.visit handler q.1.1 f (inputImage V X q) i b).peak ≤ cap) ∧
    childWork handler f V X q ≤ visits f q * price := by
  let F := q.1.1
  let A := inputImage V X q
  have hcount : ∑ i ∈ range q.2.1.len, ChargedRectangleBundlesRAM.visitCount F f A i = visits f q :=
    ChargedRectangleQueriesRAM.emitted_calls f V X q
  have hAt (i : ℕ) (hi : i<q.2.1.len) (b : ℕ) (hb : b<ChargedRectangleBundlesRAM.visitCount F f A i) :
      let y := gathered (ChargedRectangleBundlesRAM.childInput F f
        (ChargedRectangleBundlesRAM.lane A i).2) b
      (handler y).OK (output (width f q) (decode (width f q) y)) price cap := by
    intro y
    have hv : ChargedRectangleBundlesRAM.visitCount F f A i ≤ visits f q := by
      rw [← hcount]
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    apply actual_child (hw ((Nat.zero_le b).trans_lt (hb.trans_le hv))) y
    exact LinearBundleRAM.childWidth F f _ b hq
  constructor
  · intro i hi b hb
    exact ⟨(hAt i hi b hb).valid, (hAt i hi b hb).bound⟩
  · unfold childWork
    have hi (i : ℕ) (hi : i<q.2.1.len) : ChargedRectangleBundlesRAM.childWork handler F f A i ≤
        ChargedRectangleBundlesRAM.visitCount F f A i*price := by
      unfold ChargedRectangleBundlesRAM.childWork
      calc
        _ ≤ ∑ _b ∈ range (ChargedRectangleBundlesRAM.visitCount F f A i), price :=
          sum_le_sum fun b hb => (hAt i hi b (mem_range.mp hb)).time
        _ = _ := by simp
    calc
      _ ≤ ∑ i ∈ range q.2.1.len, ChargedRectangleBundlesRAM.visitCount F f A i*price :=
        sum_le_sum fun i h => hi i (mem_range.mp h)
      _ = _ := by
        rw [← sum_mul, ChargedRectangleQueriesRAM.emitted_calls]
        rfl

theorem rectangle (handler : Handler ChildPort) (f V : ℕ) (X : Data) (Q : Tape Query.T)
    (price : ℕ → ℕ) (cap : ℕ)
    (hq : ∀ j<Q.len, 0<(atQuery Q j).1.1.len)
    (hw : ∀ j<Q.len, 0<visits f (atQuery Q j) →
      AtWidth handler (width f (atQuery Q j)) (price (width f (atQuery Q j))) cap) :
    ChargedRectangleBoundaryRAM.childWork handler f V Q X ≤
      ∑ j ∈ range Q.len, visits f (atQuery Q j)*price (width f (atQuery Q j)) := by
  apply sum_le_sum
  intro j hj
  exact (query handler f V X _ _ cap (hq j (mem_range.mp hj)) (hw j (mem_range.mp hj))).2

end Charged
end
end AdaptiveDFT.RectangleCallbackLedgerRAM


