-- Prove2me | Definitions.hex_26.hex_82.Def_DSubmissionAdaptiveNativeChargedRectangleBundlesRAM
-- name    : DSubmissionAdaptiveNativeChargedRectangleBundlesRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:04:35.551785+00:00
-- url     : https://prove2.me/theorems/26821a8e-d76a-56fb-8ae0-55960c36b71d
-- title:
--   D module Submission.AdaptiveNative.ChargedRectangleBundlesRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_bc.hex_27.Def_DSubmissionAdaptiveNativeLinearBundleRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Occupied query rows of a charged rectangle

For one query the source preparation supplies a common signed sum at
every matched destination. An unmatched destination carries a shared
zero row. Its matching word is zero, so this program emits no child
calls there. Query-independent tables and source preparation are
supplied to this stage.
-/

namespace AdaptiveDFT.ChargedRectangleBundlesRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveAxisPassRAM (Signal ChildPort children written bitOffsets)
noncomputable section

abbrev Lane := p w Signal
abbrev Batch := a Lane
abbrev Input := p LinearBundleRAM.Args Batch
abbrev Row := p LinearBundleRAM.Args Lane

def fst {r : Port} {s u v : Ty} (x : Code false r s (p u v)) := Code.comp x (.atom .fst)
def snd {r : Port} {s u v : Ty} (x : Code false r s (p u v)) := Code.comp x (.atom .snd)
def len {r : Port} {s u : Ty} (x : Code false r s (a u)) := Code.comp x (.atom .len)
def get {r : Port} {s u : Ty} (x : Code false r s (a u)) (i : Code false r s w) :=
  Code.comp (.fork x i) (.atom .look)

def route : Code false ChildPort Row Signal :=
  .ifz (fst (.atom .snd)) (snd (.atom .snd))
    (.comp (.fork (.atom .fst) (snd (.atom .snd))) LinearBundleRAM.bundle)

def atRow : Code false ChildPort (p Input w) Row :=
  .fork (fst (.atom .fst)) (get (snd (.atom .fst)) (.atom .snd))

/-- Emit exactly the bundled rows selected by the given partial matching. -/
def execute : Code false ChildPort Input (a Signal) :=
  .tab (len (.atom .snd)) (.comp atRow route)

def lane (X : Batch.T) (i : ℕ) : Lane.T := X.look i (0,Tape.empty _)

def childInput (F : Tape ℕ) (f : ℕ) (v : Tape ℂ) : AdaptiveAxisPassRAM.Input.T :=
  (bitOffsets (LinearBundleRAM.selected F) (f*F.len),v)

def routed (h : Handler ChildPort) (F : Tape ℕ) (f : ℕ) (v : Tape ℂ) : Tape ℂ :=
  if f*(LinearBundleRAM.axes F).card = 0 then v
  else Tape.sow v.len v.len 0 (written h (childInput F f v))

def result (h : Handler ChildPort) (F : Tape ℕ) (f : ℕ) (X : Batch.T) (i : ℕ) : Tape ℂ :=
  let e := lane X i
  if e.1 = 0 then e.2 else routed h F f e.2

def visitCount (F : Tape ℕ) (f : ℕ) (X : Batch.T) (i : ℕ) : ℕ :=
  if (lane X i).1 = 0 then 0 else LinearBundleRAM.childCount F f

def visit (h : Handler ChildPort) (F : Tape ℕ) (f : ℕ) (X : Batch.T) (i b : ℕ) : Bill (Tape ℂ) :=
  children h (childInput F f (lane X i).2) b

def childWork (h : Handler ChildPort) (F : Tape ℕ) (f : ℕ) (X : Batch.T) (i : ℕ) :=
  ∑ b ∈ range (visitCount F f X i), (visit h F f X i b).work

theorem execute_ok (h : Handler ChildPort) (F : Tape ℕ) (f cap : ℕ) (X : Batch.T)
    (hF : 0 < F.len) (hfCap : F.len ≤ cap) (hsize : 2^(f*F.len)+4 ≤ cap)
    (hX : X.len ≤ cap) (hL : ∀ i < X.len, (lane X i).2.len = 2^(f*F.len))
    (hChild : ∀ i < X.len, ∀ b < visitCount F f X i,
      (visit h F f X i b).valid ∧ (visit h F f X i b).peak ≤ cap) :
    (execute.run h ((F,f*F.len),X)).OK (Tape.tab X.len (result h F f X))
      (1500*(X.len+1)*(2^(f*F.len)+1) + ∑ i ∈ range X.len, childWork h F f X i) cap := by
  let z : Input.T := ((F,f*F.len),X)
  have hv : 0 < 2^(f*F.len) := Nat.pow_pos (by decide)
  have hrow (i : ℕ) (hi : i < X.len) : ((atRow.comp route).run h (z,i)).OK
      (result h F f X i) (1440*(2^(f*F.len)+1)+childWork h F f X i) cap := by
    let e := lane X i
    let u : Row.T := ((F,f*F.len),e)
    have hp : (atRow.run h (z,i)).OK u 18 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [atRow, fst, snd, get, z, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have q : ((fst (.atom .snd) : Code false ChildPort Row w).run h u).OK e.1 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    let branch (j : ℕ) := if j = 0 then (snd (.atom .snd) : Code false ChildPort Row Signal).run h u
      else ((.comp (.fork (.atom .fst) (snd (.atom .snd))) LinearBundleRAM.bundle :
        Code false ChildPort Row Signal).run h u)
    have hb : (branch e.1).OK (result h F f X i)
        (1380*(2^(f*F.len)+1)+childWork h F f X i) cap := by
      by_cases hz : e.1 = 0
      · have hc : ((snd (.atom .snd) : Code false ChildPort Row Signal).run h u).OK e.2 3 cap := by
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            simp [snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
        unfold branch result
        rw [if_pos hz, if_pos hz]
        exact hc.mono (by omega) le_rfl
      · have hc := LinearBundleRAM.bundle_ok h F f cap e.2 hF (hL i hi) (by rw [hL i hi]; exact hsize)
          hfCap (fun b hb => hChild i hi b (by simpa [visitCount, ← show e.1 = (lane X i).1 by rfl, hz] using hb))
        have ha : ((.fork (.atom .fst) (snd (.atom .snd)) :
            Code false ChildPort Row LinearBundleRAM.Input).run h u).OK ((F,f*F.len),e.2) 5 cap := by
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            simp [snd, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
        unfold branch result
        rw [if_neg hz, if_neg hz]
        have hs := (ha.pass (f := LinearBundleRAM.bundle.run h) hc).pay (t := 1) (Nat.zero_le cap)
        have hw : childWork h F f X i = ∑ b ∈ range (LinearBundleRAM.childCount F f),
            (children h (childInput F f e.2) b).work := by simp [childWork, visitCount, visit, e, hz]
        rw [hw]
        exact hs.mono (by dsimp only [childInput]; rw [hL i hi]; omega) le_rfl
    have hr : (route.run h u).OK (result h F f X i)
        (3+(1380*(2^(f*F.len)+1)+childWork h F f X i)+1) cap :=
      (q.pass (f := branch) hb).pay (Nat.zero_le cap)
    exact ((hp.pass (f := route.run h) hr).pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl
  have hl : ((len (.atom .snd) : Code false ChildPort Input w).run h z).OK X.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len, z, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay, Bill.word, hX]
  let loop (k : ℕ) := Bill.tab k (Tape.empty ℂ) fun i => (atRow.comp route).run h (z,i)
  have ht := Bill.tab_ok (fun i => 1440*(2^(f*F.len)+1)+childWork h F f X i)
    X.len cap (Tape.empty ℂ) hX hrow
  apply ((hl.pass (f := loop) ht).pay (t := 1) (Nat.zero_le cap)).mono _ le_rfl
  simp only [add_assoc, sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul]
  generalize 2^(f*F.len) = v
  generalize X.len = n
  ring_nf
  omega

/-- Every nonempty matched row contributes a full physical row of
recursive input cells. The zero matching word has an empty ledger. -/
theorem recursiveVolume (F : Tape ℕ) (f : ℕ) (X : Batch.T) (i : ℕ) (hF : 0 < F.len) :
    visitCount F f X i * 2^(f*(LinearBundleRAM.axes F).card) =
      if (lane X i).1 = 0 ∨ f*(LinearBundleRAM.axes F).card = 0 then 0 else 2^(f*F.len) := by
  by_cases h : (lane X i).1 = 0
  · simp [visitCount,h]
  · simpa [visitCount,h] using LinearBundleRAM.recursiveVolume F f hF

end
end AdaptiveDFT.ChargedRectangleBundlesRAM


