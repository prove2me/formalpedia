-- Prove2me | Definitions.hex_a7.hex_16.Def_DSubmissionMultiscaleTreeBundleRAM
-- name    : DSubmissionMultiscaleTreeBundleRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:25:57.768798+00:00
-- url     : https://prove2.me/theorems/a7169855-3907-57e4-b667-71c89c176c55
-- title:
--   D module Submission.Multiscale.TreeBundleRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_26.hex_82.Def_DSubmissionAdaptiveNativeChargedRectangleBundlesRAM
import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # One level of a shared prefix tree of partial Walsh transforms

Every node of the level names a parent array of the previous level and a
flag tape on the axes of one packed column. For every grade row, the node's
array is the parent's array transformed along the flagged axes in all `f`
columns, using one recursive call per spectator fiber (`LinearBundleRAM.bundle`).
The level is a label-major, row-major bank exactly like its input.

The ingress tree of the multiscale boundary applies one level per block.
The egress tree first sums child arrays into their parents with
`RectangleBankAccumulationRAM.accumulate` and then applies a level whose
parents are the identity. -/

namespace Multiscale.TreeBundleRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data Rectangular)
noncomputable section

/-- A node: its parent index in the previous level and its column flags. -/
abbrev Descriptor := p w (a w)
/-- Header `(f, R)`: packed column count and number of grade rows. -/
abbrev Input := p (p w w) (p (a Descriptor) (Bank .left))
abbrev Program (s t : Ty) := Code false ChildPort s t

def physical (f R : ℕ) (D : Tape Descriptor.T) (X : Data) : Input.T := ((f, R), D, X)

def parentAt (D : Tape Descriptor.T) (e : ℕ) : ℕ := (D.look e Descriptor.blank).1
def flagsAt (D : Tape Descriptor.T) (e : ℕ) : Tape ℕ := (D.look e Descriptor.blank).2
def dataRow (D : Tape Descriptor.T) (X : Data) (e r : ℕ) : Tape ℂ :=
  (X.look (parentAt D e) (Tape.empty _)).look r (Tape.empty _)

def fst {s x y : Ty} (g : Program s (p x y)) := g.comp (.atom .fst)
def snd {s x y : Ty} (g : Program s (p x y)) := g.comp (.atom .snd)
def len {s t : Ty} (g : Program s (a t)) := g.comp (.atom .len)
def get {s t : Ty} (g : Program s (a t)) (i : Program s w) := (g.fork i).comp (.atom .look)

theorem seq {s t u : Ty} {f : Program s t} {g : Program t u} {h : Handler ChildPort}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (f.run h x).OK y k cap) (hg : (g.run h y).OK z l cap) :
    ((f.comp g).run h x).OK z (k+l+1) cap := (hf.pass hg).pay (Nat.zero_le cap)
theorem array {s t : Ty} {f : Program s w} {g : Program (p s w) t} {h : Handler ChildPort}
    {x : s.T} {ys : ℕ → t.T} {n k cap : ℕ} {W : ℕ → ℕ} (hn : n ≤ cap)
    (hf : (f.run h x).OK n k cap) (hg : ∀ i<n, (g.run h (x,i)).OK (ys i) (W i) cap) :
    ((f.tab g).run h x).OK (Tape.tab n ys) (k+3+4*n+∑ i ∈ range n,W i) cap := by
  have ht := Bill.tab_ok W n cap t.blank hn hg
  have hh := (hf.pass (f:=fun l => Bill.tab l t.blank (fun i => g.run h (x,i)))
    ht).pay (t:=1) (Nat.zero_le cap)
  exact hh.mono (by simp [sum_add_distrib]; omega) le_rfl

/-- The row loop sees `((input, node), row)`. -/
abbrev RowInput := p (p Input w) w
def rowInput : Program RowInput Input := fst (.atom .fst)
def rowNode : Program RowInput w := snd (.atom .fst)
def rowDescriptor : Program RowInput Descriptor := get (fst (snd rowInput)) rowNode
def rowFlags : Program RowInput (a w) := snd rowDescriptor
def rowBits : Program RowInput w :=
  .comp (.fork (fst (fst rowInput)) (len rowFlags)) (.atom (.int .mul))
def rowData : Program RowInput (a (c .left)) :=
  get (get (snd (snd rowInput)) (fst rowDescriptor)) (.atom .snd)
def rowArgs : Program RowInput LinearBundleRAM.Input :=
  .fork (.fork rowFlags rowBits) rowData

/-- The level program. -/
def step : Program Input (Bank .left) :=
  .tab (len (fst (.atom .snd)))
    (.tab (snd (fst (.atom .fst))) (rowArgs.comp LinearBundleRAM.bundle))

/-- The level's output: every node row is the routed bundle of its parent row. -/
def image (h : Handler ChildPort) (f R : ℕ) (D : Tape Descriptor.T) (X : Data) : Data :=
  Tape.tab D.len fun e => Tape.tab R fun r =>
    ChargedRectangleBundlesRAM.routed h (flagsAt D e) f (dataRow D X e r)

/-- Recursive bills of the level, on their actual inputs. -/
def childBills (h : Handler ChildPort) (f R : ℕ) (D : Tape Descriptor.T) (X : Data) : ℕ :=
  ∑ e ∈ range D.len, ∑ r ∈ range R,
    ∑ b ∈ range (LinearBundleRAM.childCount (flagsAt D e) f),
      (AdaptiveAxisPassRAM.children h
        (ChargedRectangleBundlesRAM.childInput (flagsAt D e) f (dataRow D X e r)) b).work

/-- Child validity and peak bound for every emitted recursive call. -/
def ChildOK (h : Handler ChildPort) (f R cap : ℕ) (D : Tape Descriptor.T) (X : Data) : Prop :=
  ∀ e < D.len, ∀ r < R, ∀ b < LinearBundleRAM.childCount (flagsAt D e) f,
    (AdaptiveAxisPassRAM.children h
        (ChargedRectangleBundlesRAM.childInput (flagsAt D e) f (dataRow D X e r)) b).valid ∧
      (AdaptiveAxisPassRAM.children h
        (ChargedRectangleBundlesRAM.childInput (flagsAt D e) f (dataRow D X e r)) b).peak ≤ cap

/-- A universal per-cell constant for the ordinary work of a level. -/
def cellWork : ℕ := 2000

/-- Exact output and an explicit bill: ordinary work linear in the node count,
rows and volume, plus every recursive bill. `F` is the flag tape length (the
axes of one packed column, both halves), `V = 2^(f F)` the row volume. -/
theorem step_ok (h : Handler ChildPort) (f R W V F cap : ℕ) (D : Tape Descriptor.T) (X : Data)
    (hF : 0 < F) (hV : V = 2 ^ (f * F)) (shape : Rectangular W R V X)
    (hD : ∀ e < D.len, parentAt D e < W ∧ (flagsAt D e).len = F)
    (hcap : D.len + R + V + F + 4 ≤ cap)
    (hc : ChildOK h f R cap D X) :
    (step.run h (physical f R D X)).OK (image h f R D X)
      (cellWork * (D.len + 1) * (R + 1) * (V + F + 1) + childBills h f R D X) cap := by
  let u := physical f R D X
  have hfF : f * F ≤ V := hV ▸ (Nat.lt_two_pow_self (n := f * F)).le
  let rb (e r : ℕ) := ∑ b ∈ range (LinearBundleRAM.childCount (flagsAt D e) f),
    (AdaptiveAxisPassRAM.children h
      (ChargedRectangleBundlesRAM.childInput (flagsAt D e) f (dataRow D X e r)) b).work
  have hargs (e : ℕ) (he : e < D.len) (r : ℕ) : (rowArgs.run h ((u,e),r)).OK
      ((flagsAt D e, f * (flagsAt D e).len), dataRow D X e r) 100 cap := by
    have hl : (D.look e (Ty.blank Descriptor)).2.len = F := (hD e he).2
    have hfl : f * (D.look e (Ty.blank Descriptor)).2.len ≤ cap := by rw [hl]; omega
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [rowArgs,rowFlags,rowBits,rowData,rowDescriptor,rowInput,rowNode,fst,snd,len,get,u,
        physical,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass,hl]
    omega
  have hrow (e : ℕ) (he : e < D.len) (r : ℕ) (hr : r < R) :
      ((rowArgs.comp LinearBundleRAM.bundle).run h ((u,e),r)).OK
        (ChargedRectangleBundlesRAM.routed h (flagsAt D e) f (dataRow D X e r))
        (1451 + 1350 * V + rb e r) cap := by
    have hl := (hD e he).2
    have hlen : (dataRow D X e r).len = V := (shape.2 _ (hD e he).1).2 r hr
    have hb := LinearBundleRAM.bundle_ok h (flagsAt D e) f cap (dataRow D X e r) (hl ▸ hF)
      (by rw [hlen, hV, hl]) (by omega) (by omega) (hc e he r hr)
    exact (seq (hargs e he r) hb).mono (by simp only [rb, ChargedRectangleBundlesRAM.childInput, hlen]; omega) le_rfl
  have hnode (e : ℕ) (he : e < D.len) :
      ((Code.tab (snd (fst (.atom .fst))) (rowArgs.comp LinearBundleRAM.bundle)).run h (u,e)).OK
        (Tape.tab R fun r => ChargedRectangleBundlesRAM.routed h (flagsAt D e) f (dataRow D X e r))
        (5 + 3 + 4 * R + ∑ r ∈ range R, (1451 + 1350 * V + rb e r)) cap := by
    have hl : ((snd (fst (.atom .fst)) : Program (p Input w) w).run h (u,e)).OK R 5 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [u,physical,snd,fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    exact array (by omega) hl (hrow e he)
  have hn : ((len (fst (.atom .snd)) : Program Input w).run h u).OK D.len 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [u,physical,len,fst,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass]
    omega
  have ht := array (show D.len ≤ cap by omega) hn hnode
  apply ht.mono _ le_rfl
  have hcb : childBills h f R D X = ∑ e ∈ range D.len, ∑ r ∈ range R, rb e r := rfl
  rw [hcb]
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, cellWork]
  ring_nf
  nlinarith [Nat.zero_le (D.len * R * V), Nat.zero_le (D.len * R), Nat.zero_le (D.len * V),
    Nat.zero_le (R * V), Nat.zero_le (D.len * R * F), Nat.zero_le (D.len * F), Nat.zero_le (R * F)]

theorem image_rectangular (h : Handler ChildPort) (f R V F : ℕ) (D : Tape Descriptor.T) (X : Data)
    (W : ℕ) (hV : V = 2 ^ (f * F)) (shape : Rectangular W R V X)
    (hD : ∀ e < D.len, parentAt D e < W ∧ (flagsAt D e).len = F) :
    Rectangular D.len R V (image h f R D X) := by
  refine ⟨rfl,?_⟩
  intro e he
  simp only [image,Tape.look_tab,if_pos he,Tape.len_tab,true_and]
  intro r hr
  rw [if_pos hr]
  have hlen : (dataRow D X e r).len = V := (shape.2 _ (hD e he).1).2 r hr
  change (ChargedRectangleBundlesRAM.routed h (flagsAt D e) f (dataRow D X e r)).len = V
  unfold ChargedRectangleBundlesRAM.routed
  split <;> simp [hlen]

/-- The kernel of a node row: given correct children at the bundle width,
the node row is the Walsh entry on the flagged axes against the parent row. -/
theorem image_kernel (h : Handler ChildPort) (f R V F : ℕ) (D : Tape Descriptor.T) (X : Data)
    (W : ℕ) (hF : 0 < F) (hV : V = 2 ^ (f * F)) (shape : Rectangular W R V X)
    (hD : ∀ e < D.len, parentAt D e < W ∧ (flagsAt D e).len = F)
    (e r : ℕ) (he : e < D.len) (hr : r < R)
    (price cap : ℕ)
    (hc : RectangleCallbackLedgerRAM.AtWidth h (f * (LinearBundleRAM.axes (flagsAt D e)).card) price cap)
    (y : Binary.Bits (f * F)) :
    (((image h f R D X).look e (Tape.empty _)).look r (Tape.empty _)).look
        ((Binary.bits (f * F)).loc y) 0 =
      ∑ x : Binary.Bits (f * F),
        BundleFiberSemantics.entry (LinearBundleRAM.selected (flagsAt D e)) y x *
          (dataRow D X e r).look ((Binary.bits (f * F)).loc x) 0 := by
  obtain ⟨_, hl⟩ := hD e he
  subst hl
  have hlen : (dataRow D X e r).len = 2 ^ (f * (flagsAt D e).len) :=
    ((shape.2 _ (hD e he).1).2 r hr).trans hV
  simp only [image,Tape.look_tab,if_pos he,if_pos hr]
  by_cases h0 : f * (LinearBundleRAM.axes (flagsAt D e)).card = 0
  · have hpick : ∀ i : Fin (f * (flagsAt D e).len), LinearBundleRAM.selected (flagsAt D e) i.val = false := by
      intro i
      rcases Nat.mul_eq_zero.mp h0 with hf | hc
      · exact absurd i.2 (by simp [hf])
      · rw [Finset.card_eq_zero] at hc
        have hm := Nat.mod_lt i.val hF
        have : (flagsAt D e).look (i.val % (flagsAt D e).len) 0 = 0 := by
          by_contra hne
          have : i.val % (flagsAt D e).len ∈ LinearBundleRAM.axes (flagsAt D e) := by
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hne⟩
          simp [hc] at this
        simp [LinearBundleRAM.selected, this]
    rw [ChargedRectangleBundlesRAM.routed, if_pos h0]
    have hent (x : Binary.Bits (f * (flagsAt D e).len)) :
        BundleFiberSemantics.entry (LinearBundleRAM.selected (flagsAt D e)) y x = if x = y then 1 else 0 := by
      unfold BundleFiberSemantics.entry
      simp only [hpick]
      by_cases hxy : x = y
      · subst hxy; simp [Binary.sign]
      · have hne : ¬ ∀ i, x i = y i := fun hall => hxy (funext hall)
        simp [hxy, hne]
    simp [hent]
  · exact BundleFiberSemantics.routed_kernel h (flagsAt D e) f (dataRow D X e r) hF hlen price cap
      (Nat.pos_of_ne_zero h0) hc y

end
end Multiscale.TreeBundleRAM


