-- Prove2me | Definitions.hex_64.hex_9f.Def_DSubmissionMultiscaleTreeValue
-- name    : DSubmissionMultiscaleTreeValue
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:50:05.764251+00:00
-- url     : https://prove2.me/theorems/649f82d4-8a36-52cd-a55d-1f7a5123b5ee
-- title:
--   D module Submission.Multiscale.TreeValue
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a7.hex_16.Def_DSubmissionMultiscaleTreeBundleRAM
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # Values of the prefix trees

The ingress tree: after `n` levels, a node holds the partial Walsh transform of
its root row along the union of the flagged axes on its ancestor path (the
flags on one path are disjoint). The egress fold: one egress step sums, over
the listed children, each child's partial Walsh transform along its flags. -/

namespace Multiscale.TreeValue
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.BundleFiberSemantics (entry)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open Multiscale.TreeBundleRAM (Descriptor parentAt flagsAt)
noncomputable section

variable (h : Handler ChildPort) (f R : ℕ) (levels : ℕ → Tape Descriptor.T)

def rootOf : ℕ → ℕ → ℕ
  | 0, e => e
  | n+1, e => rootOf n (parentAt (levels n) e)

def picksOf : ℕ → ℕ → ℕ → Bool
  | 0, _ => fun _ => false
  | n+1, e => TreeKernel.union (LinearBundleRAM.selected (flagsAt (levels n) e))
      (picksOf n (parentAt (levels n) e))

def chain (X0 : Data) : ℕ → Data
  | 0 => X0
  | n+1 => TreeBundleRAM.image h f R (levels n) (chain X0 n)

theorem chain_rectangular (X0 : Data) (V F : ℕ) (W : ℕ → ℕ) (hV : V = 2 ^ (f * F))
    (h0 : Rectangular (W 0) R V X0) (hlen : ∀ n, (levels n).len = W (n+1))
    (hD : ∀ n, ∀ e < W (n+1), parentAt (levels n) e < W n ∧ (flagsAt (levels n) e).len = F)
    (n : ℕ) : Rectangular (W n) R V (chain h f R levels X0 n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [← hlen n]
    exact TreeBundleRAM.image_rectangular h f R V F (levels n) _ (W n) hV ih
      (fun e he => hD n e (by rw [← hlen n]; exact he))

theorem ingress_value (X0 : Data) (V F : ℕ) (W : ℕ → ℕ) (hF : 0 < F) (hV : V = 2 ^ (f * F))
    (h0 : Rectangular (W 0) R V X0) (hlen : ∀ n, (levels n).len = W (n+1))
    (hD : ∀ n, ∀ e < W (n+1), parentAt (levels n) e < W n ∧ (flagsAt (levels n) e).len = F)
    (hdis : ∀ n, ∀ e < W (n+1), ∀ i, LinearBundleRAM.selected (flagsAt (levels n) e) i = true →
      picksOf levels n (parentAt (levels n) e) i = false)
    (price : ℕ → ℕ → ℕ) (cap : ℕ)
    (hc : ∀ n, ∀ e < W (n+1), RectangleCallbackLedgerRAM.AtWidth h
      (f * (LinearBundleRAM.axes (flagsAt (levels n) e)).card) (price n e) cap)
    (n e r : ℕ) (he : e < W n) (hr : r < R) (y : Bits (f * F)) :
    Rectangular (W n) R V (chain h f R levels X0 n) ∧
    cell (chain h f R levels X0 n) e r ((bits (f * F)).loc y) =
      ∑ x : Bits (f * F), entry (picksOf levels n e) y x *
        cell X0 (rootOf levels n e) r ((bits (f * F)).loc x) := by
  refine ⟨chain_rectangular h f R levels X0 V F W hV h0 hlen hD n, ?_⟩
  induction n generalizing e y with
  | zero =>
    classical
    have hent (x : Bits (f * F)) : entry (picksOf levels 0 e) y x = if x = y then 1 else 0 := by
      unfold entry
      by_cases hxy : x = y
      · subst hxy; simp [picksOf, sign]
      · have hne : ¬ ∀ i, x i = y i := fun hall => hxy (funext hall)
        simp [picksOf, hxy, hne]
    simp [hent, chain, rootOf]
  | succ n ih =>
    have hshape := chain_rectangular h f R levels X0 V F W hV h0 hlen hD n
    have he' : e < (levels n).len := by rw [hlen n]; exact he
    have hD' : ∀ e < (levels n).len, parentAt (levels n) e < W n ∧ (flagsAt (levels n) e).len = F :=
      fun e he => hD n e (by rw [← hlen n]; exact he)
    have hk := TreeBundleRAM.image_kernel h f R V F (levels n) (chain h f R levels X0 n) (W n) hF hV
      hshape hD' e r he' hr (price n e) cap (hc n e he) y
    change cell (TreeBundleRAM.image h f R (levels n) (chain h f R levels X0 n)) e r _ = _
    unfold cell
    rw [hk]
    have hp := (hD n e he).1
    have hrow (x : Bits (f * F)) : (TreeBundleRAM.dataRow (levels n) (chain h f R levels X0 n) e r).look
        ((bits (f * F)).loc x) 0 = cell (chain h f R levels X0 n) (parentAt (levels n) e) r ((bits (f * F)).loc x) := rfl
    simp_rw [hrow, ih (parentAt (levels n) e) hp]
    rw [TreeKernel.apply_comp _ _ (hdis n e he)]
    rfl

/-- One egress step: the level transform of the children, folded into their parents
through a directory with references `(0, child)`. -/
def foldStep (D : Tape Descriptor.T) (Dir : RectangleBankAccumulationRAM.Lists) (V : ℕ) (X : Data) : Data :=
  RectangleBankAccumulationRAM.output R V Dir (Tape.tab 1 fun _ => TreeBundleRAM.image h f R D X)
    (Tape.tab 0 fun _ => Tape.tab 0 fun _ => Tape.tab 0 fun _ => (0 : ℂ))

theorem fold_value (D : Tape Descriptor.T) (Dir : RectangleBankAccumulationRAM.Lists) (X : Data)
    (W V F : ℕ) (hF : 0 < F) (hV : V = 2 ^ (f * F)) (shape : Rectangular W R V X)
    (hD : ∀ e < D.len, parentAt D e < W ∧ (flagsAt D e).len = F)
    (hdir : ∀ e < Dir.len, ∀ j < (Dir.look e (Tape.empty _)).len,
      ((Dir.look e (Tape.empty _)).look j (0,0)).1 = 0 ∧ ((Dir.look e (Tape.empty _)).look j (0,0)).2 < D.len)
    (price : ℕ → ℕ) (cap : ℕ)
    (hc : ∀ e < D.len, RectangleCallbackLedgerRAM.AtWidth h
      (f * (LinearBundleRAM.axes (flagsAt D e)).card) (price e) cap)
    (e r : ℕ) (he : e < Dir.len) (hr : r < R) (y : Bits (f * F)) :
    Rectangular Dir.len R V (foldStep h f R D Dir V X) ∧
    cell (foldStep h f R D Dir V X) e r ((bits (f * F)).loc y) =
      ∑ j ∈ range (Dir.look e (Tape.empty _)).len,
        let c := ((Dir.look e (Tape.empty _)).look j (0,0)).2
        ∑ x : Bits (f * F), entry (LinearBundleRAM.selected (flagsAt D c)) y x *
          cell X (parentAt D c) r ((bits (f * F)).loc x) := by
  have hx : (bits (f * F)).loc y < V := hV ▸ (bits (f * F)).bd y
  refine ⟨⟨Tape.len_tab _ _, ?_⟩, ?_⟩
  · intro i hi
    simp only [foldStep, RectangleBankAccumulationRAM.output, Tape.look_tab, if_pos hi,
      Tape.len_tab, true_and]
    intro j hj
    rw [if_pos hj, Tape.len_tab]
  · simp only [cell, foldStep, RectangleBankAccumulationRAM.output, Tape.look_tab, if_pos he,
      if_pos hr, if_pos hx]
    unfold RectangleBankAccumulationRAM.sumTo RectangleBankAccumulationRAM.entries
    have h0 : cell (Tape.tab 0 fun _ => Tape.tab 0 fun _ => Tape.tab 0 fun _ => (0 : ℂ)) e r
        ((bits (f * F)).loc y) = 0 := by
      simp [cell, Tape.look, Tape.empty]
    rw [h0, zero_add]
    apply sum_congr rfl
    intro j hj
    obtain ⟨h1, h2⟩ := hdir e he j (mem_range.mp hj)
    simp only
    rw [h1]
    simp only [cell, Tape.look_tab, Nat.lt_one_iff, ite_true]
    exact TreeBundleRAM.image_kernel h f R V F D X W hF hV shape hD _ r h2 hr (price _) cap
      (hc _ h2) y

end
end Multiscale.TreeValue

namespace Multiscale.TreeValue
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.BundleFiberSemantics (entry)
open AdaptiveDFT.RectangleBankAccumulationRAM (cell)
open Multiscale.TreeBundleRAM (Descriptor parentAt flagsAt)
noncomputable section

variable (h : Handler ChildPort) (f R V : ℕ) (Ds : ℕ → Tape Descriptor.T)
  (Dirs : ℕ → RectangleBankAccumulationRAM.Lists)

/-- The egress chain: one fold per step. -/
def egressChain (X0 : Data) : ℕ → Data
  | 0 => X0
  | n+1 => foldStep h f R (Ds n) (Dirs n) V (egressChain X0 n)

/-- Leaf paths below a node after `n` steps: the leaf index and the accumulated picks. -/
def paths : ℕ → ℕ → List (ℕ × (ℕ → Bool))
  | 0, e => [(e, fun _ => false)]
  | n+1, e => ((List.range (Dirs n |>.look e (Tape.empty _)).len).flatMap fun j =>
      let c := ((Dirs n).look e (Tape.empty _)).look j (0,0)
      (paths n c.2).map fun lp =>
        (lp.1, TreeKernel.union (LinearBundleRAM.selected (flagsAt (Ds n) c.2)) lp.2))

/-- A fold step has the directory's rectangular shape. -/
theorem foldStep_rectangular (D : Tape Descriptor.T) (Dir : RectangleBankAccumulationRAM.Lists)
    (X : Data) : Rectangular Dir.len R V (foldStep h f R D Dir V X) := by
  refine ⟨Tape.len_tab _ _, ?_⟩
  intro i hi
  simp only [foldStep, RectangleBankAccumulationRAM.output, Tape.look_tab, if_pos hi,
    Tape.len_tab, true_and]
  intro j hj
  rw [if_pos hj, Tape.len_tab]

theorem egressChain_rectangular (X0 : Data) (W : ℕ → ℕ) (h0 : Rectangular (W 0) R V X0)
    (hlen : ∀ n, (Dirs n).len = W (n+1)) (n : ℕ) :
    Rectangular (W n) R V (egressChain h f R V Ds Dirs X0 n) := by
  cases n with
  | zero => exact h0
  | succ n => rw [← hlen n]; exact foldStep_rectangular h f R V _ _ _

omit h f R V Ds Dirs in
theorem sum_range_flatMap {α : Type*} (k : ℕ) (g : ℕ → List α) (F : α → ℂ) :
    (((List.range k).flatMap g).map F).sum = ∑ j ∈ range k, ((g j).map F).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

omit h f R V Ds Dirs in
theorem sum_mul_listSum {α : Type*} {k : ℕ} (a : Bits k → ℂ) (L : List α) (g : Bits k → α → ℂ) :
    ∑ x : Bits k, a x * (L.map (g x)).sum = (L.map fun l => ∑ x : Bits k, a x * g x l).sum := by
  induction L with
  | nil => simp
  | cons l L ih => simp [mul_add, sum_add_distrib, ih]

/-- The egress root value: the sum over leaf paths of the partial Walsh along the
path picks. Each step has identity parents. -/
theorem egress_value (X0 : Data) (F : ℕ) (W : ℕ → ℕ) (hF : 0 < F) (hV : V = 2 ^ (f * F))
    (h0 : Rectangular (W 0) R V X0)
    (hlen : ∀ n, (Dirs n).len = W (n+1))
    (hD : ∀ n, (Ds n).len = W n ∧ ∀ e < W n, parentAt (Ds n) e = e ∧ (flagsAt (Ds n) e).len = F)
    (hdir : ∀ n, ∀ e < W (n+1), ∀ j < ((Dirs n).look e (Tape.empty _)).len,
      (((Dirs n).look e (Tape.empty _)).look j (0,0)).1 = 0 ∧
      (((Dirs n).look e (Tape.empty _)).look j (0,0)).2 < W n)
    (hdis : ∀ n, ∀ e < W (n+1), ∀ j < ((Dirs n).look e (Tape.empty _)).len,
      let c := (((Dirs n).look e (Tape.empty _)).look j (0,0)).2
      ∀ lp ∈ paths Ds Dirs n c, ∀ i, LinearBundleRAM.selected (flagsAt (Ds n) c) i = true → lp.2 i = false)
    (price : ℕ → ℕ → ℕ) (cap : ℕ)
    (hc : ∀ n, ∀ e < W n, RectangleCallbackLedgerRAM.AtWidth h
      (f * (LinearBundleRAM.axes (flagsAt (Ds n) e)).card) (price n e) cap)
    (n e r : ℕ) (he : e < W n) (hr : r < R) (y : Bits (f * F)) :
    Rectangular (W n) R V (egressChain h f R V Ds Dirs X0 n) ∧
    cell (egressChain h f R V Ds Dirs X0 n) e r ((bits (f * F)).loc y) =
      ((paths Ds Dirs n e).map fun lp => ∑ x : Bits (f * F), entry lp.2 y x *
        cell X0 lp.1 r ((bits (f * F)).loc x)).sum := by
  refine ⟨egressChain_rectangular h f R V Ds Dirs X0 W h0 hlen n, ?_⟩
  induction n generalizing e y with
  | zero =>
    classical
    have hent (x : Bits (f * F)) : entry (fun _ => false) y x = if x = y then 1 else 0 := by
      unfold entry
      by_cases hxy : x = y
      · subst hxy; simp [sign]
      · have hne : ¬ ∀ i, x i = y i := fun hall => hxy (funext hall)
        simp [hxy, hne]
    simp [hent, egressChain, paths]
  | succ n ih =>
    have hshape := egressChain_rectangular h f R V Ds Dirs X0 W h0 hlen n
    have he' : e < (Dirs n).len := by rw [hlen n]; exact he
    have hD' : ∀ e < (Ds n).len, parentAt (Ds n) e < W n ∧ (flagsAt (Ds n) e).len = F := by
      intro e he
      rw [(hD n).1] at he
      exact ⟨by rw [((hD n).2 e he).1]; exact he, ((hD n).2 e he).2⟩
    have hdir' : ∀ e < (Dirs n).len, ∀ j < ((Dirs n).look e (Tape.empty _)).len,
        (((Dirs n).look e (Tape.empty _)).look j (0,0)).1 = 0 ∧
        (((Dirs n).look e (Tape.empty _)).look j (0,0)).2 < (Ds n).len := by
      intro e he j hj
      rw [hlen n] at he
      rw [(hD n).1]
      exact hdir n e he j hj
    have hc' : ∀ e < (Ds n).len, RectangleCallbackLedgerRAM.AtWidth h
        (f * (LinearBundleRAM.axes (flagsAt (Ds n) e)).card) (price n e) cap := by
      intro e he
      rw [(hD n).1] at he
      exact hc n e he
    have hf := (fold_value h f R (Ds n) (Dirs n) (egressChain h f R V Ds Dirs X0 n) (W n) V F hF hV
      hshape hD' hdir' (price n) cap hc' e r he' hr y).2
    change cell (foldStep h f R (Ds n) (Dirs n) V (egressChain h f R V Ds Dirs X0 n)) e r _ = _
    rw [hf]
    simp only [paths]
    rw [sum_range_flatMap]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hcW := (hdir n e he j hj').2
    rw [((hD n).2 _ hcW).1]
    simp_rw [ih _ hcW]
    rw [sum_mul_listSum, List.map_map]
    apply congrArg
    apply List.map_congr_left
    intro lp hlp
    exact TreeKernel.apply_comp _ _ (fun i hi => hdis n e he j hj' lp hlp i hi) _ y

end
end Multiscale.TreeValue


