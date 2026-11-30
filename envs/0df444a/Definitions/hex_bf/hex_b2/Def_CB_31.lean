-- Prove2me | Definitions.hex_bf.hex_b2.Def_CB_31
-- name    : CB_31
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:04:44.562584+00:00
-- url     : https://prove2.me/theorems/bfb20a41-ab38-5b2d-9fad-86a40a7d6f2d
-- title:
--   Coordinating Boundaries library, part 31
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.MRG.Alg`, `Solutions.MRG.PTDefs`, `Solutions.MRG.PT`, `Solutions.MRG.Elem`, `Solutions.MRG.Merge` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_30`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_95.hex_82.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_EraseDupsBy
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Mathlib
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_d9.hex_b3.Def_CB_30

section
namespace CoordBoundaries.Throughput.MRG
open Alg
def tL (L : LInst) : ℕ := (L.2.map fun x => x.2.2).foldr max 0
def elemL (T : ℕ) (pts : List ℕ) : List ℕ :=
  (((pts.map (· % T)) ++ [T]).dedup).mergeSort (fun a b => decide (a ≤ b))
def okL (E : List ℕ) (T : ℕ) : Bool :=
  decide (E.getD 0 0 = 0) && decide (E.getD (E.length - 1) 0 = T) &&
    (List.range (E.length - 1)).all fun a => decide (E.getD a 0 < E.getD (a + 1) 0)
def candsLK (corPtsL : ℕ × LInst → List ℕ) (K0 : ℕ → ℕ) (x : ℕ × ℕ × ℕ × LInst) :
    List ((List ℕ × List ℕ) × ℕ) :=
  let q := x.1
  let Δ := x.2.1
  let fuel := x.2.2.1
  let L := x.2.2.2
  let k := 16 * L.1 * q
  let K₀ := L.1 * K0 k + k ^ 3
  let Γ := 2 * K₀ * q ^ 7
  let E := elemL (tL L) (corPtsL (k, L))
  if 16 * L.1 * q ≤ fuel ∧ okL E (tL L) = true then
    (List.range (min q fuel)).map fun l =>
      (((List.range (lvLen (E.length - 1) (lvG Δ Γ l) + 1)).map
          (fun c => E.getD (min (c * lvG Δ Γ l) (E.length - 1)) 0),
        (List.range (lvLen (E.length - 1) (lvG Δ Γ l))).map (fun c => c / Γ)),
       2 * Δ * Γ ^ l * K₀)
  else []
end CoordBoundaries.Throughput.MRG
end
section
namespace CoordBoundaries.Throughput.MRG
open Alg
def tP (L : LInst) : ℕ :=
  ((L.2.map fun x => x.2.2).filter (fun d => (L.2.map fun x => x.2.2).all (fun e => decide (e ≤ d)))).headD 0
def sortP (A : List ℕ) : List ℕ :=
  (List.range (A.eraseDupsBy (fun a b => decide (a = b))).length).map fun i =>
    ((A.eraseDupsBy (fun a b => decide (a = b))).find? (fun y =>
      decide ((A.eraseDupsBy (fun a b => decide (a = b))).countP (fun z => decide (z < y)) = i))).getD 0
def levP (E : List ℕ) (Γ K₀ Δ l : ℕ) : (List ℕ × List ℕ) × ℕ :=
  ((((List.range (E.length + 1)).filter
        (fun c => decide (c ≤ lvLen (E.length - 1) (lvG Δ Γ l)))).map
        (fun c => E.getD (min (c * lvG Δ Γ l) (E.length - 1)) 0),
    ((List.range (E.length + 1)).filter
        (fun c => decide (c < lvLen (E.length - 1) (lvG Δ Γ l)))).map (fun c => c / Γ)),
   2 * Δ * Γ ^ l * K₀)
def candsP (corPtsL : ℕ × LInst → List ℕ) (x : ℕ × ℕ × ℕ × LInst) : List ((List ℕ × List ℕ) × ℕ) :=
  let q := x.1
  let Δ := x.2.1
  let fuel := x.2.2.1
  let L := x.2.2.2
  let k := min fuel (16 * L.1 * q)
  let K₀ := L.1 * (4 * k ^ (k ^ 2 + 3)) + k ^ 3
  let Γ := 2 * K₀ * q ^ 7
  let E := sortP ((corPtsL (k, L)).map (· % tP L) ++ [tP L])
  if (decide (16 * L.1 * q ≤ fuel) && okL E (tP L)) = true then
    ((List.range fuel).filter (fun l => decide (l < q))).map (levP E Γ K₀ Δ)
  else []
end CoordBoundaries.Throughput.MRG
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.MRG
open Alg
theorem tP_pt : ComputableTidilyInPolyTime tP encL encNat := by
  unfold tP
  fun_prop
theorem dedup_pt : ComputableTidilyInPolyTime (fun A : List ℕ => A.eraseDupsBy (fun a b => decide (a = b)))
    (encList encNat) (encList encNat) := by
  apply ComputableInPolyTime.tidy
  exact ComputableInPolyTime.eraseDupsByWithInput ComputableInPolyTime.id' (by fun_prop)
theorem selR_pt : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ =>
      (p.1.find? (fun y => decide (p.1.countP (fun z => decide (z < y)) = p.2))).getD 0)
    (encPair (encList encNat) encUnary) encNat := by
  fun_prop
theorem sortP_pt : ComputableTidilyInPolyTime sortP (encList encNat) (encList encNat) := by
  have h := (ComputableTidilyInPolyTime.mapWithInput (list := fun D : List ℕ => List.range D.length)
    (f := fun D i => (D.find? (fun y => decide (D.countP (fun z => decide (z < y)) = i))).getD 0)
    (by fun_prop) selR_pt).comp dedup_pt
  exact h
abbrev encET : (List ℕ × ℕ) ↪ List Bool := encPair (encList encNat) encNat
theorem okL_pt : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => okL p.1 p.2) encET encBool := by
  unfold okL
  have hE : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.1) encET (encList encNat) := by fun_prop
  have hT : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.2) encET encNat := by fun_prop
  have hz : ComputableTidilyInPolyTime (fun _ : List ℕ × ℕ => (0 : ℕ)) encET encUnary :=
    ComputableTidilyInPolyTime.const 0
  have hzb : ComputableTidilyInPolyTime (fun _ : List ℕ × ℕ => (0 : ℕ)) encET encNat :=
    ComputableTidilyInPolyTime.const 0
  have g0 : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.1.getD 0 0) encET encNat :=
    (ComputableTidilyInPolyTime.listGetD (encA := encNat) 0).comp (hE.prod hz)
  have hone : ComputableTidilyInPolyTime (fun _ : List ℕ × ℕ => (1 : ℕ)) encET encUnary :=
    ComputableTidilyInPolyTime.const 1
  have hlen : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.1.length) encET encUnary :=
    (ComputableTidilyInPolyTime.length_list encNat).comp hE
  have hl1 : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.1.length - 1) encET encUnary :=
    ComputableTidilyInPolyTime.unary_sub.comp (hlen.prod hone)
  have g1 : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.1.length - 1) 0) encET encNat :=
    (ComputableTidilyInPolyTime.listGetD (encA := encNat) 0).comp (hE.prod hl1)
  have hr : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => List.range (p.1.length - 1)) encET
      (encList encUnary) := ComputableTidilyInPolyTime.range.comp hl1
  have ht : ComputableTidilyInPolyTime (fun p : (List ℕ × ℕ) × ℕ => decide (p.1.1.getD p.2 0 < p.1.1.getD (p.2 + 1) 0))
      (encPair encET encUnary) encBool := by
    have hE' : ComputableTidilyInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) (encPair encET encUnary)
      (encList encNat) := by fun_prop
    have ha : ComputableTidilyInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) (encPair encET encUnary)
      encUnary := by fun_prop
    have ha1 : ComputableTidilyInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2 + 1) (encPair encET encUnary)
      encUnary := ComputableTidilyInPolyTime.unary_add.comp (ha.prod (ComputableTidilyInPolyTime.const 1))
    exact ComputableTidilyInPolyTime.binary_lt'
      ((ComputableTidilyInPolyTime.listGetD (encA := encNat) 0).comp (hE'.prod ha))
      ((ComputableTidilyInPolyTime.listGetD (encA := encNat) 0).comp (hE'.prod ha1))
  have hall := ComputableTidilyInPolyTime.allWithInput (test := fun p a => decide (p.1.getD a 0 < p.1.getD (a + 1) 0)) hr ht
  exact ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.bool_and'
    (ComputableTidilyInPolyTime.decide_eq' g0 hzb) (ComputableTidilyInPolyTime.decide_eq' g1 hT)) hall
abbrev encLev : (List ℕ × ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair (encList encNat) (encPair encNat (encPair encNat (encPair encNat encUnary)))
theorem max_one_eq (a : ℕ) : max a 1 = if a ≤ 1 then 1 else a := by
  rw [max_def]
theorem lvG_pt : ComputableTidilyInPolyTime (fun c : List ℕ × ℕ × ℕ × ℕ × ℕ => lvG c.2.2.2.1 c.2.1 c.2.2.2.2)
    encLev encNat := by
  unfold lvG
  simp only [max_one_eq]
  have ha : ComputableTidilyInPolyTime (fun c : List ℕ × ℕ × ℕ × ℕ × ℕ => 2 * c.2.2.2.1 * c.2.1 ^ c.2.2.2.2)
      encLev encNat := by
    have h2 : ComputableTidilyInPolyTime (fun _ : List ℕ × ℕ × ℕ × ℕ × ℕ => (2 : ℕ)) encLev encNat :=
      ComputableTidilyInPolyTime.const 2
    fun_prop
  have h1 : ComputableTidilyInPolyTime (fun _ : List ℕ × ℕ × ℕ × ℕ × ℕ => (1 : ℕ)) encLev encNat :=
    ComputableTidilyInPolyTime.const 1
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' ha h1) h1 ha
abbrev LevIn := List ℕ × ℕ × ℕ × ℕ × ℕ
def gL (c : LevIn) : ℕ := lvG c.2.2.2.1 c.2.1 c.2.2.2.2
def rL (c : LevIn) : ℕ := c.1.length - 1
def lenL (c : LevIn) : ℕ := lvLen (rL c) (gL c)
theorem rL_pt : ComputableTidilyInPolyTime rL encLev encNat := by
  unfold rL
  have hE : ComputableTidilyInPolyTime (fun c : LevIn => c.1) encLev (encList encNat) := by fun_prop
  have hlen : ComputableTidilyInPolyTime (fun c : LevIn => c.1.length) encLev encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp ((ComputableTidilyInPolyTime.length_list encNat).comp hE)
  exact ComputableTidilyInPolyTime.binary_sub' hlen (ComputableTidilyInPolyTime.const 1)
theorem lenL_pt : ComputableTidilyInPolyTime lenL encLev encNat := by
  unfold lenL lvLen
  have hg : ComputableTidilyInPolyTime gL encLev encNat := lvG_pt
  have hr := rL_pt
  exact ComputableTidilyInPolyTime.binary_div' (ComputableTidilyInPolyTime.binary_sub'
    (ComputableTidilyInPolyTime.binary_add' hr hg) (ComputableTidilyInPolyTime.const 1)) hg
abbrev encLD : (LevIn × ℕ) ↪ List Bool := encPair encLev encUnary
theorem min_eq_ite (a b : ℕ) : min a b = if a ≤ b then a else b := min_def a b
theorem bpEntry_pt : ComputableTidilyInPolyTime
    (fun p : LevIn × ℕ => p.1.1.getD (min (p.2 * gL p.1) (rL p.1)) 0) encLD encNat := by
  have hE : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => p.1.1) encLD (encList encNat) := by fun_prop
  have hd : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => p.2) encLD encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp (by fun_prop)
  have hg : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => gL p.1) encLD encNat :=
    lvG_pt.comp (by fun_prop)
  have hr : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => rL p.1) encLD encNat :=
    rL_pt.comp (by fun_prop)
  have hm : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => p.2 * gL p.1) encLD encNat :=
    ComputableTidilyInPolyTime.binary_mul' hd hg
  have hmin : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => min (p.2 * gL p.1) (rL p.1)) encLD encNat := by
    simp only [min_eq_ite]
    exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' hm hr) hm hr
  exact ComputableTidilyInPolyTime.listGetD_binary 0 hE hmin
theorem levP_pt : ComputableTidilyInPolyTime (fun c : LevIn => levP c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
    encLev (encPair (encPair (encList encNat) (encList encNat)) encNat) := by
  have heq : (fun c : LevIn => levP c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2) = fun c =>
      ((((List.range (c.1.length + 1)).filter (fun d => decide (d ≤ lenL c))).map
          (fun d => c.1.getD (min (d * gL c) (rL c)) 0),
        ((List.range (c.1.length + 1)).filter (fun d => decide (d < lenL c))).map (fun d => d / c.2.1)),
       2 * c.2.2.2.1 * c.2.1 ^ c.2.2.2.2 * c.2.2.1) := rfl
  rw [heq]
  have hE : ComputableTidilyInPolyTime (fun c : LevIn => c.1) encLev (encList encNat) := by fun_prop
  have hN : ComputableTidilyInPolyTime (fun c : LevIn => List.range (c.1.length + 1)) encLev (encList encUnary) :=
    ComputableTidilyInPolyTime.range.comp (ComputableTidilyInPolyTime.unary_add.comp
      (((ComputableTidilyInPolyTime.length_list encNat).comp hE).prod (ComputableTidilyInPolyTime.const 1)))
  have hlenD : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => lenL p.1) encLD encNat :=
    lenL_pt.comp (by fun_prop)
  have hd : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => p.2) encLD encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp (by fun_prop)
  have hf1 := ComputableTidilyInPolyTime.filterWithInput (test := fun c d => decide (d ≤ lenL c)) hN
    (ComputableTidilyInPolyTime.binary_le' hd hlenD)
  have hf2 := ComputableTidilyInPolyTime.filterWithInput (test := fun c d => decide (d < lenL c)) hN
    (ComputableTidilyInPolyTime.binary_lt' hd hlenD)
  have hm1 := ComputableTidilyInPolyTime.mapWithInput (f := fun c d => c.1.getD (min (d * gL c) (rL c)) 0)
    hf1 bpEntry_pt
  have hΓ : ComputableTidilyInPolyTime (fun p : LevIn × ℕ => p.1.2.1) encLD encNat := by fun_prop
  have hm2 := ComputableTidilyInPolyTime.mapWithInput (f := fun c d => d / c.2.1) hf2
    (ComputableTidilyInPolyTime.binary_div' hd hΓ)
  have hK : ComputableTidilyInPolyTime (fun c : LevIn => 2 * c.2.2.2.1 * c.2.1 ^ c.2.2.2.2 * c.2.2.1)
      encLev encNat := by
    have h2 : ComputableTidilyInPolyTime (fun _ : LevIn => (2 : ℕ)) encLev encNat :=
      ComputableTidilyInPolyTime.const 2
    fun_prop
  exact (hm1.prod hm2).prod hK
abbrev XIn := ℕ × ℕ × ℕ × LInst
abbrev encXIn : XIn ↪ List Bool := encPair encNat (encPair encNat (encPair encUnary encL))
def kX (x : XIn) : ℕ := min x.2.2.1 (16 * x.2.2.2.1 * x.1)
def K0X (x : XIn) : ℕ := x.2.2.2.1 * (4 * kX x ^ (kX x ^ 2 + 3)) + kX x ^ 3
def GX (x : XIn) : ℕ := 2 * K0X x * x.1 ^ 7
def EX (corPtsL : ℕ × LInst → List ℕ) (x : XIn) : List ℕ :=
  sortP ((corPtsL (kX x, x.2.2.2)).map (· % tP x.2.2.2) ++ [tP x.2.2.2])
theorem kX_pt : ComputableTidilyInPolyTime kX encXIn encUnary := by
  unfold kX
  have h16 : ComputableInPolyTime (fun _ : XIn => (16 : ℕ)) encXIn encNat := ComputableInPolyTime.const 16
  have hb : ComputableInPolyTime (fun x : XIn => 16 * x.2.2.2.1 * x.1) encXIn encNat := by fun_prop
  have hf : ComputableInPolyTime (fun x : XIn => x.2.2.1) encXIn encUnary := by fun_prop
  exact (ComputableInPolyTime.binary_min_unary' hf hb).tidy
theorem kXb_pt : ComputableTidilyInPolyTime kX encXIn encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp (kX_pt)
theorem K0X_pt : ComputableTidilyInPolyTime K0X encXIn encNat := by
  unfold K0X
  have hk := kXb_pt
  have hku := kX_pt
  have he : ComputableTidilyInPolyTime (fun x : XIn => kX x ^ 2 + 3) encXIn encUnary :=
    ComputableTidilyInPolyTime.unary_add.comp ((ComputableTidilyInPolyTime.unary_pow 2).comp hku
      |>.prod (ComputableTidilyInPolyTime.const 3))
  have h4 : ComputableTidilyInPolyTime (fun _ : XIn => (4 : ℕ)) encXIn encNat := ComputableTidilyInPolyTime.const 4
  have h3 : ComputableTidilyInPolyTime (fun _ : XIn => (3 : ℕ)) encXIn encUnary := ComputableTidilyInPolyTime.const 3
  have hp1 : ComputableTidilyInPolyTime (fun x : XIn => kX x ^ (kX x ^ 2 + 3)) encXIn encNat :=
    ComputableTidilyInPolyTime.binary_pow' hk he
  have hp2 : ComputableTidilyInPolyTime (fun x : XIn => kX x ^ 3) encXIn encNat :=
    ComputableTidilyInPolyTime.binary_pow' hk h3
  have hm : ComputableTidilyInPolyTime (fun x : XIn => x.2.2.2.1) encXIn encNat := by fun_prop
  exact ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.binary_mul' hm
    (ComputableTidilyInPolyTime.binary_mul' h4 hp1)) hp2
theorem GX_pt : ComputableTidilyInPolyTime GX encXIn encNat := by
  unfold GX
  have h := K0X_pt
  have h2 : ComputableTidilyInPolyTime (fun _ : XIn => (2 : ℕ)) encXIn encNat := ComputableTidilyInPolyTime.const 2
  have h7 : ComputableTidilyInPolyTime (fun _ : XIn => (7 : ℕ)) encXIn encUnary := ComputableTidilyInPolyTime.const 7
  have hq : ComputableTidilyInPolyTime (fun x : XIn => x.1) encXIn encNat := by fun_prop
  exact ComputableTidilyInPolyTime.binary_mul' (ComputableTidilyInPolyTime.binary_mul' h2 h)
    (ComputableTidilyInPolyTime.binary_pow' hq h7)
theorem EX_pt (corPtsL : ℕ × LInst → List ℕ)
    (hcor : ComputableTidilyInPolyTime corPtsL (encPair encNat encL) (encList encNat)) :
    ComputableTidilyInPolyTime (EX corPtsL) encXIn (encList encNat) := by
  unfold EX
  have hL : ComputableTidilyInPolyTime (fun x : XIn => x.2.2.2) encXIn encL := by fun_prop
  have hT : ComputableTidilyInPolyTime (fun x : XIn => tP x.2.2.2) encXIn encNat := tP_pt.comp hL
  have hc : ComputableTidilyInPolyTime (fun x : XIn => corPtsL (kX x, x.2.2.2)) encXIn (encList encNat) :=
    hcor.comp (kXb_pt.prod hL)
  have hT2 : ComputableTidilyInPolyTime (fun p : XIn × ℕ => tP p.1.2.2.2) (encPair encXIn encNat) encNat :=
    hT.comp (by fun_prop)
  have hy : ComputableTidilyInPolyTime (fun p : XIn × ℕ => p.2) (encPair encXIn encNat) encNat := by fun_prop
  have hmap := ComputableTidilyInPolyTime.mapWithInput (f := fun x y => y % tP x.2.2.2) hc
    (ComputableTidilyInPolyTime.binary_mod' hy hT2)
  have hsing : ComputableTidilyInPolyTime (fun x : XIn => [tP x.2.2.2]) encXIn (encList encNat) :=
    ComputableTidilyInPolyTime.cons' hT (ComputableTidilyInPolyTime.const [])
  exact sortP_pt.comp (ComputableTidilyInPolyTime.listAppend' hmap hsing)
theorem candsP_pt (corPtsL : ℕ × LInst → List ℕ)
    (hcor : ComputableTidilyInPolyTime corPtsL (encPair encNat encL) (encList encNat)) :
    ComputableTidilyInPolyTime (candsP corPtsL) encXIn
      (encList (encPair (encPair (encList encNat) (encList encNat)) encNat)) := by
  have heq : candsP corPtsL = fun x : XIn =>
      if (decide (16 * x.2.2.2.1 * x.1 ≤ x.2.2.1) && okL (EX corPtsL x) (tP x.2.2.2)) = true then
        ((List.range x.2.2.1).filter (fun l => decide (l < x.1))).map
          (fun l => levP (EX corPtsL x) (GX x) (K0X x) x.2.1 l)
      else [] := rfl
  rw [heq]
  have hE := EX_pt corPtsL hcor
  have hL : ComputableTidilyInPolyTime (fun x : XIn => x.2.2.2) encXIn encL := by fun_prop
  have hT : ComputableTidilyInPolyTime (fun x : XIn => tP x.2.2.2) encXIn encNat := tP_pt.comp hL
  have h16 : ComputableTidilyInPolyTime (fun _ : XIn => (16 : ℕ)) encXIn encNat := ComputableTidilyInPolyTime.const 16
  have hb : ComputableTidilyInPolyTime (fun x : XIn => 16 * x.2.2.2.1 * x.1) encXIn encNat := by fun_prop
  have hfb : ComputableTidilyInPolyTime (fun x : XIn => x.2.2.1) encXIn encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp (by fun_prop)
  have hguard : ComputableTidilyInPolyTime
      (fun x : XIn => decide (16 * x.2.2.2.1 * x.1 ≤ x.2.2.1) && okL (EX corPtsL x) (tP x.2.2.2)) encXIn encBool :=
    ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_le' hb hfb) (okL_pt.comp (hE.prod hT))
  have hr : ComputableTidilyInPolyTime (fun x : XIn => List.range x.2.2.1) encXIn (encList encUnary) :=
    ComputableTidilyInPolyTime.range.comp (by fun_prop)
  have hl : ComputableTidilyInPolyTime (fun p : XIn × ℕ => p.2) (encPair encXIn encUnary) encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp (by fun_prop)
  have hq : ComputableTidilyInPolyTime (fun p : XIn × ℕ => p.1.1) (encPair encXIn encUnary) encNat := by fun_prop
  have hfil := ComputableTidilyInPolyTime.filterWithInput (test := fun x l => decide (l < x.1)) hr
    (ComputableTidilyInPolyTime.binary_lt' hl hq)
  have hlev : ComputableTidilyInPolyTime
      (fun p : XIn × ℕ => levP (EX corPtsL p.1) (GX p.1) (K0X p.1) p.1.2.1 p.2) (encPair encXIn encUnary)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) := by
    have h1 : ComputableTidilyInPolyTime (fun p : XIn × ℕ => EX corPtsL p.1) (encPair encXIn encUnary)
        (encList encNat) := hE.comp (by fun_prop)
    have h2 : ComputableTidilyInPolyTime (fun p : XIn × ℕ => GX p.1) (encPair encXIn encUnary) encNat :=
      GX_pt.comp (by fun_prop)
    have h3 : ComputableTidilyInPolyTime (fun p : XIn × ℕ => K0X p.1) (encPair encXIn encUnary) encNat :=
      K0X_pt.comp (by fun_prop)
    have h4 : ComputableTidilyInPolyTime (fun p : XIn × ℕ => p.1.2.1) (encPair encXIn encUnary) encNat := by
      fun_prop
    have h5 : ComputableTidilyInPolyTime (fun p : XIn × ℕ => p.2) (encPair encXIn encUnary) encUnary := by
      fun_prop
    have hc := levP_pt.comp (h1.prod (h2.prod (h3.prod (h4.prod h5))))
    exact hc
  have hmap := ComputableTidilyInPolyTime.mapWithInput
    (f := fun x l => levP (EX corPtsL x) (GX x) (K0X x) x.2.1 l) hfil hlev
  exact ComputableTidilyInPolyTime.cond hguard hmap (ComputableTidilyInPolyTime.const [])
end CoordBoundaries.Throughput.MRG
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace MRG
def elemList (T : ℕ) (pts : List ℕ) : List ℕ := ((pts.map (· % T)).toFinset ∪ {T}).sort
section EL
variable {T : ℕ} {pts : List ℕ}
theorem elemList_sorted : (elemList T pts).SortedLT := Finset.sortedLT_sort _
theorem mem_elemList {x : ℕ} : x ∈ elemList T pts ↔ x ∈ (pts.map (· % T)).toFinset ∪ {T} :=
  Finset.mem_sort _
theorem elemList_le (hT : 0 < T) {x : ℕ} (hx : x ∈ elemList T pts) : x ≤ T := by
  rw [mem_elemList, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_map] at hx
  rcases hx with ⟨y, _, rfl⟩ | rfl
  · exact (Nat.mod_lt _ hT).le
  · exact le_rfl
theorem T_mem_elemList : T ∈ elemList T pts := by
  rw [mem_elemList]; simp
theorem mod_mem_elemList {x : ℕ} (hx : x ∈ pts) : x % T ∈ elemList T pts := by
  rw [mem_elemList, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inl ⟨x, hx, rfl⟩
theorem elemList_len_pos : 0 < (elemList T pts).length :=
  List.length_pos_of_mem T_mem_elemList
theorem sorted_getElem_le {l : List ℕ} (hl : l.SortedLT) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i ≤ j) : l[i] ≤ l[j] := by
  rcases hij.lt_or_eq with h | rfl
  · exact (hl.getElem_lt_getElem_of_lt h).le
  · exact le_rfl
theorem sorted_lt_of_getElem_lt {l : List ℕ} (hl : l.SortedLT) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l[i] < l[j]) : i < j := by
  by_contra hc
  push Not at hc
  have := sorted_getElem_le hl hj hi hc
  omega
theorem elemList_getD_zero (h0 : 0 ∈ pts) : (elemList T pts).getD 0 0 = 0 := by
  rw [List.getD_eq_getElem _ _ elemList_len_pos]
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 (mod_mem_elemList (T := T) h0)
  have := sorted_getElem_le elemList_sorted elemList_len_pos hi (Nat.zero_le i)
  rw [hix, Nat.zero_mod] at this
  omega
theorem elemList_getD_last (hT : 0 < T) :
    (elemList T pts).getD ((elemList T pts).length - 1) 0 = T := by
  have hl := elemList_len_pos (T := T) (pts := pts)
  rw [List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 (T_mem_elemList (T := T) (pts := pts))
  have hlt : (elemList T pts).length - 1 < (elemList T pts).length := by omega
  have h1 := sorted_getElem_le elemList_sorted hi hlt (by omega)
  have h2 := elemList_le hT (List.getElem_mem hlt)
  omega
theorem elemList_strict {a : ℕ} (ha : a < (elemList T pts).length - 1) :
    (elemList T pts).getD a 0 < (elemList T pts).getD (a + 1) 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact elemList_sorted.getElem_lt_getElem_of_lt (by omega)
theorem elemList_gap {a x : ℕ} (ha : a < (elemList T pts).length - 1)
    (h1 : (elemList T pts).getD a 0 < x) (h2 : x < (elemList T pts).getD (a + 1) 0) :
    x ∉ elemList T pts := by
  intro hx
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hx
  rw [List.getD_eq_getElem _ _ (by omega)] at h1 h2
  have := sorted_lt_of_getElem_lt elemList_sorted (by omega) hb h1
  have := sorted_lt_of_getElem_lt elemList_sorted hb (by omega) h2
  omega
theorem elemList_length_le {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T) (hv : Struct.ValidPts (m * T) pts) :
    (elemList T pts).length ≤ pts.length := by
  obtain ⟨_, hhd, hlast⟩ := hv
  cases pts with
  | nil => simp at hhd
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    have hmem : m * T ∈ rest := by
      have := List.mem_of_getLast? hlast
      rcases List.mem_cons.1 this with h | h
      · have : 1 * 1 ≤ m * T := Nat.mul_le_mul hm hT
        omega
      · exact h
    have hsub : ((0 :: rest).map (· % T)).toFinset = (rest.map (· % T)).toFinset := by
      rw [List.map_cons, List.toFinset_cons, Nat.zero_mod]
      apply Finset.insert_eq_of_mem
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨m * T, hmem, Nat.mul_mod_left _ _⟩
    unfold elemList
    rw [Finset.length_sort, hsub, List.length_cons]
    calc _ ≤ (rest.map (· % T)).toFinset.card + ({T} : Finset ℕ).card := Finset.card_union_le _ _
      _ ≤ (rest.map (· % T)).length + 1 := by
          rw [Finset.card_singleton]; exact Nat.add_le_add_right (List.toFinset_card_le _) _
      _ = rest.length + 1 := by rw [List.length_map]
end EL
end MRG
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace MRG
open Struct
theorem d_le_T (I : Instance) (j : Fin I.n) : I.d j ≤ I.T :=
  Finset.le_sup (f := I.d) (Finset.mem_univ j)
theorem seg_of_line {I : Instance} (hI : I.Valid) {σ : LineSched I} (hF : LineFeasible I σ)
    {j : Fin I.n} {s : ℕ} (hs : σ j = some s) :
    s / I.T < I.m ∧ I.r j ≤ s % I.T ∧ s % I.T + I.p j ≤ I.d j ∧ s % I.T + s / I.T * I.T = s := by
  obtain ⟨i, hi, h1, h2⟩ := hF.1 j s hs
  have hd := d_le_T I j
  have hp := (hI j).1
  have hT : 0 < I.T := by have := (hI j).2; omega
  have hdiv : s / I.T = i := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
  have hmod := Nat.mod_add_div' s I.T
  rw [hdiv] at hmod ⊢
  refine ⟨hi, by omega, by omega, hmod⟩
noncomputable def mergeSched (I : Instance) (τ : ℕ → ℕ) (r : ℕ) (σ : LineSched I) : NSched I :=
  fun j => match σ j with
    | none => none
    | some s => if h : s / I.T < I.m ∧ ∃ a < r, τ a ≤ s % I.T ∧ s % I.T + I.p j ≤ τ (a + 1)
        then some (⟨s / I.T, h.1⟩, s % I.T) else none
theorem mergeSched_some {I : Instance} {τ : ℕ → ℕ} {r : ℕ} {σ : LineSched I} {j : Fin I.n}
    {i : Fin I.m} {t : ℕ} (h : mergeSched I τ r σ j = some (i, t)) :
    ∃ s, σ j = some s ∧ s / I.T = i ∧ s % I.T = t ∧
      ∃ a < r, τ a ≤ t ∧ t + I.p j ≤ τ (a + 1) := by
  unfold mergeSched at h
  cases hs : σ j with
  | none => rw [hs] at h; simp at h
  | some s =>
    rw [hs] at h; simp only at h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨s, rfl, rfl, rfl, hc.2⟩
theorem mergeSched_of {I : Instance} {τ : ℕ → ℕ} {r : ℕ} {σ : LineSched I} {j : Fin I.n} {s : ℕ}
    (hs : σ j = some s) (hm : s / I.T < I.m)
    (ha : ∃ a < r, τ a ≤ s % I.T ∧ s % I.T + I.p j ≤ τ (a + 1)) :
    mergeSched I τ r σ j = some (⟨s / I.T, hm⟩, s % I.T) := by
  unfold mergeSched; rw [hs]; simp only; rw [dif_pos ⟨hm, ha⟩]
theorem mergeSched_feasible {I : Instance} (hI : I.Valid) {τ : ℕ → ℕ} {r : ℕ} {σ : LineSched I}
    (hF : LineFeasible I σ) : NFeasible I (mergeSched I τ r σ) := by
  constructor
  · intro j i t h
    obtain ⟨s, hs, _, rfl, _⟩ := mergeSched_some h
    obtain ⟨_, h1, h2, _⟩ := seg_of_line hI hF hs
    exact ⟨h1, h2⟩
  · intro j k i t t' hjk h h'
    obtain ⟨s, hs, hsi, rfl, _⟩ := mergeSched_some h
    obtain ⟨s', hs', hsi', rfl, _⟩ := mergeSched_some h'
    obtain ⟨_, _, _, e1⟩ := seg_of_line hI hF hs
    obtain ⟨_, _, _, e2⟩ := seg_of_line hI hF hs'
    rw [hsi] at e1; rw [hsi'] at e2
    rcases hF.2 j k s s' hjk hs hs' with h3 | h3
    · left; omega
    · right; omega
section Gap
variable {I : Instance} {pts : List ℕ}
theorem pts_gap (hT : 0 < I.T) {x : ℕ} (hx : x ∈ pts) {i a : ℕ}
    (ha : a < (elemList I.T pts).length - 1)
    (h1 : i * I.T + (elemList I.T pts).getD a 0 < x)
    (h2 : x < i * I.T + (elemList I.T pts).getD (a + 1) 0) : False := by
  have hle : (elemList I.T pts).getD (a + 1) 0 ≤ I.T := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact elemList_le hT (List.getElem_mem _)
  have hdiv : x / I.T = i := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
  have hmod := Nat.mod_add_div' x I.T
  rw [hdiv] at hmod
  exact elemList_gap ha (by omega) (by omega) (mod_mem_elemList (T := I.T) hx)
theorem pts_getD_le (hv : pts.Pairwise (· < ·)) {b c : ℕ} (hb : b < pts.length) (hc : c < pts.length)
    (hbc : b ≤ c) : pts.getD b 0 ≤ pts.getD c 0 := by
  rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hc]
  rcases hbc.lt_or_eq with h | rfl
  · exact (List.pairwise_iff_getElem.1 hv b c hb hc h).le
  · exact le_rfl
theorem same_cor_block (hT : 0 < I.T) (hv : pts.Pairwise (· < ·)) {i a : ℕ}
    (ha : a < (elemList I.T pts).length - 1) {s p s0 p0 b b0 : ℕ} (hp : 0 < p) (hp0 : 0 < p0)
    (hb : b + 1 < pts.length) (hb0 : b0 + 1 < pts.length)
    (hs1 : i * I.T + (elemList I.T pts).getD a 0 ≤ s)
    (hs2 : s + p ≤ i * I.T + (elemList I.T pts).getD (a + 1) 0)
    (hs01 : i * I.T + (elemList I.T pts).getD a 0 ≤ s0)
    (hs02 : s0 + p0 ≤ i * I.T + (elemList I.T pts).getD (a + 1) 0)
    (hB1 : pts.getD b 0 ≤ s) (hB2 : s + p ≤ pts.getD (b + 1) 0)
    (hB01 : pts.getD b0 0 ≤ s0) (hB02 : s0 + p0 ≤ pts.getD (b0 + 1) 0) : b = b0 := by
  have key : ∀ {s p s0 p0 b b0 : ℕ}, 0 < p → 0 < p0 → b + 1 < pts.length → b0 + 1 < pts.length →
      i * I.T + (elemList I.T pts).getD a 0 ≤ s →
      s0 + p0 ≤ i * I.T + (elemList I.T pts).getD (a + 1) 0 →
      s + p ≤ pts.getD (b + 1) 0 → pts.getD b0 0 ≤ s0 → ¬ b < b0 := by
    intro s p s0 p0 b b0 hp hp0 hb hb0 h1 h2 h3 h4 hlt
    have := pts_getD_le hv (b := b + 1) (c := b0) (by omega) (by omega) (by omega)
    have hmem : pts.getD (b + 1) 0 ∈ pts := by
      rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem _
    exact pts_gap (i := i) hT hmem ha (by omega) (by omega)
  rcases lt_trichotomy b b0 with h | h | h
  · exact absurd h (key hp hp0 hb hb0 hs1 hs02 hB2 hB01)
  · exact h
  · exact absurd h (key hp0 hp hb0 hb hs01 hs2 hB02 hB1)
end Gap
theorem merge_core {I : Instance} (hI : I.Valid) (hT : 0 < I.T) {pts : List ℕ}
    (hv : ValidPts (I.m * I.T) pts) {σ : LineSched I} (hF : LineFeasible I σ) {Kc : ℕ}
    (hblk : ∀ j s, σ j = some s → ∃ a : ℕ, a + 1 < pts.length ∧
      InBlock I j s (pts.getD a 0) (pts.getD (a + 1) 0))
    (hcap : ∀ a : ℕ, a + 1 < pts.length →
      (jobsIn σ (pts.getD a 0) (pts.getD (a + 1) 0)).card ≤ Kc) :
    (∀ j i t, mergeSched I (fun a => (elemList I.T pts).getD a 0) ((elemList I.T pts).length - 1) σ j
        = some (i, t) → ∃ a < (elemList I.T pts).length - 1, (elemList I.T pts).getD a 0 ≤ t ∧
          t + I.p j ≤ (elemList I.T pts).getD (a + 1) 0) ∧
    (∀ a < (elemList I.T pts).length - 1, (elemJobs (fun a => (elemList I.T pts).getD a 0)
        (mergeSched I (fun a => (elemList I.T pts).getD a 0) ((elemList I.T pts).length - 1) σ) a).card
        ≤ I.m * Kc) ∧
    (lineJobs σ).card ≤ (njobs (mergeSched I (fun a => (elemList I.T pts).getD a 0)
        ((elemList I.T pts).length - 1) σ)).card + I.m * ((elemList I.T pts).length - 1) := by
  set τ : ℕ → ℕ := fun a => (elemList I.T pts).getD a 0 with hτ
  set r := (elemList I.T pts).length - 1 with hrdef
  set O := mergeSched I τ r σ with hOdef
  have hp : ∀ j, 0 < I.p j := fun j => (hI j).1
  have h0mem : 0 ∈ pts := by
    obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.1 hv.2.1
    rw [hys]; exact List.mem_cons_self
  have hτ0 : τ 0 = 0 := elemList_getD_zero h0mem
  have hτr : τ r = I.T := elemList_getD_last hT
  refine ⟨?_, ?_, ?_⟩
  · intro j i t h
    obtain ⟨_, _, _, rfl, ha⟩ := mergeSched_some h
    exact ha
  · intro a ha
    have hsub : elemJobs τ O a ⊆ (Finset.univ : Finset (Fin I.m)).biUnion
        (fun i => (elemJobs τ O a).filter (fun j => ∃ t, O j = some (i, t))) := by
      intro j hj
      obtain ⟨i, t, hO, _⟩ := (Finset.mem_filter.1 hj).2
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hj, t, hO⟩⟩
    have hdat : ∀ i j, j ∈ (elemJobs τ O a).filter (fun j => ∃ t, O j = some (i, t)) →
        ∃ s b, σ j = some s ∧ b + 1 < pts.length ∧ InBlock I j s (pts.getD b 0) (pts.getD (b + 1) 0) ∧
          (i : ℕ) * I.T + τ a ≤ s ∧ s + I.p j ≤ (i : ℕ) * I.T + τ (a + 1) := by
      intro i j hj
      obtain ⟨hj1, t, hO⟩ := Finset.mem_filter.1 hj
      obtain ⟨i', t', hO', h1, h2⟩ := (Finset.mem_filter.1 hj1).2
      rw [hO] at hO'
      simp only [Option.some.injEq, Prod.mk.injEq] at hO'
      obtain ⟨rfl, rfl⟩ := hO'
      obtain ⟨s, hs, hsi, hst, _⟩ := mergeSched_some hO
      obtain ⟨_, _, _, e⟩ := seg_of_line hI hF hs
      obtain ⟨b, hb, hB⟩ := hblk j s hs
      rw [hsi, hst] at e
      exact ⟨s, b, hs, hb, hB, by omega, by omega⟩
    have hfib : ∀ i : Fin I.m,
        ((elemJobs τ O a).filter (fun j => ∃ t, O j = some (i, t))).card ≤ Kc := by
      intro i
      rcases Finset.eq_empty_or_nonempty
        ((elemJobs τ O a).filter (fun j => ∃ t, O j = some (i, t))) with he | ⟨j0, hj0⟩
      · rw [he]; exact Nat.zero_le _
      obtain ⟨s0, b0, hs0, hb0, hB0, h01, h02⟩ := hdat i j0 hj0
      refine le_trans (Finset.card_le_card ?_) (hcap b0 hb0)
      intro j hj
      obtain ⟨s, b, hs, hb, hB, h1, h2⟩ := hdat i j hj
      have e := same_cor_block hT hv.1 ha (hp j) (hp j0) hb hb0 h1 h2 h01 h02 hB.1 hB.2 hB0.1 hB0.2
      subst e
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs, hB⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin I.m, ((elemJobs τ O a).filter (fun j => ∃ t, O j = some (i, t))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin I.m, Kc := Finset.sum_le_sum fun i _ => hfib i
      _ = I.m * Kc := by simp
  · 
    let Cr : Finset (Fin I.n) := (lineJobs σ).filter
      (fun j => ∀ s, σ j = some s → ¬ ∃ a < r, τ a ≤ s % I.T ∧ s % I.T + I.p j ≤ τ (a + 1))
    let F : Fin I.m × ℕ → Finset (Fin I.n) := fun x => Cr.filter
      (fun j => ∃ s, σ j = some s ∧ s / I.T = x.1 ∧ s % I.T < τ x.2 ∧ τ x.2 < s % I.T + I.p j)
    have hL : lineJobs σ ⊆ njobs O ∪ Cr := by
      intro j hj
      by_cases hc : j ∈ Cr
      · exact Finset.mem_union_right _ hc
      · apply Finset.mem_union_left
        simp only [Cr, Finset.mem_filter, hj, true_and, not_forall, not_not] at hc
        obtain ⟨s, hs, ha⟩ := hc
        obtain ⟨hm, _, _, _⟩ := seg_of_line hI hF hs
        simp only [njobs, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hOdef, mergeSched_of hs hm ha]; rfl
    have hCr : Cr ⊆ (Finset.univ ×ˢ Finset.range r).biUnion F := by
      intro j hj
      have hj' := hj
      simp only [Cr, Finset.mem_filter] at hj'
      obtain ⟨hjl, hno⟩ := hj'
      simp only [lineJobs, Finset.mem_filter, Finset.mem_univ, true_and] at hjl
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hjl
      have hno' := hno s hs
      obtain ⟨hm, hw1, hw2, e⟩ := seg_of_line hI hF hs
      have hd := d_le_T I j
      have hpj := hp j
      have hE : ∃ b, s % I.T < τ b := ⟨r, by rw [hτr]; omega⟩
      have hb0 : Nat.find hE ≠ 0 := by
        intro h0
        have := Nat.find_spec hE
        rw [h0, hτ0] at this
        omega
      have hbr : Nat.find hE ≤ r := Nat.find_min' hE (by rw [hτr]; omega)
      have hprev : ¬ s % I.T < τ (Nat.find hE - 1) := Nat.find_min hE (by omega)
      have hspec := Nat.find_spec hE
      have hnot : ¬ s % I.T + I.p j ≤ τ (Nat.find hE) := by
        intro hle
        apply hno'
        refine ⟨Nat.find hE - 1, by omega, by omega, ?_⟩
        rwa [Nat.sub_add_cancel (by omega)]
      have hbr' : Nat.find hE < r := by
        rcases hbr.lt_or_eq with h | h
        · exact h
        · rw [h, hτr] at hnot; omega
      refine Finset.mem_biUnion.2 ⟨(⟨s / I.T, hm⟩, Nat.find hE),
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hbr'⟩, ?_⟩
      have hlt : τ (Nat.find hE) < s % I.T + I.p j := by omega
      exact Finset.mem_filter.2 ⟨hj, s, hs, rfl, hspec, hlt⟩
    have hF1 : ∀ x ∈ (Finset.univ ×ˢ Finset.range r), (F x).card ≤ 1 := by
      intro x _
      rw [Finset.card_le_one]
      intro j hj k hk
      obtain ⟨s, hs, hsi, h1, h2⟩ := (Finset.mem_filter.1 hj).2
      obtain ⟨s', hs', hsi', h1', h2'⟩ := (Finset.mem_filter.1 hk).2
      by_contra hjk
      obtain ⟨_, _, _, e⟩ := seg_of_line hI hF hs
      obtain ⟨_, _, _, e'⟩ := seg_of_line hI hF hs'
      rw [hsi] at e; rw [hsi'] at e'
      rcases hF.2 j k s s' hjk hs hs' with h3 | h3 <;> omega
    calc (lineJobs σ).card ≤ (njobs O ∪ Cr).card := Finset.card_le_card hL
      _ ≤ (njobs O).card + Cr.card := Finset.card_union_le _ _
      _ ≤ (njobs O).card + I.m * r := by
          apply Nat.add_le_add_left
          calc Cr.card ≤ _ := Finset.card_le_card hCr
            _ ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range r), (F x).card := Finset.card_biUnion_le
            _ ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range r), 1 := Finset.sum_le_sum hF1
            _ = I.m * r := by
                rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, Finset.card_univ,
                  Fintype.card_fin, Finset.card_range]
end MRG
end CoordBoundaries.Throughput
end


