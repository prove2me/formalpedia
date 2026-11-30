-- Prove2me | Definitions.hex_94.hex_a9.Def_CB_37
-- name    : CB_37
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:48:14.228138+00:00
-- url     : https://prove2.me/theorems/94a9456f-1924-5075-9357-4061d3bcfdf3
-- title:
--   Coordinating Boundaries library, part 37
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LM3.Defs`, `Solutions.LM3.PolyHdr`, `Solutions.LM3.Poly1`, `Solutions.LM3.Poly2`, `Solutions.LM3.LPFacts`, `Solutions.LM3.LPFacts2`, `Solutions.LM3.Corr1`, `Solutions.LM3.Corr2` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_36`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_a1.hex_d5.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryLog
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_0b.hex_dc.Def_CB_36

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
def covers (L : LInst) (e' : ℕ × ℕ) (t : ℕ) : Bool :=
  decide (e'.2 ≤ t ∧ t < e'.2 + (job L e'.1).1)
def jobRow (E : List (ℕ × ℕ)) (j : ℕ) : List ℤ := E.map fun e => if e.1 = j then (1 : ℤ) else 0
def loadRow (L : LInst) (E : List (ℕ × ℕ)) (t : ℕ) : List ℤ :=
  E.map fun e' => if covers L e' t then (1 : ℤ) else 0
def lpData (L : LInst) (E : List (ℕ × ℕ)) : List (List ℤ) × List ℤ × List ℤ :=
  ((List.range L.2.length).map (jobRow E) ++ E.map (fun e => loadRow L E e.2),
    List.replicate L.2.length 1 ++ List.replicate E.length (L.1 : ℤ),
    E.map fun _ => 1)
def wtL (π : List (ℕ × ℕ) × List ℕ × ℕ) (hist : List ℕ) : List ℕ :=
  let sel := ((List.zip π.1 π.2.1).filter fun p => decide (p.1.1 = hist.length)).map (·.2)
  sel.map (fun v => 19 * v) ++ [20 * π.2.2 - 19 * sel.sum]
def Qof (sol : List (ℕ × ℕ)) : ℕ := (sol.map Prod.snd).prod
def aLof (sol : List (ℕ × ℕ)) : List ℕ := sol.map fun e => e.1 * (Qof sol / e.2)
def post (fuel : ℕ) (L : LInst) (E : List (ℕ × ℕ)) (sol : List (ℕ × ℕ)) (cs : List Bool) : LSched :=
  greedyAssign L (chosenLM L E
    (runSeq (wtL (E, aLof sol, Qof sol)) (Nat.log 2 fuel) L.2.length [] cs))
def lmOf (cand : ℕ × LInst → List (ℕ × ℕ))
    (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ))) (x : ℕ × LInst × List Bool) :
    LSched :=
  (f (lpData x.2.1 (cand (x.1, x.2.1)))).elim [] fun sol => post x.1 x.2.1 (cand (x.1, x.2.1)) sol x.2.2
end CoordBoundaries.Throughput.LM3
end
section

end
section
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
abbrev encE : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)
@[fun_prop] theorem job_pt' {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst} {j : γ → ℕ}
    (hL : ComputableTidilyInPolyTime L encIn encL) (hj : ComputableTidilyInPolyTime j encIn encNat) :
    ComputableTidilyInPolyTime (fun a => job (L a) (j a)) encIn (encPair encNat (encPair encNat encNat)) := by
  unfold job
  have h1 : ComputableTidilyInPolyTime (fun a => (L a).2) encIn
      (encList (encPair encNat (encPair encNat encNat))) := by fun_prop
  exact listGetD_binary (0, 0, 0) h1 hj
abbrev encCv := encPair encL (encPair (encPair encNat encNat) encNat)
theorem covers_pt : ComputableTidilyInPolyTime (fun x : LInst × (ℕ × ℕ) × ℕ => covers x.1 x.2.1 x.2.2)
    encCv encBool := by
  have hL : ComputableTidilyInPolyTime (fun x : LInst × (ℕ × ℕ) × ℕ => x.1) encCv encL := by fun_prop
  have hs : ComputableTidilyInPolyTime (fun x : LInst × (ℕ × ℕ) × ℕ => x.2.1.2) encCv encNat := by fun_prop
  have hj : ComputableTidilyInPolyTime (fun x : LInst × (ℕ × ℕ) × ℕ => x.2.1.1) encCv encNat := by fun_prop
  have ht : ComputableTidilyInPolyTime (fun x : LInst × (ℕ × ℕ) × ℕ => x.2.2) encCv encNat := by fun_prop
  have hp : ComputableTidilyInPolyTime (fun x : LInst × (ℕ × ℕ) × ℕ => (job x.1 x.2.1.1).1) encCv encNat :=
    fst' (job_pt' hL hj)
  exact decide_and (binary_le' hs ht) (binary_lt' ht (binary_add' hs hp))
@[fun_prop] theorem covers_pt' {γ : Type} {encIn : γ ↪ List Bool} {L : γ → LInst} {e : γ → ℕ × ℕ} {t : γ → ℕ}
    (hL : ComputableTidilyInPolyTime L encIn encL) (he : ComputableTidilyInPolyTime e encIn (encPair encNat encNat))
    (ht : ComputableTidilyInPolyTime t encIn encNat) :
    ComputableTidilyInPolyTime (fun a => covers (L a) (e a) (t a)) encIn encBool :=
  covers_pt.comp (hL.prod (he.prod ht))
theorem jobRow_pt : ComputableTidilyInPolyTime (fun x : List (ℕ × ℕ) × ℕ => jobRow x.1 x.2)
    (encPair encE encNat) (encList encIntBin) := by
  unfold jobRow; fun_prop
theorem loadRow_pt : ComputableTidilyInPolyTime (fun x : (LInst × List (ℕ × ℕ)) × ℕ => loadRow x.1.1 x.1.2 x.2)
    (encPair (encPair encL encE) encNat) (encList encIntBin) := by
  unfold loadRow
  apply mapWithInput (by fun_prop)
  have hc : ComputableTidilyInPolyTime (fun p : ((LInst × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) => covers p.1.1.1 p.2 p.1.2)
      (encPair (encPair (encPair encL encE) encNat) (encPair encNat encNat)) encBool :=
    covers_pt' (by fun_prop) (by fun_prop) (by fun_prop)
  have := cond hc (const (1 : ℤ)) (const 0) (encB := encIntBin)
  simpa only [Bool.cond_eq_ite] using this
abbrev encLE := encPair encL encE
theorem lpData_pt : ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) => lpData x.1 x.2)
    encLE (encPair (encList (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin))) := by
  unfold lpData
  have hA1 : ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) => (List.range x.1.2.length).map (jobRow x.2))
      encLE (encList (encList encIntBin)) := by
    apply mapWithInput (range.comp (by fun_prop))
    exact jobRow_pt.comp ((show ComputableTidilyInPolyTime (fun p : (LInst × List (ℕ × ℕ)) × ℕ => p.1.2) _ encE by fun_prop).prod
      (unary_to_binary.comp (snd _ _)))
  have hA2 : ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) => x.2.map (fun e => loadRow x.1 x.2 e.2))
      encLE (encList (encList encIntBin)) := by
    apply mapWithInput (by fun_prop)
    exact loadRow_pt.comp ((fst _ _).prod (show ComputableTidilyInPolyTime (fun p : (LInst × List (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2) _ encNat by fun_prop))
  have hB : ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) =>
      List.replicate x.1.2.length (1 : ℤ) ++ List.replicate x.2.length (x.1.1 : ℤ)) encLE (encList encIntBin) := by
    fun_prop
  have hC : ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) => x.2.map fun _ => (1 : ℤ)) encLE (encList encIntBin) := by
    fun_prop
  exact (listAppend' hA1 hA2).prod (hB.prod hC)
theorem Qof_eq (sol : List (ℕ × ℕ)) : Qof sol = ((sol.map fun e => (e.2 : ℤ)).prod).toNat := by
  rw [show (sol.map fun e => (e.2 : ℤ)) = (sol.map Prod.snd).map (fun n : ℕ => (n : ℤ)) by simp [List.map_map],
    ← Nat.cast_list_prod, Int.toNat_natCast]; rfl
@[fun_prop] theorem Qof_pt' {γ : Type} {encIn : γ ↪ List Bool} {s : γ → List (ℕ × ℕ)}
    (hs : ComputableTidilyInPolyTime s encIn encE) :
    ComputableTidilyInPolyTime (fun a => Qof (s a)) encIn encNat := by
  simp only [Qof_eq]
  have h1 : ComputableTidilyInPolyTime (fun a => (s a).map fun e => (e.2 : ℤ)) encIn (encList encIntBin) := by
    apply mapWithInput hs
    exact intBin_natCast.comp (show ComputableTidilyInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2) _ encNat by fun_prop)
  exact intBin_toNat.comp (intBin_prod.comp h1)
theorem aLof_pt : ComputableTidilyInPolyTime aLof encE (encList encNat) := by
  unfold aLof
  apply mapWithInput (f := fun (s : List (ℕ × ℕ)) (e : ℕ × ℕ) => e.1 * (Qof s / e.2)) id'
  have hQ : ComputableTidilyInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => Qof p.1) (encPair encE (encPair encNat encNat)) encNat :=
    Qof_pt' (fst _ _)
  exact binary_mul' (by fun_prop) (binary_div' hQ (by fun_prop))
abbrev encPi : List (ℕ × ℕ) × List ℕ × ℕ ↪ List Bool := encPair encE (encPair (encList encNat) encNat)
def selL (π : List (ℕ × ℕ) × List ℕ × ℕ) (hist : List ℕ) : List ℕ :=
  ((List.zip π.1 π.2.1).filter fun p => decide (p.1.1 = hist.length)).map (·.2)
theorem wtL_eq' (π : List (ℕ × ℕ) × List ℕ × ℕ) (hist : List ℕ) :
    wtL π hist = (selL π hist).map (fun v => 19 * v) ++ [20 * π.2.2 - 19 * (selL π hist).sum] := rfl
abbrev encWI := encPair encPi (encList encNat)
theorem selL_pt : ComputableTidilyInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ => selL x.1 x.2)
    encWI (encList encNat) := by
  unfold selL
  have hz : ComputableTidilyInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ => List.zip x.1.1 x.1.2.1)
      encWI (encList (encPair (encPair encNat encNat) encNat)) :=
    (zip _ _).comp (show ComputableTidilyInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ => (x.1.1, x.1.2.1)) encWI _ by fun_prop)
  have hf := filterWithInput (test := fun (x : (List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ) (p : (ℕ × ℕ) × ℕ) =>
      decide (p.1.1 = x.2.length)) hz
      (decide_eq' (show ComputableTidilyInPolyTime (fun p : ((List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.1) _ encNat by fun_prop)
        (unary_to_binary.comp (show ComputableTidilyInPolyTime (fun p : ((List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1.2.length) _ encUnary by fun_prop)))
  exact (map (show ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) _ encNat by fun_prop)).comp hf
theorem wtL_pt : ComputableTidilyInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ => wtL x.1 x.2)
    encWI (encList encNat) := by
  simp only [wtL_eq']
  have hs := selL_pt
  have h1 : ComputableTidilyInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ => (selL x.1 x.2).map (fun v => 19 * v))
      encWI (encList encNat) :=
    (map (binary_mul' (const 19) id')).comp hs
  have h2 : ComputableTidilyInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ × ℕ) × List ℕ => 20 * x.1.2.2 - 19 * (selL x.1 x.2).sum)
      encWI encNat :=
    binary_sub' (binary_mul' (const 20) (by fun_prop)) (binary_mul' (const 19) (binary_sum.comp hs))
  exact listAppend' h1 (cons' h2 (const []))
theorem chosenLM_eq (L : LInst) (E : List (ℕ × ℕ)) (picks : List ℕ) :
    chosenLM L E picks = (List.range L.2.length).flatMap fun j =>
      if picks.getD j 0 < (opts E j).length then [(opts E j).getD (picks.getD j 0) (0, 0)] else [] := by
  unfold chosenLM
  congr 1; funext j
  split
  · rename_i h; rw [List.getElem?_eq_none_iff] at h; rw [if_neg (by omega)]
  · rename_i e h
    rw [List.getElem?_eq_some_iff] at h; obtain ⟨hl, rfl⟩ := h
    rw [if_pos hl, List.getD_eq_getElem _ _ hl]
abbrev encCh := encPair encL (encPair encE (encList encNat))
theorem chosen_pt : ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) × List ℕ => chosenLM x.1 x.2.1 x.2.2)
    encCh encE := by
  simp only [chosenLM_eq]
  apply flatMapWithInput (range.comp (by fun_prop))
  have hk : ComputableTidilyInPolyTime (fun p : (LInst × List (ℕ × ℕ) × List ℕ) × ℕ => p.1.2.2.getD p.2 0)
      (encPair encCh encUnary) encNat :=
    (listGetD 0).comp (show ComputableTidilyInPolyTime (fun p : (LInst × List (ℕ × ℕ) × List ℕ) × ℕ => (p.1.2.2, p.2)) _ _ by fun_prop)
  have ho : ComputableTidilyInPolyTime (fun p : (LInst × List (ℕ × ℕ) × List ℕ) × ℕ => opts p.1.2.1 p.2)
      (encPair encCh encUnary) encE := by
    unfold opts
    apply filterWithInput (by fun_prop)
    exact decide_eq' (show ComputableTidilyInPolyTime (fun p : ((LInst × List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => p.2.1) _ encNat by fun_prop)
      (unary_to_binary.comp (show ComputableTidilyInPolyTime (fun p : ((LInst × List (ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => p.1.2) _ encUnary by fun_prop))
  have hc := binary_lt' hk (unary_to_binary.comp ((length (encPair encNat encNat)).comp ho))
  exact ite_decide hc (cons' (listGetD_binary (0, 0) ho hk) (const [])) (const [])
end CoordBoundaries.Throughput.LM3
end
section
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
theorem orderedInsert_eq_idx {α : Type} (r : α → α → Prop) [DecidableRel r] (a : α) (l : List α) :
    l.orderedInsert r a = l.take ((l.map fun b => decide (r a b)).idxOf true) ++
      a :: l.drop ((l.map fun b => decide (r a b)).idxOf true) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : r a b
    · simp [List.orderedInsert_cons, h]
    · simp [List.orderedInsert_cons, h, ih]
def insStep (acc : List (ℕ × ℕ)) (a : ℕ × ℕ) : List (ℕ × ℕ) :=
  acc.take ((acc.map fun b => decide (a.2 ≤ b.2)).idxOf true) ++
    a :: acc.drop ((acc.map fun b => decide (a.2 ≤ b.2)).idxOf true)
theorem insertionSort_eq (c : List (ℕ × ℕ)) :
    c.insertionSort (fun a b : ℕ × ℕ => a.2 ≤ b.2) = c.reverse.foldl insStep [] := by
  rw [List.foldl_reverse]; unfold List.insertionSort
  congr; funext a acc; exact orderedInsert_eq_idx _ a acc
theorem insStep_pt : ComputableTidilyInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => insStep p.1 p.2)
    (encPair encE (encPair encNat encNat)) encE := by
  unfold insStep
  have hm : ComputableTidilyInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => p.1.map fun b => decide (p.2.2 ≤ b.2))
      (encPair encE (encPair encNat encNat)) (encList encBool) := by
    apply mapWithInput (fst _ _)
    exact binary_le' (show ComputableTidilyInPolyTime (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2) _ encNat by fun_prop)
      (show ComputableTidilyInPolyTime (fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2) _ encNat by fun_prop)
  have hk := (idxOf encBool).comp (hm.prod (const true))
  have ht := (takeUnary (encPair encNat encNat)).comp ((fst _ _).prod hk)
  have hd := (dropUnary (encA := encPair encNat encNat) (encL := encE)).comp ((fst _ _).prod hk)
  exact listAppend' ht (cons' (snd _ _) hd)
theorem encE_insStep (acc : List (ℕ × ℕ)) (a : ℕ × ℕ) :
    (encE (insStep acc a)).length = (encE acc).length + (2 * (encPair encNat encNat a).length + 1) := by
  have hp : insStep acc a = acc.orderedInsert (fun a b : ℕ × ℕ => a.2 ≤ b.2) a := by
    unfold insStep; exact (orderedInsert_eq_idx (fun a b : ℕ × ℕ => a.2 ≤ b.2) a acc).symm
  rw [hp, length_encList, length_encList, ((List.perm_orderedInsert _ a acc).map _).sum_eq]
  simp only [List.map_cons, List.sum_cons]; omega
theorem frame_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) (a : α) (h : a ∈ l) :
    2 * (enc a).length + 1 ≤ (encList enc l).length := by
  rw [length_encList]
  exact List.le_sum_of_mem (List.mem_map_of_mem h)
theorem sort_pt {γ : Type} {encIn : γ ↪ List Bool} {c : γ → List (ℕ × ℕ)}
    (hc : ComputableTidilyInPolyTime c encIn encE) :
    ComputableTidilyInPolyTime (fun x => (c x).insertionSort (fun a b : ℕ × ℕ => a.2 ≤ b.2)) encIn encE := by
  simp only [insertionSort_eq]
  refine foldlWithInput_of_bounded_growth (step := fun _ => insStep) (const [])
    ⟨listReverseWithInput hc, insStep_pt.comp ((snd _ _).comp (fst _ _) |>.prod (snd _ _)), inferInstance, inferInstance⟩
    (growth := fun x => (encE (c x)).length) ⟨hc.polyBounded_length, ?_⟩
  intro x st a ha
  rw [encE_insStep]
  have : 2 * (encPair encNat encNat a).length + 1 ≤ (encE (c x)).length :=
    frame_le_encList (encPair encNat encNat) (c x) a (List.mem_reverse.mp ha)
  omega
def gstep (L : LInst) (M : ℕ) (st : List ℕ × LSched) (e : ℕ × ℕ) : List ℕ × LSched :=
  ((List.range M).find? (fun i => decide (st.1.getD i 0 ≤ e.2))).elim st
    (fun i => (st.1.set i (e.2 + (job L e.1).1), st.2 ++ [(e.1, i, e.2)]))
theorem greedy_eq (L : LInst) (c : List (ℕ × ℕ)) :
    greedyAssign L c = ((c.insertionSort (fun a b : ℕ × ℕ => a.2 ≤ b.2)).foldl
      (gstep L (min c.length L.1)) (List.replicate (min c.length L.1) 0, [])).2 := by
  rw [min_comm]; unfold greedyAssign gstep
  simp only []
  congr 2; funext st e; split <;> next h => rw [h]; rfl
abbrev encSt : List ℕ × LSched ↪ List Bool := encPair (encList encNat) encS
abbrev GIn := ((LInst × List (ℕ × ℕ)) × (List ℕ × LSched)) × (ℕ × ℕ)
abbrev encGIn : GIn ↪ List Bool := encPair (encPair encLE encSt) (encPair encNat encNat)
theorem gstep_pt : ComputableTidilyInPolyTime (fun p : GIn => gstep p.1.1.1 (min p.1.1.2.length p.1.1.1.1) p.1.2 p.2)
    encGIn encSt := by
  unfold gstep
  have hM : ComputableTidilyInPolyTime (fun p : GIn => min p.1.1.2.length p.1.1.1.1) encGIn encUnary :=
    ComputableInPolyTime.binary_min_unary.tidy.comp (show ComputableTidilyInPolyTime (fun p : GIn => (p.1.1.2.length, p.1.1.1.1)) _ (encPair encUnary encNat) by fun_prop)
  have hv : ComputableTidilyInPolyTime
      (fun p : GIn => (List.range (min p.1.1.2.length p.1.1.1.1)).find? (fun i => decide (p.1.2.1.getD i 0 ≤ p.2.2)))
      encGIn (encOption encUnary) := by
    apply findWithInput (range.comp hM)
    have hg : ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.1.1.2.1.getD q.2 0) (encPair encGIn encUnary) encNat :=
      (listGetD 0).comp (show ComputableTidilyInPolyTime (fun q : GIn × ℕ => (q.1.1.2.1, q.2)) _ (encPair (encList encNat) encUnary) by fun_prop)
    exact binary_le' hg (show ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.1.2.2) _ encNat by fun_prop)
  apply optionElimWithInput hv (by fun_prop)
  have hsucc : ComputableTidilyInPolyTime (· + 1) encUnary encUnary :=
    ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime
  have hl : ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.1.1.2.1) (encPair encGIn encUnary) (encList encNat) := by fun_prop
  have hi : ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.2) (encPair encGIn encUnary) encUnary := snd _ _
  have hval : ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.1.2.2 + (job q.1.1.1.1 q.1.2.1).1) (encPair encGIn encUnary) encNat :=
    binary_add' (by fun_prop) (fst' (job_pt' (by fun_prop) (by fun_prop)))
  have hset : ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.1.1.2.1.set q.2 (q.1.2.2 + (job q.1.1.1.1 q.1.2.1).1))
      (encPair encGIn encUnary) (encList encNat) := by
    simp only [List.set_eq_take_append_cons_drop]
    have hc := binary_lt' (unary_to_binary.comp hi) (unary_to_binary.comp ((length encNat).comp hl))
    exact ite_decide hc (listAppend' ((takeUnary encNat).comp (hl.prod hi))
      (cons' hval ((dropUnary (encA := encNat) (encL := encList encNat)).comp (hl.prod (hsucc.comp hi))))) hl
  have hs2 : ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.1.1.2.2 ++ [(q.1.2.1, q.2, q.1.2.2)])
      (encPair encGIn encUnary) encS := by
    refine listAppend' (by fun_prop) (cons' ?_ (const []))
    exact (show ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.1.2.1) _ encNat by fun_prop).prod
      ((unary_to_binary.comp hi).prod (show ComputableTidilyInPolyTime (fun q : GIn × ℕ => q.1.2.2) _ encNat by fun_prop))
  exact hset.prod hs2
theorem len_set (l : List ℕ) (i v : ℕ) :
    (encList encNat (l.set i v)).length ≤ (encList encNat l).length + (2 * (encNat v).length + 1) := by
  rw [length_encList, length_encList]
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp; omega
    | succ i => simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; have := ih i; omega
theorem bits_add (a b : ℕ) : (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_add_le a b
theorem bits_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size h
theorem job_bits (L : LInst) (j : ℕ) :
    (encNat (job L j).1).length ≤ (encList (encPair encNat (encPair encNat encNat)) L.2).length := by
  unfold job
  by_cases h : j < L.2.length
  · rw [List.getD_eq_getElem _ _ h]
    have h1 := frame_le_encList (encPair encNat (encPair encNat encNat)) L.2 _ (List.getElem_mem h)
    rw [length_encPair] at h1
    omega
  · rw [List.getD_eq_default _ _ (by omega)]; simp
theorem len_snoc (l : LSched) (t : ℕ × ℕ × ℕ) :
    (encS (l ++ [t])).length = (encS l).length + (2 * (encPair encNat (encPair encNat encNat) t).length + 1) := by
  rw [length_encList, length_encList]; simp
theorem gstep_growth (x : LInst × List (ℕ × ℕ)) (st : List ℕ × LSched) (e : ℕ × ℕ) (he : e ∈ x.2) :
    (encSt (gstep x.1 (min x.2.length x.1.1) st e)).length ≤ (encSt st).length + (20 * (encLE x).length + 20) := by
  unfold gstep
  cases hf : (List.range (min x.2.length x.1.1)).find? (fun i => decide (st.1.getD i 0 ≤ e.2)) with
  | none => simp
  | some i =>
    have hi : i < min x.2.length x.1.1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Option.elim]
    have h1 := len_set st.1 i (e.2 + (job x.1 e.1).1)
    have h2 := bits_add e.2 (job x.1 e.1).1
    have h3 := job_bits x.1 e.1
    have h4 := bits_mono (show i ≤ x.1.1 by omega)
    have h5 : 2 * (encPair encNat encNat e).length + 1 ≤ (encE x.2).length :=
      frame_le_encList (encPair encNat encNat) x.2 e he
    have h6 := len_snoc st.2 (e.1, i, e.2)
    rw [length_encPair] at h5
    simp only [length_encPair] at h6 ⊢
    omega
theorem greedy_pt : ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) => greedyAssign x.1 x.2) encLE encS := by
  simp only [greedy_eq]
  have hM : ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) => min x.2.length x.1.1) encLE encUnary :=
    ComputableInPolyTime.binary_min_unary.tidy.comp
      (show ComputableTidilyInPolyTime (fun x : LInst × List (ℕ × ℕ) => (x.2.length, x.1.1)) _ (encPair encUnary encNat) by fun_prop)
  have hinit : ComputableTidilyInPolyTime
      (fun x : LInst × List (ℕ × ℕ) => (List.replicate (min x.2.length x.1.1) 0, ([] : LSched))) encLE encSt :=
    (replicate hM (const 0)).prod (const [])
  have hf := foldlWithInput_of_bounded_growth (step := fun x => gstep x.1 (min x.2.length x.1.1))
    (list := fun x : LInst × List (ℕ × ℕ) => x.2.insertionSort (fun a b : ℕ × ℕ => a.2 ≤ b.2)) hinit
    ⟨sort_pt (snd _ _), gstep_pt, inferInstance, inferInstance⟩
    (growth := fun x => 20 * (encLE x).length + 20)
    ⟨PolyBounded.of_forall_le 20 1 (fun x => by rw [pow_one]; omega),
      fun x st e he => gstep_growth x st e ((List.mem_insertionSort _).mp he)⟩
  exact snd' hf
end CoordBoundaries.Throughput.LM3
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
variable (L : LInst) (E : List (ℕ × ℕ))
def rowP (i : ℕ) (e : ℕ × ℕ) : Bool :=
  if i < L.2.length then decide (e.1 = i) else covers L e (E.getD (i - L.2.length) (0, 0)).2
def rowB (i : ℕ) : ℤ := if i < L.2.length then 1 else (L.1 : ℤ)
theorem lpA_length : (lpData L E).1.length = L.2.length + E.length := by
  simp [lpData]
theorem lpA_get (i : ℕ) (hi : i < (lpData L E).1.length) :
    (lpData L E).1[i] = E.map (fun e => if rowP L E i e then (1 : ℤ) else 0) := by
  simp only [lpData, List.getElem_append]
  split_ifs with h
  · simp only [List.getElem_map, List.getElem_range, jobRow]
    simp only [List.length_map, List.length_range] at h
    apply List.map_congr_left; intro e _; simp [rowP, h]
  · simp only [List.length_map, List.length_range] at h
    simp only [List.getElem_map, loadRow]
    apply List.map_congr_left; intro e _
    have hlen : (List.map (jobRow E) (List.range L.2.length)).length = L.2.length := by simp
    have hi2 : i - L.2.length < E.length := by
      have := lpA_length L E; omega
    simp only [rowP, h, if_false, hlen]
    rw [List.getD_eq_getElem _ _ hi2]
theorem lpB_get (i : ℕ) (hi : i < (lpData L E).1.length) :
    (lpData L E).2.1.getD i 0 = rowB L i := by
  rw [lpA_length] at hi
  simp only [lpData, rowB]
  by_cases h : i < L.2.length
  · rw [if_pos h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
      List.getElem?_replicate]; simp [h]
  · rw [if_neg h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    rw [List.getElem?_replicate]; simp only [List.length_replicate]
    rw [if_pos (by omega)]; rfl
theorem lpDims :
    (∀ row ∈ (lpData L E).1, row.length = (lpData L E).2.2.length) ∧
      (lpData L E).2.1.length = (lpData L E).1.length := by
  constructor
  · intro row hrow
    simp only [lpData, List.mem_append, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨j, _, rfl⟩ | ⟨e, _, rfl⟩ <;> simp [jobRow, loadRow, lpData]
  · simp [lpData]
theorem lpC_eq : (lpData L E).2.2 = E.map fun _ => 1 := rfl
theorem lpC_length : (lpData L E).2.2.length = E.length := by simp [lpData]
theorem dot_row (hE : E.Nodup) (x : List ℚ) (hx : x.length = E.length) (P : ℕ × ℕ → Bool) :
    dot ((E.map fun e => if P e then (1 : ℤ) else 0).map (fun z : ℤ => (z : ℚ))) x =
      ((E.filter P).map (wOf E x)).sum := by
  unfold dot
  rw [List.map_map, sum_filter_map]
  have := zipWith_eq_map_wOf E hE x hx (fun e => (((if P e then (1 : ℤ) else 0 : ℤ)) : ℚ))
  rw [show ((fun z : ℤ => (z : ℚ)) ∘ fun e => if P e = true then (1 : ℤ) else 0) =
      (fun e => (((if P e then (1 : ℤ) else 0 : ℤ)) : ℚ)) from rfl, this]
  congr 1
  apply List.map_congr_left; intro e _; split_ifs <;> simp
theorem dot_obj (hE : E.Nodup) (x : List ℚ) (hx : x.length = E.length) :
    dot ((lpData L E).2.2.map (fun z : ℤ => (z : ℚ))) x = (E.map (wOf E x)).sum := by
  have h := dot_row E hE x hx (fun _ => true)
  simp only [if_true, List.filter_true] at h
  rw [lpC_eq, ← h]
theorem feas_iff (hE : E.Nodup) (x : List ℚ) :
    Feas (lpData L E).1 (lpData L E).2.1 (lpData L E).2.2.length x ↔
      x.length = E.length ∧ (∀ v ∈ x, 0 ≤ v) ∧
        ∀ i < L.2.length + E.length, ((E.filter (rowP L E i)).map (wOf E x)).sum ≤ (rowB L i : ℚ) := by
  unfold Feas
  rw [lpC_length]
  constructor
  · rintro ⟨hl, hnn, hrow⟩
    refine ⟨hl, hnn, fun i hi => ?_⟩
    have hi' : i < (lpData L E).1.length := by rw [lpA_length]; exact hi
    have := hrow i hi'
    rw [lpA_get L E i hi', lpB_get L E i hi', dot_row E hE x hl] at this
    exact this
  · rintro ⟨hl, hnn, hrow⟩
    refine ⟨hl, hnn, fun i hi => ?_⟩
    rw [lpA_get L E i hi, lpB_get L E i hi, dot_row E hE x hl]
    exact hrow i (by rw [lpA_length] at hi; exact hi)
end CoordBoundaries.Throughput.LM3
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
variable (L : LInst) (E : List (ℕ × ℕ))
theorem rowP_lt (i : ℕ) (h : i < L.2.length) : rowP L E i = fun e => decide (e.1 = i) := by
  funext e; simp [rowP, h]
theorem feas_rows (hE : E.Nodup) (x : List ℚ)
    (hF : Feas (lpData L E).1 (lpData L E).2.1 (lpData L E).2.2.length x) :
    x.length = E.length ∧ (∀ v ∈ x, 0 ≤ v) ∧
    (∀ j < L.2.length, ((E.filter fun e => decide (e.1 = j)).map (wOf E x)).sum ≤ 1) ∧
    (∀ e ∈ E, ((E.filter fun e' => covers L e' e.2).map (wOf E x)).sum ≤ (L.1 : ℚ)) := by
  obtain ⟨hl, hnn, hrow⟩ := (feas_iff L E hE x).mp hF
  refine ⟨hl, hnn, fun j hj => ?_, fun e he => ?_⟩
  · have := hrow j (by omega)
    rw [rowP_lt L E j hj] at this
    simpa [rowB, hj] using this
  · have hidx : E.idxOf e < E.length := List.idxOf_lt_length_iff.mpr he
    have := hrow (L.2.length + E.idxOf e) (by omega)
    have hP : rowP L E (L.2.length + E.idxOf e) = fun e' => covers L e' e.2 := by
      funext e'
      simp only [rowP, show ¬ (L.2.length + E.idxOf e < L.2.length) from by omega, if_false,
        Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
    rw [hP] at this
    simpa [rowB] using this
theorem feas_of (hE : E.Nodup) (x : List ℚ) (hl : x.length = E.length) (hnn : ∀ v ∈ x, 0 ≤ v)
    (hjob : ∀ j < L.2.length, ((E.filter fun e => decide (e.1 = j)).map (wOf E x)).sum ≤ 1)
    (hload : ∀ e ∈ E, ((E.filter fun e' => covers L e' e.2).map (wOf E x)).sum ≤ (L.1 : ℚ)) :
    Feas (lpData L E).1 (lpData L E).2.1 (lpData L E).2.2.length x := by
  refine (feas_iff L E hE x).mpr ⟨hl, hnn, fun i hi => ?_⟩
  by_cases h : i < L.2.length
  · rw [rowP_lt L E i h]; simpa [rowB, h] using hjob i h
  · have hi2 : i - L.2.length < E.length := by omega
    have hmem : E.getD (i - L.2.length) (0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hi2]; exact List.getElem_mem _
    have := hload _ hmem
    have hP : rowP L E i = fun e' => covers L e' (E.getD (i - L.2.length) (0, 0)).2 := by
      funext e'; simp [rowP, h]
    rw [hP]; simpa [rowB, h] using this
theorem wOf_nonneg (x : List ℚ) (hnn : ∀ v ∈ x, 0 ≤ v) (e : ℕ × ℕ) : 0 ≤ wOf E x e := by
  unfold wOf
  by_cases h : E.idxOf e < x.length
  · rw [List.getD_eq_getElem _ _ h]; exact hnn _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
theorem obj_le_n (hE : CandOK L E) (x : List ℚ)
    (hF : Feas (lpData L E).1 (lpData L E).2.1 (lpData L E).2.2.length x) :
    dot ((lpData L E).2.2.map (fun z : ℤ => (z : ℚ))) x ≤ L.2.length := by
  obtain ⟨hl, hnn, hjob, -⟩ := feas_rows L E hE.1 x hF
  rw [dot_obj L E hE.1 x hl, sum_by_key E Prod.fst L.2.length (fun e he => (hE.2 e he).1)]
  calc ∑ j ∈ Finset.range L.2.length, ((E.filter fun e => decide (e.1 = j)).map (wOf E x)).sum
      ≤ ∑ _j ∈ Finset.range L.2.length, (1 : ℚ) :=
        Finset.sum_le_sum fun j hj => hjob j (Finset.mem_range.mp hj)
    _ = L.2.length := by simp
theorem sum_indicator (l : List (ℕ × ℕ)) (S : List (ℕ × ℕ)) :
    (l.map fun e => if e ∈ S then (1 : ℚ) else 0).sum = (l.filter fun e => decide (e ∈ S)).length := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : a ∈ S <;> simp [List.filter_cons, h, ih]; ring
def xS (S : List (ℕ × ℕ)) : List ℚ := E.map fun e => if e ∈ S then (1 : ℚ) else 0
theorem xS_feas (hE : CandOK L E) (S : List (ℕ × ℕ)) (hSE : ∀ e ∈ S, e ∈ E)
    (hS : (S.map Prod.fst).Nodup)
    (hcov : ∀ t, (S.filter fun e => covers L e t).length ≤ L.1) :
    Feas (lpData L E).1 (lpData L E).2.1 (lpData L E).2.2.length (xS E S) ∧
      (S.length : ℚ) ≤ dot ((lpData L E).2.2.map (fun z : ℤ => (z : ℚ))) (xS E S) := by
  have hl : (xS E S).length = E.length := by simp [xS]
  have hw : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e ∈ E) →
      (l.map (wOf E (xS E S))).sum = (l.filter fun e => decide (e ∈ S)).length := by
    intro l hl'
    rw [← sum_indicator]
    congr 1
    apply List.map_congr_left; intro e he
    simp only [wOf, xS]; rw [getD_idxOf_map E _ _ (hl' e he)]
  have hnodupS : S.Nodup := List.Nodup.of_map _ hS
  refine ⟨feas_of L E hE.1 _ hl ?_ ?_ ?_, ?_⟩
  · intro v hv; simp only [xS, List.mem_map] at hv; obtain ⟨e, _, rfl⟩ := hv; split_ifs <;> norm_num
  · intro j _
    rw [hw _ (fun e he => (List.mem_filter.mp he).1)]
    have := length_le_one_of_key ((E.filter fun e => decide (e.1 = j)).filter fun e => decide (e ∈ S))
      S Prod.fst j ((hE.1.filter _).filter _) hS (fun e he => by
        simp only [List.mem_filter, decide_eq_true_eq] at he; exact ⟨he.2, he.1.2⟩)
    exact_mod_cast this
  · intro e _
    rw [hw _ (fun e he => (List.mem_filter.mp he).1)]
    have h1 := length_le_of_nodup_subset ((E.filter fun e' => covers L e' e.2).filter fun e => decide (e ∈ S))
      (S.filter fun e' => covers L e' e.2) ((hE.1.filter _).filter _) (fun e' he' => by
        simp only [List.mem_filter, decide_eq_true_eq] at he' ⊢; exact ⟨he'.2, he'.1.2⟩)
    have h2 := hcov e.2
    exact_mod_cast h1.trans h2
  · rw [dot_obj L E hE.1 _ hl, hw E (fun e he => he)]
    have := length_le_of_nodup_subset S (E.filter fun e => decide (e ∈ S)) hnodupS
      (fun e he => by simp [hSE e he, he])
    exact_mod_cast this
end CoordBoundaries.Throughput.LM3
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
variable (L : LInst) (E : List (ℕ × ℕ)) (sol : List (ℕ × ℕ))
def aOf (e : ℕ × ℕ) : ℕ := (aLof sol).getD (E.idxOf e) 0
theorem Qof_pos (hpos : ∀ e ∈ sol, 0 < e.2) : 0 < Qof sol := by
  unfold Qof
  apply List.prod_pos
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨e, he, rfl⟩ := ha
  exact hpos e he
theorem aOf_div (hpos : ∀ e ∈ sol, 0 < e.2) (hlen : sol.length = E.length) {e : ℕ × ℕ}
    (he : e ∈ E) : ((aOf E sol e : ℕ) : ℚ) / (Qof sol : ℚ) = wOf E (toQ sol) e := by
  have hi : E.idxOf e < E.length := List.idxOf_lt_length_iff.mpr he
  have hi' : E.idxOf e < sol.length := by omega
  unfold aOf wOf aLof toQ
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ (by simpa using hi')]
  simp only [List.getElem_map]
  set p := sol[E.idxOf e] with hp
  have hpmem : p ∈ sol := List.getElem_mem _
  have hden : 0 < p.2 := hpos p hpmem
  have hdvd : p.2 ∣ Qof sol := List.dvd_prod (List.mem_map.mpr ⟨p, hpmem, rfl⟩)
  have hQ : (0 : ℚ) < Qof sol := by exact_mod_cast Qof_pos sol hpos
  rw [Nat.cast_mul, Nat.cast_div hdvd (by exact_mod_cast hden.ne')]
  have : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  field_simp
theorem zip_aL (hE : E.Nodup) (hlen : sol.length = E.length) :
    List.zip E (aLof sol) = E.map fun e => (e, aOf E sol e) := by
  apply List.ext_getElem
  · simp [aLof, hlen]
  · intro i h1 h2
    simp only [List.getElem_zip, List.getElem_map, aOf]
    congr 1
    rw [List.Nodup.idxOf_getElem hE, List.getD_eq_getElem]
theorem wtL_eq (hE : E.Nodup) (hlen : sol.length = E.length) :
    wtL (E, aLof sol, Qof sol) = wtLM E (Qof sol) 20 (aOf E sol) := by
  funext hist
  unfold wtL wtLM opts
  simp only
  rw [zip_aL E sol hE hlen, List.filter_map]
  simp only [List.map_map, Function.comp_def]
theorem feasB_length (s : LSched) (h : feasB L s = true) : s.length ≤ L.2.length := by
  unfold feasB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hall⟩, -⟩ := h
  have h1 : (s.map (·.1)).length ≤ (List.range L.2.length).length :=
    length_le_of_nodup_subset _ _ hnd (fun j hj => by
      simp only [List.mem_map] at hj
      obtain ⟨t, ht, rfl⟩ := hj
      have := hall t ht
      exact List.mem_range.mpr this.1.1.1)
  simpa using h1
end CoordBoundaries.Throughput.LM3
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM3
open Alg Smp LM LPS
variable (L : LInst) (E : List (ℕ × ℕ)) (sol : List (ℕ × ℕ))
theorem sum_map_div (l : List (ℕ × ℕ)) (Q : ℚ) (f : ℕ × ℕ → ℕ) :
    (l.map fun e => (f e : ℚ) / Q).sum = ((l.map f).sum : ℚ) / Q := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]
theorem lpfeas_aOf (hE : CandOK L E) (hpos : ∀ e ∈ sol, 0 < e.2)
    (hF : Feas (lpData L E).1 (lpData L E).2.1 (lpData L E).2.2.length (toQ sol)) :
    LPFeasLM L E (fun e => (aOf E sol e : ℚ) / Qof sol) := by
  obtain ⟨hl, hnn, hjob, hload⟩ := feas_rows L E hE.1 (toQ sol) hF
  have hlen : sol.length = E.length := by simpa [toQ] using hl
  have hcongr : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e ∈ E) →
      (l.map fun e => (aOf E sol e : ℚ) / Qof sol) = l.map (wOf E (toQ sol)) := by
    intro l hl'
    apply List.map_congr_left; intro e he; exact aOf_div E sol hpos hlen (hl' e he)
  refine ⟨fun e => by positivity, fun j => ?_, fun e he => ?_⟩
  · rw [hcongr _ (fun e he => (List.mem_filter.mp he).1)]
    by_cases hj : j < L.2.length
    · exact hjob j hj
    · have : (E.filter fun e => decide (e.1 = j)) = [] := by
        rw [List.filter_eq_nil_iff]; intro e he; have := (hE.2 e he).1; simp; omega
      rw [this]; simp
  · unfold loadAt
    rw [hcongr _ (fun e he => (List.mem_filter.mp he).1)]
    exact hload e he
theorem wt_ok (hE : CandOK L E) (Q D : ℕ) (a : ℕ × ℕ → ℕ) (hQ : 0 < Q) (hD : 1 ≤ D)
    (hx : LPFeasLM L E (fun e => (a e : ℚ) / Q)) (hist : List ℕ) :
    0 < (wtLM E Q D a hist).sum ∧ (wtLM E Q D a hist).length ≤ E.length + 1 := by
  constructor
  · have hs : ((opts E hist.length).map a).sum ≤ Q := by
      have := hx.2.1 hist.length
      have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
      have h2 : ((opts E hist.length).map fun e => (a e : ℚ) / Q).sum =
          (((opts E hist.length).map a).sum : ℚ) / Q := by
        exact sum_map_div _ _ _
      unfold opts at h2
      rw [h2, div_le_one hQ'] at this
      exact_mod_cast this
    unfold wtLM
    rw [List.sum_append]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have : (D - 1) * ((opts E hist.length).map a).sum ≤ (D - 1) * Q := Nat.mul_le_mul_left _ hs
    have h3 : (D - 1) * Q + Q = D * Q := by
      cases D with
      | zero => omega
      | succ d => simp [Nat.succ_mul]
    omega
  · unfold wtLM opts
    simp only [List.length_append, List.length_map, List.length_singleton]
    have := List.length_filter_le (fun e : ℕ × ℕ => decide (e.1 = hist.length)) E
    omega
end CoordBoundaries.Throughput.LM3
end


