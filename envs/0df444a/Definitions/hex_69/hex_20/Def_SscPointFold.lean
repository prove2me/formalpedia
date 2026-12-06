-- Prove2me | Definitions.hex_69.hex_20.Def_SscPointFold
-- name    : SscPointFold
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:50.302643+00:00
-- url     : https://prove2.me/theorems/69206fae-4be6-50ca-9fd3-d4fa0c174c40
-- title:
--   Accumulation of all feasible mode tuples
-- statement:
--   Identify the fold executed by the mode cursor with the sample value, including the sum and digit bounds.

import Definitions.hex_51.hex_b3.Def_SscGridTrace
import Definitions.hex_d2.hex_36.Def_SscBlockWords

namespace Ssc.D1.PointFold

open WordCode WordFunction WordRecords NodeStore NodeFrame NodeMoves

def tiers (x : Parameters) (N : Node) (t : ℕ) := GlobalModeTape.tiers (count x N t) (v x N t)
def budget (x : Parameters) (N : Node) (t : ℕ) := v x N t-1
def choices (x : Parameters) (N : Node) (t : ℕ) := exponentLists (tiers x N t) (budget x N t)
def frontierRoom (x : Parameters) (N : Node) (t : ℕ) := ModeCursorTape.allowance (tiers x N t).length (tiers x N t).sum (budget x N t)

private theorem limits (ts : List ℕ) (b : ℕ) (xs : List ℕ) (member : xs∈exponentLists ts b) :
    xs.length=ts.length ∧ xs.sum≤b := by
  induction ts generalizing b xs with
  | nil =>
    have eq : xs=[] := List.mem_singleton.mp member
    simp [eq]
  | cons j ts ih =>
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp member
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hs
    obtain ⟨len,small⟩ := ih _ _ hy
    have allowed : a≤b/(j+1) := by have := List.mem_range.mp ha; omega
    have price : (j+1)*a≤b := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mp allowed
    have enough : a≤(j+1)*a := Nat.le_mul_of_pos_left a (Nat.succ_pos j)
    exact ⟨congrArg (·+1) len,by change a+ys.sum≤b; omega⟩

theorem choiceSize {x N t xs} (member : xs∈choices x N t) :
    xs.length=count x N t ∧ xs.sum≤budget x N t := by
  obtain ⟨len,price⟩ := limits _ _ xs member
  exact ⟨by simpa only [tiers,GlobalModeTape.tiers,List.length_map,List.length_range] using len,price⟩

theorem digitsSmall {x N t xs} (member : xs∈choices x N t) : (ModeCursorTape.nums xs).length≤2*budget x N t+count x N t := by
  obtain ⟨dim,cost⟩ := choiceSize member
  rw [ModeCursorTape.numLength,dim]; omega

theorem eachSmall {x N t xs} (member : xs∈choices x N t) {y} (elt : y∈xs) : y≤budget x N t := by
  have one : ∀ys : List ℕ,y∈ys→y≤ys.sum := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      intro h
      rcases List.mem_cons.mp h with rfl|mem
      · simp
      · exact (ih mem).trans (Nat.le_add_left _ _)
  exact (one _ elt).trans (choiceSize member).2

theorem term {x N t} (child : List ℕ→Fin 64→Word) {xs} (mem : xs∈choices x N t) :
    ModeTrace.term x N t child xs=SampleStream.term x.modulus (v x N t) x.levels xs (child xs) := by
  unfold ModeTrace.term SampleStream.term
  rw [GroupTrace.all_,seed,←(choiceSize mem).1]
  rfl

private theorem foldEq {A B : Type} (xs : List A) (f g : B→A→B) (eq : ∀y∈xs,∀a,f a y=g a y) (w : B) :
    xs.foldl f w=xs.foldl g w := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons,eq y List.mem_cons_self]
    exact ih (fun i hi=>eq i (List.mem_cons_of_mem _ hi)) _

theorem value {x N t} (child : List ℕ→Fin 64→Word) :
    (choices x N t).foldl (ModeTrace.addTerm x N t child) (zero x N t)=
    SampleStream.value x.modulus (v x N t) x.levels (count x N t) child :=
  foldEq _ _ _ (fun xs mem w=>congrArg (accumulate x N t w) (term child mem)) _

theorem initialPending (ts : List ℕ) (b : ℕ) :
    ModeCursor.pending [ModeCursor.initial ts b]=exponentLists ts b := by
  simp [ModeCursor.pending,ModeCursor.contribution,ModeCursor.initial]

theorem initialWork (ts : List ℕ) (b : ℕ) :
    ModeCursor.work [ModeCursor.initial ts b]=prefixCount ts b := by simp [ModeCursor.work,ModeCursor.initial]

end Ssc.D1.PointFold


