-- Prove2me | solution 1 for sudoku16_xor_deleting_k_of_the_85_clues_leaves_at_least_k_plus_one_completions
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:31:27.632626+00:00
-- url     : https://prove2.me/submissions/2e02f30a-d59e-4930-a27c-da10e46461e6

import Theorems.hex_8d.hex_89.Thm_sudoku16_xor_each_of_85_specific_clues_is_indispensable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace XORDeletion
private def clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
private def place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
private def grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)

private theorem gridBound : (List.range 256).all (fun p => decide (grid p < 16)) = true := by decide +kernel
private theorem gridValid : (List.range 48).all (fun h => decide (((List.range 16).map (fun j => grid (place h j))).Nodup)) = true := by decide +kernel
theorem _root_.solution :
    let clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
    let place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
    let grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
    ∀ removed : Finset Nat, removed ⊆ clues.toFinset →
      ∃ boards : Fin (removed.card + 1) → Nat → Nat,
        Function.Injective (fun i (p : Fin 256) => boards i p.val) ∧
        ∀ i, (∀ p < 256, boards i p < 16) ∧
          (∀ h < 48, ((List.range 16).map (fun j => boards i (place h j))).Nodup) ∧
          ∀ q ∈ clues, q ∉ removed → boards i q = grid q := by
  change ∀ removed : Finset Nat, removed ⊆ clues.toFinset → _
  intro removed inside
  classical
  have belongs (r : ↥removed) : r.val ∈ clues := List.mem_toFinset.mp (inside r.property)
  have small (r : ↥removed) : r.val < 256 := by
    have allSmall : clues.all (fun p => decide (p < 256)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp allSmall _ (belongs r))
  have ess := sudoku16_xor_each_of_85_specific_clues_is_indispensable
  change clues.toFinset.card = 85 ∧ _ at ess
  let alt (r : ↥removed) : Nat → Nat := Classical.choose (ess.2 r.val (belongs r))
  have spec (r : ↥removed) := Classical.choose_spec (ess.2 r.val (belongs r))
  let board : Option ↥removed → Nat → Nat := fun o => o.elim grid alt
  have inject : Function.Injective (fun i (p : Fin 256) => board i p.val) := by
    intro i j eq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some b =>
        have same := congrFun eq (⟨b.val,small b⟩ : Fin 256)
        exact False.elim ((spec b).2.2.1 same.symm)
    | some a =>
      cases j with
      | none =>
        have same := congrFun eq (⟨a.val,small a⟩ : Fin 256)
        exact False.elim ((spec a).2.2.1 same)
      | some b =>
        by_cases ab : a = b
        · rw [ab]
        · have ne : a.val ≠ b.val := fun h => ab (Subtype.ext h)
          have same : alt a a.val = alt b a.val := congrFun eq (⟨a.val,small a⟩ : Fin 256)
          exact False.elim ((spec a).2.2.1 (same.trans ((spec b).2.2.2 _ (belongs a) ne)))
  let lab : Fin (removed.card+1) ≃ Option ↥removed := Fintype.equivOfCardEq (by simp)
  refine ⟨fun i => board (lab i), inject.comp lab.injective, ?_⟩
  intro i
  dsimp only
  generalize lab i = o
  cases o with
  | none =>
    refine ⟨?_, ?_, fun _ _ _ => rfl⟩
    · intro p hp
      exact of_decide_eq_true (List.all_eq_true.mp gridBound p (List.mem_range.mpr hp))
    · intro h hh
      exact of_decide_eq_true (List.all_eq_true.mp gridValid h (List.mem_range.mpr hh))
  | some r =>
    refine ⟨fun p _ => (spec r).1 p, (spec r).2.1, ?_⟩
    intro q hq outside
    exact (spec r).2.2.2 q hq (fun eq => outside (eq ▸ r.property))
end XORDeletion
#print axioms solution
