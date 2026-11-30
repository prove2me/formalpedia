-- Prove2me | solution 1 for CycSplitWork.char_eq_sum_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:47:13.876046+00:00
-- url     : https://prove2.me/submissions/00ded784-273f-442c-921e-ebdcece70fba

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
import Theorems.hex_17.hex_84.Thm_CycSplitWork_hasIrreducibleDecomposition_of_finrank_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
namespace CycSplitWork
open scoped BigOperators
section
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]
private theorem sum_fin_length_get_eq_map_sum {M : Type} [AddCommMonoid M] {α : Type} (l : List α) (f : α → M) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    show ∑ i : Fin (l.length + 1), f ((a :: l).get i) = _
    rw [Fin.sum_univ_succ]
    rfl
end
end CycSplitWork
end

set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]
namespace CycSplitWork
theorem _root_.solution {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (σ : Representation L G V) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (τ : (i : Fin r) → Representation L G (Fin (d i) → L)),
      (∀ i, (τ i).IsIrreducible) ∧ ∀ g : G, σ.character g = ∑ i, (τ i).character g := by
  obtain ⟨l, hl, hch⟩ := hasIrreducibleDecomposition_of_finrank_eq _ V σ rfl
  refine ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2, fun i => hl _ (by simp), fun g => ?_⟩
  rw [hch g]
  exact (sum_fin_length_get_eq_map_sum l (fun x => x.2.character g)).symm
end CycSplitWork
