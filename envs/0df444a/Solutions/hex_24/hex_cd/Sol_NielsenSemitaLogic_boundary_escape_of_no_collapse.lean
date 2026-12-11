-- Prove2me | solution 1 for NielsenSemitaLogic.boundary_escape_of_no_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:19:11.417325+00:00
-- url     : https://prove2.me/submissions/6cd81b98-61a0-4a8d-8253-35347b4dbe38

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
open NielsenSemitaLogic

theorem solution {X : Type} {L : LevinCover X}
    (h_no_col : ¬ UniformCollapse L)
    (E : SATEncoding L) (C : CompactClosure E) :
    ∃ x ∈ C.F, (∀ φ : X, E.encode φ ≠ x) ∧ ∀ k : ℕ, x ∉ E.openStage k := by
  let _ := E.top
  have hmono : Monotone E.openStage := monotone_nat_of_le_succ E.openStage_nested
  have key : ∀ (hcov : CoversClosure E C), UniformCollapse L := by
    intro hcov
    obtain ⟨K, hK⟩ := C.isCompact.elim_directed_cover E.openStage
      (fun k => E.openStage_isOpen k) hcov hmono.directed_le
    exact ⟨K, fun φ => (E.encode_respects K φ).2 (hK (C.contains_image φ))⟩
  have key2 : NoBoundaryEscape E C → UniformCollapse L := by
    intro h
    apply key
    intro x hx
    by_cases hx2 : ∃ φ, E.encode φ = x
    · obtain ⟨φ, rfl⟩ := hx2
      obtain ⟨k, hk⟩ := L.exhaustive φ
      exact Set.mem_iUnion.2 ⟨k, (E.encode_respects k φ).1 hk⟩
    · push_neg at hx2
      exact Set.mem_iUnion.2 (h x hx hx2)
  by_contra hcon
  apply h_no_col
  apply key2
  intro x hx hx2
  by_contra hk
  push_neg at hk
  exact hcon ⟨x, hx, hx2, hk⟩
