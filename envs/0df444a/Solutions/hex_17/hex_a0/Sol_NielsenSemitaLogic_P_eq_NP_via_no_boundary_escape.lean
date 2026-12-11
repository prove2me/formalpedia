-- Prove2me | solution 1 for NielsenSemitaLogic.P_eq_NP_via_no_boundary_escape
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:22:21.546121+00:00
-- url     : https://prove2.me/submissions/10d7f287-560f-4e72-8fef-be2718e32528

import Mathlib
import Definitions.hex_1c.hex_32.Def_NS_Complexity
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
open NielsenSemitaLogic
theorem solution {X : Type} (M : ComplexityModel)
    (h_cook_levin : M.SAT ∈ ClassP M → PEqNP M)
    (L : LevinCover X)
    (h_bridge : UniformCollapse L → M.SAT ∈ ClassP M)
    (E : SATEncoding L) (C : CompactClosure E)
    (h_no_esc : NoBoundaryEscape E C) : PEqNP M := by
  apply h_cook_levin
  apply h_bridge
  let _ := E.top
  have hmono : Monotone E.openStage := monotone_nat_of_le_succ E.openStage_nested
  have hcov : CoversClosure E C := by
    intro x hx
    by_cases hx2 : ∃ φ, E.encode φ = x
    · obtain ⟨φ, rfl⟩ := hx2
      obtain ⟨k, hk⟩ := L.exhaustive φ
      exact Set.mem_iUnion.2 ⟨k, (E.encode_respects k φ).1 hk⟩
    · push Not at hx2
      exact Set.mem_iUnion.2 (h_no_esc x hx hx2)
  obtain ⟨K, hK⟩ := C.isCompact.elim_directed_cover E.openStage
    (fun k => E.openStage_isOpen k) hcov hmono.directed_le
  exact ⟨K, fun φ => (E.encode_respects K φ).2 (hK (C.contains_image φ))⟩
