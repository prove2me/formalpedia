-- Prove2me | solution 2 for LateralTheory.DivDb.TangentIndexDvd.mem_img
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:17.715888+00:00
-- url     : https://prove2.me/submissions/22cc016e-4a93-47a9-a40b-5011d012529a

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_31.hex_37.Def_Development_EtaleCohomology_DivisorCycles_TangentIndexDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.TangentIndexDvd
variable {C : Type} [Field C] {N : ℕ}
theorem solution {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin N) C) (U : Subgroup Γ) (x : Mat C N) :
    x ∈ img ρ U ↔ ∃ u ∈ U, ((ρ u : GL (Fin N) C) : Mat C N) = x := by 
  exact Iff.rfl
