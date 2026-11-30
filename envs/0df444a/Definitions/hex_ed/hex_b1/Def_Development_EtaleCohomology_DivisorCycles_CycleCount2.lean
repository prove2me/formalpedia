-- Prove2me | Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
-- name    : Development_EtaleCohomology_DivisorCycles_CycleCount2
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:48:22.437902+00:00
-- url     : https://prove2.me/theorems/edb15199-34de-563d-98b7-57f3a943e19f
-- title:
--   Cycle Count2
-- statement:
--   Definitions and structural lemmas for Cycle Count2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
namespace LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
def fixSp (P : Mat C N) : Submodule C (Fin N → C) where
  carrier := {u | P *ᵥ u = u}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mulVec_add, ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c u hu
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mulVec_smul, hu]
end LateralTheory.DivDb.CycleCount₂


