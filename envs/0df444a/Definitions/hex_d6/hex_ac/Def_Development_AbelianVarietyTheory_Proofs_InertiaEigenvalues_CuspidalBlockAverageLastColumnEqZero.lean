-- Prove2me | Definitions.hex_d6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalBlockAverageLastColumnEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalBlockAverageLastColumnEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:31:12.839221+00:00
-- url     : https://prove2.me/theorems/d6ac5e93-4967-5d15-b213-3c7be200bf11
-- title:
--   Cuspidal Block Average Last Column Eq Zero
-- statement:
--   Definitions and structural lemmas for Cuspidal Block Average Last Column Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalBlockAverageLastColumnEqZero.lean

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep MeasureTheory
namespace GlobalTheory.CuspGeneric
def cuspBlockIndexEquivLastColumnIndex (a r : ℕ) : BlockIx a r ≃ UnipotentBlockColumnIndex a r (a - 1) where
  toFun p := ⟨p.1, p.2.1, p.2.2, by have := p.1.2.isLt; omega⟩
  invFun q := ⟨q.1, q.2.1, q.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
end GlobalTheory.CuspGeneric


