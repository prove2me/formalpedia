-- Prove2me | Definitions.hex_8e.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BiadditiveCubes_ConstantCoeffLogEqZero
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:33:10.530707+00:00
-- url     : https://prove2.me/theorems/8e93611e-8d9d-47ec-bcec-4dc589bbc19c
-- title:
--   Constant Coeff Log Eq Zero
-- statement:
--   Definitions and structural lemmas for Constant Coeff Log Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BiadditiveCubes/ConstantCoeffLogEqZero.lean

import Mathlib
import Definitions.hex_6f.hex_a8.Def_Formalism_PeriodIntegrals_BiaddOfCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace PI.BiaddOfCubeWork
open PI.BiaddOfCube
variable {p : ℕ} [Fact p.Prime]
variable {σ : Type*}
end PI.BiaddOfCubeWork


