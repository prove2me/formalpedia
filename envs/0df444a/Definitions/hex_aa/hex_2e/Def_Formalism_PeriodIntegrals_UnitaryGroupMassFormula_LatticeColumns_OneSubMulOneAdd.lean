-- Prove2me | Definitions.hex_aa.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_OneSubMulOneAdd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:37:14.574449+00:00
-- url     : https://prove2.me/theorems/aa2efeac-04c6-52b0-a584-d6b1d8e2b5b4
-- title:
--   One Sub Mul One Add
-- statement:
--   Definitions and structural lemmas for One Sub Mul One Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/OneSubMulOneAdd.lean

import Definitions.hex_0e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {K : Type} [Field K] (O : Subring K) {r k : ℕ}
end PIW.MassDataColumns


