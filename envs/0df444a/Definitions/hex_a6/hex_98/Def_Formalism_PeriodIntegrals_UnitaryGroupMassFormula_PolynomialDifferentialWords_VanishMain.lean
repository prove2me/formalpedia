-- Prove2me | Definitions.hex_a6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_VanishMain
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_VanishMain
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T23:14:15.600007+00:00
-- url     : https://prove2.me/theorems/a698a6e6-377e-4d19-9c5d-50e9101f9804
-- title:
--   Vanish Main
-- statement:
--   Definitions and structural lemmas for Vanish Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PolynomialDifferentialWords/VanishMain.lean

import Definitions.hex_f7.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_VanishExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace PI.OpWords
variable {K : Type} [Field K] [CharZero K] {k : ℕ}
end PI.OpWords


