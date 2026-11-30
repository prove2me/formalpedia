-- Prove2me | Definitions.hex_56.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_PolarizationBihomogeneous
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_PolarizationBihomogeneous
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T23:12:07.950984+00:00
-- url     : https://prove2.me/theorems/564b3d1c-6a7d-47e2-8a3b-fd394c6f3e72
-- title:
--   Polarization Bihomogeneous
-- statement:
--   Definitions and structural lemmas for Polarization Bihomogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PolynomialDifferentialWords/PolarizationBihomogeneous.lean

import Definitions.hex_a5.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_KappaRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finsupp
noncomputable section
namespace PI.OpWords
def va (k : ℕ) (a : Fin k) : Fin k ⊕ Fin k → ℤ :=
  Sum.elim (fun i => if i = a then 1 else 0) (fun i => if i = a then -1 else 0)
end PI.OpWords


