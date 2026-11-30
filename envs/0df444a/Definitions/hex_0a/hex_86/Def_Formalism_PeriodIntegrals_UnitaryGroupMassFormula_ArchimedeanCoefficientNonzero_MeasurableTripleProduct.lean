-- Prove2me | Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:07.850171+00:00
-- url     : https://prove2.me/theorems/0a8604e2-5d04-536e-929c-b42af321670f
-- title:
--   Measurable Triple Product
-- statement:
--   Definitions and structural lemmas for Measurable Triple Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/MeasurableTripleProduct.lean

import Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
namespace PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}
def invT (x : Mt k r) : Mt k r := ((Matrix.of x)⁻¹ : Mat k r)
def mul3 (p : Mt k r × Mt k r × Mt k r) : Mt k r := (Matrix.of p.1 * Matrix.of p.2.1 * Matrix.of p.2.2 : Mat k r)
def aDilT (t : ℝ) : Mt k r := aDil k r t
def limDil (p : ℝ × (Mt k r × Mt k r)) : ℝ × (Mt k r × Mt k r) :=
  (p.1, (p.2.1, conjM (aDil k r p.1) p.2.2))
end PI.BICNZ


