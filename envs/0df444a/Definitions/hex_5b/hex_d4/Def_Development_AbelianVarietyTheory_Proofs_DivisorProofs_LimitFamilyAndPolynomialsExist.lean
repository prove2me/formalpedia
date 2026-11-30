-- Prove2me | Definitions.hex_5b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyAndPolynomialsExist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyAndPolynomialsExist
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:22.954869+00:00
-- url     : https://prove2.me/theorems/5bd44cf5-74e0-556d-8c54-21d76d85b267
-- title:
--   Limit Family And Polynomials Exist
-- statement:
--   Definitions and structural lemmas for Limit Family And Polynomials Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LimitFamilyAndPolynomialsExist.lean

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
import Definitions.hex_6e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CauchyLogSqrtTendstoStatement
import Definitions.hex_4f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyExistsOfCauchyStatement
import Definitions.hex_09.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
namespace GlobalTheory.Mean4O
variable {D : D7} {Y : ShimX D.what₂.Tau}
def wtPart : (Option (D.what₂.Tau × Fin Y.N) → ℝ) →ₗ[ℝ] Wt Y where
  toFun x τ i := x (some (τ, i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end GlobalTheory.Mean4O


