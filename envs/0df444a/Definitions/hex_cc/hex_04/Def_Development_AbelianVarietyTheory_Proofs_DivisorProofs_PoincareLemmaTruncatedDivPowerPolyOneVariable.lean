-- Prove2me | Definitions.hex_cc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareLemmaTruncatedDivPowerPolyOneVariable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareLemmaTruncatedDivPowerPolyOneVariable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:57:17.716748+00:00
-- url     : https://prove2.me/theorems/cc04655e-905e-5365-ac0d-5da62cc178b0
-- title:
--   Poincare Lemma Truncated Div Power Poly One Variable
-- statement:
--   Definitions and structural lemmas for Poincare Lemma Truncated Div Power Poly One Variable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareLemmaTruncatedDivPowerPolyOneVariable.lean

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_15.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilProperties
import Definitions.hex_a7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAndAugmentationMap
import Definitions.hex_30.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerLinEMulE
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfIsStd
import Definitions.hex_e4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerPolyAlgebraHomotopyIdentityStatement
import Definitions.hex_ee.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationHomotopyOperatorFiltrationPropertiesStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamAlgebraQuotientRingSurjectiveAndKernelStatement
import Definitions.hex_ae.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientDividedPowerFiltrationCompatibleFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
namespace GlobalTheory.PDForm.Poincare
end GlobalTheory.PDForm.Poincare


