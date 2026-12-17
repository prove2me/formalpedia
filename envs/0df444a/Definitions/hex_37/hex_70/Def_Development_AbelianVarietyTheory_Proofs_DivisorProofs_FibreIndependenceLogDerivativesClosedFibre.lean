-- Prove2me | Definitions.hex_37.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIndependenceLogDerivativesClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIndependenceLogDerivativesClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:44:05.141563+00:00
-- url     : https://prove2.me/theorems/377097fa-9701-5b09-a8c6-3d7f2f8c0e05
-- title:
--   Fibre Independence Log Derivatives Closed Fibre
-- statement:
--   Definitions and structural lemmas for Fibre Independence Log Derivatives Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIndependenceLogDerivativesClosedFibre.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTranslateCoefficientsZero
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTanBasisOfUniqueCombination
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompProdOfFn
import Definitions.hex_05.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberUnitTranslateEqIdFieldPointsStatement
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstOrderTranslationFormulaGermsStatement
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationDlogCocycleCoboundaryClosedFibreCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FibreIndep
open MonObj
end GlobalTheory.FibreIndep


