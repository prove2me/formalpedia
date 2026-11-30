-- Prove2me | Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PairingNormalisingConstantLogLeBound
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PairingNormalisingConstantLogLeBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:27:00.111884+00:00
-- url     : https://prove2.me/theorems/219f7968-febf-4423-a413-4a8095c91bd6
-- title:
--   Pairing Normalising Constant Log Le Bound
-- statement:
--   Definitions and structural lemmas for Pairing Normalising Constant Log Le Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PairingNormalisingConstantLogLeBound.lean

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockNormExtremalVectorEqBoundedNatStatement
import Definitions.hex_44.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogFactorialPowMulFactorialPowLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
namespace GlobalTheory
end GlobalTheory


