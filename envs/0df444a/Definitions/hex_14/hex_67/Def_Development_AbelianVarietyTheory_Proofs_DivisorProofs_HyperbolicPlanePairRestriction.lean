-- Prove2me | Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlanePairRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:31:27.122484+00:00
-- url     : https://prove2.me/theorems/14674f5a-5ea8-51f6-b7c4-80ef4af35a6b
-- title:
--   Hyperbolic Plane Pair Restriction
-- statement:
--   Definitions and structural lemmas for Hyperbolic Plane Pair Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlanePairRestriction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalSupportCommonDenominator
import Definitions.hex_c3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleMovedHeisenbergLatticePolynomialHeigh
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_25.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorStandardCharTrivial
import Definitions.hex_dc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentTenth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
namespace GlobalTheory.EvPtDenom
end GlobalTheory.EvPtDenom


