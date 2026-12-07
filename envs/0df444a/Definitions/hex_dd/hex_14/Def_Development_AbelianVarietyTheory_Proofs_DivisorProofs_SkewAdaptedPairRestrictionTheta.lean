-- Prove2me | Definitions.hex_dd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairRestrictionTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairRestrictionTheta
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:23:15.983493+00:00
-- url     : https://prove2.me/theorems/dd14d350-929f-5aa8-b609-f4cac099f357
-- title:
--   Skew Adapted Pair Restriction Theta
-- statement:
--   Definitions and structural lemmas for Skew Adapted Pair Restriction Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairRestrictionTheta.lean

import Mathlib
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_8c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelicStatement
import Definitions.hex_12.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicEmbeddedVanishesAdelicStatement
import Definitions.hex_62.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlaneStatement
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDimensionBoundStatement
import Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalModelCoordinatesStatement
import Definitions.hex_f6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExistsStatement
import Definitions.hex_c3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpaceStatement
import Definitions.hex_8b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticInjectivePlaneCoordinatesStatement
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
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.MixedLagr
end GlobalTheory.MixedLagr
end


