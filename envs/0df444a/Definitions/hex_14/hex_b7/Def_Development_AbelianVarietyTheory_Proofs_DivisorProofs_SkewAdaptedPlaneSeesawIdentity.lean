-- Prove2me | Definitions.hex_14.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneSeesawIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneSeesawIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:11.410356+00:00
-- url     : https://prove2.me/theorems/14b7b72b-4285-5e74-8e1b-4783447172ef
-- title:
--   Skew Adapted Plane Seesaw Identity
-- statement:
--   Definitions and structural lemmas for Skew Adapted Plane Seesaw Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlaneSeesawIdentity.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairExtensionEigenStatement
import Definitions.hex_2d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairThetaIntegralStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairLocalFactorStatement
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
namespace GlobalTheory.MixWTorus
end GlobalTheory.MixWTorus


