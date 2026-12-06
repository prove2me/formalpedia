-- Prove2me | Definitions.hex_4d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAtInfinityAdeleWithComplexCompone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAtInfinityAdeleWithComplexCompone
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:21:57.117459+00:00
-- url     : https://prove2.me/theorems/4dad2f03-e8f0-5879-a7c8-7184116029cc
-- title:
--   Exists Supported At Infinity Adele With Complex Compone
-- statement:
--   Definitions and structural lemmas for Exists Supported At Infinity Adele With Complex Compone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedAtInfinityAdeleWithComplexCompone.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionConjOfPosDef
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.RealLift
end GlobalTheory.RealLift


