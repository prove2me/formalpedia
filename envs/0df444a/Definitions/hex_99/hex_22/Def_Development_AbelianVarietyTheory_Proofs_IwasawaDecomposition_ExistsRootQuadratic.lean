-- Prove2me | Definitions.hex_99.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootQuadratic
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootQuadratic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:49:25.401156+00:00
-- url     : https://prove2.me/theorems/9922e375-1b12-5082-9ecc-8e363ba248ee
-- title:
--   Exists Root Quadratic
-- statement:
--   Definitions and structural lemmas for Exists Root Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRootQuadratic.lean

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
namespace GlobalTheory.LocalNormNegOne
open Polynomial IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
end GlobalTheory.LocalNormNegOne


