-- Prove2me | Definitions.hex_ff.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtGaussianParametersAtIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtGaussianParametersAtIdentity
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:07:42.458536+00:00
-- url     : https://prove2.me/theorems/ffd21fb4-d486-54a5-8845-6299c5b2d65d
-- title:
--   Has Deriv At Gaussian Parameters At Identity
-- statement:
--   Definitions and structural lemmas for Has Deriv At Gaussian Parameters At Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDerivAtGaussianParametersAtIdentity.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_96.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtInvDetAndInvAtIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
namespace GlobalTheory.OscGauss.ParDer
variable {l m n : Type} [Fintype m]
end GlobalTheory.OscGauss.ParDer


