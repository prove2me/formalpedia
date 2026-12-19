-- Prove2me | Definitions.hex_5b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_NormalValuationBounds_CharpolyScalar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_NormalValuationBounds_CharpolyScalar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:13:07.928851+00:00
-- url     : https://prove2.me/theorems/5b5c34f0-663e-5417-933f-8f8a80431f86
-- title:
--   Charpoly Scalar
-- statement:
--   Definitions and structural lemmas for Charpoly Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/UpperTriangularPlaces/NormalValuationBounds/CharpolyScalar.lean

import Definitions.hex_a3.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_PtLawsOf
import Definitions.hex_a7.hex_ee.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvalue
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_23.hex_1d.Thm_GlobalTheory_CatCoh_Desc_IsSec_extend
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_SS_StalkDer_extend
import Theorems.hex_3f.hex_16.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_linear
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Polynomial Module UpperTheory.V.Z.Win
namespace UpperTheory.V.Keep
section linear
variable {k : Type} [Field k] [IsAlgClosed k]
end linear
section extend
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
end extend
end UpperTheory.V.Keep


