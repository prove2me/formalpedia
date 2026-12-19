-- Prove2me | Definitions.hex_11.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsInvertibleHeckeFunctionAtFinitePlaces
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsInvertibleHeckeFunctionAtFinitePlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:19:29.637186+00:00
-- url     : https://prove2.me/theorems/11ad2de5-f79f-5b87-aabd-9b8bf49ddb86
-- title:
--   Exists Invertible Hecke Function At Finite Places
-- statement:
--   Definitions and structural lemmas for Exists Invertible Hecke Function At Finite Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/ExistsInvertibleHeckeFunctionAtFinitePlaces.lean

import Definitions.hex_73.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_SeenShapeHolds
import Definitions.hex_f2.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_PConvRing
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_43.hex_7e.Thm_Formalism_FourierDecayAlt_P_FiniteSumLocalExpansion_conv
import Theorems.hex_64.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx1_conv
import Theorems.hex_2c.hex_0f.Thm_GlobalTheory_Mean4O_TiePs_conv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG (Hecke conv dosetInd IsCommensurated)
open UpperTheory.Gal.W2.Seed
namespace UpperTheory.Gal.Spc
variable {X M M' : Type} [Group X] [Group M] [Group M']
end UpperTheory.Gal.Spc


