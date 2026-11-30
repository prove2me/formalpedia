-- Prove2me | Definitions.hex_54.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasSatOfFamily
-- name    : Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasSatOfFamily
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:25:15.500223+00:00
-- url     : https://prove2.me/theorems/54751ca6-e18a-42c9-820f-cdc03bb584e4
-- title:
--   Has Sat Of Family
-- statement:
--   Definitions and structural lemmas for Has Sat Of Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/HasSatOfFamily.lean

import Mathlib
import Definitions.hex_9e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocGram
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_07.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_CharacterAugmentationSubspaceQuotientActionTop
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsBasisCols
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
namespace GlobalTheory.CompanionTheory.IwaDbl
end GlobalTheory.CompanionTheory.IwaDbl


