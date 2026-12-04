-- Prove2me | Definitions.hex_e6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryOfIsAuxiliaryCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryOfIsAuxiliaryCharacter
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:17:07.344158+00:00
-- url     : https://prove2.me/theorems/e6bb6211-9072-5ada-b068-f7f62f125430
-- title:
--   Is Auxiliary Of Is Auxiliary Character
-- statement:
--   Definitions and structural lemmas for Is Auxiliary Of Is Auxiliary Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAuxiliaryOfIsAuxiliaryCharacter.lean

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeConjugateSplit
import Definitions.hex_17.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitsInCMFieldPlaceBelowOfCompletelySplitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
namespace GlobalTheory.LamTie.GridCharacters
end GlobalTheory.LamTie.GridCharacters


