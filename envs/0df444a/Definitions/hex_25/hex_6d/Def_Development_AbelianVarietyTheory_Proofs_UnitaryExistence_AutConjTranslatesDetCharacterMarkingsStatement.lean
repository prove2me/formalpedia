-- Prove2me | Definitions.hex_25.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AutConjTranslatesDetCharacterMarkingsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AutConjTranslatesDetCharacterMarkingsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:21.132536+00:00
-- url     : https://prove2.me/theorems/256ded7b-89fd-5171-a790-997a7bdf1dfc
-- title:
--   Aut Conj Translates Det Character Markings Statement
-- statement:
--   Definitions and structural lemmas for Aut Conj Translates Det Character Markings Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/AutConjTranslatesDetCharacterMarkingsStatement.lean

import Mathlib
import Definitions.hex_71.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AutConjTranslatesDetCharacterMarkings
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix
open GlobalTheory.CompRat


