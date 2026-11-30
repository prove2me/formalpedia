-- Prove2me | Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:07.684673+00:00
-- url     : https://prove2.me/theorems/8a4fdd27-ff72-58fc-8107-facabc85017e
-- title:
--   Frobenius Paths
-- statement:
--   Definitions and structural lemmas for Frobenius Paths, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths.lean

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
end Formalism.MainNotions.LemmaBAlt


