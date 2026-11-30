-- Prove2me | Definitions.hex_b3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfPowEqOneOfValLt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfPowEqOneOfValLt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T19:20:33.496912+00:00
-- url     : https://prove2.me/theorems/b33ebf54-48eb-5417-8f95-c1d3f0a464af
-- title:
--   Eq Of Pow Eq One Of Val Lt
-- statement:
--   Definitions and structural lemmas for Eq Of Pow Eq One Of Val Lt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOfPowEqOneOfValLt.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRootEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace GlobalTheory.TameCharDet
open scoped Pointwise
end GlobalTheory.TameCharDet


