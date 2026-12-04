-- Prove2me | Definitions.hex_3d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharOfLowerRightBlockDetEventuallyEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharOfLowerRightBlockDetEventuallyEqOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:15:19.117133+00:00
-- url     : https://prove2.me/theorems/3d1087f8-0ffa-5198-97e6-9a3f88592c90
-- title:
--   Char Of Lower Right Block Det Eventually Eq One
-- statement:
--   Definitions and structural lemmas for Char Of Lower Right Block Det Eventually Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharOfLowerRightBlockDetEventuallyEqOne.lean

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BlockType
end GlobalTheory.BlockType


