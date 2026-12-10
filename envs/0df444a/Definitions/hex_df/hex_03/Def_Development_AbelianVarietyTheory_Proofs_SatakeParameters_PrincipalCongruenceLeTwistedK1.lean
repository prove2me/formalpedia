-- Prove2me | Definitions.hex_df.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceLeTwistedK1
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceLeTwistedK1
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:02:49.824787+00:00
-- url     : https://prove2.me/theorems/df0343df-916b-5f94-a5f7-9450ad77d756
-- title:
--   Principal Congruence Le Twisted K1
-- statement:
--   Definitions and structural lemmas for Principal Congruence Le Twisted K1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalCongruenceLeTwistedK1.lean

import Mathlib
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep
noncomputable section
namespace GlobalTheory.PrincipalCongruenceLevelK1
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
end GlobalTheory.PrincipalCongruenceLevelK1


