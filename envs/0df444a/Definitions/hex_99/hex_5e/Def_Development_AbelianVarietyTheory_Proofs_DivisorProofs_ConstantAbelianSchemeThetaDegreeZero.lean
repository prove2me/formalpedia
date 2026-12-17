-- Prove2me | Definitions.hex_99.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantAbelianSchemeThetaDegreeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantAbelianSchemeThetaDegreeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:52:14.394045+00:00
-- url     : https://prove2.me/theorems/995e1258-cd0e-5f99-88f7-ba5d701c193f
-- title:
--   Constant Abelian Scheme Theta Degree Zero
-- statement:
--   Definitions and structural lemmas for Constant Abelian Scheme Theta Degree Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantAbelianSchemeThetaDegreeZero.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_80.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPullbackComposite
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHodgeCh2Omega
import Definitions.hex_df.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularCoverOfAlteration
import Definitions.hex_ea.hex_18.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
import Definitions.hex_94.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackConstantBundleDegreeZeroStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTwoDegreeZeroHodgePullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
namespace GlobalTheory.PPAS
end GlobalTheory.PPAS


