-- Prove2me | Definitions.hex_83.hex_ec.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FarguesExactness_FarguesExactOfPrismatic
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FarguesExactness_FarguesExactOfPrismatic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:07:01.793602+00:00
-- url     : https://prove2.me/theorems/83eca6c3-7305-5e7c-a9bd-d1be82f70490
-- title:
--   Fargues Exact Of Prismatic
-- statement:
--   Definitions and structural lemmas for Fargues Exact Of Prismatic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/FarguesExactness/FarguesExactOfPrismatic.lean

import Mathlib
import Definitions.hex_10.hex_57.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__FarguesExact_8dfc01677d2de86a
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwich
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Definitions.hex_b3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonneStatement
import Definitions.hex_ad.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupOmegaFiniteFreeAndPSqMemDlogSpanStatement
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct GlobalTheory GlobalTheory.PDivGroup
namespace PositivityTheory.Tls2.Jfarg
end PositivityTheory.Tls2.Jfarg


