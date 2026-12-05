-- Prove2me | Definitions.hex_b4.hex_ad.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_TabBd
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_TabBd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T22:57:37.8238+00:00
-- url     : https://prove2.me/theorems/b4ad5d98-6f79-563d-b92e-8a3fdd677b4f
-- title:
--   Tab Bd
-- statement:
--   Definitions and structural lemmas for Tab Bd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/WildJets/TabBd.lean

import Mathlib
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_b7.hex_75.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbIop
import Definitions.hex_4b.hex_3d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators


