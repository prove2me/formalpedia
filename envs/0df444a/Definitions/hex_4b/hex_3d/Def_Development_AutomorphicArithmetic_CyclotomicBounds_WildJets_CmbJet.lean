-- Prove2me | Definitions.hex_4b.hex_3d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbJet
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_CmbJet
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:54:35.379955+00:00
-- url     : https://prove2.me/theorems/4b3d6e6a-74e4-52ed-bba2-25824b934c3e
-- title:
--   Cmb Jet
-- statement:
--   Definitions and structural lemmas for Cmb Jet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/WildJets/CmbJet.lean

import Mathlib
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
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


