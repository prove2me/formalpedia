-- Prove2me | Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionQDerivationModIntegralClosure
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionQDerivationModIntegralClosure
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:39:39.729337+00:00
-- url     : https://prove2.me/theorems/d55f7477-04a6-5f9c-962d-4f57d912c080
-- title:
--   Exists Tower Union QDerivation Mod Integral Closure
-- statement:
--   Definitions and structural lemmas for Exists Tower Union QDerivation Mod Integral Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTowerUnionQDerivationModIntegralClosure.lean

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_f9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribedStatement
import Definitions.hex_87.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnISupOfCompatibleStatement
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
namespace GlobalTheory.AlmostEt.QDer
section General
variable {A S M : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
end General
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
end GlobalTheory.AlmostEt.QDer


