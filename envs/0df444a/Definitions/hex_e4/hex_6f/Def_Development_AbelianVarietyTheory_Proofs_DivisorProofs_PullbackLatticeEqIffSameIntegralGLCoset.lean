-- Prove2me | Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeEqIffSameIntegralGLCoset
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeEqIffSameIntegralGLCoset
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T11:28:09.323932+00:00
-- url     : https://prove2.me/theorems/e46f0070-5fc7-5e46-8b28-5da185814f92
-- title:
--   Pullback Lattice Eq Iff Same Integral GLCoset
-- statement:
--   Definitions and structural lemmas for Pullback Lattice Eq Iff Same Integral GLCoset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeEqIffSameIntegralGLCoset.lean

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
namespace GlobalTheory.KapOrb.PullInj
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.KapOrb.PullInj


