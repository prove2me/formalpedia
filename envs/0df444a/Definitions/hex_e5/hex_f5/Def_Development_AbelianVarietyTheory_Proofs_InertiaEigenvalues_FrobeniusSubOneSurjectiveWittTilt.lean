-- Prove2me | Definitions.hex_e5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneSurjectiveWittTilt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneSurjectiveWittTilt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:03:39.069718+00:00
-- url     : https://prove2.me/theorems/e5f5dd82-c6c0-59db-b9ee-49b4209c0263
-- title:
--   Frobenius Sub One Surjective Witt Tilt
-- statement:
--   Definitions and structural lemmas for Frobenius Sub One Surjective Witt Tilt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusSubOneSurjectiveWittTilt.lean

import Mathlib
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_bb.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASWitt
import Definitions.hex_19.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASRoot
import Definitions.hex_70.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASSmall
import Definitions.hex_2d.hex_0e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ASGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ArtinSchreierTilt
open Formalism.BasicNotions.Loc
namespace Div
open scoped NNReal
open Ideal
section General
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {O : Type*} [CommRing O] [Algebra O K]
  {p : ℕ} [Fact p.Prime] [Fact (¬ IsUnit (p : O))] [IsAdicComplete (span {(p : O)}) O]
noncomputable def lift (u : PreTilt O p) (m : ℕ) : O :=
  PreTilt.untilt (((frobeniusEquiv (PreTilt O p) p).symm^[m]) u)
variable (hv : v.Integers O)
include hv
end General
end Div
section Complete
open scoped NNReal
open Ideal
variable {p : ℕ} [Fact p.Prime]
end Complete
end GlobalTheory.ArtinSchreierTilt
namespace GlobalTheory
end GlobalTheory


