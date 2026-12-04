-- Prove2me | Definitions.hex_69.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:10:17.028485+00:00
-- url     : https://prove2.me/theorems/6963e03f-128e-51e6-a6d7-d75decca48c3
-- title:
--   Smooth Automorphic Open Invariant
-- statement:
--   Definitions and structural lemmas for Smooth Automorphic Open Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothAutomorphicOpenInvariant.lean

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.GGPS
open MeasureTheory Set Filter Topology Function IsDedekindDomain
open AutomorphicForm CuspidalSpectrum
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end
end GlobalTheory.CompanionTheory.GGPS


