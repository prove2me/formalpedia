-- Prove2me | Definitions.hex_6a.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableSetTranslate
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:52.473203+00:00
-- url     : https://prove2.me/theorems/6a83b3cb-1103-5e34-a783-61822f28d6e9
-- title:
--   Measurable Set Translate
-- statement:
--   Definitions and structural lemmas for Measurable Set Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableSetTranslate.lean

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real
open Ad3 Ad3.S
namespace GlobalTheory.CompanionTheory.ShimStep
def fac (k ν : ℕ) (s : ℂ) : ℂ :=
  (1 / 2) * (Gamma (om k ν s - 1))⁻¹ * (4 * π : ℂ) ^ (om k ν s - 1)
end GlobalTheory.CompanionTheory.ShimStep
end


