-- Prove2me | Definitions.hex_e7.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPBound
-- name    : GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PRestPBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:41:34.885047+00:00
-- url     : https://prove2.me/theorems/e7e2d7be-3d26-4ecb-a33b-2409c3eb9a78
-- title:
--   PRest PBound
-- statement:
--   Definitions and structural lemmas for PRest PBound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PRestPBound.lean

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
def restCoeffBound (d : IndexData) (Q : ℕ → Fin d.f → XPoly d) (τ : Fin d.f) (k : ℕ) : ℝ :=
  ∑ e : Emb d, |((((k : ℚ) * intFl d (liePowerSum d (k - 1) e * Q k τ) : ℚ) : ℝ))|
end GroundTheory.Heights₂.Heights.TheoremB


