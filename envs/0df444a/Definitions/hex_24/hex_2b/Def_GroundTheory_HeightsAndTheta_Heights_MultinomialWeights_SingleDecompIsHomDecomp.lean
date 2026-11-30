-- Prove2me | Definitions.hex_24.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SingleDecompIsHomDecomp
-- name    : GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SingleDecompIsHomDecomp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:41:54.980931+00:00
-- url     : https://prove2.me/theorems/242b3b0c-99f1-47fb-85d9-3f2af19a7f3a
-- title:
--   Single Decomp Is Hom Decomp
-- statement:
--   Definitions and structural lemmas for Single Decomp Is Hom Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/SingleDecompIsHomDecomp.lean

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
def singleDecomp (d : IndexData) (τ : Fin d.f) (Q : XPoly d) : ℕ → Fin d.f → XPoly d :=
  fun k σ => if k = 1 then (if σ = τ then Q else 0) else 0
end GroundTheory.Heights₂.Heights.TheoremB


