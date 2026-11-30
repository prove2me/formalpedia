-- Prove2me | Definitions.hex_a6.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsShTotSmall
-- name    : GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsShTotSmall
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:41.093+00:00
-- url     : https://prove2.me/theorems/a699d824-9c4b-5fe6-9995-11be028d34d6
-- title:
--   Statements Sh Tot Small
-- statement:
--   Definitions and structural lemmas for Statements Sh Tot Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsShTotSmall.lean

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
open MvPolynomial Finset
def ShTotInvertiblePairSmall.Statement : Prop :=
  ∀ d : IndexData, 0 < d.f → ¬ d.TextRange →
    ∃ F1 F2 : XPoly d, F1.IsHomogeneous (d.D + 1) ∧ F2.IsHomogeneous (d.D + 1) ∧
      shSum d F1 * totSum d F2 - totSum d F1 * shSum d F2 ≠ 0
end GroundTheory.Heights₂.Heights.TheoremB


