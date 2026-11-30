-- Prove2me | Definitions.hex_99.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsHomDecomp
-- name    : GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsHomDecomp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:26:34.616775+00:00
-- url     : https://prove2.me/theorems/99b4206d-6b98-52e9-956f-4f4185b34e51
-- title:
--   Statements Hom Decomp
-- statement:
--   Definitions and structural lemmas for Statements Hom Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsHomDecomp.lean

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
open MvPolynomial
def HomDecompExists.Statement : Prop :=
  ∀ (d : IndexData) (F : XPoly d), F.IsHomogeneous (d.D + 1) →
    ∃ Q : ℕ → Fin d.f → XPoly d, IsHomDecomp d F Q
end GroundTheory.Heights₂.Heights.TheoremB


