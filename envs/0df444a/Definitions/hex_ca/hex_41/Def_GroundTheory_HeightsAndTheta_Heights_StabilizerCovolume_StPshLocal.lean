-- Prove2me | Definitions.hex_ca.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StPshLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StPshLocal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:29:18.2122+00:00
-- url     : https://prove2.me/theorems/ca419612-ddb8-55c2-8d52-07d84c4a2052
-- title:
--   St Psh Local
-- statement:
--   Definitions and structural lemmas for St Psh Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StPshLocal.lean

import Mathlib
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NineStatements
open ReciprocityTheory.AnForm.A (IsPsh)
def PshLocal.Statement : Prop :=
  ∀ (D : ℕ) (U : Set (Fin D → ℂ)) (φ : (Fin D → ℂ) → ℝ), IsOpen U →
    (∀ z ∈ U, ∃ W : Set (Fin D → ℂ), IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ IsPsh W φ) → IsPsh U φ
end GroundTheory.Heights₂.Heights.NineStatements


