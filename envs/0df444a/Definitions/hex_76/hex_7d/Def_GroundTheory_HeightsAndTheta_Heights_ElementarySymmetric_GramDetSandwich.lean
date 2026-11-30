-- Prove2me | Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramDetSandwich
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramDetSandwich
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:27:11.474928+00:00
-- url     : https://prove2.me/theorems/767d75d4-11cb-588d-8dfb-9618117f1f02
-- title:
--   Gram Det Sandwich
-- statement:
--   Definitions and structural lemmas for Gram Det Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/GramDetSandwich.lean

import Mathlib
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
open scoped Matrix ComplexOrder
def GramDetSandwich.Statement : Prop :=
  ∀ {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (A : Matrix (Fin N) (Fin k) ℂ) (c M : ℝ), 0 < c → H.PosDef →
    (H⁻¹ - (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef →
    ((M : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - H⁻¹).PosSemidef →
    M⁻¹ ^ k * (Aᴴ * A).det.re ≤ (Aᴴ * H * A).det.re ∧ (Aᴴ * H * A).det.re ≤ c⁻¹ ^ k * (Aᴴ * A).det.re
end GroundTheory.Heights₂.Heights.NineStatements


