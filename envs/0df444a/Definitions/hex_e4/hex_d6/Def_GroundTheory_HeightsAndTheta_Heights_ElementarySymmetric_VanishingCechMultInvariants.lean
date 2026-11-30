-- Prove2me | Definitions.hex_e4.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_VanishingCechMultInvariants
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_VanishingCechMultInvariants
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T11:26:38.474902+00:00
-- url     : https://prove2.me/theorems/e4d60d38-1156-57ac-95f6-bf1012019823
-- title:
--   Vanishing Cech Mult Invariants
-- statement:
--   Definitions and structural lemmas for Vanishing Cech Mult Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/VanishingCechMultInvariants.lean

import Mathlib
import Definitions.hex_67.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_ZeroSetFinite
import Definitions.hex_5e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_RigSymFormTauIIsBasisOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open RigSymForm
def VanishingCechMultInvariants.Statement : Prop :=
  ∀ (P : RigSymForm ℂ) (a : ℕ), 3 ≤ a → ∀ (r : ℕ) (x : Fin (r + 1) → P.Fn), P.IsBasisOf a x →
    ∀ m : ℕ, 1 ≤ m → ∀ n q : ℕ,
      (∀ φ : Finset (Fin (r + 1)) → P.Fn,
        P.IsCocycle (a * m ^ 2) (n * m ^ 2) (q + 1) (fun j z => x j ((m : ℂ) • z)) φ →
        P.IsCoboundary (a * m ^ 2) (n * m ^ 2) q (fun j z => x j ((m : ℂ) • z)) φ) →
      ∀ φ : Finset (Fin (r + 1)) → P.Fn, P.IsCocycle a n (q + 1) x φ → P.IsCoboundary a n q x φ
end
end GroundTheory.Heights₂.Heights.KeyFormula


