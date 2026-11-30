-- Prove2me | Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:48:24.610143+00:00
-- url     : https://prove2.me/theorems/23ecd1e9-56c0-5daf-854a-6d6e29ee1662
-- title:
--   HSClaim
-- statement:
--   Definitions and structural lemmas for HSClaim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LogMeanShares/LogMeanStatements/HSClaim.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.NormVectorIdentities.Items
def hsLogRho (C n D j0 Λ δ h : ℝ) : ℝ :=
  Real.log Λ + C * Real.log (n * D * j0 * δ * (2 + |h| + Real.log Λ))
def hsG (D n : ℝ) : ℝ := (D + 1) * (Real.log n + 1) / 2 + 1
def hsR (T D : ℕ) : ℝ := (Nat.choose (T - 1) D : ℝ)
def hsZ (T D : ℕ) (δ d : ℝ) : ℝ := 1 - hsR T D * δ / d
def HSClaimS (C : ℝ) (T D : ℕ) (n j0 Λ β ΛD ΛT J δ h d deg : ℝ) : Prop :=
  0 ≤ hsZ T D δ d ∧ hsZ T D δ d ≤ 1 ∧
    (1 - hsZ T D δ d) * ((T : ℝ) * h - 3 * ((D : ℝ) + 1) * |h| - J
        - C * (D : ℝ) ^ 2 * Real.log (Real.exp (hsLogRho C n D j0 Λ δ h) * T)
        - ((T : ℝ) + D + 1) * Real.log β - ((T : ℝ) + (D : ℝ) ^ 2) * (hsG D n + 2))
      - hsZ T D δ d * ((T : ℝ) * Real.log (2 * Real.exp (hsLogRho C n D j0 Λ δ h) * Real.sqrt β)
        + Real.log ΛD + Real.log ΛT) ≤ deg / d
end Formalism.NormVectorIdentities.Items


