-- Prove2me | Definitions.hex_9c.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveRegularOffFinite
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveRegularOffFinite
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:15:56.158801+00:00
-- url     : https://prove2.me/theorems/9cc57dd7-2d71-4ee7-9941-864aca395ea3
-- title:
--   St Curve Regular Off Finite
-- statement:
--   Definitions and structural lemmas for St Curve Regular Off Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StCurveRegularOffFinite.lean

import Mathlib
import Definitions.hex_04.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveNormalisationLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial ComplexSets Filter Topology
noncomputable section
def CurveRegularOffFinite.Statement : Prop :=
  ∀ (n : ℕ) (W : Ideal (MvPolynomial (Fin n) ℂ)), W.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ W) = 1 →
      ∃ F : Set (Fin n → ℂ), F.Finite ∧ ∀ x ∈ zeroSet W, x ∉ F →
        ∃ (A : (Fin n → ℂ) →L[ℂ] ℂ) (O : Set ℂ) (V : Set (Fin n → ℂ)) (g : ℂ → Fin n → ℂ),
          IsOpen O ∧ IsOpen V ∧ x ∈ V ∧ AnalyticOnNhd ℂ g O ∧ (∀ y ∈ O, A (g y) = y) ∧
            zeroSet W ∩ V = g '' O
end
end GroundTheory.Heights₂.Heights


