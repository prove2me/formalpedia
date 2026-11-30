-- Prove2me | Definitions.hex_ed.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraphInt
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraphInt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:44:41.134164+00:00
-- url     : https://prove2.me/theorems/edb247b6-18da-4873-b071-3b825efddea9
-- title:
--   St Var Int Graph Int
-- statement:
--   Definitions and structural lemmas for St Var Int Graph Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StVarIntGraphInt.lean

import Mathlib
import Definitions.hex_fe.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_GraphIdeal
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
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory
open GroundTheory.Heights₂.Heights (varInt SmoothNear chartAbsDens)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet IsFiniteProjection)
def VarIntGraphInt.Statement : Prop :=
  ∀ (n e : ℕ) (J : Ideal (MvPolynomial (Fin n) ℂ)) (p : MvPolynomial (Fin n) ℂ) (F : (Fin (n + 1) → ℂ) → ℝ)
    (Φ : Fin e → (Fin (n + 1) → ℂ) → ℝ),
    J.IsPrime → SmoothNear (zeroSet (graphIdeal J p)) F → (∀ k, SmoothNear (zeroSet (graphIdeal J p)) (Φ k)) →
    (∀ B : Matrix (Fin e) (Fin (n + 1)) ℂ, IsFiniteProjection (graphIdeal J p) B →
      Integrable (chartAbsDens (graphIdeal J p) B F Φ)) →
      varInt (graphIdeal J p) e F Φ = varInt J e (fun x => F (graphPt p x)) (fun k x => Φ k (graphPt p x))
end GroundTheory.Heights₂.Heights.Targets


