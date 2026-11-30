-- Prove2me | Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
-- name    : GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:58:27.175135+00:00
-- url     : https://prove2.me/theorems/ca386d07-e93b-5ef6-abcd-510051bfc997
-- title:
--   Uniqueness
-- statement:
--   Definitions and structural lemmas for Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
end GroundTheory.Automorphic.ArchWhittaker
namespace GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
def IsWhit (σ : UnitaryRep FiltrationCocycleLiftCriterion H) (ψ : ℝ → ℂ) (l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w
end GroundTheory.Automorphic.ArchWhittaker
namespace GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
noncomputable def whitSpace (σ : UnitaryRep FiltrationCocycleLiftCriterion H) (ψ : ℝ → ℂ) :
    Submodule ℂ (hGL2.SmoothFrechet (πσ σ) →L[ℂ] ℂ) where
  carrier := {l | ∀ (x : ℝ) (w : hGL2.SmoothFrechet (πσ σ)),
    l (hGL2.smoothOp (πσ σ) (nMat x) w) = ψ x * l w}
  add_mem' {a b} ha hb := fun x w => by
    show a _ + b _ = ψ x * (a w + b w)
    rw [ha x w, hb x w]; ring
  zero_mem' := fun x w => by
    show (0 : ℂ) = ψ x * 0
    ring
  smul_mem' c a ha := fun x w => by
    show c * a _ = ψ x * (c * a w)
    rw [ha x w]; ring
noncomputable def toLin (l : hGL2.SmoothFrechet (πσ σ) →L[ℂ] ℂ) : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ where
  toFun w := l w
  map_add' a b := l.map_add a b
  map_smul' c a := l.map_smul c a
end GroundTheory.Automorphic.ArchWhittaker


