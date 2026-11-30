-- Prove2me | Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:01.736291+00:00
-- url     : https://prove2.me/theorems/987a0c1b-d4c5-537d-b440-9f7da9a19a71
-- title:
--   Torsion Average
-- statement:
--   Definitions and structural lemmas for Torsion Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/TorsionAverage.lean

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
namespace RigSymForm
variable {K : Type} [Field K] [Algebra K ℂ] (P : RigSymForm K)
def latVec (u v : Fin P.g → ℤ) : Fin P.g → ℂ := intVec v + P.pt.τ *ᵥ intVec u
def autL (N : ℕ) (u v : Fin P.g → ℤ) (w : Fin P.g → ℂ) : ℂ :=
  perFactor P.ch N v * autFactor P.pt P.ch N u w
def torsIdx {g m : ℕ} (u : Fin g → Fin m) : Fin g → ℤ := fun i => ((u i : ℕ) : ℤ)
def torsAvg (N m : ℕ) (F : P.Fn) : P.Fn := fun z =>
  ((m : ℂ) ^ (2 * P.g))⁻¹ * ∑ u : Fin P.g → Fin m, ∑ v : Fin P.g → Fin m,
    (P.autL N (torsIdx u) (torsIdx v) ((m : ℂ) • z))⁻¹ *
      F (z + (m : ℂ)⁻¹ • P.latVec (torsIdx u) (torsIdx v))
end RigSymForm
open RigSymForm
def PullbackMulMem.Statement : Prop :=
  ∀ (P : RigSymForm ℂ) (m N : ℕ) (f : P.Fn), f ∈ P.S N → (fun z => f ((m : ℂ) • z)) ∈ P.S (N * m ^ 2)
def TorsAvgDescends.Statement : Prop :=
  ∀ (P : RigSymForm ℂ) (m : ℕ), 1 ≤ m → ∀ (N : ℕ) (F : P.Fn), F ∈ P.S (N * m ^ 2) →
    ∃ f ∈ P.S N, ∀ z, P.torsAvg N m F z = f ((m : ℂ) • z)
end
end GroundTheory.Heights₂.Heights.KeyFormula


