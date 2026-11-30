-- Prove2me | Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:36:10.914944+00:00
-- url     : https://prove2.me/theorems/5ff4ba51-cd6b-4374-a62d-a0863df02346
-- title:
--   Analytic Hypo Basic
-- statement:
--   Definitions and structural lemmas for Analytic Hypo Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoBasic.lean

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n : ℕ}
def dT {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x ↦ iteratedFDeriv ℝ k f x v
def ev (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
def pd (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  fun x ↦ fderiv ℝ f x (ev i)
def pdT {k : ℕ} (J : Fin k → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  dT (fun l ↦ ev (J l)) f
def hsD (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ J : Fin k → Fin n, ‖pdT J f x‖ ^ 2)
def l2n (g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := (eLpNorm g 2 volume).toReal
end
end GroundTheory.Automorphic.Sobolev


