-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.opM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:31.823051+00:00
-- url     : https://prove2.me/submissions/cd81bb3d-add2-4602-b8de-e39714f70f41

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Type} [Fintype S] [DecidableEq S]
theorem solution (m : ℂ → ℂ) (hm : ContDiffOn ℝ ∞ m {τ | τ ≠ 0}) (f : V1 E) (τ : ℂ) :
    (opM m hm f).1 τ = m τ • f.1 τ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold opM; first | rfl | simp_all | ring | omega | grind | aesop)
