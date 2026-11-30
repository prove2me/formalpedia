-- Prove2me | Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:21:13.586941+00:00
-- url     : https://prove2.me/theorems/4cb0e1b4-4277-5cf1-9be0-409efe728936
-- title:
--   Growth
-- statement:
--   Definitions and structural lemmas for Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/Growth.lean

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.GrowthW
open Formalism.QuantumDeterminants Formalism.MainNotions.S
def hsN {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, Complex.normSq (g i j))
def GrowthG : Prop :=
  ∀ (k r : ℕ) (μG : Measure (Mt k r)) (A : ℝ), Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.FourierDecayAlt.B.GV k r) μG → Formalism.FourierDecayAlt.B.AB k r ≤ A →
    (∫⁻ g : Mt k r, ENNReal.ofReal (hsN (Matrix.of g) ^ (-A)) ∂μG) < ∞
def UWBound : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), inWb k r z → 0 < Tz k r z →
    ∃ C : ℝ, ∀ h ∈ UWset k r z, hsN h ≤ C
def SUpper {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) : Prop := ∀ i j : Fin m, j ≤ i → X i j = 0
def LieNUpper : Prop := ∀ (k r : ℕ) (X : Formalism.FourierDecayAlt.B.Mat k r), PI.WUN.InLieN k r X → SUpper X
def ExpUpper : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C D : ℝ, 0 < D ∧ ∀ X : Matrix (Fin m) (Fin m) ℂ, SUpper X →
    1 + hsN X ≤ C * hsN (NormedSpace.exp X) ^ D
def GrowthS : Prop :=
  ∀ k r : ℕ, ∃ A0 : ℝ, 0 ≤ A0 ∧ ∀ (z : Fin (2 * r + k + 1) → ℂ) (μW : Measure (Mt k r)) (κN : ℝ≥0∞) (A : ℝ),
    inWb k r z → 0 < Tz k r z → μW {x | Matrix.of x ∉ UWset k r z} = 0 → IsFiniteMeasure μW → κN ≠ ∞ → A0 < A →
    (∫⁻ p : Mt k r × Mt k r, ENNReal.ofReal (hsN (Matrix.of p.1 * Matrix.of p.2) ^ (-A))
      ∂(μW.prod (haarLie (Nset k r) κN))) < ∞
section Assembly
variable {k r : ℕ}
abbrev EE (k r : ℕ) := EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)
end Assembly
end Formalism.MainNotions.GrowthW


