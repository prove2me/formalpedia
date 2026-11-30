-- Prove2me | Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:13:47.118687+00:00
-- url     : https://prove2.me/theorems/1ed8e2fc-2eeb-481a-8497-c11517ebedbd
-- title:
--   SGauge Dens B
-- statement:
--   Definitions and structural lemmas for SGauge Dens B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SGaugeDensB.lean

import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.S.Gauge
variable {n : ℕ}
abbrev EL (ε : Fin n → Bool) := EuclideanSpace ℝ (Fin (dimL ε))
def expC (ε : Fin n → Bool) (t : EL ε) : Formalism.REAL.UJ ε := expG ε ((obG ε).repr.symm t)
def jd (ε : Fin n → Bool) (t : EL ε) : ℝ≥0∞ := ENNReal.ofReal (chartJac (thetaExp ε) t)
def lamM (ε : Fin n → Bool) (s : ℝ) : Measure (Formalism.REAL.UJ ε) :=
  (((volume : Measure (EL ε)).restrict (Metric.ball 0 s)).withDensity (jd ε)).map (expC ε)
def ChartNhd (ε : Fin n → Bool) : Prop := ∀ s : ℝ, 0 < s → expC ε '' Metric.ball 0 s ∈ 𝓝 (1 : Formalism.REAL.UJ ε)
def TransC (ε : Fin n → Bool) : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z : Formalism.REAL.UJ ε, ∃ U : Set (EL ε), IsOpen U ∧ ∃ φ : EL ε → EL ε,
    DifferentiableOn ℝ φ U ∧ (∀ t ∈ U, Matrix.of (thetaExp ε (φ t)) = uMat z * Matrix.of (thetaExp ε t)) ∧
    ∀ t ∈ Metric.ball (0 : EL ε) s, z * expC ε t ∈ expC ε '' Metric.ball 0 s → t ∈ U ∧ φ t ∈ Metric.ball (0 : EL ε) s
def JacInv (ε : Fin n → Bool) : Prop :=
  ∀ (U : Set (EL ε)) (φ : EL ε → EL ε) (Z : Matrix (Fin n) (Fin n) ℂ), IsOpen U → DifferentiableOn ℝ φ U →
    (∀ t ∈ U, Matrix.of (thetaExp ε (φ t)) = Z * Matrix.of (thetaExp ε t)) →
    ∀ t ∈ U, chartJac (thetaExp ε) (φ t) * |(fderiv ℝ φ t).det| = chartJac (thetaExp ε) t
def LocInv (ε : Fin n → Bool) (s : ℝ) : Prop :=
  ∀ (z : Formalism.REAL.UJ ε) (A : Set (Formalism.REAL.UJ ε)), MeasurableSet A → A ⊆ expC ε '' Metric.ball 0 s →
    (fun g => z * g) '' A ⊆ expC ε '' Metric.ball 0 s → lamM ε s ((fun g => z * g) '' A) = lamM ε s A
def LocInvOf (ε : Fin n → Bool) : Prop :=
  TransC ε → JacInv ε → ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → LocInv ε s
def BallForm (ε : Fin n → Bool) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
    Formalism.REAL.muG ε (expSet ε (Metric.ball (0 : gLie ε) ρ)) = ENNReal.ofReal c * ∫⁻ t in Metric.ball (0 : EL ε) ρ, jd ε t
def BallFormOf (ε : Fin n → Bool) : Prop :=
  ChartNhd ε → (∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → LocInv ε s) → BallForm ε
def DensOfBall (ε : Fin n → Bool) : Prop := BallForm ε → GaugeDens ε
end Formalism.MainNotions.S.Gauge


