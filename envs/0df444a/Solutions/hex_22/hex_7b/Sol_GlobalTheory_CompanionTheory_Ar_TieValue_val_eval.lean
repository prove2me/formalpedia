-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieValue.val_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:36.078829+00:00
-- url     : https://prove2.me/submissions/9e36fef0-3a9a-4a2d-8ea9-460366230adb

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_5a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAt
import Theorems.hex_44.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_mul
import Theorems.hex_ab.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_add
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_TieValue_val_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieValue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {z : Spec (CommRingCat.of ℂ) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.TieValue
theorem _root_.solution (h : genPt ξ ⤳ centre z) {σ : Type} {u : σ → Ω} {e : σ → ℂ}
    (hu : ∀ p, ValAt ξ z (u p) (e p)) (G : MvPolynomial σ ℤ) :
    ValAt ξ z (MvPolynomial.eval₂ (Int.castRingHom Ω) u G)
      (MvPolynomial.eval₂ (Int.castRingHom ℂ) e G) := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    simpa using val_int h n
  | add p q hp hq => simpa [MvPolynomial.eval₂_add] using val_add hp hq
  | mul_X p i hp => simpa [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using val_mul hp (hu i)
end GlobalTheory.CompanionTheory.Ar.TieValue
