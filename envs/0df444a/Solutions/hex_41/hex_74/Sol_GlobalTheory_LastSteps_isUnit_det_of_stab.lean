-- Prove2me | solution 1 for GlobalTheory.LastSteps.isUnit_det_of_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:29:33.697688+00:00
-- url     : https://prove2.me/submissions/285875d1-cf1a-49b0-9e12-8e0e7495584b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_8a.hex_b8.Thm_GlobalTheory_LastSteps_intAt_det_of_homS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LastSteps
theorem _root_.solution {N : ℕ} {e : ℕ → ℤ} {g : Sp E N ≃ₗ[E] Sp E N} (h : g ∈ stabL E N (LocE.sclLat P (qOf P) N e)) :
    IsUnit (redP P ((LinearEquiv.det g : Eˣ) : E)) := by
  have h1 : ∀ g ∈ stabL E N (LocE.sclLat P (qOf P) N e), IntAt P ((LinearEquiv.det g : Eˣ) : E) := fun g hg => by
    rw [LinearEquiv.coe_det]
    exact intAt_det_of_homS fun y hy => (hg y).2 hy
  have h2 := reduction_mul (h1 g h) (h1 g⁻¹ (inv_mem h))
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, reduction_one₂] at h2
  exact IsUnit.of_mul_eq_one _ h2.symm
end GlobalTheory.LastSteps
