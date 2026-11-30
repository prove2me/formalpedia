-- Prove2me | solution 1 for GlobalTheory.CycDense.hasDerivAt_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:22:33.442433+00:00
-- url     : https://prove2.me/submissions/697de32b-91a9-4a4e-846f-13e12cfafb91

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_39.hex_75.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuadraticInequalityBoundHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ChainBound
import Theorems.hex_26.hex_ad.Thm_GlobalTheory_CycDense_act_apply
import Theorems.hex_38.hex_7c.Thm_GlobalTheory_CycDense_sigma_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CycDense
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.CycDense
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (v : V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (v : H))
      (σ (NormedSpace.exp ((s : ℂ) • X)) (act E X v : V)) s := by
  have h0 := hD.2.2.1 X hX v
  rw [← act_apply] at h0
  have h2 : HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((s : ℂ) • X))
      (σ (NormedSpace.exp ((t : ℂ) • X)) (v : H))) (σ (NormedSpace.exp ((s : ℂ) • X)) (act E X v : H)) (s - s) := by
    rw [sub_self]
    exact ((σ (NormedSpace.exp ((s : ℂ) • X))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0
  have h1 := h2.comp_sub_const s s
  have key : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (v : H)) =
      fun t : ℝ => σ (NormedSpace.exp ((s : ℂ) • X)) (σ (NormedSpace.exp (((t - s : ℝ) : ℂ) • X)) (v : H)) := by
    funext t
    have h := sigma_add hσ hX s (t - s)
    have e : s + (t - s) = t := by ring
    rw [e] at h
    rw [h, ContinuousLinearMap.mul_apply]
  rw [key]
  exact h1
end GlobalTheory.CycDense
