-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.Ibp.ibp_Rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:16.284248+00:00
-- url     : https://prove2.me/submissions/73a9f286-ba7e-40d4-b649-1e5a5407a000

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_1c.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpowTSucc
import Definitions.hex_ca.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjoint
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_sm_inner
import Theorems.hex_06.hex_87.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_inner
import Theorems.hex_6b.hex_c3.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_int_inner
import Theorems.hex_ec.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_WaveMult_Ibp_int_inner__a708b657f1bc
import Theorems.hex_ce.hex_b7.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_Cpt_Rd
import Theorems.hex_08.hex_ec.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_diffAt
import Theorems.hex_16.hex_8b.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_sm_Rd
import Theorems.hex_1d.hex_1f.Thm_GlobalTheory_CompanionTheory_WaveMult_Ibp_val_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.Ibp
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
namespace GlobalTheory.CompanionTheory.WaveMult.Ibp
theorem _root_.solution (hL : LgFacts) (hR : RCalc) (X : Mat n) {f h : Mat n → V}
    (hf : ContDiffOn ℝ ∞ f (GLs n)) (hh : ContDiffOn ℝ ∞ h (GLs n)) (cf : Cpt f) (ch : Cpt h) :
    ∫ y : G n, ⟪Rd X f y.val, h y.val⟫_ℂ ∂μ = -∫ y : G n, ⟪f y.val, Rd X h y.val⟫_ℂ ∂μ := by
  have h0 := (hR n).2.2 μ ℂ (fun y => ⟪f y, h y⟫_ℂ) (sm_inner hf hh) (Cpt_inner cf) X
  have e : ∀ y : G n, Rd X (fun y => ⟪f y, h y⟫_ℂ) y.val =
      ⟪f y.val, Rd X h y.val⟫_ℂ + ⟪Rd X f y.val, h y.val⟫_ℂ := by
    intro y
    exact fderiv_inner_apply ℂ (diffAt hf (val_mem y)) (diffAt hh (val_mem y)) _
  simp_rw [e] at h0
  rw [integral_add (int_inner' μ hL hf (sm_Rd hR X hh) (Cpt_Rd hL X ch))
    (int_inner μ hL (sm_Rd hR X hf) hh (Cpt_Rd hL X cf))] at h0
  exact eq_neg_of_add_eq_zero_right h0
end GlobalTheory.CompanionTheory.WaveMult.Ibp
