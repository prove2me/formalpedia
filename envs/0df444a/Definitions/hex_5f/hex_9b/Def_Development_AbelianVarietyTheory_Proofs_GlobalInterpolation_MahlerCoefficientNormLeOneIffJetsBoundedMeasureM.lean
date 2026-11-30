-- Prove2me | Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:46:45.233856+00:00
-- url     : https://prove2.me/theorems/5f9bfcba-b6e4-4641-b624-65ac816a20b1
-- title:
--   Mahler Coefficient Norm Le One Iff Jets Bounded Measure M
-- statement:
--   Definitions and structural lemmas for Mahler Coefficient Norm Le One Iff Jets Bounded Measure M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
namespace GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem continuous_zc' : Continuous (zc : ℤ_[q] → ℂ_[q]) :=
  (continuous_algebraMap ℚ_[q] ℂ_[q]).comp continuous_subtype_val
def evalFn (ι : ℂ ≃+* ℂ_[q]) {κ : Type} (P : MvPolynomial κ ℂ) : C(κ → ℤ_[q], ℂ_[q]) :=
  ⟨fun a => MvPolynomial.eval (fun i => zc (a i)) (MvPolynomial.map (ι : ℂ →+* ℂ_[q]) P),
    (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun i => continuous_zc'.comp (continuous_apply i))⟩
def jetL {κ : Type} [Fintype κ] (v : κ → V) (G : V → ℂ) : MvPolynomial κ ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials κ ℂ).constr ℂ (monoJet v G)
def Bm {κ : Type} [Fintype κ] (n : κ → ℕ) : MvPolynomial κ ℂ :=
  ∏ i, MvPolynomial.C (((n i).factorial : ℂ)⁻¹) *
    Polynomial.aeval (MvPolynomial.X i : MvPolynomial κ ℂ) (descPochhammer ℂ (n i))
def Bp {κ : Type} [Fintype κ] (n : κ → ℕ) : MvPolynomial κ ℂ :=
  ∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial κ ℂ) (descPochhammer ℂ (n i))
end GlobalTheory.MomCrit
namespace GlobalTheory.MomCrit
end GlobalTheory.MomCrit


