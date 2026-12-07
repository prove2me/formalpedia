-- Prove2me | Definitions.hex_37.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationRationalPlane
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationRationalPlane
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:37:52.94502+00:00
-- url     : https://prove2.me/theorems/37e521f8-4e88-58dc-8662-ea24032de75e
-- title:
--   Poisson Summation Rational Plane
-- statement:
--   Definitions and structural lemmas for Poisson Summation Rational Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PoissonSummationRationalPlane.lean

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurePreservingMixedSpaceReal
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Theorems.hex_12.hex_1a.Thm_GlobalTheory_CompanionTheory_RealAdele_isEmpty_isComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar restrictedTensor2 awayBox awayIntegral vecAt)
open GroundTheory.Automorphic.GJMatrix (localFourierPi localMeasurePi)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3.R (G2 Jd md KA LInv pri dia2 pt)
open Matrix
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate SchwartzMap Classical
noncomputable section
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
namespace GlobalTheory.CompanionTheory.CPois
open NumberField.mixedEmbedding
def rc (m : mixedSpace ℚ) : ℝ := m.1 ⟨Ad3.GP.wR, Ad3.GP.wR_isReal⟩
theorem rc_ext {m m' : mixedSpace ℚ} (h : rc m = rc m') : m = m' := by
  haveI := GlobalTheory.CompanionTheory.RealAdele.isEmpty_isComplex
  refine Prod.ext (funext fun w => ?_) (funext fun w => isEmptyElim w)
  have e : w = ⟨Ad3.GP.wR, Ad3.GP.wR_isReal⟩ := Subtype.ext (Subsingleton.elim _ _)
  rw [e]
  exact h
def rcE : mixedSpace ℚ ≃L[ℝ] ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := rc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun t => (fun _ => t, fun _ => 0)
      left_inv := fun m => rc_ext rfl
      right_inv := fun _ => rfl }
def rc2 : (Fin 2 → mixedSpace ℚ) ≃L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun _ => rcE
def negM (M : Matrix (Fin 2) (Fin 2) ℚ) (hd : M.det ≠ 0) : (Fin 2 → ℚ) ≃ (Fin 2 → ℚ) where
  toFun z := -(M *ᵥ z)
  invFun y := -(M⁻¹ *ᵥ y)
  left_inv z := by
    change -(M⁻¹ *ᵥ -(M *ᵥ z)) = z
    rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]
  right_inv z := by
    change -(M *ᵥ -(M⁻¹ *ᵥ z)) = z
    rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]
end GlobalTheory.CompanionTheory.CPois


