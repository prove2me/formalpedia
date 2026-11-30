-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.VacLoc.BigCellLocal.Iso.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T17:35:38.495117+00:00
-- url     : https://prove2.me/submissions/8b63005f-459e-41ea-bc0c-118787dae153

import Mathlib
import Definitions.hex_8a.hex_9a.Def_Development_AutomorphicSpectrum_Definitions_MembershipCriteria_GoodChar
import Definitions.hex_e9.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsSkewOfDiagonal
import Definitions.hex_81.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BigCellLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.VacLoc GlobalTheory.CompanionTheory.FinHeis GlobalTheory.WeilM MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VacLoc GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {A : Type} [CommRing A] (σ : A →+* A) {ι : Type} [Fintype ι] [DecidableEq ι]
variable {σ}
namespace GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
namespace Iso
theorem _root_.solution {D₁ D₂ M N : Matrix ι ι A} (h : Iso σ D₁ D₂ M) (hN : M * N = 1) : Iso σ D₂ D₁ N := by
  unfold Iso at *
  have h1 : M.map σ * N.map σ = 1 := by
    rw [← Matrix.map_mul, hN]; exact Matrix.map_one _ (map_zero σ) (map_one σ)
  have h2 : Nᵀ * Mᵀ = 1 := by rw [← transpose_mul, hN, transpose_one]
  calc _ = (Nᵀ * Mᵀ) * D₁ * (M.map σ * N.map σ) := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = D₁ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
end Iso
end GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
