-- Prove2me | solution 1 for GlobalTheory.UnitriSection.unitriangularEichlerSecondVector_initialVectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:50.258801+00:00
-- url     : https://prove2.me/submissions/66f1b94c-7668-4858-bbc6-4aca5cd0aef6

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_c5.hex_09.Thm_GlobalTheory_UnitriSection_hf_smul_l
import Theorems.hex_a6.hex_9c.Thm_GlobalTheory_UnitriSection_sigR_inclR
import Theorems.hex_69.hex_a8.Thm_GlobalTheory_UnitriSection_h_rat
import Theorems.hex_ac.hex_5a.Thm_GlobalTheory_UnitriSection_hermitianFormE_frameZ_initialVectors
import Theorems.hex_19.hex_8c.Thm_GlobalTheory_UnitriSection_hermitian_flag_dual_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) (T : F)
variable {R σ J P T}
local notation "hA" => Formalism.UG.hform (sigR R σ) (JR R J)
variable (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)
namespace GlobalTheory.UnitriSection
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (b c : Fin (r + 1)) :
    hA (wv R P T b) (ratV (F := F) R (F0 P c)) = -(if c = b then 1 else 0) := by
  induction b using Fin.lastCases with
  | last =>
    simp only [wv, Fin.lastCases_last]
    rw [hf_smul_l, h_rat, hermitianFormE_frameZ_initialVectors hσ hJ hP, sigR_inclR, AlgHom.commutes]
    by_cases hc : c = Fin.last r
    · rw [if_pos hc, if_pos hc, ← map_mul, ← map_mul, mul_neg, inv_mul_cancel₀ hP.2.2.2.2.2.2]
      simp
    · rw [if_neg hc, if_neg hc]; simp
  | cast j =>
    simp only [wv, Fin.lastCases_castSucc]
    rw [hf_smul_l, h_rat, hermitian_flag_dual_basis hσ hJ hP]
    by_cases hc : c = Fin.castSucc j
    · rw [if_pos hc, if_pos hc]; simp
    · rw [if_neg hc, if_neg hc]; simp
end GlobalTheory.UnitriSection
