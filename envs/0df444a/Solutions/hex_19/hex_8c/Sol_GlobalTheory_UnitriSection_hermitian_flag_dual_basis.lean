-- Prove2me | solution 1 for GlobalTheory.UnitriSection.hermitian_flag_dual_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:29:23.831072+00:00
-- url     : https://prove2.me/submissions/a261c445-091f-4feb-885b-2f401acdfcee

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_64.hex_6d.Thm_GlobalTheory_UnitriSection_frameInitialVectors_castSucc
import Theorems.hex_15.hex_c2.Thm_GlobalTheory_UnitriSection_frameInitialVectors_last
import Theorems.hex_a6.hex_c2.Thm_GlobalTheory_UnitriSection_hE_symm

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
namespace GlobalTheory.UnitriSection
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (j : Fin r)
    (c : Fin (r + 1)) : hE σ J (P.f j) (F0 P c) = if c = Fin.castSucc j then 1 else 0 := by
  induction c using Fin.lastCases with
  | last => rw [frameInitialVectors_last, if_neg (Fin.castSucc_ne_last j).symm]; exact hP.2.2.2.2.1 j
  | cast k =>
    rw [frameInitialVectors_castSucc, ← hE_symm hσ hJ, hP.2.2.1 k j]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Fin.castSucc_inj]
end GlobalTheory.UnitriSection
