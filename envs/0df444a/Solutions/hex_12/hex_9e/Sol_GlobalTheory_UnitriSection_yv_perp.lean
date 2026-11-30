-- Prove2me | solution 1 for GlobalTheory.UnitriSection.yv_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:39:57.876283+00:00
-- url     : https://prove2.me/submissions/64ea503e-af5d-4c35-b2be-e5177010a8f6

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_99.hex_79.Thm_GlobalTheory_UnitriSection_hf_sum_l
import Theorems.hex_69.hex_a8.Thm_GlobalTheory_UnitriSection_h_rat
import Theorems.hex_55.hex_b3.Thm_GlobalTheory_UnitriSection_coef_last
import Theorems.hex_64.hex_6d.Thm_GlobalTheory_UnitriSection_frameInitialVectors_castSucc
import Theorems.hex_28.hex_09.Thm_GlobalTheory_UnitriSection_hermitianFormE_frameE_initialVectors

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
theorem _root_.solution (hP : P.IsStd σ J T) (b c : Fin (r + 1)) :
    hA (yv R P x b) (ratV (F := F) R (F0 P c)) = 0 := by
  unfold yv
  rw [hf_sum_l]
  refine Finset.sum_eq_zero fun a _ => ?_
  induction a using Fin.lastCases with
  | last => rw [coef_last, map_zero, zero_mul]
  | cast i => rw [frameInitialVectors_castSucc, h_rat, hermitianFormE_frameE_initialVectors hP, map_zero, mul_zero]
end GlobalTheory.UnitriSection
