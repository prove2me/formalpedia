-- Prove2me | solution 1 for GlobalTheory.UnitriSection.yv_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:24.6114+00:00
-- url     : https://prove2.me/submissions/396d7f57-7107-48e9-a66a-e10c4328a8f1

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_99.hex_79.Thm_GlobalTheory_UnitriSection_hf_sum_l
import Theorems.hex_8c.hex_11.Thm_GlobalTheory_UnitriSection_hf_symm
import Theorems.hex_e1.hex_62.Thm_GlobalTheory_UnitriSection_sigR_invol
import Theorems.hex_f3.hex_1b.Thm_GlobalTheory_UnitriSection_JR_herm
import Theorems.hex_12.hex_9e.Thm_GlobalTheory_UnitriSection_yv_perp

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
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (b : Fin (r + 1)) :
    hA (yv R P x b) (yv R P x b) = 0 := by
  have h1 := hf_sum_l (sigR R σ) (JR R J) Finset.univ (coef R x b)
    (fun a => ratV (F := F) R (F0 P a)) (yv R P x b)
  rw [show hA (yv R P x b) (yv R P x b) = hA (∑ a, coef R x b a • ratV (F := F) R (F0 P a)) (yv R P x b)
    from rfl, h1]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← hf_symm _ _ (sigR_invol R σ hσ) (fun i j => JR_herm R σ J hJ i j), yv_perp x hP, map_zero, mul_zero]
end GlobalTheory.UnitriSection
