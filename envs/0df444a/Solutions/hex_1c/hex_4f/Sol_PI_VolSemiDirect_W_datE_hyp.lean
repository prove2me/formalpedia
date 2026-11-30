-- Prove2me | solution 1 for PI.VolSemiDirect.W.datE_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:25:34.256498+00:00
-- url     : https://prove2.me/submissions/83fb0c05-e18f-45f2-b706-782aa4883a4a

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {σ J P T}
namespace PI.VolSemiDirect.W
theorem _root_.solution (hσσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) :
    (datE σ J P T).Hyp := by
  obtain ⟨hee, hff, hef, hez, hfz, hzz, hT⟩ := hP
  refine ⟨fun x => ?_, fun i j => ?_, hee, hff, hef, hez, hfz, ?_⟩
  · show σ (σ x) = x
    exact hσσ x
  · show σ (J j i) = J i j
    exact hJ.1 i j
  · show (algebraMap F E (-T))⁻¹ * hE σ J P.z P.z = 1
    rw [hzz, inv_mul_cancel₀]
    rw [Ne, map_eq_zero_iff _ (algebraMap F E).injective, neg_eq_zero]
    exact hT
end PI.VolSemiDirect.W
