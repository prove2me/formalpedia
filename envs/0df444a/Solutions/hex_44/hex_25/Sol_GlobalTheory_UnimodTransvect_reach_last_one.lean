-- Prove2me | solution 1 for GlobalTheory.UnimodTransvect.reach_last_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:42:37.126135+00:00
-- url     : https://prove2.me/submissions/0e41e323-472f-4877-8108-59b73e7894f7

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
import Theorems.hex_68.hex_8d.Thm_GlobalTheory_UnimodTransvect_tv_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
noncomputable section
open GlobalTheory GlobalTheory.UnimodTransvect
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]
variable {n : ℕ}
namespace GlobalTheory.UnimodTransvect
theorem _root_.solution (w : Fin (n + 1) → R) (c : Fin n → R)
    (hc : ∑ i, c i * w i.castSucc = 1) :
    ∃ g : GL (Fin (n + 1)) R, ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ w) (Fin.last n) = 1 := by
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (n + 1) → R, c' = Fin.snoc c 0 := ⟨_, rfl⟩
  have hcl : c' (Fin.last n) = 0 := by simp [hc']
  have hcw : c' ⬝ᵥ w = 1 := by
    rw [dotProduct, Fin.sum_univ_castSucc, hcl, zero_mul, add_zero]
    simpa [hc'] using hc
  refine ⟨tv (Pi.single (Fin.last n) 1) ((1 - w (Fin.last n)) • c') ?_, ?_⟩
  · rw [dotProduct_single, Pi.smul_apply, hcl, smul_zero, zero_mul]
  · rw [tv_mulVec, smul_dotProduct, hcw, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
    simp only [smul_eq_mul]
    ring
end GlobalTheory.UnimodTransvect
