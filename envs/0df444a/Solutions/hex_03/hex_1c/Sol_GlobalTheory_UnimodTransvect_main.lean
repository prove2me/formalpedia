-- Prove2me | solution 1 for GlobalTheory.UnimodTransvect.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:54:29.413855+00:00
-- url     : https://prove2.me/submissions/8b7af931-e655-4c13-a48b-e8a17f6264e2

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
import Theorems.hex_68.hex_8d.Thm_GlobalTheory_UnimodTransvect_tv_mulVec
import Theorems.hex_c0.hex_e3.Thm_GlobalTheory_UnimodTransvect_vecMul_tv_inv
import Theorems.hex_7b.hex_09.Thm_GlobalTheory_UnimodTransvect_reach_of_last_one
import Theorems.hex_44.hex_25.Thm_GlobalTheory_UnimodTransvect_reach_last_one
import Theorems.hex_57.hex_e5.Thm_GlobalTheory_UnimodTransvect_reach_first_unimod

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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s → ∀ (n : ℕ), s ≤ n → ∀ v f : Fin (n + 1) → R, f ⬝ᵥ v = 1 → ∃ g : GL (Fin (n + 1)) R, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ v = Pi.single (Fin.last n) 1 ∧ f ᵥ* ((g⁻¹ : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = Pi.single (Fin.last n) 1 := by
  intro R _ s hS n hn v f hfv
  obtain ⟨g1, c, hc⟩ := reach_first_unimod hS hn v f hfv
  obtain ⟨g2, hg2⟩ := reach_last_one _ c hc
  obtain ⟨g3, hg3⟩ := reach_of_last_one _ hg2
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin (n + 1)) R, g = g3 * g2 * g1 := ⟨_, rfl⟩
  have hgv : (g : Matrix _ _ R) *ᵥ v = Pi.single (Fin.last n) 1 := by
    rw [hg, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hg3
  obtain ⟨f', hf'⟩ : ∃ f' : Fin (n + 1) → R, f' = f ᵥ* ((g⁻¹ : GL _ R) : Matrix _ _ R) := ⟨_, rfl⟩
  have hfl : f' (Fin.last n) = 1 := by
    have : f' ⬝ᵥ ((g : Matrix _ _ R) *ᵥ v) = 1 := by
      rw [hf', ← dotProduct_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, hfv]
    rwa [hgv, dotProduct_single, mul_one] at this
  have hb : (f' - Pi.single (Fin.last n) 1) ⬝ᵥ Pi.single (Fin.last n) (1 : R) = 0 := by
    rw [dotProduct_single, Pi.sub_apply, hfl, Pi.single_eq_same]
    ring
  refine ⟨tv (Pi.single (Fin.last n) 1) (f' - Pi.single (Fin.last n) 1) hb * g, ?_, ?_⟩
  · rw [Units.val_mul, ← mulVec_mulVec, hgv, tv_mulVec, hb, zero_smul, add_zero]
  · rw [_root_.mul_inv_rev, Units.val_mul, ← vecMul_vecMul, ← hf', vecMul_tv_inv, dotProduct_single,
      hfl, mul_one, one_smul]
    abel
end GlobalTheory.UnimodTransvect
