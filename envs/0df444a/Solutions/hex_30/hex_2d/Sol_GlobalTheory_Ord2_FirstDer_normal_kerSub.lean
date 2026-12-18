-- Prove2me | solution 1 for GlobalTheory.Ord2.FirstDer.normal_kerSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:46:31.218861+00:00
-- url     : https://prove2.me/submissions/50a86d8e-42ff-442b-b307-fa6ff21a8fde

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_7c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIneSmulIff
import Definitions.hex_5d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSmulLeSelf
import Definitions.hex_c5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedCocycleKillsRoots
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix Pointwise
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.FirstDer
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
namespace GlobalTheory.Ord2.FirstDer
theorem _root_.solution {W : R2 Ω l} {ψ : G ℚ Ω →* Multiplicative (ZMod (l ^ n))} {Y : G ℚ Ω → ZMod (l ^ n) → Fin 2 → Qbar l}
    (hY : ∀ s t x, Y (s * t) x = Y s x + mat W s *ᵥ Y t (x - (ψ s).toAdd)) : (kerSub W ψ Y hY).Normal := by
  refine ⟨fun g hg s => ?_⟩
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have e1 : W (s * g) = W s := by rw [map_mul, hg1, mul_one]
  have e2 : ψ (s * g) = ψ s := by rw [map_mul, hg2, mul_one]
  have e1' : mat W (s * g) = mat W s := by unfold mat; rw [e1]
  refine ⟨by rw [map_mul, e1, map_inv, mul_inv_cancel], by rw [map_mul, e2, map_inv, mul_inv_cancel], fun x => ?_⟩
  rw [hY (s * g) s⁻¹ x, hY s g x, hg3, Matrix.mulVec_zero, add_zero, e1', e2, ← hY s s⁻¹ x, mul_inv_cancel,
    coc_one hY]
end GlobalTheory.Ord2.FirstDer
