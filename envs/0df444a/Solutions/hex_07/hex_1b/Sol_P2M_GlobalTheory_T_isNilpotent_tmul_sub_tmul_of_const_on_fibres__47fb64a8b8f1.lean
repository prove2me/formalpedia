-- Prove2me | solution 1 for P2M_GlobalTheory_T_isNilpotent_tmul_sub_tmul_of_const_on_fibres__47fb64a8b8f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:24:03.599325+00:00
-- url     : https://prove2.me/submissions/ae20f9ab-82d0-4b50-92f9-e643b04796c9

import Mathlib
import Definitions.hex_4f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNilpotentTmulSubTmulOfConstOnFibres
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNilpotentTmulSubTmulOfConstOnFibresStatement
import Theorems.hex_99.hex_3f.Thm_GlobalTheory_ClassFin_isNilpotent_tmul_sub_tmul_of_const_on_fibres


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B A : Type) [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A] [Algebra.FiniteType ℂ A] (f : A), (∀ χ χ' : A →ₐ[ℂ] ℂ, (∀ b : B, χ (algebraMap B A b) = χ' (algebraMap B A b)) → χ f = χ' f) → IsNilpotent (f ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] f) := by
  first | exact @GlobalTheory.ClassFin.isNilpotent_tmul_sub_tmul_of_const_on_fibres | exact GlobalTheory.ClassFin.isNilpotent_tmul_sub_tmul_of_const_on_fibres | (intros; apply GlobalTheory.ClassFin.isNilpotent_tmul_sub_tmul_of_const_on_fibres <;> assumption)
end _root_.GlobalTheory.T
