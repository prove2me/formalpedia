-- Prove2me | solution 1 for GlobalTheory.PicDiv.pic_divisible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:47:06.924846+00:00
-- url     : https://prove2.me/submissions/d8e1b1bd-396f-4c05-b8cb-7770c76c89f6

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Definitions.hex_13.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletionEmbedding
import Definitions.hex_44.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeCountGenerates
import Definitions.hex_eb.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupNthPowerOfCodimOneMod
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalBoundedIn
import Definitions.hex_3e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetsMemSubalgebraOfFiniteType
import Definitions.hex_9f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CcSubst
import Definitions.hex_77.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroForallPointExtendSubalgebra
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseDerivativePowerSeriesMulSubstLeibnizStatement
import Definitions.hex_ed.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasseJetVanishingMemPowStatement
import Definitions.hex_0d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOneStatement
import Definitions.hex_43.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableNormalisationReducedFibresStatement
import Definitions.hex_49.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicDivisibleDedekindFiniteTypeAlgClosed
import Theorems.hex_2c.hex_47.Thm_GlobalTheory_PicDiv_exists_classGroup_mk0_eq_mul_pow_reduced
import Theorems.hex_b5.hex_7e.Thm_GlobalTheory_PicDiv_injective_of_finite_not_field
import Theorems.hex_6b.hex_af.Thm_GlobalTheory_PicDiv_classGroup_nthPower_of_codim_one_mod
import Theorems.hex_5e.hex_9d.Thm_GlobalTheory_T_exists_separable_normalization_reduced_fibers
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_98.hex_64.Thm_P2M_GlobalTheory_T_exists_finrank_quotient_span_mod_eq_one__6314db949f9f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv
namespace GlobalTheory.PicDiv
theorem _root_.solution : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), IsUnit (q : k) → ∀ c : CommRing.Pic B, ∃ d, d ^ q = c := by
  intro k B _ _ _ _ _ _ _ q hq c
  suffices h : ∀ c : ClassGroup B, ∃ d, d ^ q = c by
    obtain ⟨d, hd⟩ := h ((ClassGroup.equivPic B).symm c)
    exact ⟨ClassGroup.equivPic B d, by rw [← map_pow, hd, MulEquiv.apply_symm_apply]⟩
  intro c
  have hNk : (q : k) ≠ 0 := hq.ne_zero
  have hq0 : q ≠ 0 := by rintro rfl; exact hNk (by simp)
  by_cases hfield : IsField B
  · refine ⟨1, ?_⟩
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective c
    rw [one_pow, eq_comm, ClassGroup.mk0_eq_one_iff]
    have hI0 : I ≠ ⊥ := nonZeroDivisors.ne_zero hI
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
    have hu : IsUnit x := by
      obtain ⟨z, hz⟩ := hfield.mul_inv_cancel hx0
      exact isUnit_iff_exists_inv.mpr ⟨z, hz⟩
    rw [Ideal.eq_top_of_isUnit_mem I hxI hu]
    exact ⟨⟨1, by simp⟩⟩
  rcases Nat.lt_or_ge q 2 with h1 | h2
  · have : q = 1 := by omega
    subst this; exact ⟨c, pow_one c⟩
  obtain ⟨y, hfin, hred⟩ := GlobalTheory.T.exists_separable_normalization_reduced_fibers k B hfield
  letI : Algebra k[X] B := (Polynomial.aeval y).toRingHom.toAlgebra
  have hmap : ∀ p : k[X], algebraMap k[X] B p = Polynomial.aeval y p := fun p => rfl
  haveI : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hmap, Polynomial.algebraMap_eq, Polynomial.aeval_C])
  haveI : Module.Finite k[X] B := hfin
  have hinj : Function.Injective (algebraMap k[X] B) := injective_of_finite_not_field k B y hfin hfield
  haveI : Module.IsTorsionFree k[X] B := (NoZeroSMulDivisors.iff_algebraMap_injective).mpr hinj
  haveI : Module.Free k[X] B := Module.free_of_finite_type_torsion_free'
  have hred' : (∃ δ : k[X], δ ≠ 0 ∧ ∀ α : k, δ.eval α ≠ 0 → ∀ Q : Ideal B, Q.IsMaximal → algebraMap k[X] B (X - C α) ∉ Q ^ 2) := by
    obtain ⟨δ, hδ0, hδ⟩ := hred
    refine ⟨δ, hδ0, fun α hα Q hQ => ?_⟩
    rw [hmap, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact hδ α hα Q hQ
  have key := exists_classGroup_mk0_eq_mul_pow_reduced k B hred' q h2 hNk
  obtain ⟨f, hf0, hfmod⟩ := GlobalTheory.T.exists_finrank_quotient_span_mod_eq_one' k B q (by omega)
  obtain ⟨d, hd⟩ := classGroup_nthPower_of_codim_one_mod k B q (by omega) key ⟨f, hf0, hfmod⟩ c
  exact ⟨d, hd.symm⟩
end GlobalTheory.PicDiv
