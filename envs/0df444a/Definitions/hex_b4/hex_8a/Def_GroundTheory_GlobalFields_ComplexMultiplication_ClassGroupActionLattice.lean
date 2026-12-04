-- Prove2me | Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:19:08.738158+00:00
-- url     : https://prove2.me/theorems/b48a13b5-67b4-5a16-9125-bb96405e2e35
-- title:
--   Class Group Action Lattice
-- statement:
--   Definitions and structural lemmas for Class Group Action Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionLattice.lean

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620


set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
namespace GroundTheory.Global
namespace Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
def idealLattice (I : FractionalIdeal (𝓞 K)⁰ K) : Submodule ℤ ℂ :=
  Submodule.map σ.toIntAlgHom.toLinearMap ((I : Submodule (𝓞 K) K).restrictScalars ℤ)
def cmRing : Subring ℂ := (σ.comp (algebraMap (𝓞 K) K)).range
def cmRingEquiv : 𝓞 K ≃+* cmRing σ :=
  RingEquiv.ofBijective (σ.comp (algebraMap (𝓞 K) K)).rangeRestrict
    ⟨fun a b h ↦ (FaithfulSMul.algebraMap_injective (𝓞 K) K) (σ.injective (congrArg Subtype.val h)),
      (σ.comp (algebraMap (𝓞 K) K)).rangeRestrict_surjective⟩
section Quadratic
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
theorem exists_rat_eq_of_im_eq_zero {x : K} (hx : (σ x).im = 0) : ∃ q : ℚ, algebraMap ℚ K q = x := by
  by_contra hq
  push_neg at hq
  have hind : LinearIndependent ℚ ![1, x] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at hst
      exact ⟨hst, rfl⟩
    · exfalso
      apply hq (-(s / t))
      rw [Algebra.algebraMap_eq_smul_one] at *
      have : t • x = -(s • (1 : K)) := eq_neg_of_add_eq_zero_right hst
      calc (-(s / t)) • (1 : K) = t⁻¹ • (-(s • (1 : K))) := by
            rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
        _ = x := by rw [← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  let b := basisOfLinearIndependentOfCardEqFinrank hind (by rw [hK]; rfl)
  have hreal : ∀ y : K, (σ y).im = 0 := by
    intro y
    rw [← b.sum_repr y, Fin.sum_univ_two]
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, Rat.smul_def, map_mul, map_one,
      mul_one, map_ratCast, Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re,
      hx, Complex.one_im, zero_mul, mul_zero, add_zero]
  have hR : ComplexEmbedding.IsReal σ := by
    rw [ComplexEmbedding.isReal_iff]
    ext y
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_im]
    exact hreal y
  exact InfinitePlace.isComplex_mk_iff.mp (IsTotallyComplex.isComplex _) hR
omit [IsTotallyComplex K] in
theorem card_chooseBasisIndex (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = 2 := by
  rw [← hK, ← finrank_eq_card_basis (basisOfFractionalIdeal K I)]
def idealBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Basis (Fin 2) ℚ K :=
  (basisOfFractionalIdeal K I).reindex (Fintype.equivFinOfCardEq (card_chooseBasisIndex hK I))
theorem linearIndependent_real {a c : K} (h : LinearIndependent ℚ ![a, c]) :
    LinearIndependent ℝ ![σ a, σ c] := by
  have ha : a ≠ 0 := by simpa using h.ne_zero 0
  have hσa : σ a ≠ 0 := (map_ne_zero σ).2 ha
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero, Complex.real_smul, mul_eq_zero] at hst
    exact ⟨by exact_mod_cast hst.resolve_right hσa, rfl⟩
  · exfalso
    rw [Complex.real_smul, Complex.real_smul] at hst
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hc : σ (c / a) = ((-(s / t) : ℝ) : ℂ) := by
      rw [map_div₀, div_eq_iff hσa]
      push_cast
      field_simp
      linear_combination hst
    obtain ⟨q, hq⟩ := exists_rat_eq_of_im_eq_zero σ hK (x := c / a) (by rw [hc, Complex.ofReal_im])
    have hq' : (q : K) = c / a := hq
    have e : q • a + (-1 : ℚ) • c = 0 := by
      rw [Rat.smul_def, Rat.smul_def, hq', div_mul_cancel₀ _ ha]
      simp
    exact absurd (h q (-1) e).2 (by norm_num)
def idealPeriodPair (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : PeriodPair where
  ω₁ := σ (idealBasis hK I 0)
  ω₂ := σ (idealBasis hK I 1)
  indep := by
    apply linearIndependent_real σ hK
    have := (idealBasis hK I).linearIndependent
    convert this using 1
    ext i
    fin_cases i <;> rfl
end Quadratic
end Elliptic
end GroundTheory.Global


