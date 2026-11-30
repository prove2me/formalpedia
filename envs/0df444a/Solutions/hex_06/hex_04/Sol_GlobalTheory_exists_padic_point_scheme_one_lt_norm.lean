-- Prove2me | solution 1 for GlobalTheory.exists_padic_point_scheme_one_lt_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:31:40.419225+00:00
-- url     : https://prove2.me/submissions/aa0a7788-7c80-4f04-bdfd-8849ddf74444

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_14.hex_4f.Thm_GlobalTheory_exists_padic_point_one_lt_norm
import Theorems.hex_ae.hex_43.Thm_GlobalTheory_algebraMap_mem_range_atPrime_iff
import Theorems.hex_3b.hex_7f.Thm_GlobalTheory_top_le_preimage_iff_genericPoint_mem
import Theorems.hex_a2.hex_a9.Thm_GlobalTheory_AffinePointValues_appLE_specMap_fromSpec
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_charZero_sections_of_flat
import Theorems.hex_b0.hex_48.Thm_GlobalTheory_finiteType_int_sections
import Theorems.hex_d5.hex_77.Thm_GlobalTheory_mem_primeIdealOf_iff_evaluation_eq_zero
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
local notation "genericPt(" p ", " K ", " y ")" =>
  Spec.map (CommRingCat.ofHom (algebraMap (integralClosure ℤ_[p] K) K)) ≫ y
variable {Z : Scheme.{0}} [IsIntegral Z] (π : Z ⟶ Spec (.of ℤ)) [Flat π] [LocallyOfFiniteType π]
include π
namespace GlobalTheory
theorem _root_.solution {p : ℕ} [Fact p.Prime] {x : Z}
    (hx : IsClosed ({x} : Set Z)) (hp : (p : Z.residueField x) = 0)
    [IsIntegrallyClosed (Z.presheaf.stalk x)] {U : Z.Opens} [Nonempty U] (U' : Z.Opens)
    [Nonempty U'] {φ : Γ(Z, U)}
    (h : Z.germToFunctionField U φ ∉ (algebraMap (Z.presheaf.stalk x) Z.functionField).range) :
    ∃ K₀ : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K₀ ∧
      ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K], K₀ ≤ K →
        ∃ (y : Spec (.of (integralClosure ℤ_[p] K)) ⟶ Z) (hy : ⊤ ≤ (genericPt(p, K, y)) ⁻¹ᵁ U),
          y (closedPoint (integralClosure ℤ_[p] K)) = x ∧ y (genericPoint _) ∈ U' ∧
            1 < ‖(((Scheme.ΓSpecIso (.of K)).hom ((genericPt(p, K, y)).appLE U ⊤ hy φ) : K) :
              PadicAlgCl p)‖ := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  haveI := finiteType_int_sections π hV
  haveI := charZero_sections_of_flat π hV
  haveI := hV.primeIdealOf_isMaximal_of_isClosed ⟨x, hxV⟩ hx
  have hg : ∀ (W : Z.Opens) [Nonempty W], genericPoint Z ∈ W := fun W h =>
    ((genericPoint_spec Z).mem_open_set_iff W.isOpen).mpr (by simpa using h)
  obtain ⟨f, hfU, hxf⟩ := hV.exists_basicOpen_le (V := U ⊓ U') ⟨_, hg U, hg U'⟩ (hg V)
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hxf
  haveI : Nonempty (Z.basicOpen f) := ⟨⟨_, hxf⟩⟩
  letI : Algebra Γ(Z, V) (Z.presheaf.stalk x) := Z.presheaf.algebra_section_stalk ⟨x, hxV⟩
  haveI : IsLocalization.AtPrime (Z.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  haveI : IsScalarTower Γ(Z, V) (Z.presheaf.stalk x) Z.functionField :=
    functionField_isScalarTower Z V ⟨x, hxV⟩
  haveI := hV.isLocalization_basicOpen f
  haveI : IsScalarTower Γ(Z, V) Γ(Z, Z.basicOpen f) Z.functionField := .of_algebraMap_eq fun a =>
    (Z.presheaf.germ_res_apply (homOfLE (Z.basicOpen_le f)) _ _ a).symm
  haveI : FaithfulSMul Γ(Z, V) Z.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Z.germToFunctionField_injective V)
  let φ' : Γ(Z, Z.basicOpen f) := Z.presheaf.map (homOfLE (hfU.trans inf_le_left)).op φ
  have hφ' : algebraMap _ Z.functionField φ' = Z.germToFunctionField U φ :=
    Z.presheaf.germ_res_apply (homOfLE (hfU.trans inf_le_left)) _ _ φ
  rw [← hφ', algebraMap_mem_range_atPrime_iff f (hV.primeIdealOf ⟨x, hxV⟩).asIdeal] at h
  push Not at h
  obtain ⟨K₀, hK₀, H⟩ := exists_padic_point_one_lt_norm (p := p)
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    ((mem_primeIdealOf_iff_evaluation_eq_zero hV hxV _).mpr (by simpa using hp))
    (Z.presheaf.stalk x) hf one_ne_zero h
  refine ⟨K₀, hK₀, fun K _ hK => ?_⟩
  obtain ⟨y, hyf, hy, -, hlt⟩ := H K hK
  let y' : Spec (.of (integralClosure ℤ_[p] K)) ⟶ Z :=
    Spec.map (CommRingCat.ofHom y) ≫ hV.fromSpec
  have hgen : y' (genericPoint _) ∈ Z.basicOpen f := by
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage, hV.fromSpec_preimage_basicOpen,
      genericPoint_eq_bot_of_affine]
    exact hyf
  have hD := (top_le_preimage_iff_genericPoint_mem (K := K) y' _).mpr hgen
  have hU := (top_le_preimage_iff_genericPoint_mem (K := K) y' U).mpr (hfU hgen).1
  refine ⟨y', hU, ?_, (hfU hgen).2, ?_⟩
  · refine (Scheme.Hom.comp_apply _ _ _).trans ?_
    exact (congrArg hV.fromSpec (PrimeSpectrum.ext hy)).trans (hV.fromSpec_primeIdealOf ⟨x, hxV⟩)
  · have e : IsLocalization.Away.lift f (isUnit_val_comp_of_ne_zero y hyf) =
        ((genericPt(p, K, y')).appLE (Z.basicOpen f) ⊤ hD ≫ (Scheme.ΓSpecIso (.of K)).hom).hom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers f) ?_
      rw [IsLocalization.Away.lift_comp]
      have e1 : (genericPt(p, K, y')) = Spec.map (CommRingCat.ofHom
          ((algebraMap (integralClosure ℤ_[p] K) K).comp y)) ≫ hV.fromSpec := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      have e2 : ∀ (t : Spec (.of K) ⟶ Z) (ht : ⊤ ≤ t ⁻¹ᵁ Z.basicOpen f) (g : Γ(Z, V) ⟶ .of K),
          t = Spec.map g ≫ hV.fromSpec →
          g = Z.presheaf.map (homOfLE (Z.basicOpen_le f)).op ≫ t.appLE (Z.basicOpen f) ⊤ ht ≫
            (Scheme.ΓSpecIso (.of K)).hom := by
        rintro t ht g rfl
        rw [Scheme.Hom.map_appLE_assoc, AffinePointValues.appLE_specMap_fromSpec]
      exact congrArg CommRingCat.Hom.hom (e2 _ hD _ e1)
    rw [e] at hlt
    have e3 := (genericPt(p, K, y')).map_appLE hD (homOfLE (hfU.trans inf_le_left)).op
    rw [← e3]
    exact hlt
end GlobalTheory
