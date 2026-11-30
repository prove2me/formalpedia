-- Prove2me | Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:22:31.446933+00:00
-- url     : https://prove2.me/theorems/53ece19a-d07c-5e96-95f6-121c7918325d
-- title:
--   Weil Divisor Sheaf Iso
-- statement:
--   Definitions and structural lemmas for Weil Divisor Sheaf Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Theorems.hex_29.hex_5d.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_ord_zero
import Theorems.hex_ee.hex_e2.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_valuation_le_exp_iff
import Theorems.hex_0e.hex_ed.Thm_GroundTheory_Arith_SchemeCoh_divisorSections_apply_eq
import Theorems.hex_ec.hex_78.Thm_GroundTheory_Arith_SchemeCoh_divisorSections_smul_apply
import Theorems.hex_c3.hex_8e.Thm_GroundTheory_Arith_SchemeCoh_exists_section_of_ord_nonneg
import Theorems.hex_88.hex_7f.Thm_GroundTheory_Arith_SchemeCoh_principalDivisor_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
section Mul
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
lemma mul_mem_divisorSections {D E : WeilDivisor X} (c : (X.functionField)ˣ)
    (hc : ∀ Z : PrimeDivisor X, D Z - E Z ≤ Z.ord (c : X.functionField)) {V : X.Opens}
    {f : V → X.functionField} (hf : f ∈ divisorSections D V) :
    (fun y => f y * (c : X.functionField)) ∈ divisorSections E V := by
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨W, hyW, h⟩ := hf.1 y
    exact ⟨W, hyW, fun z hz => by simp only [h z hz]⟩
  · set Z := PrimeDivisor.ofPoint y.1 hy
    by_cases hfy : f y = 0
    · simp [hfy]
    · have h1 := hf.2 y hy
      change Z.valuation (f y) ≤ WithZero.exp (D Z) at h1
      change Z.valuation (f y * c) ≤ WithZero.exp (E Z)
      rw [Z.valuation_le_exp_iff hfy] at h1
      rw [Z.valuation_le_exp_iff (mul_ne_zero hfy (Units.ne_zero c)),
        Z.ord_mul hfy (Units.ne_zero c)]
      have := hc Z
      omega
noncomputable def divisorMulPresheaf {D E : WeilDivisor X} (c : (X.functionField)ˣ)
    (hc : ∀ Z : PrimeDivisor X, D Z - E Z ≤ Z.ord (c : X.functionField)) :
    divisorPresheaf D ⟶ divisorPresheaf E where
  app _ := AddCommGrpCat.ofHom
    { toFun := fun f => ⟨fun y => f.1 y * c, mul_mem_divisorSections c hc f.2⟩
      map_zero' := Subtype.ext (funext fun _ => zero_mul _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => add_mul _ _ _) }
  naturality _ _ _ := rfl
noncomputable def divisorMul {D E : WeilDivisor X} (c : (X.functionField)ˣ)
    (hc : ∀ Z : PrimeDivisor X, D Z - E Z ≤ Z.ord (c : X.functionField)) :
    divisorSheaf D ⟶ divisorSheaf E :=
  ⟨PresheafOfModules.homMk (divisorMulPresheaf c hc) (fun _ _ _ =>
    Subtype.ext (funext fun _ => mul_assoc _ _ _))⟩
end Mul
section MulIso
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
noncomputable def divisorMulIso {D E : WeilDivisor X} (c : (X.functionField)ˣ)
    (hc : D - E = principalDivisor (Additive.ofMul c)) : divisorSheaf D ≅ divisorSheaf E where
  hom := divisorMul c (fun Z => by
    have := congrArg (fun F : WeilDivisor X => F Z) hc
    simp only [Finsupp.coe_sub, Pi.sub_apply, principalDivisor_apply] at this
    omega)
  inv := divisorMul c⁻¹ (fun Z => by
    have := congrArg (fun F : WeilDivisor X => F Z) hc
    simp only [Finsupp.coe_sub, Pi.sub_apply, principalDivisor_apply] at this
    have h := Z.ord_mul (Units.ne_zero c) (Units.ne_zero c⁻¹)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, PrimeDivisor.ord_one] at h
    omega)
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    ext f
    apply Subtype.ext
    funext y
    change f.1 y * c * ((c⁻¹ : (X.functionField)ˣ) : X.functionField) = f.1 y
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    ext f
    apply Subtype.ext
    funext y
    change f.1 y * ((c⁻¹ : (X.functionField)ˣ) : X.functionField) * c = f.1 y
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
end MulIso
section Basis
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
noncomputable def localBasis (D : WeilDivisor X) (U : X.Opens) (g : (X.functionField)ˣ)
    (hg : ∀ Z : PrimeDivisor X, Z.point ∈ U → Z.ord (g : X.functionField) = D Z) :
    divisorSections D U :=
  ⟨fun _ => ((g⁻¹ : (X.functionField)ˣ) : X.functionField), by
    refine ⟨fun y => ⟨⊤, trivial, fun _ _ => rfl⟩, fun y hy => ?_⟩
    rw [PrimeDivisor.valuation_le_exp_iff _ (Units.ne_zero _)]
    have h1 := PrimeDivisor.ord_mul (PrimeDivisor.ofPoint y.1 hy) (Units.ne_zero g)
      (Units.ne_zero g⁻¹)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, PrimeDivisor.ord_one,
      hg (PrimeDivisor.ofPoint y.1 hy) y.2] at h1
    dsimp only
    omega⟩
theorem localBasis_bijective (D : WeilDivisor X) (U : X.Opens) (g : (X.functionField)ˣ)
    (hg : ∀ Z : PrimeDivisor X, Z.point ∈ U → Z.ord (g : X.functionField) = D Z)
    (V : X.Opens) (hVU : V ≤ U) :
    Function.Bijective (fun r : Γ(X, V) => r • divisorSectionsRes D hVU (localBasis D U g hg)) := by
  by_cases hne : Nonempty V
  · constructor
    · intro r₁ r₂ h12
      obtain ⟨y⟩ := hne
      have : Nonempty V := ⟨y⟩
      have := congrArg (fun t : divisorSections D V => t.1 y) h12
      have h := mul_right_cancel₀ (Units.ne_zero g⁻¹) this
      rw [sectionValue_eq V y r₁, sectionValue_eq V y r₂] at h
      exact Scheme.germToFunctionField_injective X V h
    · intro t
      obtain ⟨y0⟩ := hne
      have : Nonempty V := ⟨y0⟩
      set c := t.1 y0
      have hord : ∀ Z : PrimeDivisor X, Z.point ∈ V →
          0 ≤ Z.ord (c * (g : X.functionField)) := by
        intro Z hZ
        by_cases hc : c = 0
        · rw [hc, zero_mul, PrimeDivisor.ord_zero]
        · rw [PrimeDivisor.ord_mul Z hc (Units.ne_zero g), hg Z (hVU hZ)]
          have ht := t.2.2 ⟨Z.point, hZ⟩ Z.2
          have hcZ : t.1 ⟨Z.point, hZ⟩ = c := divisorSections_apply_eq D t _ y0
          rw [hcZ] at ht
          have := (PrimeDivisor.valuation_le_exp_iff Z hc (D Z)).mp ht
          omega
      obtain ⟨r, hr⟩ := exists_section_of_ord_nonneg V _ hord
      refine ⟨r, Subtype.ext (funext fun y => ?_)⟩
      rw [divisorSections_smul_apply, sectionValue_eq, hr, divisorSections_apply_eq D t y y0]
      change c * (g : X.functionField) * ((g⁻¹ : (X.functionField)ˣ) : X.functionField) = c
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  · have hV : V = ⊥ := by
      ext y
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hy => hne ⟨⟨y, hy⟩⟩
    have : Subsingleton Γ(X, V) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hV)
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun t => ⟨0, Subtype.ext (funext fun y => ?_)⟩⟩
    exact (hne ⟨y⟩).elim
noncomputable def divisorSectionsOne (V : X.Opens) : divisorSections (0 : WeilDivisor X) V :=
  divisorSectionsRes 0 le_top (localBasis 0 ⊤ 1 (fun Z _ => by simp [PrimeDivisor.ord_one]))
noncomputable def unitToDivisorZero (V : (Opens X)ᵒᵖ) :
    (X.ringCatSheaf.obj.obj V) →ₗ[X.ringCatSheaf.obj.obj V]
      ((divisorPresheaf (0 : WeilDivisor X)).obj V) :=
  LinearMap.toSpanSingleton _ _ (divisorSectionsOne V.unop)
lemma unitToDivisorZero_bijective (V : (Opens X)ᵒᵖ) :
    Function.Bijective (unitToDivisorZero (X := X) V) :=
  localBasis_bijective 0 ⊤ 1 (fun Z _ => by simp [PrimeDivisor.ord_one]) V.unop le_top
noncomputable def divisorSheafZeroIso :
    SheafOfModules.unit X.ringCatSheaf ≅ divisorSheaf (0 : WeilDivisor X) :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
    (PresheafOfModules.isoMk
      (fun V => (LinearEquiv.ofBijective (unitToDivisorZero V)
        (unitToDivisorZero_bijective V)).toModuleIso)
      (fun V W i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        apply Subtype.ext
        funext y
        change sectionValue W.unop y (X.presheaf.map i r) * 1 =
          sectionValue V.unop ⟨y.1, i.unop.le y.2⟩ r * 1
        exact congrArg (· * 1) (sectionValue_res i.unop.le y (show Γ(X, V.unop) from r))))
end Basis
section Hom
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
end Hom
section Iso
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
end Iso
end GroundTheory.Arith.SchemeCoh


