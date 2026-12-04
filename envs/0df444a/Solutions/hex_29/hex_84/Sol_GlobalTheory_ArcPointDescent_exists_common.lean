-- Prove2me | solution 1 for GlobalTheory.ArcPointDescent.exists_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:43:43.268458+00:00
-- url     : https://prove2.me/submissions/3f9394b1-71f1-4dc7-9810-3d374d8b8633

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_01.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationDataStatement
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Theorems.hex_a0.hex_89.Thm_GlobalTheory_ArcPointDescent_exists_finset
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_ed.hex_f9.Thm_GlobalTheory_exists_complete_dvr_finite_subalgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ArcPointDescent
namespace GlobalTheory.ArcPointDescent
theorem _root_.solution {V F R₁ A₁ R₂ A₂ : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : CDvr V) [Field F] [Algebra V F]
    [FaithfulSMul V F] [Algebra.IsAlgebraic V F] [CommRing R₁] [CommRing A₁] [CommRing R₂] [CommRing A₂]
    (g₁ : R₁ →+* A₁) (hg₁ : g₁.Finite) (φ₁ : R₁ →+* V) (ψ₁ : A₁ →+* F) (h₁ : ∀ r, ψ₁ (g₁ r) = algebraMap V F (φ₁ r))
    (g₂ : R₂ →+* A₂) (hg₂ : g₂.Finite) (φ₂ : R₂ →+* V) (ψ₂ : A₂ →+* F) (h₂ : ∀ r, ψ₂ (g₂ r) = algebraMap V F (φ₂ r)) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsLocalRing W) (α : V →+* W) (ω : W →+* F) (e₁ : A₁ →+* W)
      (e₂ : A₂ →+* W), CDvr W ∧ α.Finite ∧ Function.Injective ω ∧ (∀ v, ω (α v) = algebraMap V F v) ∧
      (∀ a, ω (e₁ a) = ψ₁ a) ∧ ∀ a, ω (e₂ a) = ψ₂ a := by
  classical
  obtain ⟨d, hc, h0⟩ := hV
  obtain ⟨s₁, i₁, m₁⟩ := exists_finset g₁ hg₁ φ₁ ψ₁ h₁
  obtain ⟨s₂, i₂, m₂⟩ := exists_finset g₂ hg₂ φ₂ ψ₂ h₂
  obtain ⟨W, dW, cW, -, fW, -, -, -, hW⟩ := GlobalTheory.exists_complete_dvr_finite_subalgebra V F (s₁ ∪ s₂)
  have : CharZero W := charZero_of_injective_algebraMap (R := V) fun x y h =>
    FaithfulSMul.algebraMap_injective V F (congrArg Subtype.val h)
  exact ⟨W, inferInstance, inferInstance, inferInstance, algebraMap V W, W.val.toRingHom,
    ψ₁.codRestrict W (m₁ W fun x hx => hW x (Finset.mem_union_left _ hx) (i₁ x hx)),
    ψ₂.codRestrict W (m₂ W fun x hx => hW x (Finset.mem_union_right _ hx) (i₂ x hx)),
    ⟨dW, cW, this⟩, RingHom.finite_algebraMap.2 fW, Subtype.val_injective, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
end GlobalTheory.ArcPointDescent
