-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.card_compactH_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:28.018384+00:00
-- url     : https://prove2.me/submissions/73187b0a-b837-40bd-ac3a-554dccb99e2c

import Mathlib
import Definitions.hex_5b.hex_91.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryCard
import Definitions.hex_d4.hex_2d.Def_WeilConjectures_CurveTrace_HcBasicHeavy1
import Definitions.hex_ec.hex_2e.Def_WeilConjectures_CurveTrace_HcBasicHeavy2
import Definitions.hex_8d.hex_3d.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSectionsHeavy
import Theorems.hex_ae.hex_b9.Thm_WeilConjectures_CurveTrace_Twist_BoundaryRetraction_constant_globalSectionsGerm_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.card_compactH_one_mul`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Abstract

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

include hS in

theorem H_map_f_surjective (q : ℕ) (h : Subsingleton (S.X₃.H (q + 1))) :
    Function.Surjective (Sheaf.H.map S.f (q + 1)) := by
  intro y
  have hy : y ∈ (Sheaf.H.map S.g (q + 1)).ker := (AddMonoidHom.mem_ker).2 (Subsingleton.elim _ _)
  rw [← map_f_range hS (q + 1)] at hy
  exact hy

variable {G : Type*} [AddCommGroup G] (e : S.X₃.H 0 ≃+ G)

theorem range_comp_H_map_g_zero : (e.toAddMonoidHom.comp (Sheaf.H.map S.g 0)).range =
    ((bdry hS 0).comp e.symm.toAddMonoidHom).ker := by
  ext y
  have h : e.symm y ∈ (bdry hS 0).ker ↔ e.symm y ∈ (Sheaf.H.map S.g 0).range := by
    rw [bdry_ker]
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range] at h
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, AddMonoidHom.coe_comp,
    Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [h]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, by rw [AddEquiv.symm_apply_apply]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [hx, AddEquiv.apply_symm_apply]⟩

end Abstract

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem range_resZ (F : SmallEtaleAbelianSheaf X) : (resZ i F).range = (bdryZ i F).ker :=
  range_comp_H_map_g_zero (excision_shortExact i F) (eZ i F)

section FiniteZ

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [IsFinite (i ≫ c)]

include c in

theorem HcToH_one_surjective (F : SmallEtaleAbelianSheaf X) :
    Function.Surjective (HcToH i F 1) :=
  H_map_f_surjective (excision_shortExact i F) 0 (subsingleton_H_X₃ i c F 0)

end FiniteZ

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (F : SmallEtaleAbelianSheaf Y)
  (H : SmallEtaleAbelianSheaf X) (a : (smallEtalePullback f).obj F ⟶ H)

theorem extZero_pullbackCoefficient (v : F.H 0) :
    Ext.addEquiv₀ (Sheaf.H.map a 0
      ((Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        (v.mapExactFunctor (smallEtalePullback f)) (zero_add 0))) =
    CompactSupportModel.sectionsFunctor.map a ((Godement.sectionsPullback f).app F (Ext.addEquiv₀ v)) := by
  apply (Ext.mk₀_bijective _ H).injective
  rw [Ext.mk₀_addEquiv₀_apply]
  conv_lhs => rw [← Ext.mk₀_addEquiv₀_apply v]
  simp only [Sheaf.H.map_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  rfl
end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}}

theorem extZero_constantSectionsPullback (f : X ⟶ Y) (A : Ab.{1}) (v : (const Y A).H 0) :
    Ext.addEquiv₀ (pullbackH f A 0 v) = constantSectionsPullback f A (Ext.addEquiv₀ v) := by
  have h := extZero_pullbackCoefficient f (const Y A) (const X A) (constIso f A).hom v
  simp only [Sheaf.H.map_apply] at h
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ext.comp_assoc_of_third_deg_zero]
  simp only [Ext.comp_assoc_of_third_deg_zero] at h
  convert h using 1 <;> rfl

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (A : Ab.{1})

theorem globalSectionsEquiv_constantGlobalSection (m : A) :
    globalSectionsEquiv (const X A) (constantGlobalSection X A m) =
      (WeilConjectures.HigherDirectImage.Sp.cAdjX X).unit.app A m := by
  let z := (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm m
  let adj := WeilConjectures.HigherDirectImage.Sp.cAdjX X
  have h := adj.homEquiv_naturality_left z (𝟙 (const X A))
  simp only [Category.comp_id, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id] at h
  have hz : z (ULift.up 1) = m := (AddCommGrpCat.uliftZMultiplesAddEquiv A).apply_symm_apply m
  have hv := ConcreteCategory.congr_hom h (ULift.up 1)
  simp only [ConcreteCategory.comp_apply, hz] at hv
  convert hv using 1 <;> rfl

variable {X} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
theorem globalSectionsGerm_constantGlobalSection (m : A) :
    globalSectionsGerm s (const X A) (constantGlobalSection X A m) =
      WeilConjectures.HigherDirectImage.Sp.constGerm s A m := by
  change (Scheme.pointSmallEtale s).toPresheafFiber _ (topPt (s := s)) (const X A).obj
    (globalSectionsEquiv (const X A) (constantGlobalSection X A m)) = _
  rw [globalSectionsEquiv_constantGlobalSection]
  rfl

variable {Y : Scheme.{0}} (f : X ⟶ Y)
theorem sectionsPullback_constantGlobalSection (m : A) :
    CompactSupportModel.sectionsFunctor.map (constIso f A).hom
      ((Godement.sectionsPullback f).app (const Y A) (constantGlobalSection Y A m)) =
    constantGlobalSection X A m := by
  let z := (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm m
  have h : (smallEtalePullback f).map ((constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).map z) ≫
      (constIso f A).hom = (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom ≫
        (constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map z :=
    (smallEtalePullbackConstantIso f).hom.naturality z
  change ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫
    (smallEtalePullback f).map ((constantSheaf (smallEtaleSiteTopology Y) Ab.{1}).map z)) ≫
      (constIso f A).hom = _
  rw [Category.assoc, h, Iso.inv_hom_id_assoc]
  rfl
end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale WeilConjectures.CurveTrace
namespace WeilConjectures.CurveTrace.Twist.BoundaryRetraction
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

section Constant
variable {X : Scheme.{0}} (A : Ab.{1})

theorem constant_section_eq [PreconnectedSpace X] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (x : CompactSupportModel.sectionsFunctor.obj (const X A)) :
    ∃ m, x = constantGlobalSection X A m := by
  obtain ⟨m, hm⟩ := (WeilConjectures.HigherDirectImage.Sp.bijective_constGerm s A).surjective
    (globalSectionsGerm s (const X A) x)
  exact ⟨m, constant_globalSectionsGerm_injective A s
    ((globalSectionsGerm_constantGlobalSection A s m).trans hm).symm⟩

variable {Z : Scheme.{0}} (i : Z ⟶ X) {K : Type} [Field K] [IsAlgClosed K]
  (c : X ⟶ Spec (.of K)) [IsFinite (i ≫ c)]

end Constant

variable {Z X : Scheme.{0}}
  (i : Z ⟶ X)
  [IsClosedImmersion i]
  {K : Type}
  [Field K]
  [IsAlgClosed K]
  [IsIntegral X]
  (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c]
  [IsProper c]
  [IsFinite (i ≫ c)]
  (n : ℕ)
  [NeZero n]
  (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M]
  [Module.Projective (ZMod n) M]

end WeilConjectures.CurveTrace.Twist.BoundaryRetraction
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

private theorem resZ_const_apply (A : Ab.{1}) (x : (const X A).H 0) :
    Sheaf.H.map (constIso i A).hom 0 (resZ i (const X A) x) = pullbackH i A 0 x := by
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  let adj := smallEtalePullbackPushforwardAdjunction i
  change Sheaf.H.map (constIso i A).hom 0
    (HClosed i _ 0 (Sheaf.H.map (adj.unit.app (const X A)) 0 (Ext.mk₀ a))) = _
  rw [Sheaf.H.map_apply (adj.unit.app (const X A)), Ext.mk₀_comp_mk₀]
  unfold HClosed
  rw [AddMonoidHom.comp_apply, extAdj_mk₀, AddMonoidHom.mk'_apply]
  have he : (adj.homEquiv _ _).symm (a ≫ adj.unit.app (const X A)) =
      (smallEtalePullback i).map a := by
    apply (adj.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    exact adj.unit.naturality a
  rw [he]
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sheaf.H.map_apply,
    Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Category.assoc]

private theorem constantSectionsPullback_injective [PreconnectedSpace X] [Nonempty Z]
    (A : Ab.{1}) : Function.Injective (constantSectionsPullback i A) := by
  let s := geomPt Z (Classical.arbitrary Z)
  intro x y h
  obtain ⟨a, rfl⟩ := Twist.BoundaryRetraction.constant_section_eq A (s ≫ i) x
  obtain ⟨b, rfl⟩ := Twist.BoundaryRetraction.constant_section_eq A (s ≫ i) y
  change CompactSupportModel.sectionsFunctor.map (constIso i A).hom
      ((Godement.sectionsPullback i).app (const X A) (constantGlobalSection X A a)) =
    CompactSupportModel.sectionsFunctor.map (constIso i A).hom
      ((Godement.sectionsPullback i).app (const X A) (constantGlobalSection X A b)) at h
  rw [sectionsPullback_constantGlobalSection, sectionsPullback_constantGlobalSection] at h
  have h' := congrArg (globalSectionsGerm s (const Z A)) h
  rw [globalSectionsGerm_constantGlobalSection, globalSectionsGerm_constantGlobalSection] at h'
  rw [(WeilConjectures.HigherDirectImage.Sp.bijective_constGerm s A).injective h']

theorem resZ_const_injective [PreconnectedSpace X] [Nonempty Z] (A : Ab.{1}) :
    Function.Injective (resZ i (const X A)) := by
  intro x y h
  apply Ext.addEquiv₀.injective
  apply constantSectionsPullback_injective i A
  rw [← extZero_constantSectionsPullback, ← extZero_constantSectionsPullback,
    ← resZ_const_apply, ← resZ_const_apply, h]

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

theorem card_of_exact_surjective {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) (hg : Function.Surjective g) :
    Nat.card B = Nat.card C * Nat.card f.range := by
  rw [h]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker).trans
    (congrArg (· * Nat.card g.ker)
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv))

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)] [Nonempty Z]

private theorem card_sections_boundary (g : Z ⟶ Spec (.of K)) [IsFinite g]
    (A : Ab.{1}) :
    Nat.card ((const Z A).H 0) = Nat.card A ^ Nat.card (BoundaryPoints g) := by
  let e : (const Z A).H 0 ≃+ ((t : BoundaryPoints g) → ToType A) :=
    Ext.addEquiv₀.trans
      ((finitePointGlobalSectionsEquiv K g (const Z A)).trans
        (AddEquiv.piCongrRight fun t =>
          (AddEquiv.ofBijective (WeilConjectures.HigherDirectImage.Sp.constGerm t.val A).hom
            (WeilConjectures.HigherDirectImage.Sp.bijective_constGerm t.val A)).symm))
  haveI : Finite (BoundaryPoints g) := fibPt_finite
  rw [Nat.card_congr e.toEquiv, Nat.card_fun]

include c in
/-- Order of the first compactly supported cohomology group -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) :
    Nat.card (SmallEtaleCohomology X
      ((shriek (jCompl i)).obj (const (openCompl i).toScheme (Lam.{0} ℓ ν))) 1) *
        (ℓ ^ (ν + 1)) =
      Nat.card (Hfin ℓ X ν 1) * (ℓ ^ (ν + 1)) ^ Nat.card (BoundaryPoints (i ≫ c)) := by
  let n := ℓ ^ (ν + 1)
  haveI : NeZero n := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let A := Lam.{0} ℓ ν
  let F := const X A
  let e : Hc i F 1 ≃+ SmallEtaleCohomology X
      ((shriek (jCompl i)).obj (const (openCompl i).toScheme A)) 1 :=
    (hIso (CurveDu.eUA i A) 1).symm
  let r := resZ i F
  let b := bdryZ i F
  let p := HcToH i F 1
  have hc := card_of_exact_surjective b p (range_bdryZ i F)
    (HcToH_one_surjective i c F)
  have hb := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup b.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange b).toEquiv] at hb
  have hker : Nat.card b.ker = n := by
    rw [← range_resZ i F]
    let E := AddEquiv.ofBijective r.rangeRestrict
      ⟨fun x y h => resZ_const_injective i A (congrArg Subtype.val h), r.rangeRestrict_surjective⟩
    rw [← Nat.card_congr E.toEquiv]
    change Nat.card (Hfin ℓ X ν 0) = n
    rw [Nat.card_congr ((H0Equiv' c ℓ ν).trans (AddEquiv.funUnique _ _)).toEquiv, Nat.card_zmod]
  have hz : Nat.card (((smallEtalePullback i).obj F).H 0) = n ^ Nat.card (BoundaryPoints (i ≫ c)) := by
    rw [Nat.card_congr (hIso (constIso i A) 0).toEquiv, card_sections_boundary (i ≫ c)]
    change Nat.card (ULift (ZMod n)) ^ _ = _
    rw [Nat.card_congr Equiv.ulift, Nat.card_zmod]
  change _ * n = _
  rw [← Nat.card_congr e.toEquiv, hc, mul_assoc, ← hker, ← hb, hz]
  rfl

end WeilConjectures.PoincareDuality
end

end
