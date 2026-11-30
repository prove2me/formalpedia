-- Prove2me | Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:25:10.928302+00:00
-- url     : https://prove2.me/theorems/a58a8244-2ea4-548c-bd69-f376e881998c
-- title:
--   Curve Cohomology Sheaves
-- statement:
--   Definitions and structural lemmas for Curve Cohomology Sheaves, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CurveCohomologySheaves.lean

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_45.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHFlasque
import Theorems.hex_ee.hex_e2.Thm_GroundTheory_Arith_SchemeCoh_PrimeDivisor_valuation_le_exp_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe u
namespace GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
section Local
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
def PrimeDivisor.divisorSubgroup (Z : PrimeDivisor X) (D : WeilDivisor X) :
    AddSubgroup X.functionField where
  carrier := {f | Z.valuation f ≤ WithZero.exp (D Z)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    have hf' : Z.valuation f ≤ WithZero.exp (D Z) := hf
    have hg' : Z.valuation g ≤ WithZero.exp (D Z) := hg
    exact (Valuation.map_add _ _ _).trans (max_le hf' hg')
  neg_mem' {f} hf := by
    have hf' : Z.valuation f ≤ WithZero.exp (D Z) := hf
    change Z.valuation (-f) ≤ WithZero.exp (D Z)
    rwa [Valuation.map_neg]
lemma PrimeDivisor.mem_divisorSubgroup (Z : PrimeDivisor X) (D : WeilDivisor X)
    (f : X.functionField) : f ∈ Z.divisorSubgroup D ↔ Z.valuation f ≤ WithZero.exp (D Z) := by
  simp only [PrimeDivisor.divisorSubgroup, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
open Classical in

noncomputable def pointSubgroup (D : WeilDivisor X) (x : X) : AddSubgroup X.functionField :=
  if h : ringKrullDim (X.presheaf.stalk x) = 1 then (PrimeDivisor.ofPoint x h).divisorSubgroup D
  else ⊤
lemma mem_pointSubgroup_iff (D : WeilDivisor X) (x : X) (f : X.functionField) :
    f ∈ pointSubgroup D x ↔ ∀ h : ringKrullDim (X.presheaf.stalk x) = 1,
      (PrimeDivisor.ofPoint x h).valuation f ≤ WithZero.exp (D (PrimeDivisor.ofPoint x h)) := by
  unfold pointSubgroup
  split_ifs with h
  · simp only [PrimeDivisor.mem_divisorSubgroup]
    exact ⟨fun hf _ => hf, fun hf => hf h⟩
  · exact ⟨fun _ h' => absurd h' h, fun _ => AddSubgroup.mem_top f⟩
end Local
section Finite
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
lemma finite_not_mem_divisorSubgroup (D : WeilDivisor X)
    (f : X.functionField) : {Z : PrimeDivisor X | f ∉ Z.divisorSubgroup D}.Finite := by
  by_cases hf : f = 0
  · simp [hf]
  refine ((PrimeDivisor.finite_ord_ne_zero hf).union D.support.finite_toSet).subset ?_
  intro Z hZ
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe,
    Finsupp.mem_support_iff] at hc
  apply hZ
  rw [PrimeDivisor.mem_divisorSubgroup, PrimeDivisor.valuation_le_exp_iff Z hf, hc.1, hc.2]
  simp
end Finite
section Constant
variable [IsIntegral X]
def constPredicate : TopCat.LocalPredicate (X := X.carrier) (fun _ => X.functionField) where
  pred {V} f := ∀ y : V, ∃ W : X.Opens, y.1 ∈ W ∧ ∀ z : V, z.1 ∈ W → f z = f y
  res {V W} i f h := by
    intro y
    obtain ⟨W', hyW', hW'⟩ := h (i y)
    exact ⟨W', hyW', fun z hz => hW' (i z) hz⟩
  locality {V} f w := by
    intro y
    obtain ⟨W, hyW, i, hW⟩ := w y
    obtain ⟨W', hyW', hW'⟩ := hW ⟨y.1, hyW⟩
    refine ⟨W ⊓ W', ⟨hyW, hyW'⟩, fun z hz => ?_⟩
    exact hW' ⟨z.1, hz.1⟩ hz.2
def constSections (V : X.Opens) : AddSubgroup (V → X.functionField) where
  carrier := {f | constPredicate.pred f}
  zero_mem' := fun _ => ⟨⊤, trivial, fun _ _ => rfl⟩
  add_mem' {f g} hf hg := by
    intro y
    obtain ⟨W₁, hy₁, h₁⟩ := hf y
    obtain ⟨W₂, hy₂, h₂⟩ := hg y
    exact ⟨W₁ ⊓ W₂, ⟨hy₁, hy₂⟩, fun z hz => by simp only [Pi.add_apply, h₁ z hz.1, h₂ z hz.2]⟩
  neg_mem' {f} hf := by
    intro y
    obtain ⟨W, hyW, h⟩ := hf y
    exact ⟨W, hyW, fun z hz => by simp only [Pi.neg_apply, h z hz]⟩
lemma constSections_apply_eq {V : X.Opens} (t : constSections V) (y z : V) : t.1 y = t.1 z := by
  obtain ⟨Wy, hyW, hy⟩ := t.2 y
  obtain ⟨Wz, hzW, hz⟩ := t.2 z
  obtain ⟨w, hw⟩ := nonempty_preirreducible_inter (Wy ⊓ V).isOpen (Wz ⊓ V).isOpen
    ⟨y.1, hyW, y.2⟩ ⟨z.1, hzW, z.2⟩
  rw [← hy ⟨w, hw.1.2⟩ hw.1.1, hz ⟨w, hw.1.2⟩ hw.2.1]
def constSection (V : X.Opens) (c : X.functionField) : constSections V :=
  ⟨fun _ => c, fun _ => ⟨⊤, trivial, fun _ _ => rfl⟩⟩
def constSectionsRes {V W : X.Opens} (h : W ≤ V) : constSections V →+ constSections W where
  toFun f := ⟨fun y => f.1 ⟨y.1, h y.2⟩, constPredicate.res (homOfLE h) f.1 f.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
variable (X) in

noncomputable def constPresheaf : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (constSections V.unop)
  map i := AddCommGrpCat.ofHom (constSectionsRes i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl
variable (X) in

theorem constPresheaf_isSheaf : TopCat.Presheaf.IsSheaf (X := X.carrier) (constPresheaf X) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)]
  refine TopCat.Presheaf.isSheaf_of_iso ?_
    (TopCat.subpresheafToTypes.isSheaf (constPredicate (X := X)))
  refine NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun f => ⟨f.1, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) ?_
  intro V W i
  rfl
variable (X) in

noncomputable def constSheaf : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u} :=
  ⟨constPresheaf X, constPresheaf_isSheaf X⟩
instance : TopCat.Presheaf.IsFlasque (constSheaf X).obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro t
    by_cases hV : Nonempty V.unop
    · obtain ⟨y⟩ := hV
      refine ⟨constSection U.unop (t.1 y), ?_⟩
      apply Subtype.ext
      funext z
      exact constSections_apply_eq t y z
    · refine ⟨0, ?_⟩
      apply Subtype.ext
      funext z
      exact absurd ⟨z⟩ hV
end Constant
section Quot
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)
def quotPredicate :
    TopCat.LocalPredicate (X := X.carrier) (fun x => X.functionField ⧸ pointSubgroup D x) where
  pred {V} a := ∀ y : V, ∃ W : X.Opens, y.1 ∈ W ∧ {z : V | z.1 ∈ W ∧ a z ≠ 0}.Finite
  res {V W} i a h := by
    intro y
    obtain ⟨W', hyW', hW'⟩ := h (i y)
    refine ⟨W', hyW', ?_⟩
    have hinj : Function.Injective (fun z : V => i z) := fun z z' hz =>
      Subtype.ext (congrArg Subtype.val hz :)
    exact (hW'.preimage hinj.injOn).subset fun z hz => hz
  locality {V} a w := by
    intro y
    obtain ⟨V', hyV', i, hV'⟩ := w y
    obtain ⟨W, hyW, hW⟩ := hV' ⟨y.1, hyV'⟩
    refine ⟨W ⊓ V', ⟨hyW, hyV'⟩, ?_⟩
    refine (hW.image (fun z : V' => i z)).subset ?_
    rintro z ⟨⟨hzW, hzV'⟩, hz⟩
    exact ⟨⟨z.1, hzV'⟩, ⟨hzW, hz⟩, rfl⟩
def quotSections (V : X.Opens) : AddSubgroup (∀ z : V, X.functionField ⧸ pointSubgroup D z.1) where
  carrier := {a | (quotPredicate D).pred a}
  zero_mem' := fun _ => ⟨⊤, trivial, by simp⟩
  add_mem' {a b} ha hb := by
    intro y
    obtain ⟨W₁, hy₁, h₁⟩ := ha y
    obtain ⟨W₂, hy₂, h₂⟩ := hb y
    refine ⟨W₁ ⊓ W₂, ⟨hy₁, hy₂⟩, (h₁.union h₂).subset ?_⟩
    rintro z ⟨⟨hz₁, hz₂⟩, hz⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hc
    exact hz (by simp only [Pi.add_apply, hc.1 hz₁, hc.2 hz₂, add_zero])
  neg_mem' {a} ha := by
    intro y
    obtain ⟨W, hyW, h⟩ := ha y
    refine ⟨W, hyW, h.subset ?_⟩
    rintro z ⟨hzW, hz⟩
    exact ⟨hzW, fun h0 => hz (by simp only [Pi.neg_apply, h0, neg_zero])⟩
def quotSectionsRes {V W : X.Opens} (h : W ≤ V) : quotSections D V →+ quotSections D W where
  toFun a := ⟨fun y => a.1 ⟨y.1, h y.2⟩, (quotPredicate D).res (homOfLE h) a.1 a.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl
noncomputable def quotPresheaf : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (quotSections D V.unop)
  map i := AddCommGrpCat.ofHom (quotSectionsRes D i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl
theorem quotPresheaf_isSheaf : TopCat.Presheaf.IsSheaf (X := X.carrier) (quotPresheaf D) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)]
  refine TopCat.Presheaf.isSheaf_of_iso ?_
    (TopCat.subpresheafToTypes.isSheaf (quotPredicate D))
  refine NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun f => ⟨f.1, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) ?_
  intro V W i
  rfl
noncomputable def quotSheaf : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u} :=
  ⟨quotPresheaf D, quotPresheaf_isSheaf D⟩
noncomputable def divisorToConst : modulesAb (divisorSheaf D) ⟶ constSheaf X :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom
        { toFun := fun t => ⟨(show divisorSections D V.unop from t).1,
            (show divisorSections D V.unop from t).2.1⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
     naturality := fun _ _ _ => rfl }⟩
end Quot
section Resolution
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)
lemma finite_not_mem_pointSubgroup (c : X.functionField) :
    {x : X | c ∉ pointSubgroup D x}.Finite := by
  refine ((finite_not_mem_divisorSubgroup D c).image PrimeDivisor.point).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq, mem_pointSubgroup_iff, not_forall] at hx
  obtain ⟨h, hc⟩ := hx
  exact ⟨PrimeDivisor.ofPoint x h, by
    simpa only [Set.mem_ofPred_eq, PrimeDivisor.mem_divisorSubgroup] using hc, rfl⟩
lemma mk_mem_quotSections {V : X.Opens} (t : constSections V) :
    (fun z : V => (QuotientAddGroup.mk (t.1 z) : X.functionField ⧸ pointSubgroup D z.1)) ∈
      quotSections D V := by
  intro y
  refine ⟨⊤, trivial, ?_⟩
  have hinj : Function.Injective (fun z : V => z.1) := Subtype.val_injective
  refine (((finite_not_mem_pointSubgroup D (t.1 y)).preimage hinj.injOn)).subset ?_
  rintro z ⟨-, hz⟩
  intro hmem
  apply hz
  change (QuotientAddGroup.mk (t.1 z) : X.functionField ⧸ pointSubgroup D z.1) = 0
  rw [constSections_apply_eq t z y]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem
noncomputable def constToQuot : constSheaf X ⟶ quotSheaf D :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom
        { toFun := fun t => ⟨fun z => QuotientAddGroup.mk (t.1 z), mk_mem_quotSections D t⟩
          map_zero' := by
            apply Subtype.ext
            funext z
            exact QuotientAddGroup.mk_zero _
          map_add' := fun s t => by
            apply Subtype.ext
            funext z
            exact QuotientAddGroup.mk_add _ _ _ }
     naturality := fun _ _ _ => rfl }⟩
noncomputable def divisorSeq : ShortComplex (Sheaf (Opens.grothendieckTopology X.toTopCat)
    AddCommGrpCat.{u}) :=
  ShortComplex.mk (divisorToConst D) (constToQuot D) (by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply AddCommGrpCat.ext
    intro t
    apply Subtype.ext
    funext z
    change (QuotientAddGroup.mk ((show divisorSections D V.unop from t).1 z) :
      X.functionField ⧸ pointSubgroup D z.1) = 0
    rw [QuotientAddGroup.eq_zero_iff, mem_pointSubgroup_iff]
    exact fun h => (show divisorSections D V.unop from t).2.2 z h)
instance : Mono (divisorSeq D).f := by
  apply Sheaf.mono_of_injective
  intro V s t hst
  exact Subtype.ext (congrArg Subtype.val hst :)
end Resolution
end GroundTheory.Arith.SchemeCoh


