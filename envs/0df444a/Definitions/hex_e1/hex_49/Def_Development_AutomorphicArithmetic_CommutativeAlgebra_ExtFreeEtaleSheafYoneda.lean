-- Prove2me | Definitions.hex_e1.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExtFreeEtaleSheafYoneda
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExtFreeEtaleSheafYoneda
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:47:37.872111+00:00
-- url     : https://prove2.me/theorems/e149956e-e3f1-58c5-b757-ed70b6f5bf19
-- title:
--   Ext Free Etale Sheaf Yoneda
-- statement:
--   Definitions and structural lemmas for Ext Free Etale Sheaf Yoneda, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExtFreeEtaleSheafYoneda.lean

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
namespace UpperTheory.YonedaTruncation
section Abs
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
noncomputable def tr {K T : CochainComplex C ℤ} {n : ℤ} (x : Cocycle K T n) :
    DerivedCategory.Q.obj K ⟶ (CategoryTheory.shiftFunctor _ n).obj (DerivedCategory.Q.obj T) :=
  DerivedCategory.Q.map (Cocycle.equivHomShift.symm x) ≫ (DerivedCategory.Q.commShiftIso n).hom.app T
noncomputable def dm (A : C) (T : CochainComplex C ℤ) (n : ℤ) (f : A ⟶ T.X n) (hf : f ≫ T.d n (n + 1) = 0) :
    (DerivedCategory.singleFunctor C 0).obj A ⟶ (CategoryTheory.shiftFunctor _ n).obj (DerivedCategory.Q.obj T) :=
  (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app A ≫ tr (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)
end Abs
section Site
variable {B : Scheme.{0}} {q : ℕ}
noncomputable abbrev Z0 (B : Scheme.{0}) (q : ℕ) : B.Etale ⥤ (B.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))) :=
  yoneda ⋙ (Functor.whiskeringRight B.Etaleᵒᵖ (Type 0) (ModuleCat.{1} (ULift.{1} (ZMod q)))).obj
    (uliftFunctor.{1, 0} ⋙ ModuleCat.free (ULift.{1} (ZMod q)))
noncomputable abbrev ZS (B : Scheme.{0}) (q : ℕ) : B.Etale ⥤ SShv B q :=
  Z0 B q ⋙ presheafToSheaf (EtTop B) _
noncomputable def tau (U : B.Etale) : ((Z0 B q).obj U).obj (op U) :=
  ModuleCat.freeMk (ULift.up (𝟙 U))
lemma tau_map {U U' : B.Etale} (a : U' ⟶ U) :
    ((((Z0 B q).obj U).map a.op).hom (tau U) : ((Z0 B q).obj U).obj (op U')) = ModuleCat.freeMk (ULift.up a) := by
  have h := ModuleCat.free_map_apply (R := ULift.{1} (ZMod q)) (uliftFunctor.{1, 0}.map ((yoneda.obj U).map a.op)) (ULift.up (𝟙 U))
  refine h.trans ?_
  congr 1
lemma nat_ap {M N : B.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))} (η : M ⟶ N) {U U' : B.Etale} (a : U' ⟶ U)
    (x : M.obj (op U)) : (η.app (op U')).hom ((M.map a.op).hom x) = (N.map a.op).hom ((η.app (op U)).hom x) :=
  ConcreteCategory.congr_hom (η.naturality a.op) x
lemma pre_inj {U : B.Etale} {N : B.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))} {η γ : (Z0 B q).obj U ⟶ N}
    (h : (η.app (op U)).hom (tau U) = (γ.app (op U)).hom (tau U)) : η = γ := by
  apply NatTrans.ext
  funext V
  induction V using Opposite.rec with | _ V => ?_
  apply ModuleCat.free_hom_ext
  rintro ⟨k⟩
  have e := tau_map (q := q) (k : V ⟶ U)
  have h1 := nat_ap η (k : V ⟶ U) (tau U)
  have h2 := nat_ap γ (k : V ⟶ U) (tau U)
  rw [e, h] at h1
  rw [e] at h2
  exact h1.trans h2.symm
noncomputable def pD {U : B.Etale} {N : B.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))} (s : N.obj (op U))
    (V : B.Etaleᵒᵖ) : ((Z0 B q).obj U).obj V ⟶ N.obj V :=
  ModuleCat.freeDesc (↾fun k : ULift.{1} (V.unop ⟶ U) => (N.map k.down.op).hom s)
lemma pD_mk {U : B.Etale} {N : B.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))} (s : N.obj (op U))
    (V : B.Etaleᵒᵖ) (k : V.unop ⟶ U) :
    (pD s V).hom (ModuleCat.freeMk (ULift.up k) : ((Z0 B q).obj U).obj V) = (N.map k.op).hom s :=
  ModuleCat.freeDesc_apply (↾fun k : ULift.{1} (V.unop ⟶ U) => (N.map k.down.op).hom s) (ULift.up k)
lemma fm_map {U : B.Etale} {V V' : B.Etaleᵒᵖ} (g : V ⟶ V') (k : V.unop ⟶ U) :
    ((((Z0 B q).obj U).map g).hom (ModuleCat.freeMk (ULift.up k) : ((Z0 B q).obj U).obj V) : ((Z0 B q).obj U).obj V') =
      ModuleCat.freeMk (ULift.up (g.unop ≫ k)) := by
  have h := ModuleCat.free_map_apply (R := ULift.{1} (ZMod q)) (uliftFunctor.{1, 0}.map ((yoneda.obj U).map g)) (ULift.up k)
  refine h.trans ?_
  congr 1
lemma pre_surj {U : B.Etale} {N : B.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))} (s : N.obj (op U)) :
    ∃ η : (Z0 B q).obj U ⟶ N, (η.app (op U)).hom (tau U) = s := by
  refine ⟨{ app := pD s, naturality := ?_ }, ?_⟩
  · intro V V' g
    apply ModuleCat.free_hom_ext
    rintro ⟨k⟩
    have e1 := fm_map (q := q) g (k : V.unop ⟶ U)
    have e2 := pD_mk s V' (g.unop ≫ (k : V.unop ⟶ U))
    have e3 := pD_mk s V (k : V.unop ⟶ U)
    change (pD s V').hom ((((Z0 B q).obj U).map g).hom (ModuleCat.freeMk (ULift.up (k : V.unop ⟶ U)) : ((Z0 B q).obj U).obj V)) =
      (N.map g).hom ((pD s V).hom (ModuleCat.freeMk (ULift.up (k : V.unop ⟶ U)) : ((Z0 B q).obj U).obj V))
    refine (congrArg (fun x => (pD s V').hom x) e1).trans (e2.trans ?_)
    refine Eq.trans ?_ (congrArg (fun x => (N.map g).hom x) e3.symm)
    rw [op_comp, Functor.map_comp]
    rfl
  · change (pD s (op U)).hom (ModuleCat.freeMk (ULift.up (𝟙 U)) : ((Z0 B q).obj U).obj (op U)) = s
    have e := pD_mk s (op U) (𝟙 U)
    refine e.trans ?_
    change (N.map (𝟙 U).op).hom s = s
    simp
noncomputable def gen (U : B.Etale) : Sc ((ZS B q).obj U) U :=
  ((toSheafify (EtTop B) ((Z0 B q).obj U)).app (op U)).hom (tau U)
noncomputable def ev (F : SShv B q) (U : B.Etale) (f : (ZS B q).obj U ⟶ F) : Sc F U :=
  (f.hom.app (op U)).hom (gen U)
lemma ev_eq (F : SShv B q) (U : B.Etale) (f : (ZS B q).obj U ⟶ F) :
    ev F U f = ((((sheafificationAdjunction (EtTop B) (ModuleCat.{1} (ULift.{1} (ZMod q)))).homEquiv ((Z0 B q).obj U) F f).app (op U)).hom (tau U)) := by
  have e2 := Adjunction.homEquiv_unit (sheafificationAdjunction (EtTop B) (ModuleCat.{1} (ULift.{1} (ZMod q)))) (X := (Z0 B q).obj U) (Y := F) (f := f)
  exact (congrArg (fun η : (Z0 B q).obj U ⟶ F.obj => (η.app (op U)).hom (tau U)) e2).symm
lemma ev_bij (F : SShv B q) (U : B.Etale) : Function.Bijective (ev F U) := by
  have hA := ((sheafificationAdjunction (EtTop B) (ModuleCat.{1} (ULift.{1} (ZMod q)))).homEquiv ((Z0 B q).obj U) F).bijective
  constructor
  · intro f g h
    rw [ev_eq, ev_eq] at h
    exact hA.1 (pre_inj h)
  · intro s
    obtain ⟨η, hη⟩ := pre_surj (N := F.obj) s
    obtain ⟨f, rfl⟩ := hA.2 η
    exact ⟨f, (ev_eq F U f).trans hη⟩
noncomputable def ee (F : SShv B q) (U : B.Etale) : Sc F U → ((ZS B q).obj U ⟶ F) :=
  (Equiv.ofBijective _ (ev_bij F U)).symm
end Site
end UpperTheory.YonedaTruncation


