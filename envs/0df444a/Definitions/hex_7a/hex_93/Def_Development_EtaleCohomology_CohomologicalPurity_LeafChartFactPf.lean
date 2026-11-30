-- Prove2me | Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:18.122756+00:00
-- url     : https://prove2.me/theorems/7a93992c-8d88-5cc9-96b3-966594ef3c61
-- title:
--   Leaf Chart Fact Pf
-- statement:
--   Definitions and structural lemmas for Leaf Chart Fact Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChartFactPf.lean

import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
import Theorems.hex_e9.hex_fb.Thm_LateralTheory_CohomologicalPurity_Thom_map_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
def WVec (d : ℕ) (U : Scheme.{0}) : Type := {v : Vec (d + 1) 0 U // IsUnit (v.1 0)}
instance (d : ℕ) (U : Scheme.{0}) : SmallCategory (WVec d U) where
  Hom v w := v.1 ⟶ w.1
  id v := 𝟙 v.1
  comp f g := f ≫ g
  id_comp f := Category.id_comp (obj := Vec (d + 1) 0 U) f
  comp_id f := Category.comp_id (obj := Vec (d + 1) 0 U) f
  assoc f g h := Category.assoc (obj := Vec (d + 1) 0 U) f g h
def WVec.map (d : ℕ) {V U : Scheme.{0}} (f : V ⟶ U) : WVec d U ⥤ WVec d V where
  obj v := ⟨(Vec.map (d + 1) 0 f).obj v.1, v.2.map f.appTop.hom⟩
  map u := (Vec.map (d + 1) 0 f).map u
  map_id v := (Vec.map (d + 1) 0 f).map_id v.1
  map_comp p q := (Vec.map (d + 1) 0 f).map_comp p q
def wCat (d : ℕ) : Scheme.{0}ᵒᵖ ⥤ Cat.{0,0} where
  obj U := Cat.of (WVec d U.unop)
  map f := (WVec.map d f.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl
def Wsp (d : ℕ) : Spc := (wCat d ⋙ nerveFunctor).flip
def WVec.incl (d : ℕ) (U : Scheme.{0}) : WVec d U ⥤ Vec (d + 1) 0 U where
  obj v := v.1
  map u := u
def Wincl (d : ℕ) : Wsp d ⟶ Pj (d + 1) 0 :=
  nerveMap { app := fun U => (WVec.incl d U.unop).toCatHom, naturality := fun _ _ _ => rfl }
def Wpt {d : ℕ} {X : Scheme.{0}} (v : WVec d X) : sch.obj X ⟶ Wsp d where
  app n :=
    { app := fun U => TypeCat.ofHom fun (f : U.unop ⟶ X) =>
        (Functor.const (Fin (n.unop.len + 1))).obj ((WVec.map d f).obj v)
      naturality := fun U U' g => by
        ext f
        refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq ?_)
        exact ((WVec.map d g.unop).map_id ((WVec.map d f).obj v)).symm }
  naturality n m f := rfl
def wvec1 {d : ℕ} {A : Type} [CommRing A] (x : Fin d → A) : WVec d (Spec (CommRingCat.of A)) :=
  ⟨vec1 x, by
    show IsUnit ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom ((Fin.cons 1 x : Fin (d + 1) → A) 0))
    rw [Fin.cons_zero, map_one]; exact isUnit_one⟩
abbrev W (d : ℕ) (R : Type) [CommRing R] : Spc := Wsp d ⨯ sp R
def wb (d : ℕ) (R : Type) [CommRing R] : W d R ⟶ PR (d + 1) 0 R := prod.map (Wincl d) (𝟙 _)
def wa (d : ℕ) (R : Type) [CommRing R] : sp (MvPolynomial (Fin d) R) ⟶ W d R :=
  prod.lift (Wpt (wvec1 MvPolynomial.X)) (spMap MvPolynomial.C)
def LeafWCov : Prop := Hyp → ∀ (q : ℕ) [NeZero q] (d : ℕ) (R : Type) [CommRing R], IsUnit (q : R) →
  Cover2 (ZMod q) (wb d R) (pr d R).hom
def LeafWEqvR : Prop := Hyp → ∀ (q : ℕ) [NeZero q] (d : ℕ) (R : Type) [CommRing R], IsUnit (q : R) →
  ∀ i, Eqv _ (wa d R) (tw q i)
def LeafWEqvL : Prop := Hyp → ∀ (q : ℕ) [NeZero q] (d : ℕ) (R : Type) [CommRing R]
  (I : Ideal (MvPolynomial (Fin d) R)), Ideal.span (Set.range MvPolynomial.X) = I → IsUnit (q : R) →
  ∀ g : (opn (off (MvPolynomial (Fin d) R) I)).left ⟶ pullback (wb d R) (pr d R).hom,
  g ≫ pullback.fst _ _ = (opn (off (MvPolynomial (Fin d) R) I)).hom ≫ wa d R → ∀ i, Eqv _ g (tw q i)
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP
end LateralTheory.CohomologicalPurity.Thom.ExcP


