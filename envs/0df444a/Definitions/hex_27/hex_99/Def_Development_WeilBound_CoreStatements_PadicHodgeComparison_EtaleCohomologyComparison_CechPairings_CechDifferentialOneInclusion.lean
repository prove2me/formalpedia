-- Prove2me | Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:06:08.887331+00:00
-- url     : https://prove2.me/theorems/2799d7cf-271e-51f7-a4c7-d940e4612da7
-- title:
--   Cech Differential One Inclusion
-- statement:
--   Definitions and structural lemmas for Cech Differential One Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/CechDifferentialOneInclusion.lean

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
namespace CrystallineSemistableComparison.Auxfi
section Gen
variable {R : Type} [CommRing R]
end Gen
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section Aug
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
theorem d_aug (F : C ⥤ ModuleCat.{w} R) {M : Type w'} [AddCommGroup M] [Module R M] (e : ∀ T : C, M →ₗ[R] F.obj T)
    (he : ∀ {X Y : C} (ψ : X ⟶ Y) (x : M), (F.map ψ).hom (e X x) = e Y x) (x : M) :
    d F 0 (aug F e x) = 0 := by
  funext s
  change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (F.map (GlobalTheory.CatH.toLast i s)).hom (aug F e x (GlobalTheory.CatH.face i s)) = 0
  rw [Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • (F.map (GlobalTheory.CatH.toLast 0 s)).hom (e _ x) + (-1 : ℤ) ^ 1 • (F.map (GlobalTheory.CatH.toLast 1 s)).hom (e _ x) = 0
  rw [he, he]; simp
end Aug
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section Pw
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R)
def pmap {A : C} (P : Powers j A) : pts j P.B ⟶ pts j A := Functor.whiskerLeft j (coyoneda.map P.f.op)
end Pw
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section S0
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R)
end S0
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section S0b
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R)
noncomputable def initB {B : C} (t0 : T) (g : B ⟶ j.obj t0) (hg : ∀ (t : T) (y : B ⟶ j.obj t), ∃! φ : t0 ⟶ t, g ≫ j.map φ = y) :
    Limits.IsInitial ((pts j B).elementsMk t0 g) :=
  Limits.IsInitial.ofUniqueHom (fun (Y : (pts j B).Elements) => ⟨(hg Y.1 Y.2).exists.choose, (hg Y.1 Y.2).exists.choose_spec⟩)
    (fun (Y : (pts j B).Elements) m => Subtype.ext ((hg Y.1 Y.2).unique m.2 (hg Y.1 Y.2).exists.choose_spec))
end S0b
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section Col
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R) {A : C} (P : Powers j A)
theorem cech_compat {n : ℕ} (X : (cech (pmap j P) n).Elements) (i : Fin (n + 1)) :
    P.f ≫ X.2.1 i = P.f ≫ X.2.1 0 := X.2.2 i 0
noncomputable def zz {n : ℕ} (X : (cech (pmap j P) n).Elements) : P.K (n + 1) ⟶ j.obj X.1 :=
  (P.univ (n + 1) X.1 (P.f ≫ X.2.1 0) X.2.1 (cech_compat j P X)).exists.choose
theorem zz_spec {n : ℕ} (X : (cech (pmap j P) n).Elements) :
    P.a (n + 1) ≫ zz j P X = P.f ≫ X.2.1 0 ∧ ∀ i, P.ι (n + 1) i ≫ zz j P X = X.2.1 i :=
  (P.univ (n + 1) X.1 (P.f ≫ X.2.1 0) X.2.1 (cech_compat j P X)).exists.choose_spec
theorem zz_uniq {n : ℕ} (X : (cech (pmap j P) n).Elements) (z : P.K (n + 1) ⟶ j.obj X.1)
    (h1 : P.a (n + 1) ≫ z = P.f ≫ X.2.1 0) (h2 : ∀ i, P.ι (n + 1) i ≫ z = X.2.1 i) : z = zz j P X :=
  (P.univ (n + 1) X.1 (P.f ≫ X.2.1 0) X.2.1 (cech_compat j P X)).unique ⟨h1, h2⟩ (zz_spec j P X)
theorem cech_hom {n : ℕ} {X Y : (cech (pmap j P) n).Elements} (ψ : X ⟶ Y) (i : Fin (n + 1)) :
    X.2.1 i ≫ j.map ψ.1 = Y.2.1 i := congrFun (congrArg Subtype.val ψ.2) i
theorem zz_nat {n : ℕ} {X Y : (cech (pmap j P) n).Elements} (ψ : X ⟶ Y) :
    zz j P X ≫ j.map ψ.1 = zz j P Y := by
  apply zz_uniq
  · rw [← Category.assoc, (zz_spec j P X).1, Category.assoc, cech_hom j P ψ]
  · intro i; rw [← Category.assoc, (zz_spec j P X).2, cech_hom j P ψ]
end Col
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section Col2
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R) {A : C} (P : Powers j A)
noncomputable def eta (n : ℕ) : F.obj (P.K (n + 1)) →ₗ[R] Cn (elF (cech (pmap j P) n) (j ⋙ F)) 0 :=
  aug (elF (cech (pmap j P) n) (j ⋙ F)) fun X => (F.map (zz j P X)).hom
theorem eta_d (n : ℕ) (x : F.obj (P.K (n + 1))) : d (elF (cech (pmap j P) n) (j ⋙ F)) 0 (eta j F P n x) = 0 := by
  refine d_aug _ _ (fun {X Y} ψ x => ?_) x
  change (F.map (j.map ψ.1)).hom ((F.map (zz j P X)).hom x) = (F.map (zz j P Y)).hom x
  rw [← zz_nat j P ψ, F.map_comp]; rfl
noncomputable def cosK : Cos.{w} R where
  X n := F.obj (P.K (n + 1))
  δ n i := (F.map (P.δ (n + 1) i)).hom
  rel n k i x := by
    rw [← ModuleCat.comp_apply, ← F.map_comp, P.rel (n + 1) k i, F.map_comp]; rfl
theorem zz_δ (n : ℕ) (i : Fin (n + 2)) (X : (cech (pmap j P) (n + 1)).Elements) :
    zz j P ((CategoryOfElements.map (cechMap (pmap j P) i.succAbove)).obj X) = P.δ (n + 1) i ≫ zz j P X := by
  symm
  refine zz_uniq j P ((CategoryOfElements.map (cechMap (pmap j P) i.succAbove)).obj X) (P.δ (n + 1) i ≫ zz j P X) ?_ ?_
  · change P.a (n + 1) ≫ P.δ (n + 1) i ≫ zz j P X = P.f ≫ X.2.1 (i.succAbove 0)
    rw [← Category.assoc, P.aδ, (zz_spec j P X).1]
    exact (cech_compat j P X _).symm
  · intro k
    change P.ι (n + 1) k ≫ P.δ (n + 1) i ≫ zz j P X = X.2.1 (i.succAbove k)
    rw [← Category.assoc, P.ιδ, (zz_spec j P X).2]
end Col2
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section Col3
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R) {A : C} (P : Powers j A)
noncomputable def augc : DCx.AugCol (cosK j F P).cx (cechCos (pmap j P) (j ⋙ F)).dcx where
  η p := eta j F P p
  hη p x := eta_d j F P p x
  comm p x := by
    funext s
    change (Cos.d ((cechCos (pmap j P) (j ⋙ F)).cos 0) p (eta j F P p x)) s =
      (F.map (zz j P (s.obj (Fin.last 0)))).hom (Cos.d (cosK j F P) p x)
    rw [Cos.d_apply, Cos.d_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, map_zsmul]
    congr 1
    change (F.map (zz j P ((CategoryOfElements.map (cechMap (pmap j P) i.succAbove)).obj (s.obj (Fin.last 0))))).hom x =
      (F.map (zz j P (s.obj (Fin.last 0)))).hom ((F.map (P.δ (p + 1) i)).hom x)
    rw [zz_δ, F.map_comp]; rfl
end Col3
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section Col4
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R) {A : C} (P : Powers j A)
def uK (n : ℕ) : pts j (P.K (n + 1)) ⟶ cech (pmap j P) n where
  app t := TypeCat.ofHom fun z => ⟨fun i => P.ι (n + 1) i ≫ z, fun i k => by
    change P.f ≫ P.ι (n + 1) i ≫ z = P.f ≫ P.ι (n + 1) k ≫ z
    rw [← Category.assoc, ← Category.assoc, P.w, P.w]⟩
  naturality X Y φ := by
    ext z
    exact Subtype.ext (funext fun i => (Category.assoc (P.ι (n + 1) i) z (j.map φ)).symm)
end Col4
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section Step
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R) {A : C} (P : Powers j A)
noncomputable def init0 (t0 : T) (g : P.B ⟶ j.obj t0) (hg : ∀ (t : T) (y : P.B ⟶ j.obj t), ∃! φ : t0 ⟶ t, g ≫ j.map φ = y) :
    Limits.IsInitial ((cech (pmap j P) 0).elementsMk t0 ⟨fun _ => g, fun _ _ => rfl⟩) :=
  Limits.IsInitial.ofUniqueHom
    (fun (Y : (cech (pmap j P) 0).Elements) => ⟨(hg Y.1 (Y.2.1 0)).exists.choose, Subtype.ext (funext fun i => by
      rw [Fin.fin_one_eq_zero i]; exact (hg Y.1 (Y.2.1 0)).exists.choose_spec)⟩)
    (fun (Y : (cech (pmap j P) 0).Elements) m =>
      Subtype.ext ((hg Y.1 (Y.2.1 0)).unique (cech_hom j P m 0) (hg Y.1 (Y.2.1 0)).exists.choose_spec))
end Step
end CrystallineSemistableComparison.Auxfi
namespace CrystallineSemistableComparison.Auxfi
section Step2
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R)
end Step2
end CrystallineSemistableComparison.Auxfi


