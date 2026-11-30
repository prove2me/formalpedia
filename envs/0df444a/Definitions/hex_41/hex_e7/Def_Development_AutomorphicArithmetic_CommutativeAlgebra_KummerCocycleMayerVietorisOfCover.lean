-- Prove2me | Definitions.hex_41.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_KummerCocycleMayerVietorisOfCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T23:01:58.073199+00:00
-- url     : https://prove2.me/theorems/41e7f2e1-8f04-5242-af67-b2591e2b0e5f
-- title:
--   Kummer Cocycle Mayer Vietoris Of Cover
-- statement:
--   Definitions and structural lemmas for Kummer Cocycle Mayer Vietoris Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/KummerCocycleMayerVietorisOfCover.lean

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Theorems.hex_5f.hex_cf.Thm_GlobalTheory_EtC_ClsSpec_map_comp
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
namespace UpperTheory.MayerVietorisKummerChernClass
abbrev um {V U : Scheme.{0}} (g : V ⟶ U) : (Γ(U, ⊤))ˣ →* (Γ(V, ⊤))ˣ := Units.map g.appTop.hom.toMonoidHom
theorem um_id {U : Scheme.{0}} (u : (Γ(U, ⊤))ˣ) : um (𝟙 U) u = u := by
  ext; simp [um]
theorem um_comp {W V U : Scheme.{0}} (f : W ⟶ V) (g : V ⟶ U) (u : (Γ(U, ⊤))ˣ) :
    um (f ≫ g) u = um f (um g u) := by
  ext
  change (f ≫ g).appTop.hom (u : Γ(U, ⊤)) = f.appTop.hom (g.appTop.hom (u : Γ(U, ⊤)))
  rw [Scheme.Hom.comp_appTop]
  rfl
def EG (q : ℕ) : Spc where
  obj n :=
    { obj := fun U => {h : Fin (n.unop.len + 1) → (Γ(U.unop, ⊤))ˣ // IsUnit (q : Γ(U.unop, ⊤))}
      map := fun g => TypeCat.ofHom fun h => ⟨fun i => um g.unop (h.1 i), by simpa using h.2.map g.unop.appTop.hom⟩
      map_id := fun U => by
        ext h x
        exact congrArg Units.val (um_id (h.1 x))
      map_comp := fun f g => by
        ext h x
        exact congrArg Units.val (um_comp g.unop f.unop (h.1 x)) }
  map θ :=
    { app := fun U => TypeCat.ofHom fun h => ⟨fun i => h.1 (θ.unop.toOrderHom i), h.2⟩
      naturality := fun U V g => by
        ext h
        rfl }
  map_id n := by
    ext U h
    rfl
  map_comp f g := by
    ext U h
    rfl
def cob {A : Type} [CommRing A] {ι : Type} [Preorder ι] (h : ι → Aˣ) : ι ⥤ SingleObj (GL (Fin 1) A) where
  obj _ := SingleObj.star _
  map {i j} _ := Matrix.GeneralLinearGroup.scalar (Fin 1) (h i / h j)
  map_id i := by
    change Matrix.GeneralLinearGroup.scalar (Fin 1) (h i / h i) = 1
    rw [div_self', map_one]
  map_comp {i j k} _ _ := by
    change Matrix.GeneralLinearGroup.scalar (Fin 1) (h i / h k) =
      Matrix.GeneralLinearGroup.scalar (Fin 1) (h j / h k) * Matrix.GeneralLinearGroup.scalar (Fin 1) (h i / h j)
    rw [← map_mul, mul_comm, div_mul_div_cancel]
theorem fext {ι : Type} [Category ι] {M : Type} [Monoid M] (F G : ι ⥤ SingleObj M)
    (h : ∀ (i j : ι) (f : i ⟶ j), F.map f = G.map f) : F = G := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  rw [eqToHom_refl _ rfl, Category.id_comp]
  exact (h i j f).trans (Category.comp_id _).symm
theorem map_scalar {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : Aˣ) :
    Matrix.GeneralLinearGroup.map φ (Matrix.GeneralLinearGroup.scalar (Fin 1) u) =
      Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.map φ.toMonoidHom u) := by
  ext a b
  obtain rfl := Subsingleton.elim a b
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.GeneralLinearGroup.map_apply]
theorem cob_nat {U V : Schemeᵒᵖ} (g : U ⟶ V) {ι : Type} [Preorder ι] (h : ι → (Γ(U.unop, ⊤))ˣ) :
    cob (fun i => um g.unop (h i)) = cob h ⋙ ((glCat 1).map (Scheme.Γ.map g)).toFunctor := by
  refine fext _ _ fun i j f => ?_
  change Matrix.GeneralLinearGroup.scalar (Fin 1) (um g.unop (h i) / um g.unop (h j)) =
    Matrix.GeneralLinearGroup.map (Scheme.Γ.map g).hom (Matrix.GeneralLinearGroup.scalar (Fin 1) (h i / h j))
  rw [← map_div]
  exact (map_scalar (Scheme.Γ.map g).hom (h i / h j)).symm
def pr (q : ℕ) : EG q ⟶ ofCat (glCat 1) where
  app n :=
    { app := fun U => TypeCat.ofHom fun h =>
        (show Fin (n.unop.len + 1) ⥤ SingleObj (GL (Fin 1) Γ(U.unop, ⊤)) from cob h.1)
      naturality := fun U V g => by
        ext h
        exact cob_nat g h.1 }
  naturality m n θ := by
    ext U h
    exact fext _ _ fun i j f => rfl
def Wmap {q : ℕ} {A : Spc} (w : ∀ T : Scheme.{0}, Sx A 0 T → (Γ(T, ⊤))ˣ) (hq : Inv q A)
    (hw : ∀ {T' T : Scheme.{0}} (g : T' ⟶ T) (x : Sx A 0 T), w T' (x.res g) = um g (w T x)) : A ⟶ EG q where
  app n :=
    { app := fun U => TypeCat.ofHom fun y =>
        ⟨fun i => w U.unop ((A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop i).op).app U y),
          hq U.unop ⟨(A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op).app U y⟩⟩
      naturality := fun U V g => by
        ext y
        refine Subtype.ext (funext fun i => ?_)
        have h := ConcreteCategory.congr_hom ((A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop i).op).naturality g) y
        exact (congrArg (w V.unop) h).trans (hw g.unop _) }
  naturality m n θ := by
    ext U y
    refine Subtype.ext (funext fun i => ?_)
    have h2 : θ ≫ (SimplexCategory.const (SimplexCategory.mk 0) n.unop i).op =
        (SimplexCategory.const (SimplexCategory.mk 0) m.unop (θ.unop.toOrderHom i)).op :=
      Quiver.Hom.unop_inj (SimplexCategory.const_comp _ _ _)
    have h3 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (A.map_comp θ (SimplexCategory.const (SimplexCategory.mk 0) n.unop i).op) U) y
    rw [h2] at h3
    exact congrArg (w U.unop) h3.symm
def IsC (q : ℕ) [NeZero q] {E : Spc} (ℓ : ∀ U : Scheme.{0}, Sx E 1 U → (Γ(U, ⊤))ˣ)
    (γ : Cochain ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2) : Prop :=
  (∀ (U : Scheme.{0}) (x : Sx E 0 U), ev γ 0 2 (by simp) U x = 0) ∧
  (∀ (U : Scheme.{0}) (x : Sx E 1 U) (v : (Γ(U, ⊤))ˣ), v ^ q = ℓ U x →
    ev γ 1 1 (by simp) U x = Sec.map ((res _ (tw q 1)).d 0 1) (kumT q U v)) ∧
  ∀ (U : Scheme.{0}) (x : Sx E 2 U) (v w : (Γ(U, ⊤))ˣ), v ^ q = ℓ U (x.sub 0 1 (by omega)) →
    w ^ q = ℓ U (x.sub 1 1 (by omega)) → ev γ 2 0 (by simp) U x = kumT q U v + kumT q U w - kumT q U (v * w)
section Simplices
variable {q : ℕ} {U : Scheme.{0}} (hq : IsUnit (q : Γ(U, ⊤)))
def s2 (a b : (Γ(U, ⊤))ˣ) : Sx (EG q) 1 U := ⟨![a, b], hq⟩
def s3 (a b c : (Γ(U, ⊤))ˣ) : Sx (EG q) 2 U := ⟨![a, b, c], hq⟩
def s4 (a b c d : (Γ(U, ⊤))ˣ) : Sx (EG q) 3 U := ⟨![a, b, c, d], hq⟩
variable (a b c d : (Γ(U, ⊤))ˣ)
end Simplices
section Facts
variable {q : ℕ} [NeZero q] {U : Scheme.{0}} (hq : IsUnit (q : Γ(U, ⊤)))
  (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2) (hZ : IsC q (fun _ x => lineUnit (pr q) x) Z.1)
  (a b c d : (Γ(U, ⊤))ˣ)
abbrev G1 : Sec ((res _ (tw q 1)).X 1) U := ev Z.1 1 1 (by simp) U (s2 hq a b)
abbrev G2 : Sec ((res _ (tw q 1)).X 0) U := ev Z.1 2 0 (by simp) U (s3 hq a b c)
include hZ
end Facts
section Theta
variable {q : ℕ} [NeZero q]
def thetaFam (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2) :
    ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + 1 = s → ∀ U : Scheme.{0}, Sx (EG q) p U → Sec ((res _ (tw q 1)).X s) U
  | 0, s, h, U, x => ev Z.1 1 s (by omega) U (s2 x.2 (x.1 0) 1)
  | 1, s, h, U, x => -ev Z.1 2 s (by omega) U (s3 x.2 (x.1 0) (x.1 1) 1)
  | _ + 2, _, _, _, _ => 0
end Theta
section Core
variable {q : ℕ} [NeZero q]
def tauFam {D : Spc} (Z : Cocycle ((chains (ZMod q)).obj (EG q)) (res _ (tw q 1)) 2) (V₁ V₂ : D ⟶ EG q) :
    ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + 0 = s → ∀ U : Scheme.{0}, Sx D p U → Sec ((res _ (tw q 1)).X s) U
  | 0, s, h, U, y => -ev Z.1 2 s (by omega) U (s3 (y.map V₁).2 ((y.map V₁).1 0) ((y.map V₂).1 0) 1)
  | _ + 1, _, _, _, _ => 0
end Core
section Core2
variable {q : ℕ} [NeZero q]
end Core2
section Final
variable {q : ℕ} [NeZero q]
theorem inv_map {A X : Spc} (f : A ⟶ X) (h : Inv q X) : Inv q A := fun U ⟨x⟩ => h U ⟨x.map f⟩
end Final
end UpperTheory.MayerVietorisKummerChernClass


