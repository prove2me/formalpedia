-- Prove2me | solution 1 for GlobalTheory.BXOf.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:19:20.045166+00:00
-- url     : https://prove2.me/submissions/eb395bd5-563e-45df-a0d6-cf4d1b080969

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Theorems.hex_55.hex_c4.Thm_GlobalTheory_BXOf_del_id
import Theorems.hex_69.hex_71.Thm_GlobalTheory_BXOf_del_comp
import Theorems.hex_db.hex_76.Thm_GlobalTheory_BXOf_val_nat
import Theorems.hex_2c.hex_4f.Thm_GlobalTheory_BXOf_biextension_firstLaw_associativity_value
import Theorems.hex_02.hex_b9.Thm_GlobalTheory_BXOf_biextension_secondLaw_associativity_value
import Theorems.hex_5c.hex_db.Thm_GlobalTheory_BXOf_biextension_firstLaw_commutativity_value
import Theorems.hex_66.hex_d1.Thm_GlobalTheory_BXOf_biextension_secondLaw_commutativity_value
import Theorems.hex_0f.hex_b9.Thm_GlobalTheory_BXOf_law_compat
import Theorems.hex_6b.hex_a5.Thm_GlobalTheory_BXOf_biextension_first_law_product
import Theorems.hex_24.hex_4d.Thm_GlobalTheory_BXOf_biextension_second_law_product
import Theorems.hex_ae.hex_f5.Thm_GlobalTheory_BXOf_prod_swap
import Theorems.hex_74.hex_08.Thm_GlobalTheory_BXOf_alg_three
import Theorems.hex_9c.hex_1a.Thm_GlobalTheory_BXOf_alg_two
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.BXOf
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
namespace GlobalTheory.BXOf
theorem _root_.solution :
  (∀ {R₀ : Type} [CommRing R₀] (G : Over (Spec (CommRingCat.of R₀))) [GrpObj G] [IsCommMonObj G] [IsLocalRing R₀] (g : ℕ), SmoothOfRelativeDimension g G.hom →
    ∃ (B : BX R₀) (e : ∀ R : LAlg R₀, B.G R → (sp (R₀ := R₀) (R : Type) ⟶ G)), (∀ R, Function.Bijective (e R)) ∧ (∀ R x y, e R (x + y) = e R x * e R y) ∧
      (∀ {R S : LAlg R₀} (f : LHom R S) (x : B.G R), e S (B.map f x) = spMap f.1 ≫ e R x)) →
  (∀ {R₀ : Type} [CommRing R₀] (B₀ : BX R₀) (δ : ∀ {R S : LAlg R₀}, LHom R S → B₀.G R → B₀.G R → (S : Type)ˣ)
    (t₁ t₂ : ∀ R : LAlg R₀, B₀.G R → B₀.G R → B₀.G R → (R : Type)ˣ) (w : ∀ R : LAlg R₀, B₀.G R → B₀.G R → (R : Type)ˣ),
    (∀ R x y, δ (LHom.id R) x y = 1) →
    (∀ {Q R S : LAlg R₀} (f : LHom Q R) (h : LHom R S) x y, δ (h.comp f) x y = Units.map (h.1 : (R : Type) →* (S : Type)) (δ f x y) * δ h (B₀.map f x) (B₀.map f y)) →
    (∀ R x x' x'' y, t₁ R (x + x') x'' y * t₁ R x x' y = t₁ R x (x' + x'') y * t₁ R x' x'' y) → (∀ R x x' y, t₁ R x x' y = t₁ R x' x y) →
    (∀ R x y y' y'', t₂ R x (y + y') y'' * t₂ R x y y' = t₂ R x y (y' + y'') * t₂ R x y' y'') → (∀ R x y y', t₂ R x y y' = t₂ R x y' y) →
    (∀ R x x' y y', t₁ R x x' (y + y') * t₂ R x y y' * t₂ R x' y y' = t₂ R (x + x') y y' * t₁ R x x' y * t₁ R x x' y') →
    (∀ {R S : LAlg R₀} (f : LHom R S) x x' y, Units.map (f.1 : (R : Type) →* (S : Type)) (t₁ R x x' y) * δ f (x + x') y =
      δ f x y * δ f x' y * t₁ S (B₀.map f x) (B₀.map f x') (B₀.map f y)) →
    (∀ {R S : LAlg R₀} (f : LHom R S) x y y', Units.map (f.1 : (R : Type) →* (S : Type)) (t₂ R x y y') * δ f x (y + y') =
      δ f x y * δ f x y' * t₂ S (B₀.map f x) (B₀.map f y) (B₀.map f y')) →
    (∀ R x y, w R x y * w R y x = 1) → (∀ R x x' y, t₁ R x x' y * w R (x + x') y = w R x y * w R x' y * t₂ R y x x') →
    (∀ {R S : LAlg R₀} (f : LHom R S) x y, Units.map (f.1 : (R : Type) →* (S : Type)) (w R x y) * δ f y x = δ f x y * w S (B₀.map f x) (B₀.map f y)) →
    ∃ (B : BX R₀) (κ : ∀ R, B.G R ≃+ B₀.G R) (b : ∀ R x y, B.P R x y),
      (∀ {R S : LAlg R₀} (f : LHom R S) x, κ S (B.map f x) = B₀.map f (κ R x)) ∧
      (∀ R x x' y, B.add1 (b R x y) (b R x' y) = B.smul (t₁ R (κ R x) (κ R x') (κ R y)) (b R (x + x') y)) ∧
      (∀ R x y y', B.add2 (b R x y) (b R x y') = B.smul (t₂ R (κ R x) (κ R y) (κ R y')) (b R x (y + y'))) ∧
      (∀ {R S : LAlg R₀} (f : LHom R S) x y, B.pmap f (b R x y) = B.smul (δ f (κ R x) (κ R y)) (b S (B.map f x) (B.map f y)))) →
  (∀ {R₀ : Type} [CommRing R₀] (G : Over (Spec (CommRingCat.of R₀))) [GrpObj G] [IsCommMonObj G] [IsLocalRing R₀] (g : ℕ), SmoothOfRelativeDimension g G.hom →
    ∀ (P : ReciprocityTheory.ChartRestriction.G.Semi.LB (G ⊗ G).left) (β : ReciprocityTheory.ChartRestriction.G.Semi.IsBiext G P) (s : ReciprocityTheory.ChartRestriction.G.Semi.LB.Gen (ReciprocityTheory.ChartRestriction.G.Semi.LB.LinComb P (K := Fin 2) ![(lift (snd G G) (fst G G)).left, 𝟙 (G ⊗ G).left] ![1, -1])),
    (s.IsGen ∧ ∀ (T : Over (Spec (CommRingCat.of R₀))) (z : T.left) (J : (T.left ⟶ (G ⊗ G).left) → P.1), ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good P z J → ∀ x x' y : T ⟶ G,
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.val s (lift x y).left z J * ReciprocityTheory.ChartRestriction.G.Geo.Tor.val s (lift y x).left z J = 1 ∧
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law1 (lift x (lift x' y)).left z J * ReciprocityTheory.ChartRestriction.G.Geo.Tor.val s (lift (x * x') y).left z J =
        ReciprocityTheory.ChartRestriction.G.Geo.Tor.val s (lift x y).left z J * ReciprocityTheory.ChartRestriction.G.Geo.Tor.val s (lift x' y).left z J * ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law2 (lift y (lift x x')).left z J) →
    ∃ (B : BX R₀) (e : ∀ R : LAlg R₀, B.G R → (sp (R₀ := R₀) (R : Type) ⟶ G)), (∀ R, Function.Bijective (e R)) ∧ (∀ R x y, e R (x + y) = e R x * e R y) ∧
      (∀ {R S : LAlg R₀} (f : LHom R S) (x : B.G R), e S (B.map f x) = spMap f.1 ≫ e R x) ∧
      ∃ (b : ∀ R x y, B.P R x y) (J : ∀ R : LAlg R₀, ((sp (R₀ := R₀) (R : Type)).left ⟶ (G ⊗ G).left) → P.1),
        (∀ R : LAlg R₀, ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good P (Z := (sp (R₀ := R₀) (R : Type)).left) (IsLocalRing.closedPoint (R : Type)) (J R)) ∧
        (∀ (R : LAlg R₀) x x' y, B.add1 (b R x y) (b R x' y) =
          B.smul (Units.map (stalkClosedPointIso (CommRingCat.of (R : Type))).hom.hom.toMonoidHom (ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law1 (lift (e R x) (lift (e R x') (e R y))).left (IsLocalRing.closedPoint (R : Type)) (J R))) (b R (x + x') y)) ∧
        (∀ (R : LAlg R₀) x y y', B.add2 (b R x y) (b R x y') =
          B.smul (Units.map (stalkClosedPointIso (CommRingCat.of (R : Type))).hom.hom.toMonoidHom (ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law2 (lift (e R x) (lift (e R y) (e R y'))).left (IsLocalRing.closedPoint (R : Type)) (J R))) (b R x (y + y')))) := by
  intro GRP CyclotomicNorms R₀ _ G _ _ _ g hg P β s hs
  obtain ⟨hs, hsym⟩ := hs
  obtain ⟨B₀, e, he, hadd, hnat⟩ := GRP G g hg
  have hex : ∀ R : LAlg R₀, ∃ J : (Spec (CommRingCat.of (R : Type)) ⟶ (G ⊗ G).left) → P.ι,
      Good P (closedPoint (R : Type)) J := fun R => by
    choose I hI using fun χ : Spec (CommRingCat.of (R : Type)) ⟶ (G ⊗ G).left =>
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_chart β.isLB (χ (closedPoint (R : Type)))
    exact ⟨I, hI⟩
  choose J hJ using hex
  have n2 : ∀ {R S : LAlg R₀} (f : LHom R S) (x y : B₀.G R),
      (lift (e S (B₀.map f x)) (e S (B₀.map f y))).left =
        Spec.map (CommRingCat.ofHom f.1.toRingHom) ≫ (lift (e R x) (e R y)).left := fun f x y => by
    rw [hnat, hnat, ← comp_lift]; rfl
  have n3 : ∀ {R S : LAlg R₀} (f : LHom R S) (x y w : B₀.G R),
      (lift (e S (B₀.map f x)) (lift (e S (B₀.map f y)) (e S (B₀.map f w)))).left =
        Spec.map (CommRingCat.ofHom f.1.toRingHom) ≫ (lift (e R x) (lift (e R y) (e R w))).left := fun f x y w => by
    rw [hnat, hnat, hnat, ← comp_lift, ← comp_lift]; rfl
  obtain ⟨B, κ, b, hκ, h1, h2, -⟩ := CyclotomicNorms B₀
    (fun {R S} f x y => del P f.1.toRingHom (J R) (J S) (lift (e R x) (e R y)).left)
    (fun R x x' y => sig R (val β.law1 (lift (e R x) (lift (e R x') (e R y))).left (closedPoint (R : Type)) (J R)))
    (fun R x y y' => sig R (val β.law2 (lift (e R x) (lift (e R y) (e R y'))).left (closedPoint (R : Type)) (J R)))
    (fun R x y => sig R (val s (lift (e R x) (e R y)).left (closedPoint (R : Type)) (J R)))
    (fun R x y => del_id β.isLB (hJ R) _)
    (fun {Q R S} f h x y => by
      rw [n2 f x y]
      exact del_comp β.isLB f.1.toRingHom h.1.toRingHom (hJ Q) (hJ R) (hJ S) _)
    (fun R x x' x'' y => by
      rw [hadd, hadd, ← map_mul, ← map_mul]
      exact congrArg (sig R) (biextension_firstLaw_associativity_value β (T := sp (R : Type)) (hJ R) _ _ _ _))
    (fun R x x' y => congrArg (sig R) (biextension_firstLaw_commutativity_value β (T := sp (R : Type)) (hJ R) _ _ _))
    (fun R x y y' y'' => by
      rw [hadd, hadd, ← map_mul, ← map_mul]
      exact congrArg (sig R) (biextension_secondLaw_associativity_value β (T := sp (R : Type)) (hJ R) _ _ _ _))
    (fun R x y y' => congrArg (sig R) (biextension_secondLaw_commutativity_value β (T := sp (R : Type)) (hJ R) _ _ _))
    (fun R x x' y y' => by
      rw [hadd, hadd, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg (sig R) (law_compat β (T := sp (R : Type)) (hJ R) _ _ _ _))
    (fun {R S} f x x' y => by
      rw [n3 f x x' y, hadd]
      exact alg_three ((val_nat β.isGen1 f.1.toRingHom (hJ R) (hJ S) _).trans
        (congrArg₂ (· * ·) (biextension_first_law_product (T := sp (R : Type)) _ _ _ (del P f.1.toRingHom (J R) (J S))) rfl)))
    (fun {R S} f x y y' => by
      rw [n3 f x y y', hadd]
      exact alg_three ((val_nat β.isGen2 f.1.toRingHom (hJ R) (hJ S) _).trans
        (congrArg₂ (· * ·) (biextension_second_law_product (T := sp (R : Type)) _ _ _ (del P f.1.toRingHom (J R) (J S))) rfl)))
    (fun R x y => by
      rw [← map_mul]
      exact (congrArg (sig R) (hsym (sp (R : Type)) _ _ (hJ R) (e R x) (e R x) (e R y)).1).trans (map_one _))
    (fun R x x' y => by
      rw [hadd, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg (sig R) (hsym (sp (R : Type)) _ _ (hJ R) (e R x) (e R x') (e R y)).2)
    (fun {R S} f x y => by
      rw [n2 f x y]
      exact alg_two ((val_nat hs f.1.toRingHom (hJ R) (hJ S) _).trans
        (congrArg₂ (· * ·) (prod_swap (T := sp (R : Type)) _ _ (del P f.1.toRingHom (J R) (J S))) rfl)))
  refine ⟨B, fun R x => e R (κ R x), fun R => (he R).comp (κ R).bijective, fun R x y => ?_, fun f x => ?_,
    b, J, hJ, h1, h2⟩
  · show e R (κ R (x + y)) = _
    rw [map_add, hadd]
  · show e _ (κ _ (B.map f x)) = _
    rw [hκ, hnat]
end GlobalTheory.BXOf
