-- Prove2me | solution 1 for GlobalTheory.exists_oAdj_of_rosatiAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:28:21.694668+00:00
-- url     : https://prove2.me/submissions/1ec32a76-dd8a-4bb9-b41e-f6992097efec

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GrpPullbackSquareProductLift
import Theorems.hex_d0.hex_09.Thm_GlobalTheory_adjPair3_eq
import Theorems.hex_01.hex_dc.Thm_GlobalTheory_adjAdd
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_adjPoints
import Theorems.hex_89.hex_b1.Thm_GlobalTheory_adjBase
import Theorems.hex_40.hex_17.Thm_GlobalTheory_adjEnd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open TensorProduct IsLocalRing Matrix CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Be2 ReciprocityTheory.ChartRestriction.G.Chart
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem _root_.solution :
  (∀ {R₀ : Type} [CommRing R₀] (B : BX R₀) (b : ∀ R x y, B.P R x y) (t₁ t₂ : ∀ R : LAlg R₀, B.G R → B.G R → B.G R → (R : Type)ˣ),
    (∀ R x x' y, B.add1 (b R x y) (b R x' y) = B.smul (t₁ R x x' y) (b R (x + x') y)) →
    (∀ R x y y', B.add2 (b R x y) (b R x y') = B.smul (t₂ R x y y') (b R x (y + y'))) →
    (∀ R (N : ℕ) (x y : B.G R) (z : (R : Type)ˣ), B.IsPairing (N + 1) x y z ↔ (N + 1) • x = 0 ∧ (N + 1) • y = 0 ∧
      z = (t₁ R 0 0 y * ∏ k ∈ Finset.range N, t₁ R ((k + 1) • x) x y) / (t₂ R x 0 0 * ∏ k ∈ Finset.range N, t₂ R x ((k + 1) • y) y)) ∧
    ∀ (O : LAlg R₀) (a a' : OEnd B O) (u : ∀ {R : LAlg R₀}, LHom O R → B.G R → B.G R → (R : Type)ˣ),
      (∀ {R : LAlg R₀} (s : LHom O R) x x' y, u s (x + x') y * t₁ R x x' (a'.f s y) = t₁ R (a.f s x) (a.f s x') y * (u s x y * u s x' y)) →
      (∀ {R : LAlg R₀} (s : LHom O R) x y y', u s x (y + y') * t₂ R x (a'.f s y) (a'.f s y') = t₂ R (a.f s x) y y' * (u s x y * u s x y')) →
      ∃ A : OAdj B O, A.a = a ∧ A.ab = a') →
  (∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (P : ReciprocityTheory.ChartRestriction.G.Semi.LB (G ⊗ G).left) (β : ReciprocityTheory.ChartRestriction.G.Semi.IsBiext G P) (T : Over S) (z : T.left)
    (J : (T.left ⟶ (G ⊗ G).left) → P.1), ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good P z J → ∀ t₁ t₂ : (T ⟶ G) → (T ⟶ G) → (T ⟶ G) → (T.left.presheaf.stalk z)ˣ,
    (∀ x x' y, t₁ x x' y = ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law1 (lift x (lift x' y)).left z J) → (∀ x y y', t₂ x y y' = ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law2 (lift x (lift y y')).left z J) →
    (∀ x x' x'' y, t₁ (x * x') x'' y * t₁ x x' y = t₁ x (x' * x'') y * t₁ x' x'' y) ∧ (∀ x x' y, t₁ x x' y = t₁ x' x y) ∧
    (∀ x y y' y'', t₂ x (y * y') y'' * t₂ x y y' = t₂ x y (y' * y'') * t₂ x y' y'') ∧ (∀ x y y', t₂ x y y' = t₂ x y' y) ∧
    (∀ x x' y y', t₁ x x' (y * y') * t₂ x y y' * t₂ x' y y' = t₂ (x * x') y y' * t₁ x x' y * t₁ x x' y')) →
  (ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt → ∀ {R₀ : Type} [CommRing R₀] (G : Over (Spec (CommRingCat.of R₀))) [GrpObj G] [IsCommMonObj G] (P : ReciprocityTheory.ChartRestriction.G.Semi.LB (G ⊗ G).left) (β : ReciprocityTheory.ChartRestriction.G.Semi.IsBiext G P) (B : BX R₀) (e : ∀ R : LAlg R₀, B.G R → (sp (R₀ := R₀) (R : Type) ⟶ G)) (b : ∀ R x y, B.P R x y)
    (J : ∀ R : LAlg R₀, ((sp (R₀ := R₀) (R : Type)).left ⟶ (G ⊗ G).left) → P.1),
    (∀ R, Function.Bijective (e R)) → (∀ R x y, e R (x + y) = e R x * e R y) →
    (∀ {R S : LAlg R₀} (f : LHom R S) (x : B.G R), e S (B.map f x) = spMap f.1 ≫ e R x) →
    (∀ R : LAlg R₀, ReciprocityTheory.ChartRestriction.G.Geo.Tor.Good P (Z := (sp (R₀ := R₀) (R : Type)).left) (IsLocalRing.closedPoint (R : Type)) (J R)) →
    (∀ (R : LAlg R₀) x x' y, B.add1 (b R x y) (b R x' y) =
      B.smul (Units.map (stalkClosedPointIso (CommRingCat.of (R : Type))).hom.hom.toMonoidHom (ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law1 (lift (e R x) (lift (e R x') (e R y))).left (IsLocalRing.closedPoint (R : Type)) (J R))) (b R (x + x') y)) →
    (∀ (R : LAlg R₀) x y y', B.add2 (b R x y) (b R x y') =
      B.smul (Units.map (stalkClosedPointIso (CommRingCat.of (R : Type))).hom.hom.toMonoidHom (ReciprocityTheory.ChartRestriction.G.Geo.Tor.val β.law2 (lift (e R x) (lift (e R y) (e R y'))).left (IsLocalRing.closedPoint (R : Type)) (J R))) (b R x (y + y'))) →
    ∀ (O : LAlg R₀) (G' : Over (Spec (CommRingCat.of (O : Type)))) [GrpObj G'] [IsCommMonObj G'] (φ : G'.left ⟶ G.left) (φ₂ : (G' ⊗ G').left ⟶ (G ⊗ G).left),
    ReciprocityTheory.ChartRestriction.G.Semi.IsAbelianScheme G' → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsGrpPullback G' G (Spec.map (CommRingCat.ofHom (algebraMap R₀ (O : Type)))) φ →
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsSquare φ φ₂ →
    ∀ (f f' : G' ⟶ G') [IsMonHom f] [IsMonHom f'], (∃ t : ReciprocityTheory.ChartRestriction.G.Semi.LB.Gen (ReciprocityTheory.ChartRestriction.G.Semi.LB.LinComb P (K := Fin 2)
      ![(lift (fst G' G' ≫ f) (snd G' G')).left ≫ φ₂, (lift (fst G' G') (snd G' G' ≫ f')).left ≫ φ₂] ![1, -1]), t.IsGen) →
    ∃ A : OAdj B O, (∀ {R : LAlg R₀} (s : LHom O R) (x : B.G R) (x' : Over.mk (Spec.map (CommRingCat.ofHom s.1.toRingHom)) ⟶ G'),
      x'.left ≫ φ = (e R x).left → (x' ≫ f).left ≫ φ = (e R (A.a.f s x)).left) ∧
      (∀ {R : LAlg R₀} (s : LHom O R) (x : B.G R) (x' : Over.mk (Spec.map (CommRingCat.ofHom s.1.toRingHom)) ⟶ G'),
      x'.left ≫ φ = (e R x).left → (x' ≫ f').left ≫ φ = (e R (A.ab.f s x)).left)) := by
  intro FRM _ hG R₀ _ G _ _ P β B e b J hb hm hn hJ h1 h2 O G' _ _ φ φ₂ hA gp sq f f' _ _ ⟨t, ht⟩
  obtain ⟨a, ha⟩ := adjEnd G B e hb hm hn O G' φ gp f
  obtain ⟨a', ha'⟩ := adjEnd G B e hb hm hn O G' φ gp f'
  choose E hE using fun (R : LAlg R₀) (s : LHom O R) => adjPoints gp _ _ (adjBase s)
  let l := fun (R : LAlg R₀) (s : LHom O R) (x : B.G R) => (E R s).symm (e R x)
  have hl : ∀ R s x, (e R x).left = (l R s x).left ≫ φ := fun R s x =>
    (congrArg (fun q => q.left) ((E R s).apply_symm_apply _)).symm.trans (hE R s _)
  have lm : ∀ R s x y, l R s (x + y) = l R s x * l R s y := fun R s x y =>
    (congrArg (E R s).symm (hm R x y)).trans (map_mul (E R s).symm _ _)
  let v := fun (R : LAlg R₀) (s : LHom O R) (x y : Over.mk (Spec.map (CommRingCat.ofHom s.1.toRingHom)) ⟶ G') =>
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.val (Z := (sp (R₀ := R₀) (R : Type)).left) t (lift x y).left
      (IsLocalRing.closedPoint (R : Type)) (J R)
  refine Exists.elim ((FRM B b _ _ h1 h2).2 O a a'
    (fun {R} s x y => Units.map (stalkClosedPointIso (CommRingCat.of (R : Type))).hom.hom.toMonoidHom
      (v R s (l R s x) (l R s y) * (v R s 1 1)⁻¹)) (fun {R} s x x' y => ?_) (fun {R} s x y y' => ?_)) fun A hA' => ?_
  rotate_left 2
  · obtain ⟨rfl, rfl⟩ := hA'
    exact ⟨A, ha, ha'⟩
  · have k := (adjAdd gp hG hA β sq f f' t ht (l R s x) (l R s x') (l R s y) (hJ R)).1
    rw [← adjPair3_eq gp (adjBase s) _ _ _ _ _ _ (hl R s x) (hl R s x') (ha' s y _ (hl R s y).symm).symm,
      ← adjPair3_eq gp (adjBase s) _ _ _ _ _ _ (ha s x _ (hl R s x).symm).symm (ha s x' _ (hl R s x').symm).symm
        (hl R s y), ← lm] at k
    rw [← map_mul, ← map_mul, ← map_mul]
    refine congrArg _ ?_
    have k' := congrArg Additive.ofMul k
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, v] at k' ⊢
    linear_combination (norm := abel) k'
  · have k := (adjAdd gp hG hA β sq f f' t ht (l R s y) (l R s y') (l R s x) (hJ R)).2
    rw [← adjPair3_eq gp (adjBase s) _ _ _ _ _ _ (hl R s x) (ha' s y _ (hl R s y).symm).symm
        (ha' s y' _ (hl R s y').symm).symm,
      ← adjPair3_eq gp (adjBase s) _ _ _ _ _ _ (ha s x _ (hl R s x).symm).symm (hl R s y) (hl R s y'), ← lm] at k
    rw [← map_mul, ← map_mul, ← map_mul]
    refine congrArg _ ?_
    have k' := congrArg Additive.ofMul k
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, v] at k' ⊢
    linear_combination (norm := abel) k'
end GlobalTheory
