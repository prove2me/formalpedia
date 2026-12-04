-- Prove2me | Definitions.hex_18.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_IsoBij
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_IsoBij
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:10:32.7098+00:00
-- url     : https://prove2.me/theorems/1825b981-b6bb-5254-b1ff-0f8fa386d414
-- title:
--   Iso Bij
-- statement:
--   Definitions and structural lemmas for Iso Bij, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/IsoBij.lean

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_b1.hex_c0.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_pt_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w w'
namespace CrystallineSemistableComparison.Onto
open Pb HT
namespace IsoBijectionLift
section Abstract
variable {R : Type} [CommRing R]
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C'] {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R}
end Abstract
section Geo
variable {K : Type} [CommRing K] {Z Y : Scheme.{0}}
theorem range_sub {S X : Scheme.{0}} (z : S ⟶ X) (V : X.Opens) (hz : ⊤ ≤ z ⁻¹ᵁ V) :
    Set.range z ⊆ Set.range V.ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  exact hz (show x ∈ (⊤ : S.Opens) from trivial)
variable (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)]
def liftPt {S : Scheme.{0}} (z : S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ U) : S ⟶ Y :=
  IsOpenImmersion.lift U.ι z (range_sub z U hz) ≫ inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι
theorem liftPt_fac {S : Scheme.{0}} (z : S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ U) : liftPt π U z hz ≫ π = z := by
  unfold liftPt
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, IsOpenImmersion.lift_fac]
theorem liftPt_self {S : Scheme.{0}} (a : S ⟶ Y) (ha : ⊤ ≤ a ⁻¹ᵁ (π ⁻¹ᵁ U)) (hz : ⊤ ≤ (a ≫ π) ⁻¹ᵁ U) :
    liftPt π U (a ≫ π) hz = a := by
  have e : IsOpenImmersion.lift (π ⁻¹ᵁ U).ι a (range_sub a _ ha) ≫ (π ⁻¹ᵁ U).ι = a := IsOpenImmersion.lift_fac _ _ _
  have e2 : IsOpenImmersion.lift U.ι (a ≫ π) (range_sub _ U hz) =
      IsOpenImmersion.lift (π ⁻¹ᵁ U).ι a (range_sub a _ ha) ≫ (π ∣_ U) := by
    symm
    apply IsOpenImmersion.lift_uniq
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, e]
  unfold liftPt
  rw [e2, Category.assoc, IsIso.hom_inv_id_assoc, e]
theorem liftPt_congr {S : Scheme.{0}} (z z' : S ⟶ Z) (e : z = z') (hz : ⊤ ≤ z ⁻¹ᵁ U) (hz' : ⊤ ≤ z' ⁻¹ᵁ U) :
    liftPt π U z hz = liftPt π U z' hz' := by
  subst e; rfl
theorem pt_mono {S : Scheme.{0}} (a b : S ⟶ Y) (ha : ⊤ ≤ a ⁻¹ᵁ (π ⁻¹ᵁ U)) (hb : ⊤ ≤ b ⁻¹ᵁ (π ⁻¹ᵁ U))
    (h : a ≫ π = b ≫ π) : a = b := by
  have hz : ⊤ ≤ (a ≫ π) ⁻¹ᵁ U := by rwa [Scheme.Hom.comp_preimage]
  have hz' : ⊤ ≤ (b ≫ π) ⁻¹ᵁ U := by rwa [Scheme.Hom.comp_preimage]
  rw [← liftPt_self π U a ha hz, ← liftPt_self π U b hb hz']
  exact liftPt_congr π U _ _ h hz hz'
variable (q : Z ⟶ Spec (CommRingCat.of K))
def liftT (T : Thick (smFun Z q)) (hT : ⊤ ≤ CosieveSiteLaws.ptZ q T ⁻¹ᵁ U) : Thick (smFun Y (π ≫ q)) :=
  mkT (γ := dividedPowersBot K) (p := 0) (X := Y) (q := π ≫ q) (κ := Ideal.Quotient.mk ⊥) T.B T.i T.J T.δ T.adm T.compat
    ⟨((show PtOver Z q (Ideal.Quotient.mk (⊥ : Ideal K)) (T.B ⧸ T.J) from T.y).1.1, liftPt π U _ hT), by
      rw [← Category.assoc, liftPt_fac]
      exact (show PtOver Z q (Ideal.Quotient.mk (⊥ : Ideal K)) (T.B ⧸ T.J) from T.y).2⟩ T.w
theorem ptMap_id {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) {B : Type} [CommRing B] (J : Ideal B) (h)
    (z : PtOver X p (Ideal.Quotient.mk (⊥ : Ideal K)) (B ⧸ J)) :
    (ptFun X p (Ideal.Quotient.mk (⊥ : Ideal K))).map (CommRingCat.ofHom (Ideal.quotientMap J (RingHom.id B) h)) z = z := by
  have hq : Ideal.quotientMap J (RingHom.id B) h = RingHom.id _ := by ext; rfl
  rw [hq, CommRingCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl
theorem comp_eq_id {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of K)} {T0 T1 : Thick (smFun X p)} (f : T0 ⟶ T1)
    (g : T1 ⟶ T0) (h : ∀ x, g.φ (f.φ x) = x) : f ≫ g = 𝟙 T0 :=
  Thick.Hom.ext (RingHom.ext h) (funext fun j => j.elim)
theorem liftT_y (T : Thick (smFun Z q)) (hT : ⊤ ≤ CosieveSiteLaws.ptZ q T ⁻¹ᵁ U) :
    ((smS π rfl).G.obj (liftT π U q T hT)).y = T.y :=
  Subtype.ext (Prod.ext rfl (liftPt_fac π U _ hT))
def liftHom (T : Thick (smFun Z q)) (hT : ⊤ ≤ CosieveSiteLaws.ptZ q T ⁻¹ᵁ U) :
    (smS π rfl).G.obj (liftT π U q T hT) ⟶ T :=
  mkH (γ := dividedPowersBot K) (p := 0) (X := Z) (q := q) (κ := Ideal.Quotient.mk ⊥)
    (T := (smS π rfl).G.obj (liftT π U q T hT)) (T' := T) (RingHom.id T.B) (fun _ => rfl)
    (DPMorphism.id T.δ).isDPMorphism (fun _ h => h) ((ptMap_id q T.J _ _).trans (liftT_y π U q T hT))
set_option maxHeartbeats 2000000 in

def liftInv (T : Thick (smFun Z q)) (hT : ⊤ ≤ CosieveSiteLaws.ptZ q T ⁻¹ᵁ U) :
    T ⟶ (smS π rfl).G.obj (liftT π U q T hT) :=
  mkH (γ := dividedPowersBot K) (p := 0) (X := Z) (q := q) (κ := Ideal.Quotient.mk ⊥)
    (T := T) (T' := (smS π rfl).G.obj (liftT π U q T hT))
    (RingHom.id T.B)
    (by exact fun _ => rfl)
    (by exact (DPMorphism.id T.δ).isDPMorphism)
    (by exact fun _ h => h)
    (by exact (ptMap_id q T.J _ _).trans (liftT_y π U q T hT).symm)
theorem liftHom_φ (T : Thick (smFun Z q)) (hT : ⊤ ≤ CosieveSiteLaws.ptZ q T ⁻¹ᵁ U) (x : T.B) :
    (liftHom π U q T hT).φ x = x := rfl
set_option maxHeartbeats 2000000 in
theorem liftInv_φ (T : Thick (smFun Z q)) (hT : ⊤ ≤ CosieveSiteLaws.ptZ q T ⁻¹ᵁ U) (x : T.B) :
    (liftInv π U q T hT).φ x = x := rfl
set_option maxHeartbeats 2000000 in

def liftIso (T : Thick (smFun Z q)) (hT : ⊤ ≤ CosieveSiteLaws.ptZ q T ⁻¹ᵁ U) :
    (smS π rfl).G.obj (liftT π U q T hT) ≅ T where
  hom := liftHom π U q T hT
  inv := liftInv π U q T hT
  hom_inv_id := comp_eq_id _ _ fun x => (congrArg _ (liftHom_φ π U q T hT x)).trans (liftInv_φ π U q T hT x)
  inv_hom_id := comp_eq_id _ _ fun x => (congrArg _ (liftInv_φ π U q T hT x)).trans (liftHom_φ π U q T hT x)
def pre {T T' : Thick (smFun Y (π ≫ q))} (hT : inU (π ≫ q) (π ⁻¹ᵁ U) T) (hT' : inU (π ≫ q) (π ⁻¹ᵁ U) T')
    (g : (smS π rfl).G.obj T ⟶ (smS π rfl).G.obj T') : T ⟶ T' :=
  mkH (γ := dividedPowersBot K) (p := 0) (X := Y) (q := π ≫ q) (κ := Ideal.Quotient.mk ⊥) (T := T) (T' := T')
    g.φ g.comm g.dp g.hle (by
      have e := g.pt
      have hh : CosieveSiteLaws.ptZ (π ≫ q) T' ≫ π = Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.J g.φ g.hle)) ≫
          (CosieveSiteLaws.ptZ (π ≫ q) T ≫ π) := CosieveSiteLaws.pt_hom q g
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact congrArg (fun z : (smFun Z q).Pt.obj (CommRingCat.of (T'.B ⧸ T'.J)) =>
          (show PtOver Z q (Ideal.Quotient.mk (⊥ : Ideal K)) (T'.B ⧸ T'.J) from z).1.1) e
      · refine pt_mono π U _ _ ?_ hT' ?_
        · change ⊤ ≤ CosieveSiteLaws.ptZ (π ≫ q) T ⁻¹ᵁ (π ⁻¹ᵁ U) at hT
          rw [top_le_iff] at hT ⊢
          change Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.J g.φ g.hle)) ⁻¹ᵁ
            (CosieveSiteLaws.ptZ (π ≫ q) T ⁻¹ᵁ (π ⁻¹ᵁ U)) = ⊤
          rw [hT, Scheme.Hom.preimage_top]
        · change (Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.J g.φ g.hle)) ≫ CosieveSiteLaws.ptZ (π ≫ q) T) ≫ π =
            CosieveSiteLaws.ptZ (π ≫ q) T' ≫ π
          rw [Category.assoc]
          exact hh.symm)
variable (V : Z.Opens) (hV : V ≤ U)
end Geo
end IsoBijectionLift
end CrystallineSemistableComparison.Onto
end


