-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_openCounitLevels
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T05:51:09.210696+00:00
-- url     : https://prove2.me/submissions/3f177a71-43a9-402a-a83f-0f563074fd47

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Theorems.hex_df.hex_1c.Thm_WeilConjectures_Etale_lerayShriekCorner_open_app_of_zeroObjIso

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_openCounitLevels`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma rt_kmap {W X P S : Scheme.{0}} (σ' : W ⟶ X) [IsOpenImmersion σ'] (k : X ⟶ P) [IsOpenImmersion k]
    (q : P ⟶ S) (ℓ : ℕ) [Fact ℓ.Prime] (n ν : ℕ) :
    (higherDirectImage q n).map ((shriekCompIso σ' k).hom.app ((CurveTr.Dsh ℓ W).obj ν)) ≫
      (RfShriek.higher k q n).map
          (((higherDirectImageZeroIso (𝟙 X) ≪≫ smallEtalePushforwardId X).inv.app
              ((shriek σ').obj ((CurveTr.Dsh ℓ W).obj ν)) :
              (shriek σ').obj ((CurveTr.Dsh ℓ W).obj ν) ⟶
                (higherDirectImage (𝟙 X) 0).obj ((shriek σ').obj ((CurveTr.Dsh ℓ W).obj ν))) :
            (shriek σ').obj ((CurveTr.Dsh ℓ W).obj ν) ⟶
              (RfShriek.higher σ' (𝟙 X) 0).obj ((CurveTr.Dsh ℓ W).obj ν)) ≫
        (RfShriek.higher k q n).map ((openCounitLevels ℓ σ').app ν) =
      (higherDirectImage q n).map ((shriekCompIso σ' k).hom.app ((CurveTr.Dsh ℓ W).obj ν) ≫
        (shriek k).map ((openCounitConst σ').app ((CurveTr.Lseq ℓ).obj ν))) := by
  simp only [RfShriek.higher, Functor.comp_map, ← Functor.map_comp]
  congr 3
  simp only [openCounitLevels, Iso.trans_inv, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Functor.associator_hom_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [Category.id_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in

private lemma rt_La {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    (ℓ : ℕ) [Fact ℓ.Prime] (d ν : ℕ)
    (E : CurveTr.Dsh ℓ X ⋙ RfShriek.higher (ι ≫ k) q (2 * d) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher ι (𝟙 Y) 0 ⋙ RfShriek.higher k q (2 * d))
    (h : (@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher (ι ≫ k) q (2 * ((d + 0) + 0)) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher ι (𝟙 Y) (2 * 0) ⋙ RfShriek.higher k q (2 * (d + 0))) E).hom.app ν =
      (higherDirectImage q (2 * ((d + 0) + 0))).map ((shriekCompIso ι k).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (RfShriek.higher k q (2 * (d + 0))).map
          (((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
              ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν)) :
              (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
                (higherDirectImage (𝟙 Y) 0).obj ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν))) :
            (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
              (RfShriek.higher ι (𝟙 Y) (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν))) :
    (@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher (ι ≫ k) q (2 * d) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher ι (𝟙 Y) (2 * 0) ⋙ RfShriek.higher k q (2 * d)) E).hom.app ν =
      (higherDirectImage q (2 * d)).map ((shriekCompIso ι k).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (RfShriek.higher k q (2 * d)).map
          (((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
              ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν)) :
              (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
                (higherDirectImage (𝟙 Y) 0).obj ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν))) :
            (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
              (RfShriek.higher ι (𝟙 Y) (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν)) := h

set_option backward.isDefEq.respectTransparency.types false in

private lemma rt_Lb {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    (ℓ : ℕ) [Fact ℓ.Prime] (d ν : ℕ)
    (E : CurveTr.Dsh ℓ X ⋙ RfShriek.higher (ι ≫ k) q (2 * d) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher ι (𝟙 Y) 0 ⋙ RfShriek.higher k q (2 * d))
    (h : (@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher (ι ≫ k) q (2 * d) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher ι (𝟙 Y) (2 * 0) ⋙ RfShriek.higher k q (2 * d)) E).hom.app ν =
      (higherDirectImage q (2 * d)).map ((shriekCompIso ι k).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (RfShriek.higher k q (2 * d)).map
          (((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
              ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν)) :
              (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
                (higherDirectImage (𝟙 Y) 0).obj ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν))) :
            (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
              (RfShriek.higher ι (𝟙 Y) (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν))) :
    E.hom.app ν = (higherDirectImage q (2 * d)).map ((shriekCompIso ι k).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (RfShriek.higher k q (2 * d)).map
          (((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
              ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν)) :
              (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
                (higherDirectImage (𝟙 Y) 0).obj ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν))) :
            (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
              (RfShriek.higher ι (𝟙 Y) (0)).obj ((CurveTr.Dsh ℓ X).obj ν)) := h

set_option backward.isDefEq.respectTransparency.types false in

/-- The Leray corner $(d,0)$ along an open immersion, followed by the counit -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S Q : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (ι : X ⟶ Y) [IsOpenImmersion ι]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hq : LocallyProjective K q) (hr : LocallyProjective K (𝟙 Y))
    (h : (ι ≫ k) ≫ q = ((ι ≫ 𝟙 Y) ≫ k) ≫ q) (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (d + 0 : ℕ)) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    [∀ x, ((lerayShriekAb ι (𝟙 Y)).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (E : CurveTr.Dsh ℓ X ⋙ RfShriek.higher (ι ≫ k) q (2 * d) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher ι (𝟙 Y) 0 ⋙ RfShriek.higher k q (2 * d))
    (hE : E = lerayShriekCorner w (ι ≫ k) q k q ι (𝟙 Y) hq hq hr h (d + 0) 0 ℓ hd hS (CurveTr.Dsh ℓ X)
      (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 Y) x b)) :
    E.hom.app ν ≫ (RfShriek.higher k q (2 * d)).map ((openCounitLevels ℓ ι).app ν) =
      (higherDirectImage q (2 * d)).map ((shriekCompIso ι k).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
        (shriek k).map ((openCounitConst ι).app ((CurveTr.Lseq ℓ).obj ν) :
          (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ (CurveTr.Dsh ℓ Y).obj ν)) := by

  have r0 : (@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher (ι ≫ k) q (2 * ((d + 0) + 0)) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher ι (𝟙 Y) (2 * 0) ⋙ RfShriek.higher k q (2 * (d + 0))) E).hom.app ν =
      (higherDirectImage q (2 * ((d + 0) + 0))).map ((shriekCompIso ι k).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (RfShriek.higher k q (2 * (d + 0))).map
          (((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
              ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν)) :
              (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
                (higherDirectImage (𝟙 Y) 0).obj ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν))) :
            (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
              (RfShriek.higher ι (𝟙 Y) (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν)) := by
    subst hE
    have h' := lerayShriekCorner_open_app_of_zeroObjIso w ι k q hq hr h ℓ (d + 0) hd hS (CurveTr.Dsh ℓ X)
      (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 Y) x b) ν
    rw [show (rfShriekObjIso (ι ≫ k) q (2 * (d + 0 + 0)) ((CurveTr.Dsh ℓ X).obj ν)).hom = 𝟙 _ from rfl, Category.id_comp,
      show (rfShriekZeroObjIso ι ((CurveTr.Dsh ℓ X).obj ν)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.comp_id] at h'
    exact h'
  have r : E.hom.app ν = (higherDirectImage q (2 * d)).map ((shriekCompIso ι k).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (RfShriek.higher k q (2 * d)).map
          (((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
              ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν)) :
              (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
                (higherDirectImage (𝟙 Y) 0).obj ((shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν))) :
            (shriek ι).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
              (RfShriek.higher ι (𝟙 Y) (0)).obj ((CurveTr.Dsh ℓ X).obj ν)) :=
    rt_Lb ι k q ℓ d ν E (rt_La ι k q ℓ d ν E r0)
  rw [r, Category.assoc]
  exact rt_kmap ι k q ℓ (2 * d) ν

end WeilConjectures.Etale
end

end
