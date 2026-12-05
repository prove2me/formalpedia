-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_clopenPair_degreeZero_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T20:09:45.595159+00:00
-- url     : https://prove2.me/submissions/05e4e1d3-f030-4adf-a29e-f03f158f42a7

import Mathlib
import Definitions.hex_15.hex_13.Def_WeilConjectures_Etale_LerayIndependentNatIsoClopenPairDegreeZeroReadDefs
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
import Theorems.hex_76.hex_a1.Thm_WeilConjectures_Etale_lerayIndependentNatIso_clopen_degreeZero_read
import Theorems.hex_60.hex_14.Thm_WeilConjectures_Etale_lerayIndependentNatIso_self
import Theorems.hex_41.hex_a3.Thm_WeilConjectures_Etale_lerayIndependentNatIso_trans

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.zniShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_clopenPair_degreeZero_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem zni_transport {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime] {X S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) {f f' : X ⟶ S} [r1 : IsProper f] [r1' : IsProper f']
    [l1 : LocallyOfFiniteType (f ≫ w)] [l1' : LocallyOfFiniteType (f' ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hf : LocallyProjective K f) (hf' : LocallyProjective K f') (e : f = f') (h : 𝟙 X ≫ f = 𝟙 X ≫ f') (ν : ℕ) :
    (Hp _ ((0 : ℕ) : ℤ)).map ((lerayIndependentNatIso w (𝟙 X) f (𝟙 X) f' hf hf' h (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X)).hom.app ν ≫
      (derivedPush f').map ((exactPlusSingleNatIso (shriek (𝟙 X)) 0).hom.app ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward f') 0).hom.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforward f').rightDerivedZeroIsoSelf.hom.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) =
    (Hp _ ((0 : ℕ) : ℤ)).map
        ((derivedPush f).map ((exactPlusSingleNatIso (shriek (𝟙 X)) 0).hom.app ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward f) 0).hom.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforward f).rightDerivedZeroIsoSelf.hom.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      eqToHom (congrArg (fun g => (smallEtalePushforward g).obj
        ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν))) e) := by
  subst e
  obtain rfl : r1' = r1 := rfl
  obtain rfl : l1' = l1 := rfl
  obtain rfl : hf' = hf := rfl
  have hy : (lerayIndependentNatIso w (𝟙 X) f (𝟙 X) f hf' hf' h (constantLevelComplex ℓ X)
      (constantLevelComplex_isLevel ℓ X)).hom.app ν = 𝟙 _ := by
    rw [lerayIndependentNatIso_self]; rfl
  rw [hy, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

private theorem zni_push_nat {X S : Scheme.{0}} {f f' : X ⟶ S} (e : f = f') {A B : SmallEtaleAbelianSheaf X}
    (g : A ⟶ B) :
    (smallEtalePushforward f).map g ≫ eqToHom (congrArg (fun f => (smallEtalePushforward f).obj B) e) =
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj A) e) ≫ (smallEtalePushforward f').map g := by
  subst e
  simp

private theorem zni_chase {𝒟 ℰ : Type*} [Category* 𝒟] [Category* ℰ] (Hh : 𝒟 ⥤ ℰ)
    {O0 O1 O2 RelativeModel O4 O7 O10 O13 : 𝒟} {V1 V2 V3 V4 E1 E2 E3 E4 : ℰ}
    {I : O0 ⟶ O1} {A : O0 ⟶ O2} {B : O2 ⟶ RelativeModel} {C : RelativeModel ⟶ O1} {α : O2 ⟶ O0}
    {a1 : O0 ⟶ O4} {b1 : O2 ⟶ O7} {c1 : O1 ⟶ O10} {d1 : RelativeModel ⟶ O13}
    {ρa₁ : Hh.obj O4 ⟶ V1} {ρa₂ : V1 ⟶ E1} {ρb₁ : Hh.obj O7 ⟶ V2} {ρb₂ : V2 ⟶ E2}
    {ρc₁ : Hh.obj O10 ⟶ V3} {ρc₂ : V3 ⟶ E3} {ρd₁ : Hh.obj O13 ⟶ V4} {ρd₂ : V4 ⟶ E4}
    {ψ : E2 ⟶ E1} {ψi : E1 ⟶ E2} {ψ' : E4 ⟶ E3} {τ : E2 ⟶ E4} {Φ : E1 ⟶ E3}
    (hI : I = A ≫ B ≫ C) (hu2 : A ≫ α = 𝟙 _)
    (Rj : Hh.map (α ≫ a1) ≫ ρa₁ ≫ ρa₂ = Hh.map b1 ≫ ρb₁ ≫ ρb₂ ≫ ψ)
    (Rj' : Hh.map (C ≫ c1) ≫ ρc₁ ≫ ρc₂ = Hh.map d1 ≫ ρd₁ ≫ ρd₂ ≫ ψ')
    (Tr : Hh.map (B ≫ d1) ≫ ρd₁ ≫ ρd₂ = Hh.map b1 ≫ ρb₁ ≫ ρb₂ ≫ τ)
    (hψ : ψ ≫ ψi = 𝟙 _) (hsh : ψi ≫ τ ≫ ψ' = Φ) :
    Hh.map (I ≫ c1) ≫ ρc₁ ≫ ρc₂ = Hh.map a1 ≫ ρa₁ ≫ ρa₂ ≫ Φ := by
  subst hI hsh
  have h1 : Hh.map a1 ≫ ρa₁ ≫ ρa₂ ≫ ψi = Hh.map A ≫ Hh.map b1 ≫ ρb₁ ≫ ρb₂ := by
    have h := congrArg (fun z => Hh.map A ≫ z ≫ ψi) Rj
    simp only [Hh.map_comp, Category.assoc, hψ, Category.comp_id] at h
    rw [← h, ← Hh.map_comp_assoc, hu2, Hh.map_id, Category.id_comp]
  simp only [Hh.map_comp, Category.assoc] at Rj' Tr ⊢
  rw [Rj', reassoc_of% Tr, ← reassoc_of% h1]

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero reading of the change between two proper models with open and closed sections -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ)
    [Fact ℓ.Prime] {X P P' S : Scheme.{0}} (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (p : P ⟶ S) [IsProper p] (j' : X ⟶ P') [IsOpenImmersion j'] [IsClosedImmersion j']
    (p' : P' ⟶ S) [IsProper p'] [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (p' ≫ w)]
    [LocallyOfFiniteType ((j ≫ p) ≫ w)] [LocallyOfFiniteType ((j' ≫ p') ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hp : LocallyProjective K p) (hp' : LocallyProjective K p')
    (e : j ≫ p = j' ≫ p') (ν : ℕ) :
    let Λ := (CurveTr.Dsh ℓ X).obj ν
    (Hp _ ((0 : ℕ) : ℤ)).map ((lerayIndependentNatIso w j p j' p' hp hp' e (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X)).hom.app ν ≫
      (derivedPush p').map ((exactPlusSingleNatIso (shriek j') 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward p') 0).hom.app ((shriek j').obj Λ) ≫
      (smallEtalePushforward p').rightDerivedZeroIsoSelf.hom.app ((shriek j').obj Λ) =
    (Hp _ ((0 : ℕ) : ℤ)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ)) ≫
      (rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.app ((shriek j).obj Λ) ≫
      (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app ((shriek j).obj Λ) ≫
      ((smallEtalePushforward p).map ((ShriekFin.clopenIso j).hom.app Λ) ≫
        (smallEtalePushforwardComp j p).hom.app Λ ≫
        eqToHom (congrArg (fun f => (smallEtalePushforward f).obj Λ) e) ≫
        (smallEtalePushforwardComp j' p').inv.app Λ ≫
        (smallEtalePushforward p').map ((ShriekFin.clopenIso j').inv.app Λ)) := by
  intro Λ
  have h1 : LocallyProjective K (𝟙 X) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K ((j ≫ p) ≫ w) (𝟙 X)
  have hj : LocallyProjective K j :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (p ≫ w) j
  have hj' : LocallyProjective K j' :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (p' ≫ w) j'
  have hjp : LocallyProjective K (j ≫ p) := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed j hp
  have hjp' : LocallyProjective K (j' ≫ p') := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed j' hp'
  have H1 : IsPullback (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X) := IsPullback.of_vert_isIso ⟨by simp⟩
  have Hj : IsPullback (𝟙 X) (𝟙 X) j j := IsKernelPair.id_of_mono j
  have Hj' : IsPullback (𝟙 X) (𝟙 X) j' j' := IsKernelPair.id_of_mono j'
  have Rj := lerayIndependentNatIso_clopen_degreeZero_read ℓ w j p hjp hp (by simp) h1 hj H1 Hj ((j ≫ p) ≫ w) ν
  have Rj' := lerayIndependentNatIso_clopen_degreeZero_read ℓ w j' p' hjp' hp' (by simp) h1 hj' H1 Hj'
    ((j ≫ p) ≫ w) ν
  have Tr := zni_transport ℓ w hjp hjp' e (by simp [e]) ν
  have h12 : j ≫ p = 𝟙 X ≫ (j ≫ p) := by simp
  have t1 := lerayIndependentNatIso_trans w j p (𝟙 X) (j ≫ p) j' p' hp hjp hp' h12 (by simp [e])
    (constantLevelComplex ℓ X) (constantLevelComplex_isLevel ℓ X)
  have t1 : _ = lerayIndependentNatIso w j p j' p' hp hp' e (constantLevelComplex ℓ X)
      (constantLevelComplex_isLevel ℓ X) := t1
  have t2 := lerayIndependentNatIso_trans w (𝟙 X) (j ≫ p) (𝟙 X) (j' ≫ p') j' p' hjp hjp' hp' (by simp [e])
    (by simp) (constantLevelComplex ℓ X) (constantLevelComplex_isLevel ℓ X)
  have u2 := lerayIndependentNatIso_trans w j p (𝟙 X) (j ≫ p) j p hp hjp hp h12 (by simp)
    (constantLevelComplex ℓ X) (constantLevelComplex_isLevel ℓ X)
  rw [lerayIndependentNatIso_self] at u2
  have tI := t1.symm.trans (congrArg (Iso.trans (lerayIndependentNatIso w j p (𝟙 X) (j ≫ p) hp hjp h12
    (constantLevelComplex ℓ X) (constantLevelComplex_isLevel ℓ X))) t2.symm)
  have hI := congrArg (fun φ => φ.hom.app ν) tI
  have e3 := congrArg (fun φ => φ.hom.app ν) u2
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.refl_hom, NatTrans.id_app] at hI e3
  exact zni_chase (Hp _ ((0 : ℕ) : ℤ))
    (ψi := (smallEtalePushforward p).map ((ShriekFin.clopenIso j).hom.app Λ) ≫
      (smallEtalePushforwardComp j p).hom.app Λ ≫ (smallEtalePushforward (j ≫ p)).map ((shriekIdIso X).inv.app Λ))
    hI e3 Rj Rj' Tr
    (by
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id])
    (by
      simp only [Category.assoc]
      congr 2
      rw [reassoc_of% (zni_push_nat e ((shriekIdIso X).inv.app Λ)), ← Functor.map_comp_assoc,
        Iso.inv_hom_id_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp])

end WeilConjectures.Etale
end

end
