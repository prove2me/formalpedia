-- Prove2me | Definitions.hex_cc.hex_c6.Def_WeilConjectures_CurveTrace_TraceExcision
-- name    : WeilConjectures_CurveTrace_TraceExcision
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:41:52.096025+00:00
-- url     : https://prove2.me/theorems/ccc602da-8109-59ef-a2fb-bda897ef7376
-- title:
--   The excision sequence for an open and its closed complement
-- statement:
--   Let $i_Z:Z\to U$ be a closed immersion and $j':U'\to U$ an open immersion onto the complement. Then $U'\times_UZ=\varnothing$ and every point lies in one of them.
--   - `excisionOpenComplex F`: the complex $j'_!j'^{*}F\to F\to i_{Z*}i_Z^{*}F$ of abelian sheaves.
--   - For sheaves of $\mathbb Z/n$-modules: `excisionOpenForgetIso`, `excisionClosedForgetIso`, `excisionCounitΛ`, `excisionUnitΛ`, `excisionSheafΛ`, `excisionSheafΛForgetIso`: the same complex; `excisionΛ G`: termwise for a complex $G$, with outer terms bounded below when $G$ is (instances).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L): the exact sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The excision sequence for an open and its closed complement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal CoefficientFibre

set_option backward.isDefEq.respectTransparency.types false

variable {Z U U' : Scheme.{0}} (iZ : Z ⟶ U) [IsClosedImmersion iZ] (j' : U' ⟶ U)
  [IsOpenImmersion j'] (hcompl : Set.range iZ.base = (Set.range j'.base)ᶜ)

section Abelian

include hcompl in
omit [IsClosedImmersion iZ] [IsOpenImmersion j'] in

theorem isEmpty_pullback_openClosed : IsEmpty ↑(pullback j' iZ) := by
  have hc' : Set.range iZ = (Set.range j')ᶜ := hcompl
  refine ⟨fun x ↦ ?_⟩
  have h₂ : iZ (pullback.snd j' iZ x) ∈ Set.range iZ := ⟨_, rfl⟩
  rw [hc'] at h₂
  apply h₂
  refine ⟨pullback.fst j' iZ x, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]

include hcompl in
omit [IsClosedImmersion iZ] [IsOpenImmersion j'] in

theorem openClosed_cover (x : U) : x ∈ Set.range j' ∨ x ∈ Set.range iZ := by
  have hc' : Set.range iZ = (Set.range j')ᶜ := hcompl
  by_cases h : x ∈ Set.range iZ
  · exact .inr h
  · left
    rw [hc'] at h
    simpa only [Set.mem_compl_iff, not_not] using h

include hcompl in

theorem excisionOpen_zero (F : SmallEtaleAbelianSheaf U) :
    (shriekAdj j').counit.app F ≫ (smallEtalePullbackPushforwardAdjunction iZ).unit.app F = 0 := by
  haveI := isEmpty_pullback_openClosed iZ j' hcompl
  apply ((shriekAdj j').homEquiv _ _).injective
  exact (isZero_restr_pushforward j' iZ _).eq_of_tgt _ _

/-- The excision complex of an abelian sheaf. -/
@[simps]
def excisionOpenComplex (F : SmallEtaleAbelianSheaf U) : ShortComplex (SmallEtaleAbelianSheaf U) :=
  ShortComplex.mk ((shriekAdj j').counit.app F) ((smallEtalePullbackPushforwardAdjunction iZ).unit.app F)
    (excisionOpen_zero iZ j' hcompl F)

end Abelian

section Lambda

variable (n : ℕ)

/-- The open part of the excision complex on underlying abelian sheaves. -/
def excisionOpenForgetIso :
    (coefficientPullback n j' ⋙ nativeShriek j' n) ⋙ forgetFunctor U n ≅
      forgetFunctor U n ⋙ (restr j' ⋙ shriek j') :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coefficientPullback n j') (nativeShriekForgetIso j' n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (coefficientPullbackForgetIso n j') (shriek j') ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (forgetFunctor U n)
      (Functor.isoWhiskerRight (restrIsoPullback j').symm (shriek j'))

/-- The closed part of the excision complex on underlying abelian sheaves. -/
def excisionClosedForgetIso :
    (coefficientPullback n iZ ⋙ coefficientPushforward n iZ) ⋙ forgetFunctor U n ≅
      forgetFunctor U n ⋙ (smallEtalePullback iZ ⋙ smallEtalePushforward iZ) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (coefficientPullback n iZ) (coefficientPushforwardForgetIso n iZ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (coefficientPullbackForgetIso n iZ) (smallEtalePushforward iZ) ≪≫
    Functor.associator _ _ _

/-- The counit `j'_! j'^* ⟶ 𝟭` for `ZMod n`-module sheaves. -/
def excisionCounitΛ : coefficientPullback n j' ⋙ nativeShriek j' n ⟶ 𝟭 (Sheaves U n) :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor U n)).whiskeringRight (Sheaves U n)).preimage
    ((excisionOpenForgetIso j' n).hom ≫
      Functor.whiskerLeft (forgetFunctor U n) (shriekAdj j').counit ≫
      (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv)

/-- The unit `𝟭 ⟶ i_* i^*` for `ZMod n`-module sheaves. -/
def excisionUnitΛ : 𝟭 (Sheaves U n) ⟶ coefficientPullback n iZ ⋙ coefficientPushforward n iZ :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor U n)).whiskeringRight (Sheaves U n)).preimage
    ((Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv ≫
      Functor.whiskerLeft (forgetFunctor U n) (smallEtalePullbackPushforwardAdjunction iZ).unit ≫
      (excisionClosedForgetIso iZ n).inv)

theorem excisionCounitΛ_forget (F : Sheaves U n) :
    (forgetFunctor U n).map ((excisionCounitΛ j' n).app F) =
      (excisionOpenForgetIso j' n).hom.app F ≫ (shriekAdj j').counit.app ((forgetFunctor U n).obj F) := by
  have h := congrArg (fun τ => NatTrans.app τ F)
    (((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor U n)).whiskeringRight
      (Sheaves U n)).map_preimage
      ((excisionOpenForgetIso j' n).hom ≫
        Functor.whiskerLeft (forgetFunctor U n) (shriekAdj j').counit ≫
        (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv))
  refine h.trans ?_
  simp

theorem excisionUnitΛ_forget (F : Sheaves U n) :
    (forgetFunctor U n).map ((excisionUnitΛ iZ n).app F) =
      (smallEtalePullbackPushforwardAdjunction iZ).unit.app ((forgetFunctor U n).obj F) ≫
        (excisionClosedForgetIso iZ n).inv.app F := by
  have h := congrArg (fun τ => NatTrans.app τ F)
    (((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor U n)).whiskeringRight
      (Sheaves U n)).map_preimage
      ((Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv ≫
        Functor.whiskerLeft (forgetFunctor U n) (smallEtalePullbackPushforwardAdjunction iZ).unit ≫
        (excisionClosedForgetIso iZ n).inv))
  refine h.trans ?_
  simp

include hcompl in
theorem excisionΛ_zero (F : Sheaves U n) :
    (excisionCounitΛ j' n).app F ≫ (excisionUnitΛ iZ n).app F = 0 := by
  apply (forgetFunctor U n).map_injective
  rw [Functor.map_comp, excisionCounitΛ_forget, excisionUnitΛ_forget, Functor.map_zero,
    Category.assoc, reassoc_of% (excisionOpen_zero iZ j' hcompl ((forgetFunctor U n).obj F)),
    zero_comp, comp_zero]

/-- The excision complex of a `ZMod n`-module sheaf. -/
@[simps]
def excisionSheafΛ (F : Sheaves U n) : ShortComplex (Sheaves U n) :=
  ShortComplex.mk ((excisionCounitΛ j' n).app F) ((excisionUnitΛ iZ n).app F)
    (excisionΛ_zero iZ j' hcompl n F)

/-- The excision complex of a `ZMod n`-module sheaf on underlying abelian sheaves. -/
def excisionSheafΛForgetIso (F : Sheaves U n) :
    (excisionSheafΛ iZ j' hcompl n F).map (forgetFunctor U n) ≅
      excisionOpenComplex iZ j' hcompl ((forgetFunctor U n).obj F) :=
  ShortComplex.isoMk ((excisionOpenForgetIso j' n).app F) (Iso.refl _)
    ((excisionClosedForgetIso iZ n).app F)
    (by
      change (excisionOpenForgetIso j' n).hom.app F ≫ (shriekAdj j').counit.app _ =
        (forgetFunctor U n).map ((excisionCounitΛ j' n).app F) ≫ 𝟙 _
      rw [excisionCounitΛ_forget]
      exact (Category.comp_id _).symm)
    (by
      change 𝟙 _ ≫ (smallEtalePullbackPushforwardAdjunction iZ).unit.app _ =
        (forgetFunctor U n).map ((excisionUnitΛ iZ n).app F) ≫ (excisionClosedForgetIso iZ n).hom.app F
      rw [excisionUnitΛ_forget, Category.assoc, Iso.inv_hom_id_app]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)

include hcompl in

/-- The excision short complex of complexes of `ZMod n`-module sheaves. -/
def excisionΛ (G : CochainComplex (Sheaves U n) ℤ) : ShortComplex (CochainComplex (Sheaves U n) ℤ) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex (excisionCounitΛ j' n) (ComplexShape.up ℤ)).app G ≫
      (Functor.mapHomologicalComplexIdIso (Sheaves U n) (ComplexShape.up ℤ)).hom.app G)
    ((Functor.mapHomologicalComplexIdIso (Sheaves U n) (ComplexShape.up ℤ)).inv.app G ≫
      (NatTrans.mapHomologicalComplex (excisionUnitΛ iZ n) (ComplexShape.up ℤ)).app G)
    (by
      ext q : 1
      have h := excisionΛ_zero iZ j' hcompl n (G.X q)
      simp [Functor.mapHomologicalComplexIdIso]
      exact h)

/-- The open part of the excision complex is bounded below. Registered as an instance. -/
instance excisionΛ_X₁_isStrictlyGE (G : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [G.IsStrictlyGE m] :
    (excisionΛ iZ j' hcompl n G).X₁.IsStrictlyGE m := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (coefficientPullback n j' ⋙ nativeShriek j' n).map_isZero (G.isZero_of_isStrictlyGE m i hi)

/-- The closed part of the excision complex is bounded below. Registered as an instance. -/
instance excisionΛ_X₃_isStrictlyGE (G : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [G.IsStrictlyGE m] :
    (excisionΛ iZ j' hcompl n G).X₃.IsStrictlyGE m := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (coefficientPullback n iZ ⋙ coefficientPushforward n iZ).map_isZero
    (G.isZero_of_isStrictlyGE m i hi)

end Lambda

end WeilConjectures.CurveTrace.Trace


