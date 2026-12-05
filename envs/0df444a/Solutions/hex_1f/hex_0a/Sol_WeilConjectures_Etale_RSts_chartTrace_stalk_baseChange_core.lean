-- Prove2me | solution 1 for WeilConjectures.Etale.RSts.chartTrace_stalk_baseChange_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:32.302909+00:00
-- url     : https://prove2.me/submissions/9b2fb842-930c-441b-8f29-edac8112f33d

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_44.hex_93.Def_WeilConjectures_Etale_RSts_GermGlobalClass
import Theorems.hex_70.hex_df.Thm_WeilConjectures_PoincareDuality_TraceFK_lineKummer_constGerm_pullback
import Theorems.hex_31.hex_1a.Thm_WeilConjectures_Etale_RSts_germ_relHBaseChange_diagSec
import Theorems.hex_5f.hex_5f.Thm_WeilConjectures_Etale_affineLineChartTrace_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSts.chartTrace_stalk_baseChange_core`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.Nonreduced
open WeilConjectures.HigherDirectImage.Sp (constGerm)
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_hgs {Z W : Scheme.{0}} (p : W ⟶ Z) (q : ℕ) {F : SmallEtaleAbelianSheaf W}
    (ξ : Abelian.Ext (freeSheaf (smallEtaleSiteTopology W) ((smallEtaleBaseChange p).obj (topEtale Z))) F q) :
    WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection p q
        ((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology W)).map (GabberAffine.tZ p))).comp ξ
          (zero_add q)) =
      (toHigherDirectImage p q F).app (op (topEtale Z)) ξ := by
  have h' : ((bcTopIsTerminal p).uniqueUpToIso (termIsTerminal W)).hom = inv (GabberAffine.tZ p) :=
    (termIsTerminal W).hom_ext _ _
  change (toHigherDirectImage p q F).app (op (topEtale Z))
    ((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology W)).map
      ((bcTopIsTerminal p).uniqueUpToIso (termIsTerminal W)).hom)).comp _ (zero_add q)) = _
  rw [h']
  congr 1
  rw [← Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, ← Functor.map_comp,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Abelian.Ext.mk₀_id_comp]

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_cls {X' Y' : Scheme.{0}} (f' : Y' ⟶ X') [QuasiCompact f'] [QuasiSeparated f']
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ X') (q : ℕ) {F F' : SmallEtaleAbelianSheaf Y'}
    (κ : F ⟶ F')
    (ξ : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y') ((smallEtaleBaseChange f').obj (topEtale X'))) F q) :
    (Scheme.pointSmallEtale p).sheafFiber.map ((higherDirectImage f' q).map κ)
        ((Scheme.pointSmallEtale p).toPresheafFiber (topEtale X') (tP p) ((higherDirectImage f' q).obj F).obj
          ((toHigherDirectImage f' q F).app (op (topEtale X')) ξ)) =
      higherFibreClass f' p q F'
        (WeilConjectures.P1Proper.ElemFib.extTopEquiv F' q
          (((Abelian.Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology Y')).map (GabberAffine.tZ f'))).comp ξ
            (zero_add q)).comp (Abelian.Ext.mk₀ κ) (add_zero q))) := by
  rw [← ts_hgs f' q ξ]
  unfold higherFibreClass
  rw [AddEquiv.symm_apply_apply, ← WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_coefficient]
  exact (Scheme.pointSmallEtale p).toPresheafFiber_naturality_apply ((higherDirectImage f' q).map κ).hom
    (topEtale X') (tP p) _

theorem ts_fin {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    (Ψ : 𝒜 ⥤ Ab.{1}) (σs : 𝒜 ⥤ ℬ) (Ψ' : ℬ ⥤ Ab.{1}) (ι : Ψ ≅ σs ⋙ Ψ')
    {R CA : 𝒜} {R' CB : ℬ} (TA : R ⟶ CA) (TB : R' ⟶ CB) (H : σs.obj R ⟶ R') (cI : σs.obj CA ⟶ CB) [IsIso cI]
    (hT : σs.map TA ≫ cI = H ≫ TB) (y : ToType (Ψ.obj R)) (yB : ToType (Ψ'.obj R'))
    (gA : ToType (Ψ.obj CA)) (gB : ToType (Ψ'.obj CB))
    (hH : Ψ'.map H (ι.hom.app R y) = yB) (hB : Ψ'.map TB yB = gB) (hK : Ψ'.map cI (ι.hom.app CA gA) = gB) :
    Ψ.map TA y = gA := by
  apply (ConcreteCategory.bijective_of_isIso (ι.hom.app CA ≫ Ψ'.map cI)).1
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hK]
  have hn := ConcreteCategory.congr_hom (ι.hom.naturality TA) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  rw [hn]
  change Ψ'.map cI (Ψ'.map (σs.map TA) (ι.hom.app R y)) = gB
  rw [← ConcreteCategory.comp_apply, ← Ψ'.map_comp, hT, Ψ'.map_comp, ConcreteCategory.comp_apply, hH, hB]

set_option backward.isDefEq.respectTransparency.types false in

theorem ts_e1 (ℓ : ℕ) [Fact ℓ.Prime] {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
    [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q ν : ℕ) :
    (WeilConjectures.Etale.higherShriekBaseChangeLevels ℓ j p j' p' hJ hP q).app ν =
      higherDirectImageBaseChange hP q ((shriek j).obj ((CurveTr.Dsh ℓ U).obj ν)) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app ((CurveTr.Dsh ℓ U).obj ν) ≫
          (shriek j').map ((smallEtalePullbackConstantIso u).hom.app ((CurveTr.Lseq ℓ).obj ν))) := by
  simp only [WeilConjectures.Etale.higherShriekBaseChangeLevels, WeilConjectures.Etale.higherShriekBaseChange_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Category.id_comp, Category.comp_id, Functor.comp_map, Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- Core of part (1) of the stalk base change of the chart trace -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {A B : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (φ : A →+* B)
    [AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom φ))]
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u] (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial B))) [Flat u'] [LocallyOfFinitePresentation u'] (c' : Model u')
    [IsFinite c'.p] (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 B ⟶ P1 A} {uA : Spec (.of (Polynomial B)) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU B) (P1.ιU A) g')
    (hP : IsPullback g' (P1.π B) (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    [QuasiCompact cf.p] [QuasiSeparated cf.p] (hqB : QuasiCompact cf'.p) (hsB : QuasiSeparated cf'.p)
    (ν : ℕ) [NeZero (ℓ ^ (ν + 1))] {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : φ ζ ^ (ℓ ^ (ν + 1)) = 1) (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (φ ζ ^ k - 1))
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ' : B →+* Ω)
    (x : ToType ((relHPre cf.p 2 ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν))).obj
      (op (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ))))))
    (c0 : ToType (ZN.{0} (ℓ ^ (ν + 1))))
    (hc0 : (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ'))).sheafFiber.map
        (WeilConjectures.Etale.affineLineChartTrace ℓ K hℓ B u' c' cf' hf' ν hζ' hu')
        (higherFibreClass cf'.p (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) 2 _
          (tsZ ℓ (Spec.map (CommRingCat.ofHom φ)) hJf hPf ν x)) =
      constGerm (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) (ZN.{0} (ℓ ^ (ν + 1))) c0) :
    (Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
        Spec.map (CommRingCat.ofHom φ))).sheafFiber.map
        (WeilConjectures.Etale.affineLineChartTrace ℓ K hℓ A u c cf hf ν hζ hu)
        ((Scheme.pointSmallEtale ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫
            Spec.map (CommRingCat.ofHom φ))).toPresheafFiber
          (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ)))
          (Over.homMk (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) rfl)
          ((higherDirectImage cf.p 2).obj ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν))).obj
          ((toHigherDirectImage cf.p 2 ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν))).app _ x)) =
      constGerm ((𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ≫ Spec.map (CommRingCat.ofHom φ))
        (ZN.{0} (ℓ ^ (ν + 1))) c0 := by
  have hW := WeilConjectures.Etale.RSts.germ_relHBaseChange_diagSec (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ))) hPf hqB hsB
    (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) 2 ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν)) x
  have hC := ts_cls cf'.p (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) 2
    ((shriekCartesianIso cf.j vPf vX cf'.j hJf).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
      (shriek cf'.j).map ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν)))
    ((relHPre cf'.p 2 ((smallEtalePullback vPf).obj ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν)))).map
        (diagSec (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ))) : topEtale (Spec (.of B)) ⟶ _).op
        (relHBaseChange hPf 2 ((shriek cf.j).obj ((CurveTr.Dsh ℓ X).obj ν))
          (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom φ))) x))
  have hT := WeilConjectures.Etale.affineLineChartTrace_baseChange ℓ K hℓ φ u c cf hf u' c' cf' hf'
    hJc hPc hJ hP hJf hPf ν hζ hu hζ' hu' rfl
  have e1 := ts_e1 ℓ cf.j cf.p cf'.j cf'.p hJf hPf 2 ν
  refine ts_fin _ (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))) _
    (sheafFiberPullbackIso (Spec.map (CommRingCat.ofHom φ)) (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')))
    _ _ _ _ hT _ _ _ _ ?_ hc0
    (lineKummer_constGerm_pullback (Spec.map (CommRingCat.ofHom φ))
      (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ')) ((CurveTr.Lseq ℓ).obj ν) c0)
  rw [e1, Functor.map_comp, ConcreteCategory.comp_apply]
  exact (congrArg _ hW).trans hC

end WeilConjectures.Etale.RSts
end

end
