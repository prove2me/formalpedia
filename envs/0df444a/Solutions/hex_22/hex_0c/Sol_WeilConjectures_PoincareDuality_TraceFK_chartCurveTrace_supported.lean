-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_supported
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:56:27.547528+00:00
-- url     : https://prove2.me/submissions/e3b862d9-33e8-4aec-b02b-4f0f2ff13899

import Mathlib
import Definitions.hex_6b.hex_74.Def_WeilConjectures_TraceFormula_AdditivityCompactDerived
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_c6.hex_13.Thm_WeilConjectures_PoincareDuality_TraceFK_chartCurveTrace_transfer
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_supported`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedTrace_eq_ambient_trace {U P Y : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y) [IsFinite p] [Flat p]
    [LocallyOfFinitePresentation p] (F : SmallEtaleAbelianSheaf Y) :
    (supportedTrace j p).app F =
      (supportedToAmbient j p).app F ≫ (finiteFlatTrace p).hom.app F := by
  ext V a
  apply IsTraceSection.unique p F (exists_supportedTraceSection j p F V.unop a).choose_spec
  exact (exists_traceSection_of_local p F V.unop _
    (locallyRealizesTrace_finiteFlat p F V.unop _)).choose_spec

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

section HFin

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma HFinite_comp {A B : SmallEtaleAbelianSheaf Y} {r s n : ℕ}
    (w : SmallEtaleCohomology X ((smallEtalePushforward f).obj A) r) (v : Ext A B s)
    (h : r + s = n) :
    HFinite f B n (w.comp (v.mapExactFunctor (smallEtalePushforward f)) h) =
      (HFinite f A r w).comp v h := by
  simp only [HFinite, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply]
  rw [Ext.mapExactFunctor_comp, ← ExtMap.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePullbackPushforwardAdjunction f).counit v,
    mapExactFunctor_id, ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ v (zero_add r) h (by omega)).symm

end HFin

end WeilConjectures.PoincareDuality.FinPush
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.PoincareDuality.FinPush

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in

theorem chartHFinite_symm_map {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {F G : SmallEtaleAbelianSheaf X} (a : F ⟶ G) (m : ℕ) (z : F.H m) :
    (HFiniteEquiv f G m).symm (Sheaf.H.map a m z) =
      Sheaf.H.map ((smallEtalePushforward f).map a) m ((HFiniteEquiv f F m).symm z) := by
  let P := smallEtalePushforward f
  let w := (HFiniteEquiv f F m).symm z
  apply (HFiniteEquiv f G m).injective
  rw [AddEquiv.apply_symm_apply]
  change z.comp (Ext.mk₀ a) (add_zero m) = HFinite f G m
    (w.comp (Ext.mk₀ (P.map a)) (add_zero m))
  rw [← Ext.mapExactFunctor_mk₀]
  exact ((HFinite_comp f w (Ext.mk₀ a) (add_zero m)).trans
    (congrArg (fun b ↦ b.comp (Ext.mk₀ a) (add_zero m))
      (AddEquiv.apply_symm_apply (HFiniteEquiv f F m) z))).symm

variable {k : Type}
  [Field k]
  [IsAlgClosed k]
  {X Y : Scheme.{0}}
  [IsIntegral X]
  [IsIntegral Y]
  (f : X ⟶ Y)
  [IsFinite f]
  [Flat f]
  [LocallyOfFinitePresentation f]
  [IsDominant f]
  [IsLocallyNoetherian Y]
  (cX : X ⟶ Spec (.of k))
  [IsProper cX]
  [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k))
  [IsProper cY]
  [SmoothOfRelativeDimension 1 cY]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem chartSupportedH_eq_transfer {U P Y : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] (A : Ab.{1}) (m : ℕ)
    (z : ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))).H m) :
    let G := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))
    let a := (forgetSupport j p).app (const Y A)
    Sheaf.H.map ((supportedTrace j p).app (const Y A)) m ((HFiniteEquiv p G m).symm z) =
      transferH p (finiteFlatTrace p) A m (Sheaf.H.map (a ≫ (constIso p A).hom) m z) := by
  intro G a
  let F := (smallEtalePullback p).obj (const Y A)
  let t := (finiteFlatTrace p).hom.app (const Y A)
  let c := constIso p A
  let w := (HFiniteEquiv p G m).symm z
  have h : (supportedTrace j p).app (const Y A) = (smallEtalePushforward p).map a ≫ t :=
    supportedTrace_eq_ambient_trace j p (const Y A)
  have hw : Sheaf.H.map ((smallEtalePushforward p).map a) m w =
      (HFiniteEquiv p F m).symm (Sheaf.H.map a m z) :=
    (chartHFinite_symm_map p a m z).symm
  have hc : Sheaf.H.map c.inv m (Sheaf.H.map (a ≫ c.hom) m z) = Sheaf.H.map a m z := by
    rw [← Sheaf.H.map_comp_apply]
    exact congrArg (fun b ↦ Sheaf.H.map b m z)
      ((Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) c.hom_inv_id).trans (Category.comp_id _)))
  change _ = Sheaf.H.map t m ((HFiniteEquiv p F m).symm
    (Sheaf.H.map c.inv m (Sheaf.H.map (a ≫ c.hom) m z)))
  exact (congrArg (fun b ↦ Sheaf.H.map b m w) h).trans
    ((Sheaf.H.map_comp_apply (n := m) _ _ w).trans
      (congrArg (fun x ↦ Sheaf.H.map t m x)
        (hw.trans (congrArg (HFiniteEquiv p F m).symm hc.symm))))

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace of curves with supports, compatibly with transfer -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {U P Y : Scheme.{0}} [IsIntegral P] [IsIntegral Y]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] [IsDominant p] [IsLocallyNoetherian Y]
    (cP : P ⟶ Spec (.of k)) [IsProper cP] [SmoothOfRelativeDimension 1 cP]
    (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (hp : p ≫ cY = cP) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n)
    (z : ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj (constZN Y n))).H 2) :
    let A := ZN n
    let G := (shriek j).obj ((smallEtalePullback (j ≫ p)).obj (const Y A))
    let a := (forgetSupport j p).app (const Y A)
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map (phi cY n hζ) 2
        (Sheaf.H.map ((supportedTrace j p).app (const Y A)) 2 ((HFiniteEquiv p G 2).symm z))) =
      HigherDirectImage.Curve.H2muEquivZMod cP n hn
        (Sheaf.H.map (phi cP n hζ) 2 (Sheaf.H.map (a ≫ (constIso p A).hom) 2 z)) := by
  intro A G a
  let w := Sheaf.H.map (a ≫ (constIso p A).hom) 2 z
  have h := chartSupportedH_eq_transfer j p A 2 z
  exact (congrArg (fun x ↦ HigherDirectImage.Curve.H2muEquivZMod cY n hn
    (Sheaf.H.map (phi cY n hζ) 2 x)) h).trans
    (chartCurveTrace_transfer p cP cY hp n hn hζ w)

end WeilConjectures.PoincareDuality.TraceFK
end

end
