-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.tU_natural
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:56.452859+00:00
-- url     : https://prove2.me/submissions/37deb4ad-cf41-4de6-8eff-a7fb922f2cce

import Mathlib
import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.tU_natural`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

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

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat (supportedTrace)
open WeilConjectures.PoincareDuality.TraceFK (compactH)

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem tU_HFiniteEquiv_symm_natural {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G) (n : ℕ) (z : F.H n) :
    Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z) =
      (HFiniteEquiv p G n).symm (Sheaf.H.map ψ n z) := by
  apply (HFiniteEquiv p G n).injective
  rw [AddEquiv.apply_symm_apply]
  change HFinite p G n (Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z)) = _
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply, ← Abelian.Ext.mapExactFunctor_mk₀, WeilConjectures.PoincareDuality.FinPush.HFinite_comp]
  have hz : HFinite p F n ((HFiniteEquiv p F n).symm z) = z := (HFiniteEquiv p F n).apply_symm_apply z
  rw [hz]

/-- The transfer is natural in the coefficient sheaf -/
theorem _root_.solution {U Q P : Scheme.{0}} (j : U ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G)
    {W : SmallEtaleAbelianSheaf U} (κ : W ⟶ (smallEtalePullback (j ≫ p)).obj F) (z : (compactH j 2).obj W) :
    Sheaf.H.map ψ 2 (compactTransfer j p F ((compactH j 2).map κ z)) =
      compactTransfer j p G ((compactH j 2).map (κ ≫ (smallEtalePullback (j ≫ p)).map ψ) z) := by
  have hT : ∀ (H : SmallEtaleAbelianSheaf P) (lam : W ⟶ (smallEtalePullback (j ≫ p)).obj H),
      compactTransfer j p H ((compactH j 2).map lam z) =
        Sheaf.H.map ((smallEtalePushforward p).map ((shriek j).map lam) ≫ (supportedTrace j p).app H) 2
          ((HFiniteEquiv p ((shriek j).obj W) 2).symm z) := by
    intro H lam
    rw [Sheaf.H.map_comp_apply]
    exact (congrArg (Sheaf.H.map ((supportedTrace j p).app H) 2)
      (tU_HFiniteEquiv_symm_natural p ((shriek j).map lam) 2 z)).symm
  rw [hT, hT, ← Sheaf.H.map_comp_apply]
  refine congrArg (fun φ ↦ Sheaf.H.map φ 2 ((HFiniteEquiv p ((shriek j).obj W) 2).symm z)) ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ ((supportedTrace j p).naturality ψ).symm

end WeilConjectures.CurveTrace.Nonreduced
end

end
