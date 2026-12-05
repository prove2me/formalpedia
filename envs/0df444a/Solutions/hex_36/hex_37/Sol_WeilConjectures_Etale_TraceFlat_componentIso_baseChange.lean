-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.componentIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:07.403776+00:00
-- url     : https://prove2.me/submissions/d0c0b394-be35-49d4-badd-6774b966cbac

import Mathlib
import Definitions.hex_3c.hex_71.Def_WeilConjectures_CurveTrace_PerfectFiniteStalkNaturality
import Definitions.hex_b5.hex_1d.Def_WeilConjectures_CurveTrace_TraceCurveBaseChangeMate
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Theorems.hex_99.hex_d9.Thm_WeilConjectures_Etale_stalkHom_bcMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.componentIso_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso unitI)
open WeilConjectures.CurveTrace.Trace.Curve.FinalMate (pullback_unit_bcMap)

namespace WeilConjectures.Etale.TraceFlat

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {i : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback i f' f v)
  {K : Type} [Field K] [IsAlgClosed K]
  (s : Spec (.of K) ⟶ Y') (t' : FibPt f' s)

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "pt" => Scheme.pointSmallEtale

set_option backward.isDefEq.respectTransparency.types false in

theorem stalkMap_baseChange (G : SmallEtaleAbelianSheaf X) :
    (sheafFiberPullbackIso v s).hom.app ((PF f).obj G) ≫
      (pt s).sheafFiber.map ((bcMap h).app G) ≫
      stalkMap f' s ((PB i).obj G) t' =
    stalkMap f (s ≫ v) G (fibPtEquiv h s t') ≫
      (sheafFiberPullbackIso i t'.val).hom.app G := by
  ext z
  exact stalkHom_bcMap h s G z t'

set_option backward.isDefEq.respectTransparency.types false in
private theorem unit_stalkMap_fibPt {A B : Scheme.{0}} (q : A ⟶ B)
    (r : Spec (.of K) ⟶ B) (t : FibPt q r) (F : SmallEtaleAbelianSheaf B) :
    (pt r).sheafFiber.map (unitI q F) ≫ stalkMap q r ((PB q).obj F) t =
      (componentIso q r F t).inv := by
  rcases t with ⟨t, ht⟩
  subst r
  exact unit_stalkMap q t F

set_option backward.isDefEq.respectTransparency.types false in

/-- Stalk components of $f_*f^{*}F$ are compatible with base change -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf Y) :
    (componentIso f (s ≫ v) F (fibPtEquiv h s t')).inv ≫
      (sheafFiberPullbackIso i t'.val).hom.app ((PB f).obj F) ≫
      (pt t'.val).sheafFiber.map ((sqPullIso f v f' i h.w.symm).hom.app F) =
    (sheafFiberPullbackIso v s).hom.app F ≫
      (componentIso f' s ((PB v).obj F) t').inv := by
  let G := (PB f).obj F
  let H := (PB v).obj F
  let P := (PF f).obj G
  let α := (sqPullIso f v f' i h.w.symm).app F
  let η : F ⟶ P := unitI f F
  let η' : H ⟶ (PF f').obj ((PB f').obj H) := unitI f' H
  let b : (PB v).obj P ⟶ (PF f').obj ((PB i).obj G) := (bcMap h).app G
  let ψ := (sheafFiberPullbackIso v s).hom
  let χ := (sheafFiberPullbackIso i t'.val).hom.app G
  let S := (pt s).sheafFiber (A := Ab.{1})
  let S₀ := (pt (s ≫ v)).sheafFiber (A := Ab.{1})
  let T := (pt t'.val).sheafFiber (A := Ab.{1})
  let m := stalkMap f (s ≫ v) G (fibPtEquiv h s t')
  let m' := stalkMap f' s ((PB i).obj G) t'
  let n := stalkMap f' s ((PB f').obj H) t'
  have hu : (PB v).map η ≫ b ≫ (PF f').map α.hom = η' := by
    rw [← Category.assoc, pullback_unit_bcMap h F, Category.assoc, ← Functor.map_comp]
    change η' ≫ (PF f').map (α.inv ≫ α.hom) = η'
    rw [α.inv_hom_id]
    exact (congrArg (fun k ↦ η' ≫ k) ((PF f').map_id ((PB f').obj H))).trans (Category.comp_id η')
  have hm : ψ.app P ≫ S.map b ≫ m' = m ≫ χ := stalkMap_baseChange h s t' G
  have hn : S.map ((PF f').map α.hom) ≫ n = m' ≫ T.map α.hom :=
    CurveTrace.finiteStalkMap_naturality f' s α.hom t'
  have hψ : S₀.map η ≫ ψ.app P = ψ.app F ≫ S.map ((PB v).map η) :=
    ψ.naturality η
  have h₀ : S₀.map η ≫ m = (componentIso f (s ≫ v) F (fibPtEquiv h s t')).inv :=
    unit_stalkMap_fibPt f (s ≫ v) (fibPtEquiv h s t') F
  have h₁ : S.map η' ≫ n = (componentIso f' s H t').inv :=
    unit_stalkMap_fibPt f' s t' H
  change _ ≫ χ ≫ T.map α.hom = ψ.app F ≫ _
  calc
    _ = S₀.map η ≫ (m ≫ χ) ≫ T.map α.hom := by
      rw [← h₀]
      exact Category.assoc _ _ _
    _ = (S₀.map η ≫ ψ.app P) ≫ S.map b ≫ m' ≫ T.map α.hom := by
      rw [← hm]
      simp only [Category.assoc]
    _ = ψ.app F ≫ S.map ((PB v).map η) ≫ S.map b ≫ (m' ≫ T.map α.hom) := by
      rw [hψ]
      simp only [Category.assoc]
    _ = _ := by
      rw [← hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
        Category.assoc ((PB v).map η) b ((PF f').map α.hom), hu, h₁]

end WeilConjectures.Etale.TraceFlat
end

end
