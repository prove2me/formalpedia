-- Prove2me | Definitions.hex_0c.hex_37.Def_WeilConjectures_TraceFormula_AdditivityCompactLocalHeavy1
-- name    : WeilConjectures_TraceFormula_AdditivityCompactLocalHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:35:20.403881+00:00
-- url     : https://prove2.me/theorems/0c372199-8f2c-5e7d-875d-c86b2639e93d
-- title:
--   Fibre vanishing for extensions by zero along locally projective morphisms
-- statement:
--   Assume `ProjStalkHyp` (the stalk computation of higher direct images for projective morphisms, see `AdditivityStalk`). Let $K$ be a perfect field, $p:X'\to X$ locally projective over $K$, $L$ a locally closed $W\subset X$ and $G'$ a sheaf on $p^{-1}(W)$ killed by some $n>0$. Then `ShriekFibreVanish p L G'` holds: for every $q$ and every geometric point of $T$, the stalk of $R^qp_*$ of the extension by zero of $G'$ vanishes (`shriekFibreVanish_of_locallyProjective`).
--
--   The proof computes the stalk on a projective chart as the cohomology of the geometric fibre, which misses the support of the extension by zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$ are the cohomology of the geometric fibre). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_5a.hex_c8.Thm_WeilConjectures_TraceFormula_Additivity_isEmpty_pullback_of_apply
import Theorems.hex_e0.hex_e8.Thm_WeilConjectures_TraceFormula_Additivity_isZero_pullback_pushforward_shriek
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre vanishing for extensions by zero along locally projective morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

theorem shriekFibreVanish_of_locallyProjective (hP : ProjStalkHyp) (K : Type) [Field K]
    [PerfectField K] {X X' : Scheme.{0}} (p : X' ⟶ X) (hp : LocallyProjective K p)
    (L : LocClosed X) (G' : SmallEtaleAbelianSheaf (pullback L.j (bcZ L p))) {n : ℕ}
    (hn : 0 < n) (hG : n • 𝟙 G' = 0) : ShriekFibreVanish p L G' := by
  intro q t
  let s := (geomPt L.T t ≫ L.k) ≫ L.iZ
  obtain ⟨A, _, _, _, u, _, N, jP, _, ⟨y, hy⟩, hj⟩ := hp (s default)
  have hr : Set.range s ⊆ Set.range u := by
    rintro _ ⟨z, rfl⟩
    exact ⟨y, by rw [hy, Subsingleton.elim z default]⟩
  let s' := IsOpenImmersion.lift u s hr
  have hs' : s' ≫ u = s := IsOpenImmersion.lift_fac u s hr
  let E := extZeroPull' p L G'
  let pU := pullback.fst u p
  let g' := pullback.snd u p

  suffices H : IsZero ((Scheme.pointSmallEtale s').sheafFiber (A := Ab.{1}).obj
      ((higherDirectImage pU q).obj ((restr g').obj E))) by
    have e : (Scheme.pointSmallEtale (s' ≫ u)).sheafFiber (A := Ab.{1}).obj
        ((higherDirectImage p q).obj E) ≅ (Scheme.pointSmallEtale s').sheafFiber (A := Ab.{1}).obj
          ((higherDirectImage pU q).obj ((restr g').obj E)) :=
      (sheafFiberPullbackIso u s').app _ ≪≫
        ((Scheme.pointSmallEtale s').sheafFiber (A := Ab.{1})).mapIso
          (((restrIsoPullback u).app _).symm ≪≫ higherDirectImageRestrIso u p q E)
    have H' := H.of_iso e
    rwa [hs'] at H'
  have hres : n • 𝟙 ((restr g').obj E) = 0 := by
    rw [← (restr g').map_id, ← Functor.map_nsmul, extZeroPull'_nsmul p L hG, Functor.map_zero]
  obtain ⟨e⟩ := hP K A (pullback u p) pU N jP hj _ s' q ((restr g').obj E)
    (LambdaInj.isTorsionSheaf_of_nsmul_id hn hres)
  have hE : IsEmpty ↑(pullback (j' p L ≫ iZ' p L) (fibreκι pU s' ≫ g')) := by
    refine WeilConjectures.TraceFormula.Additivity.isEmpty_pullback_of_apply p L _ t fun z ↦ ?_
    rw [← Scheme.Hom.comp_apply, Category.assoc, ← pullback.condition, ← Category.assoc,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, fibreκι_apply, ← Scheme.Hom.comp_apply, hs']
    exact geomPt_comp_apply L t
  have hz : IsZero ((smallEtalePullback (fibreκι pU s')).obj ((restr g').obj E)) :=
    (WeilConjectures.TraceFormula.Additivity.isZero_pullback_pushforward_shriek _ _ _ G' hE).of_iso
      ((smallEtalePullbackComp (fibreκι pU s') g').app E ≪≫
        (smallEtalePullback (fibreκι pU s')).mapIso ((restrIsoPullback g').app E).symm).symm
  have := ext_subsingleton_of_isZero
    (freeSheaf (smallEtaleSiteTopology (fibreκ pU s')) (topEtale _)) hz q
  have : Subsingleton (ToType ((Scheme.pointSmallEtale s').sheafFiber.obj
      ((higherDirectImage pU q).obj ((restr g').obj E)))) := e.injective.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

end WeilConjectures.TraceFormula.Additivity


