-- Prove2me | solution 1 for WeilConjectures.Etale.openCounitLevels_sum_epi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:05:00.648824+00:00
-- url     : https://prove2.me/submissions/72207049-fd7e-4fa3-a35f-24380dbf83e6

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openCounitLevels_sum_epi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale GrothendieckTopology
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The sum of open counits along a finite open cover is an epimorphism -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} {m : ℕ} (W : Fin m → Scheme.{0})
    (ι : ∀ i, W i ⟶ X) [∀ i, IsOpenImmersion (ι i)] (hcov : ∀ x : X, ∃ i, x ∈ Set.range (ι i)) (ν : ℕ) :
    Epi (biproduct.desc (fun i => (openCounitLevels ℓ (ι i)).app ν)) := by
  let φ := biproduct.desc (fun i => (openCounitLevels ℓ (ι i)).app ν)

  have hc : ∀ i (F : SmallEtaleAbelianSheaf X), IsIso ((restr (ι i)).map ((shriekAdj (ι i)).counit.app F)) := by
    intro i F
    have h := (shriekAdj (ι i)).right_triangle_components F
    rw [IsIso.eq_inv_of_hom_inv_id h]
    infer_instance
  have hκ : ∀ i, IsIso ((restr (ι i)).map ((openCounitLevels ℓ (ι i)).app ν)) := by
    intro i
    have := hc i
    simp only [openCounitLevels, openCounitConst, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.rightUnitor_hom_app, Functor.map_comp,
      Category.id_comp, Category.comp_id, Functor.comp_obj, Functor.id_obj]
    infer_instance

  have hcons := isConservative_pointSmallEtale_ulift (fun t : (Σ i, W i) => geomPt (W t.1) t.2 ≫ ι t.1) (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, t, rfl⟩ := hcov x
    exact ⟨⟨i, t⟩, default, by change (ι i) ((geomPt (W i) t) default) = (ι i) t; rw [geomPt_default]⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : (Σ i, W i) ↦
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt (W t.1) t.2 ≫ ι t.1)))).FullSubcategory,
      Epi (Φ.obj.sheafFiber (A := Ab.{1}).map φ) := by
    rintro ⟨_, ⟨⟨i, t⟩⟩⟩
    change Epi ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt (W i) t ≫ ι i))).sheafFiber
      (A := Ab.{1}).map φ)
    rw [epi_map_iff_of_iso (sheafFiberUliftIso _ ≪≫ sheafFiberPullbackIso (ι i) (geomPt (W i) t) ≪≫
      Functor.isoWhiskerRight (restrIsoPullback (ι i)).symm _)]
    change Epi ((sf (Scheme.pointSmallEtale (geomPt (W i) t))).map ((restr (ι i)).map φ))
    have := hκ i
    have : IsSplitEpi ((restr (ι i)).map φ) :=
      ⟨⟨inv ((restr (ι i)).map ((openCounitLevels ℓ (ι i)).app ν)) ≫
          (restr (ι i)).map (biproduct.ι (fun i => (CurveTr.Dsh ℓ (W i) ⋙ RfShriek.higher (ι i) (𝟙 X) 0).obj ν) i),
        by rw [Category.assoc, ← Functor.map_comp, biproduct.ι_desc, IsIso.inv_hom_id]⟩⟩
    infer_instance
  exact (hcons.jointlyReflectEpimorphisms Ab.{1}).epi φ

end WeilConjectures.Etale
end

end
