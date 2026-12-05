-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.exists_baseCompactification_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:38.730282+00:00
-- url     : https://prove2.me/submissions/1772cb56-201f-4f72-b992-031458104168

import Mathlib
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
import Theorems.hex_25.hex_3d.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_chart_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.exists_baseCompactification_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial FiniteFields.Betti FiniteFields.Betti.ProjCharts

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Additivity

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Compactifying the base of an elementary fibration -/
theorem _root_.solution {K : Type} [Field K] {B : Type} [CommRing B] (d : ℕ)
    (q : Spec (.of B) ⟶ Spec (.of K)) [SmoothOfRelativeDimension d q] :
    ∃ (Sb Zs : Scheme.{0}) (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) (_ : IsClosedImmersion iS)
      (_ : IsProper gS) (_ : LocallyProjective K gS)
      (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) (_ : IsIso eS),
      SmoothOfRelativeDimension d (jCompl iS ≫ gS) ∧ eS ≫ jCompl iS ≫ gS = q := by
  set σ : K →+* B := (Spec.preimage q).hom with hσdef
  have hq : Spec.map (CommRingCat.ofHom σ) = q := by
    rw [hσdef, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hft : σ.FiniteType := by
    have : Smooth q := SmoothOfRelativeDimension.smooth d q
    have : LocallyOfFiniteType q := inferInstance
    rw [← hq, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
    exact this
  obtain ⟨m, ψ, hψ, hψσ⟩ := exists_chart_surjective σ hft

  let cB : Spec (.of B) ⟶ Spec (.of (Chart K m 0)) := Spec.map (CommRingCat.ofHom ψ)
  have : IsClosedImmersion cB := IsClosedImmersion.spec_of_surjective _ hψ
  let ι : Spec (.of B) ⟶ PN K m := cB ≫ chartι K m 0
  have : QuasiCompact ι := inferInstance
  have : IsImmersion ι := inferInstance

  let Z : TopologicalSpace.Closeds ι.image :=
    ⟨(Set.range ι.toImage)ᶜ, ι.toImage.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let iS := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  have hrange : Set.range ι.toImage = Set.range (jCompl iS) := by
    rw [jCompl, Scheme.Opens.range_ι]
    change Set.range ι.toImage = (Set.range iS)ᶜ
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [Z]
  let eS := (IsOpenImmersion.isoOfRangeEq ι.toImage (jCompl iS) hrange).hom

  let c : ι.image ⟶ pullback (ProjSpace.π K m) (𝟙 (Spec (.of K))) :=
    ι.imageι ≫ inv (pullback.fst (ProjSpace.π K m) (𝟙 (Spec (.of K))))
  have hc : c ≫ pullback.snd (ProjSpace.π K m) (𝟙 (Spec (.of K))) =
      ι.imageι ≫ ProjSpace.π K m := by
    simp only [c, Category.assoc]
    congr 1
    rw [IsIso.inv_comp_eq, pullback.condition, Category.comp_id]
  let gS := c ≫ pullback.snd (ProjSpace.π K m) (𝟙 (Spec (.of K)))
  have hfin : eS ≫ jCompl iS ≫ gS = q := by
    rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
    change ι.toImage ≫ c ≫ pullback.snd _ _ = q
    rw [hc, Scheme.Hom.toImage_imageι_assoc]
    change cB ≫ chartι K m 0 ≫ ProjSpace.π K m = q
    rw [← PN.toSpec_eq_π]
    change cB ≫ chartι K m 0 ≫ projectiveSpaceOver.toSpec K m = q
    rw [chartι_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψσ, hq]
  refine ⟨ι.image, _, gS, iS, inferInstance, inferInstance,
    WeilConjectures.TraceFormula.ModEll.PNHc.locallyProjective_of_closed K
      (𝟙 (Spec (.of K))) m c, eS, inferInstance, ?_, hfin⟩
  have hjg : jCompl iS ≫ gS = inv eS ≫ q := by rw [← hfin, IsIso.inv_hom_id_assoc]
  rw [hjg]
  have : SmoothOfRelativeDimension (0 + d) (inv eS ≫ q) := inferInstance
  rwa [Nat.zero_add] at this

end WeilConjectures.PoincareDuality.FundSucc
end

end
