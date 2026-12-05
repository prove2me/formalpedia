-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.PNHc.isPullback_toImage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:23.119788+00:00
-- url     : https://prove2.me/submissions/57739540-075f-4a8f-b6ed-fa35ab73a16a

import Mathlib
import Definitions.hex_81.hex_36.Def_WeilConjectures_TraceFormula_OpenPreimageCorestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.PNHc.isPullback_toImage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.ModEll.PNHc

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {U T Y : Scheme.{u}} (γ : U ⟶ T) [QuasiCompact γ] (r : T ⟶ Y) (D : Y.Opens)
  (t : U ⟶ D.toScheme) [IsIso t] (hγ : γ ≫ r = t ≫ D.ι)

include hγ in

/-- A graph-like morphism is cartesian over an open subscheme through its image -/
theorem _root_.solution [IsClosedImmersion (γO γ r D t hγ)] :
    IsPullback γ.toImage t (γ.imageι ≫ r) D.ι := by
  let O := r ⁻¹ᵁ D
  let i := γ.imageι
  let iO := i ∣_ O

  have hs : Set.range γ.toImage ⊆ ((i ⁻¹ᵁ O : γ.image.Opens) : Set γ.image) := by
    rintro _ ⟨x, rfl⟩
    change i (γ.toImage x) ∈ O
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
    exact range_le_preimage γ r D t hγ ⟨x, rfl⟩
  let sO : U ⟶ (i ⁻¹ᵁ O).toScheme :=
    IsOpenImmersion.lift (i ⁻¹ᵁ O).ι γ.toImage (by rw [Scheme.Opens.range_ι]; exact hs)
  have hsO : sO ≫ (i ⁻¹ᵁ O).ι = γ.toImage := IsOpenImmersion.lift_fac _ _ _
  have hfac : sO ≫ iO = γO γ r D t hγ := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hsO,
      Scheme.Hom.toImage_imageι, γO_ι]

  have hker : (γO γ r D t hγ).ker = iO.ker := by
    have h₁ : IsPullback (γO γ r D t hγ) (𝟙 U) O.ι γ := by
      apply IsOpenImmersion.isPullback
      · rw [Category.id_comp, γO_ι]
      · rw [Scheme.Opens.opensRange_ι]
        ext x
        simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe]
        refine ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ range_le_preimage γ r D t hγ ⟨x, rfl⟩⟩
    have h₂ : IsPullback iO (i ⁻¹ᵁ O).ι O.ι i := isPullback_morphismRestrict i O
    ext W : 2
    rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion γ _ _ _ h₁,
      Scheme.ker_ideal_of_isPullback_of_isOpenImmersion i _ _ _ h₂]
    simp only [i, Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
  have : IsIso sO := IsClosedImmersion.isIso_of_ker_eq _ iO sO hfac hker

  have : IsOpenImmersion γ.toImage := by rw [← hsO]; infer_instance
  refine (IsOpenImmersion.isPullback t γ.toImage D.ι (γ.imageι ≫ r) ?_ ?_).flip
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, hγ]
  · rw [Scheme.Opens.opensRange_ι]
    ext x
    change i x ∈ O ↔ x ∈ Set.range γ.toImage
    refine ⟨fun hx ↦ ?_, fun hx ↦ hs hx⟩
    refine ⟨inv sO ⟨x, hx⟩, ?_⟩
    rw [← hsO, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]
    rfl

end WeilConjectures.TraceFormula.ModEll.PNHc
end

end
