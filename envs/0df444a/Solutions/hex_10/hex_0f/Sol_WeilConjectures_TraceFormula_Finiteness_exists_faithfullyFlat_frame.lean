-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_faithfullyFlat_frame
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:52.289227+00:00
-- url     : https://prove2.me/submissions/28d27791-a746-44be-9026-fbba5f448891

import Mathlib
import Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr
import Theorems.hex_86.hex_a6.Thm_WeilConjectures_Etale_exists_glue_ofArrows
import Theorems.hex_78.hex_6a.Thm_WeilConjectures_TraceFormula_Finiteness_IsFrame_of_cover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_faithfullyFlat_frame`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Cover

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)
  {L : SmallEtaleAbelianSheaf Z} {M₀ : Type u} [AddCommGroup M₀]

/-- A locally framed sheaf on an affine scheme has a frame on one étale cover -/
theorem _root_.solution (hL : LocFramed L M₀) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (x : M₀ →+ Γs L (obj θ S)), IsFrame x := by
  classical
  have : CompactSpace (topEtale Z).left :=
    @Homeomorph.compactSpace _ _ _ _ (inferInstanceAs (CompactSpace (PrimeSpectrum R)))
      θ.inv.homeomorph
  choose W f hf hz using hL
  have hR : frameSieve L M₀ (topEtale Z) ∈ Scheme.smallEtaleTopology Z (topEtale Z) := by
    refine (Scheme.smallEtaleTopology Z).superset_covering ?_
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff (fun z ↦ toTop (W z))).2 ?_)
    · rintro V g ⟨_, a, b, ⟨z⟩, rfl⟩
      exact ⟨frRes (f z) a, (hf z).restrict a⟩
    · refine Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.2 ⟨z, ?_⟩
      exact hz z
  obtain ⟨σ, hσ, V, g, hV, hgS, hsurj⟩ := FilteredColim.exists_affine_refinement hR
  have : Fintype σ := Fintype.ofFinite σ
  let A : σ → Type u := fun α ↦ Γa θ (V α)
  let S := ∀ α, A α
  choose t ht using hgS
  let xα : ∀ α, M₀ →+ Γs L (obj θ (A α)) := fun α ↦ frRes (t α) (toW θ (V α))
  have hglue : ∀ m, ∃ s : Γs L (obj θ S), ∀ α, L.obj.map (evalHom θ A α).op s = xα α m :=
    fun m ↦ exists_glue_ofArrows L (evalHom θ A) (iUnion_range_evalHom θ A)
      (disjoint_range_evalHom θ A) (mono_evalHom_left θ A) (fun α ↦ xα α m)
  choose x0 hx0 using hglue
  have hcov : ∀ P : (obj θ S).left, ∃ α, P ∈ Set.range (evalHom θ A α).left := fun P ↦
    Set.mem_iUnion.1 ((iUnion_range_evalHom θ A).symm ▸ Set.mem_univ P)
  let x : M₀ →+ Γs L (obj θ S) :=
    { toFun := x0
      map_zero' := eq_of_fam L (evalHom θ A) hcov fun α ↦ by rw [hx0, map_zero, map_zero]
      map_add' m m' := eq_of_fam L (evalHom θ A) hcov fun α ↦ by
        rw [hx0, map_add, map_add, hx0, hx0] }
  have hxα : ∀ α, frRes x (evalHom θ A α) = xα α := fun α ↦ by
    ext m
    exact hx0 m α
  refine ⟨S, inferInstance, inferInstance, inferInstance, ?_, x,
    IsFrame.of_cover x (evalHom θ A) hcov fun α ↦ by rw [hxα]; exact (ht α).restrict _⟩
  refine Module.FaithfullyFlat.of_comap_surjective fun p ↦ ?_
  obtain ⟨α, w, hw⟩ := hsurj (θ.inv p)
  obtain ⟨P', hP'⟩ := exists_toW_eq θ (V α) w
  refine ⟨(evalHom θ A α).left P', ?_⟩
  have e1 : (evalHom θ A α).left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (A α))) := by
    rw [left_comp_specMap]
    simp
  have e2 : (toW θ (V α)).left ≫ (V α).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (A α))) ≫ θ.inv :=
    MorphismProperty.Over.w _
  have e3 : (g α).left ≫ 𝟙 _ = (V α).hom := MorphismProperty.Over.w (g α)
  have : (Spec.map (CommRingCat.ofHom (algebraMap R S))) ((evalHom θ A α).left P') = p := by
    calc (Spec.map (CommRingCat.ofHom (algebraMap R S))) ((evalHom θ A α).left P')
        = ((evalHom θ A α).left ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) P' := rfl
      _ = ((Spec.map (CommRingCat.ofHom (algebraMap R (A α))) ≫ θ.inv) ≫ θ.hom) P' := by
          rw [e1, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
      _ = θ.hom (((toW θ (V α)).left ≫ (V α).hom) P') := by rw [e2]; rfl
      _ = θ.hom ((V α).hom w) := by rw [← hP']; rfl
      _ = θ.hom (((g α).left ≫ 𝟙 _) w) := by rw [e3]; rfl
      _ = θ.hom (θ.inv p) := by rw [← hw]; rfl
      _ = p := by
          change (θ.inv ≫ θ.hom) p = p
          rw [Iso.inv_hom_id]
          rfl
  rw [Spec.map_base] at this
  exact this

end Cover

end WeilConjectures.TraceFormula.Finiteness
end

end
