-- Prove2me | solution 1 for GlobalTheory.FibreClosure.interNum_genericFibre_eq_interNumRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:11.23164+00:00
-- url     : https://prove2.me/submissions/ac653cbb-cdd5-4174-9356-4441453f74ea

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_9e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibrePreimmersionIntegralStatement
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_b5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreClosedSubvariety
import Theorems.hex_76.hex_07.Thm_GlobalTheory_GenSpread_lbIso_pull_pull
import Theorems.hex_84.hex_62.Thm_GlobalTheory_InterModel_interNumRed_eq_interNumOn
import Theorems.hex_61.hex_0c.Thm_GlobalTheory_T_generic_fibre_preimmersion_integral
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bf.hex_b4.Thm_GlobalTheory_interNum_congr_lbIso
import Theorems.hex_72.hex_2d.Thm_P2M_GlobalTheory_appTop_algebra_OfHom_f12e8b287be4
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
open GlobalTheory GlobalTheory.FibreClosure
namespace GlobalTheory.FibreClosure
theorem _root_.solution : ∀ (B Y : Scheme.{0}) [IsIntegral B] (f : Y ⟶ B) (G : Scheme.{0}) (j : G ⟶ Y) (s : G ⟶ Sp B.functionField), IsPullback j s f (B.fromSpecStalk (genericPoint B)) → ∀ (x : G) (Z : Scheme.{0}) (i : Z ⟶ Y) [IsClosedImmersion i] [IsIntegral Z], i (genericPoint Z) = j x → ∀ (G' : Scheme.{0}) (j' : G' ⟶ Z) (s' : G' ⟶ Sp B.functionField), IsPullback j' s' (i ≫ f) (B.fromSpecStalk (genericPoint B)) → ∀ (ι : Type) [Fintype ι] (P : ι → LB Y), (∀ a, (P a).IsLB) → (letI := algebraΓOfHom s'; interNum B.functionField (structureModule G') (fun a => ((P a).pull i).pull j')) = (letI := algebraΓOfHom s; interNumRed B.functionField (⟨closure {x}, isClosed_closure⟩ : Closeds _) (fun a => (P a).pull j)) := by
  intro B Y _ f G j s hG x Z i _ _ hx G' j' s' hG' ι _ P hP
  obtain ⟨hj, hrj, -, -⟩ := GlobalTheory.T.generic_fibre_preimmersion_integral B Y f G j s hG
  obtain ⟨-, hrj', -, hint'⟩ := GlobalTheory.T.generic_fibre_preimmersion_integral B Z (i ≫ f) G' j' s' hG'

  let u : G' ⟶ G := hG.lift (j' ≫ i) s' (by rw [Category.assoc]; exact hG'.w)
  have hu₁ : u ≫ j = j' ≫ i := hG.lift_fst _ _ _
  have hu₂ : u ≫ s = s' := hG.lift_snd _ _ _
  have hsq : IsPullback j' u i j := IsPullback.of_bot (by rw [hu₂]; exact hG') hu₁.symm hG
  have : IsClosedImmersion u := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq ‹_›

  have hη : (i ≫ f) (genericPoint Z) = genericPoint B := by
    have : j x ∈ Set.range j := ⟨x, rfl⟩
    rw [hrj] at this
    rw [Scheme.Hom.comp_apply, hx]
    exact this
  have hne : Nonempty G' := by
    have : genericPoint Z ∈ (i ≫ f) ⁻¹' {genericPoint B} := hη
    rw [← hrj'] at this
    obtain ⟨y, -⟩ := this
    exact ⟨y⟩
  obtain ⟨_, hgen⟩ := hint' hne
  have hux : u (genericPoint G') = x := by
    apply (Scheme.Hom.isEmbedding j).injective
    rw [← Scheme.Hom.comp_apply, hu₁, Scheme.Hom.comp_apply, hgen, hx]
  have hrange : Set.range u = closure {x} := by
    apply subset_antisymm
    · rintro _ ⟨y, rfl⟩
      have hy : y ∈ closure {genericPoint G'} := by
        rw [(genericPoint_spec G').def]; trivial
      have := image_closure_subset_closure_image (f := u) u.continuous ⟨y, hy, rfl⟩
      rwa [Set.image_singleton, hux] at this
    · exact (Scheme.Hom.isClosedEmbedding u).isClosed_range.closure_subset_iff.2
        (Set.singleton_subset_iff.2 ⟨_, hux⟩)
  letI := algebraΓOfHom s'
  letI := algebraΓOfHom s
  rw [GlobalTheory.InterModel.interNumRed_eq_interNumOn _ u _ hrange,
    interNumOn_eq_interNum_pull (appTop_algebraΓOfHom u s hu₂) (fun a => pull_isLB (hP a) j)]
  refine interNum_congr_lbIso _ _ (fun a => pull_isLB (pull_isLB (hP a) i) j')
    (fun a => pull_isLB (pull_isLB (hP a) j) u) fun a => ?_
  exact LBIso.trans (pull_isLB (pull_isLB (hP a) i) j') (pull_isLB (hP a) (u ≫ j))
    (pull_isLB (pull_isLB (hP a) j) u)
    (GlobalTheory.GenSpread.lbIso_pull_pull (hP a) j' hu₁).symm
    (GlobalTheory.GenSpread.lbIso_pull_pull (hP a) u rfl)
end GlobalTheory.FibreClosure
