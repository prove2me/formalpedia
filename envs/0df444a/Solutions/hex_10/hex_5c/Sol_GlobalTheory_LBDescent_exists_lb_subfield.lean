-- Prove2me | solution 1 for GlobalTheory.LBDescent.exists_lb_subfield
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:26.5967+00:00
-- url     : https://prove2.me/submissions/d669aecd-a40c-4c22-b593-93c5a34b7df1

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleDescentToSubfield
import Theorems.hex_67.hex_6f.Thm_GlobalTheory_LBDescent_exists_fg_lb
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.LBDescent
namespace GlobalTheory.LBDescent
theorem _root_.solution : ∀ (K : Type) [Field K] (K₀ : Subfield K) (X₀ X : Scheme.{0}) (p₀ : X₀ ⟶ Sp K₀)
    (p : X ⟶ Sp K) (φ : X ⟶ X₀) [QuasiCompact p₀] [QuasiSeparated p₀] (L : LB X), L.IsLB →
    IsPullback φ p p₀ (spMap K₀.subtype) → ∃ s : Finset K, ∀ (K₁ : Subfield K) (h : K₀ ≤ K₁),
      (s : Set K) ⊆ K₁ → ∀ (X₁ : Scheme.{0}) (p₁ : X₁ ⟶ Sp K₁) (φ₁ : X₁ ⟶ X₀) (ψ : X ⟶ X₁),
      IsPullback φ₁ p₁ p₀ (spMap (Subfield.inclusion h)) → ψ ≫ φ₁ = φ → ψ ≫ p₁ = p ≫ spMap K₁.subtype →
      ∃ L₁ : LB X₁, L₁.IsLB ∧ LBIso L (L₁.pull ψ) := by
  intro K _ K₀ X₀ X p₀ p φ _ _ L hL hX
  obtain ⟨R, M, ρ, ⟨s, hs⟩, hM, h₁, h₂, hI⟩ := exists_fg_lb (k := K₀) (C := K) p₀ p φ hX L hL
  refine ⟨s, fun K₁ h hsK X₁ p₁ φ₁ ψ hX₁ e₁ e₂ => ?_⟩
  have hR : ∀ x ∈ R, x ∈ K₁ := by
    intro x hx
    rw [← hs] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hsK hx
    | algebraMap r => exact h r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let ι : R →+* K₁ := R.val.toRingHom.codRestrict K₁ fun x => hR x x.2
  let r : X₁ ⟶ pullback p₀ (spMap (algebraMap K₀ R)) := pullback.lift φ₁ (p₁ ≫ spMap ι) (by
    rw [hX₁.w, Category.assoc, spMap_comp_ring]
    rfl)
  have hr : ψ ≫ r = ρ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, e₁, h₁]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, e₂, h₂, Category.assoc, spMap_comp_ring]
      rfl
  exact ⟨M.pull r, pull_isLB hM r, LBIso.chartPull (chartPullId L)
    (chartPullLinComb M r (fun _ : PUnit => ψ) (fun _ => ρ) (fun _ => 1) (𝟙 X)
      (fun _ => hr.trans (Category.id_comp _).symm)) hI⟩
end GlobalTheory.LBDescent
