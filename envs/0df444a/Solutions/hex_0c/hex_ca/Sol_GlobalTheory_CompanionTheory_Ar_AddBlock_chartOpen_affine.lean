-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.chartOpen_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:51.101235+00:00
-- url     : https://prove2.me/submissions/a4fe4019-2e64-45fd-96e0-f580eccffabd

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_d9.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_val_res
import Theorems.hex_34.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_val_injective
import Theorems.hex_92.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_val_eq
import Theorems.hex_2a.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_chartOpen_le
import Theorems.hex_3d.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_basicOpen_le_chartOpen
import Theorems.hex_d6.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_mem_chartOpen
import Theorems.hex_3e.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_span_trace
import Theorems.hex_f7.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_denom_of_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
variable {κ' : Type} (U : X.Opens) (hξ : genPt ξ ∈ U) (s : κ' → Ω) (i : κ')
variable {U hξ s i}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution [Finite κ'] (hgen : IsCptGen ξ) (hU : IsAffineOpen U)
    (hcl : ∀ q ∈ U, genPt ξ ⤳ q) (hsi : s i ≠ 0) (hs : ∀ p : Cpt ξ, ∃ j, InChart ξ s j p)
    (hW : genPt ξ ∈ chartOpen U hξ s i) : IsAffineOpen (chartOpen U hξ s i) := by
  set W := chartOpen U hξ s i with hWdef
  have hWU : W ≤ U := chartOpen_le
  have hclW : ∀ q ∈ W, genPt ξ ⤳ q := fun q hq => hcl q (hWU hq)
  have hτ : ∀ j, ∃ τ : Γ(X, W), val ξ W hW τ = s j / s i := by
    intro j
    refine exists_val_eq hgen W hW hclW _ fun p hp => ?_
    obtain ⟨-, h, -, hreg⟩ := (mem_chartOpen hgen hU hcl hsi p.1).1 hp
    exact hreg j
  choose τ hτ using hτ
  let r := X.presheaf.map (homOfLE hWU).op
  refine isAffineOpen_of_isAffineOpen_basicOpen W (r '' denoms U hξ s i) ?_ ?_
  · rw [eq_top_iff]
    have h1 : Ideal.map r.hom (Ideal.span (trace U hξ s)) = ⊤ := by
      rw [span_trace hU hcl hs, Ideal.map_top]
    rw [← h1, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, j, ha, hv⟩ := exists_denom_of_trace (i := i) hsi hf
    have e : r.hom f = r a * τ j := by
      apply val_injective hgen W hW hclW
      rw [map_mul, hτ]
      exact (val_res ξ hWU hW f).trans (hv.trans (congrArg (· * _) (val_res ξ hWU hW a).symm))
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, ha, rfl⟩)
  · rintro _ ⟨a, ha, rfl⟩
    rw [Scheme.basicOpen_res, inf_eq_right.2 (basicOpen_le_chartOpen ha)]
    exact hU.basicOpen a
end GlobalTheory.CompanionTheory.Ar.AddBlock
