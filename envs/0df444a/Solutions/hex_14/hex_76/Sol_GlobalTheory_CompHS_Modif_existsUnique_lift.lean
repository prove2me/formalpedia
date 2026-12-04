-- Prove2me | solution 1 for GlobalTheory.CompHS.Modif.existsUnique_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:56:06.529868+00:00
-- url     : https://prove2.me/submissions/4d035a4c-804b-4ee5-a900-274bc3a76851

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
open GlobalTheory.CompHS.Modif
variable {p : Y ⟶ Sp k} {U : Y.Opens} {D : ℕ}
variable (M : Modif p U D)
namespace GlobalTheory.CompHS.Modif
theorem _root_.solution {S : Scheme.{0}} (x : S ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U) : ∃! z : S ⟶ M.X, z ≫ M.σ = x := by
  have hr : Set.range x.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hx (show s ∈ (⊤ : S.Opens) from trivial)
  let x' := IsOpenImmersion.lift U.ι x hr
  have hx' : x' ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have := M.iso
  refine ⟨x' ≫ inv (M.σ ∣_ U) ≫ M.opn.ι, ?_, fun z hz => ?_⟩
  · show (x' ≫ inv (M.σ ∣_ U) ≫ M.opn.ι) ≫ M.σ = x
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hx']
  · have hz : z ≫ M.σ = x := hz
    have hr' : Set.range z.base ⊆ Set.range M.opn.ι.base := by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι]
      have h1 : x.base s ∈ U := hx (show s ∈ (⊤ : S.Opens) from trivial)
      rw [← hz] at h1
      exact h1
    let z' := IsOpenImmersion.lift M.opn.ι z hr'
    have hz' : z' ≫ M.opn.ι = z := IsOpenImmersion.lift_fac _ _ _
    have e : z' ≫ (M.σ ∣_ U) = x' := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hz', hz, hx']
    rw [← hz', ← e, Category.assoc, IsIso.hom_inv_id_assoc]
end GlobalTheory.CompHS.Modif
