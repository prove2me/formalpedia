-- Prove2me | solution 1 for LateralTheory.E.CorePf.Core_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:09:20.7297+00:00
-- url     : https://prove2.me/submissions/9d10c97f-67e1-460c-8b6f-3729d7acc74a

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_7c.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_CorePf
import Theorems.hex_56.hex_5a.Thm_LateralTheory_E_CorePf_inf_nonempty
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut LateralTheory.E.ChowGraphCut
open LateralTheory LateralTheory.E LateralTheory.E.CorePf
namespace LateralTheory.E.CorePf
theorem _root_.solution (hI : ImageClosed) : Core := by
  intro S X₁ p₁ _ hX n U Pj qj W e P q π hUn hUc hsep he hc hπ hUP
  have hne : Nonempty X₁ := inferInstance
  obtain ⟨x₀⟩ := hne
  obtain ⟨j₀, -⟩ := hUc x₀
  let V : X₁.Opens := Finset.univ.inf U
  have hV : ∀ j, V ≤ U j := fun j => Finset.inf_le (Finset.mem_univ j)
  have hVne : (V : Set X₁).Nonempty := inf_nonempty U hUn _ ⟨j₀, Finset.mem_univ _⟩
  obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := hUP (V.ι ≫ p₁) (fun j => X₁.homOfLE (hV j) ≫ e j ≫ (W j).ι) (by
    intro j
    simp only [Category.assoc, hc j, Scheme.homOfLE_ι_assoc])
  let γ : V.toScheme ⟶ pullback p₁ q := pullback.lift V.ι g hg1.symm
  have hγ1 : γ ≫ pullback.fst p₁ q = V.ι := pullback.lift_fst _ _ _
  have hγ2 : ∀ j, γ ≫ pullback.snd p₁ q ≫ π j = X₁.homOfLE (hV j) ≫ e j ≫ (W j).ι := by
    intro j; rw [pullback.lift_snd_assoc, hg2 j]
  refine ⟨γ.image, γ.imageι, V, γ.toImage, inferInstance,
    hI p₁ n U Pj qj W e P q π hUc hsep he hc hπ V hV γ hγ1 hγ2, hVne, ?_⟩
  rw [Scheme.Hom.toImage_imageι_assoc, hγ1]
end LateralTheory.E.CorePf
