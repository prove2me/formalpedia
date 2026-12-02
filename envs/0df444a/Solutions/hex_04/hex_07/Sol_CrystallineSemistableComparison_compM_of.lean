-- Prove2me | solution 1 for CrystallineSemistableComparison.compM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:54:17.643792+00:00
-- url     : https://prove2.me/submissions/7e1890e2-7827-4dec-991a-af122543ba66

import Mathlib
import Definitions.hex_1f.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_56.hex_28.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_ConnectedSpacePullbackOfIsIntegral
import Theorems.hex_84.hex_da.Thm_CrystallineSemistableComparison_connectedSpace_pullback_of_isIntegral
import Theorems.hex_57.hex_78.Thm_CrystallineSemistableComparison_exists_isSum_components
import Theorems.hex_88.hex_c4.Thm_CrystallineSemistableComparison_exists_smoothOfRelativeDimension
import Theorems.hex_d4.hex_2e.Thm_GlobalTheory_IsNormalScheme_isIntegral_of_connectedSpace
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
theorem _root_.solution (G : Model l K → Prop)
    (hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom (OK l K).subtype)))
    (hsub : ∀ M, G M → ∀ U : M.X.Opens, IsClosed (U : Set M.X) → G (M.sub U))
    (hN : ∀ M, G M → NoetherianSpace M.X)
    (hF : ∀ M, G M → GlobalTheory.IsNormalScheme M.X ∧ IsLocallyNoetherian M.X ∧ GeneralizingMap M.p ∧ Smooth M.q) :
    CompM G := by
  intro M hM
  have := hN M hM
  obtain ⟨r, U, hU, hc⟩ := exists_isSum_components M.X
  have hcl : ∀ a, IsClosed (U a : Set M.X) := by
    intro a
    have hrange := hU.2.1

    have : (U a : Set M.X)ᶜ = ⋃ b ∈ {b | b ≠ a}, (U b : Set M.X) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hx
        obtain ⟨b, hb⟩ := hU.2.1 x
        rw [Scheme.Opens.range_ι] at hb
        exact ⟨b, fun h ↦ hx (h ▸ hb), hb⟩
      · rintro ⟨b, hba, hb⟩ hx
        have := hU.2.2 b a hba
        rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι] at this
        exact Set.disjoint_left.mp this hb hx
    rw [← isOpen_compl_iff, this]
    exact isOpen_biUnion fun b _ ↦ (U b).isOpen
  have hG : ∀ a, G (M.sub (U a)) := fun a ↦ hsub M hM (U a) (hcl a)
  have hconn : ∀ a, ∃ d, (M.sub (U a)).Conn d := by
    intro a
    obtain ⟨hnorm, hnoeth, hgen, hsm⟩ := hF _ (hG a)
    have : ConnectedSpace (M.sub (U a)).X := hc a
    have : IsIntegral (M.sub (U a)).X := GlobalTheory.IsNormalScheme.isIntegral_of_connectedSpace _
    have : ConnectedSpace (M.sub (U a)).gen :=
      connectedSpace_pullback_of_isIntegral (M.sub (U a)).p _ hgen
    obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension (M.sub (U a)).q
    exact ⟨d, inferInstance, hd⟩
  choose d hd using hconn
  exact ⟨r, fun a ↦ M.sub (U a), d, fun a ↦ (U a).ι, fun a ↦ rfl, hU, fun a ↦ ⟨hG a, hd a⟩⟩
end CrystallineSemistableComparison
