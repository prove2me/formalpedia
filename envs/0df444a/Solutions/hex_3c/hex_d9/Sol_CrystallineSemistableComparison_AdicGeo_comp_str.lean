-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicGeo.comp_str
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:39:05.438335+00:00
-- url     : https://prove2.me/submissions/df38a4d3-e63b-4dc2-9b8a-7d335812c718

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Theorems.hex_cb.hex_ee.Thm_CrystallineSemistableComparison_AdicGeo_proper_str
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicGeo
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.AdicGeo
theorem _root_.solution {M : Model l K} (h : M.Good) {d : ℕ} (hc : M.Conn d) {r : ℕ} {Y : Fin r → Scheme.{0}}
    (j : ∀ s, Y s ⟶ GlobalTheory.Et.geom (PadicAlgCl l) M.q) (hj : IsSum j) (s : Fin r) :
    IsProper (j s ≫ str M) ∧ SmoothOfRelativeDimension d (j s ≫ str M) := by
  obtain ⟨ho, hcov, hd⟩ := hj
  have := ho s
  have := proper_str h
  constructor
  · have hcl : IsClosed (Set.range (j s)) := by
      have : Set.range (j s) = (⋃ t ∈ ({s}ᶜ : Set (Fin r)), Set.range (j t))ᶜ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        constructor
        · intro hx t hts hxt
          exact Set.disjoint_left.1 (hd s t (Ne.symm hts)) hx hxt
        · intro hx
          obtain ⟨t, ht⟩ := hcov x
          by_cases hts : t = s
          · exact hts ▸ ht
          · exact absurd ht (hx t hts)
      rw [this, isClosed_compl_iff]
      exact isOpen_biUnion fun t _ => (ho t).base_open.isOpen_range
    have : IsClosedImmersion (j s) := .of_isPreimmersion _ hcl
    infer_instance
  · have h1 : SmoothOfRelativeDimension d M.q := hc.2
    have := smoothOfRelativeDimension_isStableUnderBaseChange d
    have h2 : SmoothOfRelativeDimension d (str M) :=
      MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension d) _ _ h1
    have h3 := smoothOfRelativeDimension_comp (n := 0) (m := d) (j s) (str M)
    rwa [zero_add] at h3
end CrystallineSemistableComparison.AdicGeo
