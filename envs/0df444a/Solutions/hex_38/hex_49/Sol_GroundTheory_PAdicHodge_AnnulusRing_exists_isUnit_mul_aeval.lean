-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AnnulusRing.exists_isUnit_mul_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:24.666695+00:00
-- url     : https://prove2.me/submissions/0bd66e74-22b2-497c-b089-0f6619fd1310

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Definitions.hex_ec.hex_d1.Def_GroundTheory_PAdicHodge_RobbaPreparation
import Definitions.hex_af.hex_44.Def_GroundTheory_PAdicHodge_RobbaAnnulusBezout
import Theorems.hex_1f.hex_ca.Thm_GroundTheory_PAdicHodge_AnnulusRing_eq_zpow_mul_aeval
import Theorems.hex_dd.hex_96.Thm_GroundTheory_PAdicHodge_AnnulusRing_isUnit_of_lowIndex_eq_highIndex
import Theorems.hex_a3.hex_ce.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_of_le_of_le
import Theorems.hex_f9.hex_ad.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_convergesAt
import Theorems.hex_56.hex_d6.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_of_support
import Theorems.hex_3e.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_dominant_zero_of_gaussNorm_sub_one_lt
import Theorems.hex_5d.hex_5a.Thm_GroundTheory_PAdicHodge_Laurent_weierstrass_preparation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Polynomial
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.AnnulusRing
variable {I : Set ℝ} [Fact (∃ ρ ∈ I, 0 < ρ)]
variable {α β : ℝ} [Fact (∃ ρ ∈ Set.Icc α β, 0 < ρ)]
namespace GroundTheory.PAdicHodge.AnnulusRing
theorem _root_.solution (hα : 0 < α) (f : AnnulusRing K (Set.Icc α β)) (hf : f ≠ 0) :
    ∃ u : AnnulusRing K (Set.Icc α β), ∃ p : K[X], IsUnit u ∧ f = u * aeval T p := by
  obtain ⟨ρ₀, hρ₀, -⟩ := (Fact.out : ∃ ρ ∈ Set.Icc α β, 0 < ρ)
  have hαβ : α ≤ β := hρ₀.1.trans hρ₀.2
  have hβ : 0 < β := hα.trans_le hαβ
  have hf0 : f.coeff ≠ 0 := fun e => hf (AnnulusRing.ext e)
  obtain ⟨P, u, hPs, hu1, hu2, hb1, hb2, hfe⟩ := weierstrass_preparation hα hαβ
    (f.convergesAt ⟨le_rfl, hαβ⟩ hα) (f.convergesAt ⟨hαβ, le_rfl⟩ hβ) hf0
  let Pe : AnnulusRing K (Set.Icc α β) := ⟨P, fun ρ _ _ => convergesAt_of_support hPs ρ⟩
  let Ue : AnnulusRing K (Set.Icc α β) := ⟨u, fun ρ hρ _ => hu1.of_le_of_le hu2 hα hρ.1 hρ.2⟩
  have hfPU : f = Pe * Ue := AnnulusRing.ext hfe
  obtain ⟨hUne, hUl, -⟩ := dominant_zero_of_gaussNorm_sub_one_lt hα hu1 hb1
  obtain ⟨-, -, hUh⟩ := dominant_zero_of_gaussNorm_sub_one_lt hβ hu2 hb2
  have hU : IsUnit Ue := isUnit_of_lowIndex_eq_highIndex hα Ue
    (fun e => hUne (congrArg AnnulusRing.coeff e)) (hUl.trans hUh.symm)
  obtain ⟨p, hp⟩ := eq_zpow_mul_aeval Pe hPs
  refine ⟨((unitT ^ lowIndex f.coeff α : (AnnulusRing K (Set.Icc α β))ˣ) :
    AnnulusRing K (Set.Icc α β)) * Ue, p, (Units.isUnit _).mul hU, ?_⟩
  conv_lhs => rw [hfPU, hp]
  ring
end GroundTheory.PAdicHodge.AnnulusRing
