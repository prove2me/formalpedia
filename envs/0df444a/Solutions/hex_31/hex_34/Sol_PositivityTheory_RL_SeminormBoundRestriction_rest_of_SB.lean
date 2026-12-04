-- Prove2me | solution 1 for PositivityTheory.RL.SeminormBoundRestriction.rest_of_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:07.163368+00:00
-- url     : https://prove2.me/submissions/755138c6-e641-4e23-863d-ff7abef5821d

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Theorems.hex_d8.hex_ba.Thm_PositivityTheory_RL_SeminormBoundRestriction_at_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.SeminormBoundRestriction
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.RL.SeminormBoundRestriction
theorem _root_.solution (f : SInf F κ) {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) :
    Rest (evI F) f (fun x => g fun i => (x i).2) := by
  refine ⟨fun x z hz => ?_, Submodule.subset_span ⟨f, g, hg, rfl⟩⟩
  rw [at_iff] at hz
  refine congrArg g (funext fun i => ?_)
  show (x i).2 + (z i).2 = (x i).2
  rw [hz i, add_zero]
end PositivityTheory.RL.SeminormBoundRestriction
