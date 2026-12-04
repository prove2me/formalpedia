-- Prove2me | solution 1 for PositivityTheory.RL.SeminormBoundRestriction.exists_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:27.002861+00:00
-- url     : https://prove2.me/submissions/09530397-15f6-4b8f-9a3a-7145f9245976

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Theorems.hex_5d.hex_24.Thm_PositivityTheory_RL_SeminormBoundRestriction_exists_compact_open
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField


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
theorem _root_.solution : ∃ g ∈ SB (κ → Af F), ∃ y, g y = 1 := by
  have := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
  obtain ⟨U, hc, ho, u, hu⟩ := exists_compact_open (F := F)
  let W : Set (κ → Af F) := Set.pi Set.univ fun _ => U
  have hWc : IsCompact W := isCompact_univ_pi fun _ => hc
  have hW : IsClopen W := ⟨hWc.isClosed, isOpen_set_pi Set.finite_univ fun _ _ => ho⟩
  refine ⟨W.indicator fun _ => (1 : ℂ), ⟨?_, ?_⟩, fun _ => u, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ W
    · filter_upwards [hW.isOpen.mem_nhds hx] with y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · filter_upwards [hW.compl.isOpen.mem_nhds hx] with y hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  · exact HasCompactSupport.intro hWc fun x hx => Set.indicator_of_notMem hx _
  · exact Set.indicator_of_mem (show (fun _ => u) ∈ W from fun _ _ => hu) _
end PositivityTheory.RL.SeminormBoundRestriction
