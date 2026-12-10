-- Prove2me | solution 1 for GlobalTheory.T.indicator_hom_selfDual_components_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:18:27.061132+00:00
-- url     : https://prove2.me/submissions/36d744d2-fa45-4a43-b39a-d5d0f0c315ae

import Mathlib
import Definitions.hex_07.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndicatorHomSelfDualComponentsSchwartzBruhat
import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_7f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndicatorHomSelfDualComponentsSchwartzBruhatStatement
import Theorems.hex_52.hex_68.Thm_GlobalTheory_FinPl_latInd_mem_SB_of_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k) (n n' : Type) [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (S T : HSp D) (α : Frame p S n') (β : Frame p T n) (LS : Lat S) (LT : Lat T), IsSelfDualC S LS → IsSelfDualC T LT → ∀ (ΛS : Submodule 𝒪[k] (n' → k)) (ΛT : Submodule 𝒪[k] (n → k)), α.IsLat LS ΛS → β.IsLat LT ΛT → latInd ΛS ΛT ∈ SB (Matrix n n' k) := by
  first | exact @GlobalTheory.FinPl.latInd_mem_SB_of_selfDual | exact GlobalTheory.FinPl.latInd_mem_SB_of_selfDual | (intros; apply GlobalTheory.FinPl.latInd_mem_SB_of_selfDual <;> assumption)
end _root_.GlobalTheory.T
