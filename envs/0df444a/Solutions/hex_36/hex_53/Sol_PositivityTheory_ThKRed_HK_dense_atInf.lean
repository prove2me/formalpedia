-- Prove2me | solution 1 for PositivityTheory.ThKRed.HK.dense_atInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:32:49.25224+00:00
-- url     : https://prove2.me/submissions/48261a5e-9da0-4b51-bdd2-6868ce376606

import Mathlib
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_6b.hex_78.Def_Development_WeilBound_ThetaLifts_Reductions_WeightConstants_Bridge
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKRed PositivityTheory.ThKRed.HK
open NumberField IsDedekindDomain Complex Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open Formalism.L2.Host (HChar atInf atFin unif unif_spec)
open GlobalTheory.CMVal (IsHeckeL IsCMType eulerFactor)
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.ThKRed.HK
theorem _root_.solution : DenseRange fun (k : Eˣ) (w : InfinitePlace E) => atInf w k := by
  let j : (∀ w : InfinitePlace E, (w.Completion)ˣ) → ∀ w : InfinitePlace E, w.Completion := fun x w => (x w : w.Completion)
  have hj : IsInducing j := IsInducing.piMap fun w => (Units.isEmbedding_val₀ (G₀ := w.Completion)).isInducing
  have hd : Dense (Set.range (algebraMap E (InfiniteAdeleRing E))) := InfiniteAdeleRing.denseRange_algebraMap E
  have hU : IsOpen {y : ∀ w : InfinitePlace E, w.Completion | ∀ w, y w ≠ 0} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_ne_fun (continuous_apply w) continuous_const
  intro x
  rw [hj.closure_eq_preimage_closure_image, Set.mem_preimage]
  refine closure_mono ?_ (hd.open_subset_closure_inter hU fun w => (x w).ne_zero)
  rintro _ ⟨hy, k, rfl⟩
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace E) := inferInstance
  have hk : k ≠ 0 := fun h => hy w₀ (by rw [h, map_zero]; rfl)
  exact ⟨_, ⟨Units.mk0 k hk, rfl⟩, rfl⟩
end PositivityTheory.ThKRed.HK
