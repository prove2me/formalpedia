-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.not_ri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:11.674232+00:00
-- url     : https://prove2.me/submissions/97b041d0-8a24-4be9-a0bd-bed8e50d3976

import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Definitions.hex_a2.hex_88.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_SlopeTestRemainingChoices
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
import Theorems.hex_fb.hex_49.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_ri_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]
  {n d d₁ : ℕ} (e : Fin d₁ ⊕ Bool ≃ Fin d) {W : Type} [AddCommGroup W] [Module ℂ W]
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution {m : ℕ} {Y : Matrix (Fin n) (Fin m) k} (h : ¬ RI Y) : ∃ c : Fin n → k, c ≠ 0 ∧ c ᵥ* Y = 0 := by
  by_contra h'
  push Not at h'
  have : Function.Injective Y.vecMul := fun a b hab => by
    by_contra hne
    exact h' (a - b) (sub_ne_zero.2 hne) (by rw [sub_vecMul]; exact sub_eq_zero.2 hab)
  exact h (ri_iff.2 (by rw [(vecMul_injective_iff.1 this).rank_matrix, Fintype.card_fin]))
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
