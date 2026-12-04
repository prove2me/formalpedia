-- Prove2me | solution 1 for GlobalTheory.LinPair.Model.not_coinvQuot_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:59:31.499489+00:00
-- url     : https://prove2.me/submissions/a92388f0-ecd9-43f5-aed1-f0a31c81d7fc

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_2d.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConclusionRankZero_719714706465a47c
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.Published.HoweDualityFiniteModel
open scoped Matrix
open GlobalTheory GlobalTheory.LinPair GlobalTheory.LinPair.Model
namespace GlobalTheory.LinPair.Model
theorem _root_.solution {G G' H Y' : Type} [Group G] [Group G'] [Group H] [TopologicalSpace Y']
    (om : G × H →* Module.End ℂ (Empty → ℂ)) (om' : G' × H →* Module.End ℂ (Y' → ℂ)) (hle : locAug om' ≤ SB Y') :
    ¬ IsCoinvQuot om om' := by
  rintro ⟨h0, -, p, hp, -⟩
  refine h0 (le_antisymm hle fun φ hφ => ?_)
  obtain ⟨z, -, hz⟩ : (locAug om').mkQ φ ∈ (SB Empty).map p := hp ▸ ⟨φ, hφ, rfl⟩
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact (Submodule.Quotient.mk_eq_zero _).1 hz.symm
end GlobalTheory.LinPair.Model
