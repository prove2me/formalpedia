-- Prove2me | solution 1 for Formalism.BasicNotions.RowWeightLemmas.nuRow_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:21:24.590067+00:00
-- url     : https://prove2.me/submissions/cce3f8c6-3286-432b-ab4b-60857ad6c80a

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_92.hex_65.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_head
import Theorems.hex_97.hex_e6.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_block
import Theorems.hex_4f.hex_e9.Thm_Formalism_BasicNotions_RowWeightLemmas_block_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas
namespace Formalism.BasicNotions.RowWeightLemmas
theorem _root_.solution (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) (r : ℕ) (hr : r < D.R.N i) :
    ∃ z : ℤ, DV.nuRow D u (i + 1) τ r = z := by
  by_cases hk : r < D.R.k
  · obtain ⟨a, ha⟩ := (D.hcW u τ).u_half ⟨r, hk⟩
    obtain ⟨b, hb⟩ := (D.hcW u τ).e_int ⟨i, hi⟩
    obtain ⟨c, hc⟩ := D.R.t_odd
    refine ⟨a + b - (D.R.N i + c - r), ?_⟩
    rw [nuRow_head D u i hi τ r hk, ha, hb, hc]
    push_cast
    ring
  · obtain ⟨q, s, hq, hs, rfl⟩ := block_decomp D.R i r (by omega) hr
    obtain ⟨a, ha⟩ := (D.hcW u τ).e_int ⟨q, by omega⟩
    obtain ⟨b, hb⟩ := (D.hcW u τ).e_int ⟨i, hi⟩
    refine ⟨b - a - ((i : ℤ) - q) * ((D.R.t : ℤ) + 1), ?_⟩
    rw [nuRow_block D u i hi τ q s hq hs, ha, hb]
    push_cast
    ring
end Formalism.BasicNotions.RowWeightLemmas
