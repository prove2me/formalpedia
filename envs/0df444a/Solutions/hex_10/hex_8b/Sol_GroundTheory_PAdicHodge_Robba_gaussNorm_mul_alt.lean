-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.gaussNorm_mul_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:33:39.12709+00:00
-- url     : https://prove2.me/submissions/6d6dec83-9e55-4bb0-a311-699c5e203477

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_30.hex_f3.Def_GroundTheory_PAdicHodge_RobbaLazard
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Theorems.hex_2d.hex_74.Thm_GroundTheory_PAdicHodge_Robba_tendsto_gaussNorm_norm1
import Theorems.hex_4b.hex_75.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_cmul
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f g : Robba K} (hf : f ∈ bounded K) (hg : g ∈ bounded K) :
    norm1 (f * g) = norm1 f * norm1 g := by
  by_cases hf0 : f.coeff = 0
  · have : f = 0 := Robba.ext hf0
    subst this; simp [norm1]
  by_cases hg0 : g.coeff = 0
  · have : g = 0 := Robba.ext hg0
    subst this; simp [norm1]
  obtain ⟨r, hr0, hr1, hc⟩ := exists_common f g
  have hI : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Set.Ioo r 1 := Ioo_mem_nhdsLT hr1
  have h1 := tendsto_gaussNorm_norm1 ((bounded K).mul_mem hf hg)
  have h2 := (tendsto_gaussNorm_norm1 hf).mul (tendsto_gaussNorm_norm1 hg)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hI] with ρ hρ
  exact (gaussNorm_cmul (hr0.trans hρ.1) (hc ρ hρ.1.le hρ.2).1 (hc ρ hρ.1.le hρ.2).2 hf0 hg0).symm
end GroundTheory.PAdicHodge.Robba
