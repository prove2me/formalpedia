-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_pot_ins_75d4fd6d3f71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:08:10.22852+00:00
-- url     : https://prove2.me/submissions/46c02fd4-5f67-4c72-a201-2316c491d84d

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_2a.hex_96.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_ins_blockNonzero_2116a1505f8b
import Theorems.hex_4c.hex_38.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_contDiff_ins_d02ab35b9d4a
import Theorems.hex_e8.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isOpen_blockNonzero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.SegreSheetFormComparison
theorem _root_.solution {e : ℕ} (L : Fin e → HermLine ι) (j : Fin e) (hL : IsSmoothHerm (L j)) :
    ContDiff ℝ 2 (fun t => pot L j (ins jj t)) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have hh : ContDiffAt ℝ 2 (L j).h (ins jj t) :=
    (hL.contDiffAt (ReciprocityTheory.ChartRestriction.G.Geo.isOpen_blockNonzero.mem_nhds (ins_blockNonzero jj t))).of_le
      (WithTop.coe_le_coe.2 le_top)
  exact (hh.comp t ((contDiff_ins jj).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).log
    ((L j).pos _ (ins_blockNonzero jj t)).ne'
end GroundTheory.Heights₂.Heights.SegreSheetFormComparison
