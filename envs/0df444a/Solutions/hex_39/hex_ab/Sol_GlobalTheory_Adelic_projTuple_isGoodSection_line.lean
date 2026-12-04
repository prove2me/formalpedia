-- Prove2me | solution 1 for GlobalTheory.Adelic.projTuple.isGoodSection_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:20.506088+00:00
-- url     : https://prove2.me/submissions/6cfc9099-0ad4-491e-9af9-a77a92ff10ea

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Theorems.hex_23.hex_65.Thm_GlobalTheory_Adelic_LinSys_ncard_subPts_of_isIso
import Theorems.hex_02.hex_55.Thm_GlobalTheory_Adelic_projTuple_mem_chart_of_mem_support
import Theorems.hex_1a.hex_30.Thm_GlobalTheory_Adelic_projTuple_isIso_cut_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
open GlobalTheory.Adelic.projTuple
namespace GlobalTheory.Adelic.projTuple
theorem _root_.solution : (projTuple 1).IsGoodSection ℚ (fun _ => ![1, 0]) ∧
    ((projTuple 1).geomPts ℚ ((projTuple 1).linSection ℚ fun _ => ![1, 0])).ncard = 1 := by
  have := isIso_cut_line
  refine ⟨⟨⟨?_, ?_⟩, fun y hy => ?_⟩, lineBC.ncard_subPts_of_isIso _ _⟩
  · exact inferInstanceAs (IsFinite ((lineBC.cut fun _ : Fin 1 => ![1, 0]).subschemeι ≫ lineBC.str))
  · exact inferInstanceAs (Etale ((lineBC.cut fun _ : Fin 1 => ![1, 0]).subschemeι ≫ lineBC.str))
  · exact (Opens.compl_compl (chart ℚ 1 1)).ge (mem_chart_of_mem_support y hy)
end GlobalTheory.Adelic.projTuple
