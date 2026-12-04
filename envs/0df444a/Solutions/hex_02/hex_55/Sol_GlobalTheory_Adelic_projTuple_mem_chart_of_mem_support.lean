-- Prove2me | solution 1 for GlobalTheory.Adelic.projTuple.mem_chart_of_mem_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:32.544953+00:00
-- url     : https://prove2.me/submissions/aa4ebb9d-449c-4ab4-88d3-33b1ddb2d165

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Theorems.hex_6f.hex_c8.Thm_GlobalTheory_Adelic_projTuple_comb_one_zero
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull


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
theorem _root_.solution (y : lineBC.Y) (hy : y ∈ (lineBC.cut fun _ : Fin 1 => ![1, 0]).support) :
    (projSys ℚ 1).bcFst ℚ y ∈ chart ℚ 1 1 := by
  have h := (mem_support_cutIdeal _ _ y).1 hy 0
  rw [comb_one_zero] at h
  replace h : (projSys ℚ 1).bcFst ℚ y ∉ chart ℚ 1 0 := fun hc =>
    h ((nonzeroLocus_secPull (coord ℚ 1 0) _).ge ((nonzeroLocus_coord ℚ 1 0).ge hc))
  obtain ⟨i, hi⟩ := exists_mem_chart ℚ 1 ((projSys ℚ 1).bcFst ℚ y)
  fin_cases i
  · exact (h hi).elim
  · exact hi
end GlobalTheory.Adelic.projTuple
