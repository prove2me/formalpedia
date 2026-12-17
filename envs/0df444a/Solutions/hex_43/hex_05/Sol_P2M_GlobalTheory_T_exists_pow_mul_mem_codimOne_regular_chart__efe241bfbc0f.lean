-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_pow_mul_mem_codimOne_regular_chart__efe241bfbc0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:15:00.183489+00:00
-- url     : https://prove2.me/submissions/1dbc8109-f55e-429a-a4ee-8270ee0a79fb

import Mathlib
import Definitions.hex_4a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChart
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
import Theorems.hex_52.hex_c0.Thm_GlobalTheory_Desc_exists_pow_mul_mem_codimOne_regular_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (σ : Setup) (x : Sp σ.R) (u : σ.A.left.functionField), ∃ m : ℕ, σ.c₀ σ.f ^ m * u ∈ σ.W x := by
  first | exact @GlobalTheory.Desc.exists_pow_mul_mem_codimOne_regular_chart | exact GlobalTheory.Desc.exists_pow_mul_mem_codimOne_regular_chart | (intros; apply GlobalTheory.Desc.exists_pow_mul_mem_codimOne_regular_chart <;> assumption)
end _root_.GlobalTheory.T
