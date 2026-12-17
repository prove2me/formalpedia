-- Prove2me | solution 1 for GlobalTheory.ConstLat.CramerFrame.MaxFun.pow_div_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:39.860309+00:00
-- url     : https://prove2.me/submissions/c05626c0-adde-4e02-b8b5-04b2f2f5e85c

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Definitions.hex_45.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMatricesValueMultiplicative
import Definitions.hex_53.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionEquivRegularUnitValue
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_20.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularMinorNorms
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame GlobalTheory.ConstLat.CramerFrame.MaxFun
namespace GlobalTheory.ConstLat.CramerFrame.MaxFun
theorem _root_.solution {m : ℕ} {l a b n n' : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hn' : 0 < n')
    (h1 : m * l = Real.log b) (h2 : l = Real.log a + Real.log n' - Real.log n) : a ^ m / b = (n / n') ^ m := by
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  rw [Real.log_div (by positivity) hb.ne', Real.log_pow, Real.log_pow, Real.log_div hn.ne' hn'.ne', ← h1, h2]
  ring
end GlobalTheory.ConstLat.CramerFrame.MaxFun
