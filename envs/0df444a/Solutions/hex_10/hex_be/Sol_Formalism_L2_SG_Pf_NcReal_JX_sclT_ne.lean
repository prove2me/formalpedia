-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.sclT_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:47:34.760824+00:00
-- url     : https://prove2.me/submissions/04e0b0d1-8f68-419b-a4c3-b7d49d80388a

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} {r k : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution {T : ℝ} (hT : 0 < T) (j : Fin (k + 1)) : sclT T j ≠ 0 := by
  unfold sclT
  split_ifs
  · exact one_ne_zero
  · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hT).ne'
end Formalism.L2.SG.Pf.NcReal.JX
