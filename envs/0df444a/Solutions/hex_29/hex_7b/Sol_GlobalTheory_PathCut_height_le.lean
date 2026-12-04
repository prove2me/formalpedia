-- Prove2me | solution 1 for GlobalTheory.PathCut.height_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:23:02.714605+00:00
-- url     : https://prove2.me/submissions/405c586f-4216-4552-91da-4899c10ada7e

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridPathCutAtSquareSwapRoute
import Theorems.hex_d0.hex_24.Thm_GlobalTheory_PathCut_height_tgt
import Theorems.hex_9a.hex_f0.Thm_GlobalTheory_PathCut_onGrid_snoc
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.PathCut
variable {T : Type}
namespace GlobalTheory.PathCut
theorem _root_.solution {m : ℕ} {t : T} {X : Node} : ∀ {Y : Node} (p : Path T X Y), OnGrid m t p → height X ≤ height Y
  | _, .nil, _ => le_rfl
  | _, .snoc a p, h => by
    rw [onGrid_snoc] at h
    have := solution p h.1
    rw [height_tgt h.2]; omega
end GlobalTheory.PathCut
