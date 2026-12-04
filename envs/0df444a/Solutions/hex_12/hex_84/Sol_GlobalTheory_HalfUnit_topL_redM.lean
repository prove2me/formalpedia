-- Prove2me | solution 1 for GlobalTheory.HalfUnit.topL_redM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:05:17.31475+00:00
-- url     : https://prove2.me/submissions/38f97892-fed7-47b0-bab4-24b8e52a56cd

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_46.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseAtSplitPlacesOfUnitsStatement
import Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIdempotentMulOfUnitTopBlockReductions
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_HalfUnit_redM_apply
import Theorems.hex_b7.hex_97.Thm_GlobalTheory_HalfUnit_redE_zero
import Theorems.hex_19.hex_37.Thm_GlobalTheory_HalfUnit_topL_pos
import Theorems.hex_21.hex_91.Thm_GlobalTheory_HalfUnit_topL_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfUnit
variable {D : D7}
local notation "SI" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace GlobalTheory.HalfUnit
theorem _root_.solution (PP : Formalism.L2.DIV.Pl D.host.E) {m n : ℕ} (A : Matrix (Fin m) (Fin n) (EAf D)) :
    topL n (redM PP A) = redM PP (topL n A) := by
  ext i j
  by_cases h : i.val < m ∧ j.val < n
  · rw [topL_pos _ h, redM_apply, redM_apply, topL_pos _ h]
  · rw [topL_neg _ h, redM_apply, topL_neg _ h, redE_zero]
end GlobalTheory.HalfUnit
