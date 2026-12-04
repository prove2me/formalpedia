-- Prove2me | solution 1 for GlobalTheory.SpaceMove.vac_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:27:51.592309+00:00
-- url     : https://prove2.me/submissions/340abb06-e95d-48af-9895-a4194b1c98ef

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomTripleTransportSameRanksConstants
import Theorems.hex_7d.hex_ff.Thm_GlobalTheory_SpaceMove_theta_eq
import Theorems.hex_cf.hex_07.Thm_GlobalTheory_Per_FJDat_theta_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SpaceMove
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Matrix
open scoped TensorProduct
variable {D : D7}
variable {n m : ℕ}
namespace GlobalTheory.SpaceMove
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS sT LS LT f) :
    IsVacO ψ θ S T sS sT LS LT f ↔ VacM ψ θ S.gram T.gram sS sT LS LT f := by
  unfold IsVacO VacM
  rw [theta_eq]
  rfl
end GlobalTheory.SpaceMove
