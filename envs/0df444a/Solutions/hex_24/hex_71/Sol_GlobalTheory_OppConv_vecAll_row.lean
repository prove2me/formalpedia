-- Prove2me | solution 1 for GlobalTheory.OppConv.vecAll_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:45:31.735517+00:00
-- url     : https://prove2.me/submissions/99cbe450-5fe9-46ed-90a1-0db88e3ca6ad

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePath
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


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
noncomputable section
open GlobalTheory GlobalTheory.OppConv
open GlobalTheory.FlipRun GlobalTheory.RowClaim
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} {G : GridData L sc} {X Y : Node}
namespace GlobalTheory.OppConv
theorem _root_.solution {W : G.Weil} (ρ : RealMatch W) (e : AE D) (j : ℕ) : ∀ (n : ℕ) (φ f : ∀ i : Fin n, Sch G (.right i j)),
    VecAll ρ e (rowPath T j n) (rowFam j n φ) (rowFam j n f) ↔ ∀ i : Fin n, IsLocVec W (.chi i j) e (ρ.vX i j) (φ i) (f i)
  | 0, _, _ => ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | n + 1, φ, f => by
      show VecAll ρ e (rowPath T j n) (rowFam j n fun i => φ i.castSucc) (rowFam j n fun i => f i.castSucc) ∧
        IsLocVec W (.chi n j) e (ρ.vX n j) (φ (Fin.last n)) (f (Fin.last n)) ↔ _
      rw [solution ρ e j n, Fin.forall_fin_succ']
      rfl
end GlobalTheory.OppConv
