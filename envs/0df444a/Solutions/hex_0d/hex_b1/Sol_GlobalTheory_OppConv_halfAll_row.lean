-- Prove2me | solution 1 for GlobalTheory.OppConv.halfAll_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:46:59.001456+00:00
-- url     : https://prove2.me/submissions/251f3d75-5acd-4529-9294-3fad60cbfb18

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorOfRepresentingOppositePath
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair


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
theorem _root_.solution (e : AE D) (j : ℕ) : ∀ (n : ℕ)
    (x : ∀ i : Fin n, WO (G.pS (Arrow.right (T := T) i j).pair) (G.pT (Arrow.right (T := T) i j).pair)),
    HalfAll (G := G) e (rowPath T j n) (rowFam (S := fun a => WO (G.pS a.pair) (G.pT a.pair)) j n x) ↔ ∀ i, IsHalf e (x i)
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | n + 1, x => by
      show HalfAll (G := G) e (rowPath T j n) (rowFam (S := fun a => WO (G.pS a.pair) (G.pT a.pair)) j n fun i => x i.castSucc) ∧
        IsHalf e (x (Fin.last n)) ↔ _
      rw [solution e j n, Fin.forall_fin_succ']
end GlobalTheory.OppConv
