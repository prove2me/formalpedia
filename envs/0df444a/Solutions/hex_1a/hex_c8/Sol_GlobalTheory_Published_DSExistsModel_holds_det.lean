-- Prove2me | solution 1 for GlobalTheory.Published.DSExistsModel.holds_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:19:19.173269+00:00
-- url     : https://prove2.me/submissions/bd04efa7-eef2-4a0a-8eae-e02cbfebbf81

import Mathlib
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Theorems.hex_3c.hex_54.Thm_GlobalTheory_Published_DSExistsModel_lamDet_hc
import Theorems.hex_8d.hex_ff.Thm_GlobalTheory_Published_DSExistsModel_isDS_detPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsModel
namespace GlobalTheory.Published.DSExistsModel
theorem _root_.solution (N : ℕ) (s : Bool) (m : ℤ) :
    Formalism.QuantumDeterminants.IsHCParam (lamDet N m) ∧
    IsDS (fun _ : Fin N => s) (lamDet N m) (detPow N m) :=
  ⟨lamDet_hc N m, isDS_detPow N s m⟩
end GlobalTheory.Published.DSExistsModel
