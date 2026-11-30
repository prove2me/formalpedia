-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.W4.free_bTA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:48:43.662517+00:00
-- url     : https://prove2.me/submissions/29889b3b-c992-46cd-aad6-9c41c6a32189

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d1.hex_56.Thm_Formalism_FourierDecayAlt_P_Wd11_free_bT
import Theorems.hex_a1.hex_6f.Thm_Formalism_FourierDecayAlt_P_Wd7_free_bT
import Theorems.hex_60.hex_2a.Thm_Formalism_FourierDecayAlt_P_Wd8_free_bT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.W4
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.Fr4
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.W4
theorem _root_.solution (L : LevelData A r) (w : List (Letter ℂ S)) {a : S} (ha : a ∉ w.map Letter.intersection_update_fsHerm_neg_one) :
    FreeOf a (bTA L w : SlopeTestRemainingChoices S A) := fun i j => by
  unfold bTA
  apply Commute.list_prod_right
  intro x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  exact Wd8.free_bT _ w ha i j
end Formalism.FourierDecayAlt.P.TLA.W4
