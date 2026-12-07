-- Prove2me | solution 1 for GlobalTheory.NRows.Model.bc_iff_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:28.179544+00:00
-- url     : https://prove2.me/submissions/06566ada-4e7e-450e-9662-9be52fd42047

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Theorems.hex_ec.hex_f9.Thm_GlobalTheory_NRows_Model_definite_of_tied
import Theorems.hex_d0.hex_97.Thm_GlobalTheory_NRows_Model_baseChangeConditions_of_tied
import Theorems.hex_ac.hex_a4.Thm_Formalism_L2_Col_nV_pos
import Theorems.hex_9f.hex_92.Thm_Formalism_MainNotions_N_hypCM_of
import Theorems.hex_df.hex_c0.Thm_Formalism_MainNotions_N_nV_pos
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
namespace GlobalTheory.NRows.Model
theorem _root_.solution {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} (T : Tied hL D) :
    SphericalInertData.Conclusion1 D ↔ ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ π : D.nbc.AU j, SphericalInertData.SphInert D.nd D.naut D.nbc j π →
      ∃ Pa, SphericalInertData.IsBC D.nd D.naut D.nbc j π Pa :=
  ⟨fun h j h1 h2 => h (baseChangeConditions_of_tied T).1 (hypCM_of D (baseChangeConditions_of_tied T)) j h1 h2 (nV_pos D) (definite_of_tied T j h1 h2),
    fun h _ _ j h1 h2 _ _ => h j h1 h2⟩
end GlobalTheory.NRows.Model
