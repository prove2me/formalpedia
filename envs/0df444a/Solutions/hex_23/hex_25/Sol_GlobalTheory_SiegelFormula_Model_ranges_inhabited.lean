-- Prove2me | solution 1 for GlobalTheory.SiegelFormula.Model.ranges_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:23:36.087073+00:00
-- url     : https://prove2.me/submissions/d2f2a417-dc18-4ec7-9e1f-9c2382545fe1

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Theorems.hex_c1.hex_bb.Thm_GlobalTheory_SiegelFormula_Model_wittIdx_pos
import Theorems.hex_cb.hex_0f.Thm_GlobalTheory_SiegelFormula_Model_wittIdx_dblSp
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
variable {D : D7}
namespace GlobalTheory.SiegelFormula.Model
theorem _root_.solution (D : D7) :
    (∃ A B : HSp D, 1 ≤ A.rank ∧ Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∧ 2 * A.rank < B.rank) ∧
    (∃ A B : HSp D, 1 ≤ A.rank ∧ Formalism.MainNotions.SchurIrreducible.wittIdx B = 0 ∧ 1 ≤ B.rank ∧ B.rank ≤ A.rank) ∧
    (∃ A B : HSp D, 1 ≤ A.rank ∧ 0 < Formalism.MainNotions.SchurIrreducible.wittIdx B ∧ A.rank + Formalism.MainNotions.SchurIrreducible.wittIdx B < B.rank ∧
      2 * A.rank < B.rank) :=
  ⟨⟨pos D 1, pos D 3, le_rfl, wittIdx_pos 3, show 2 * 1 < 3 by decide⟩, ⟨pos D 1, pos D 1, le_rfl, wittIdx_pos 1, le_rfl, le_rfl⟩,
    ⟨pos D 1, dblSp (pos D 2), le_rfl, by rw [wittIdx_dblSp]; exact show 0 < 2 by decide,
      by rw [wittIdx_dblSp]; exact show 1 + 2 < 2 + 2 by decide, show 2 * 1 < 2 + 2 by decide⟩⟩
end GlobalTheory.SiegelFormula.Model
