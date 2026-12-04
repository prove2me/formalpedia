-- Prove2me | solution 1 for P2M_GlobalTheory_LogU___surjective_98885c816ddb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:01:52.23959+00:00
-- url     : https://prove2.me/submissions/73d263c3-d5b0-4bce-a8d4-3eb38b243e6f

import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisLogOneAdd
import Theorems.hex_85.hex_44.Thm_GlobalTheory_LogU_frobenius_surjective_modP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LogU
variable {l : ℕ} [Fact l.Prime]
theorem solution : Function.Surjective (Per.θ l) := by
  exact surjective_fontaineTheta frobenius_surjective_modP
