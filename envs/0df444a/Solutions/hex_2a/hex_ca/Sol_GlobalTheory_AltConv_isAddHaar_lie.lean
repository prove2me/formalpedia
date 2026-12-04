-- Prove2me | solution 1 for GlobalTheory.AltConv.isAddHaar_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:57:27.510249+00:00
-- url     : https://prove2.me/submissions/b52fc443-ca09-4408-9ea6-655e28e35eff

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq
import Theorems.hex_00.hex_82.Thm_GlobalTheory_AltConv_isAddHaar_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.AltConv
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.AltConv
theorem _root_.solution : (volume : Measure (Lie E a)).IsAddHaarMeasure := by
  haveI := isAddHaar_row (E := E) (a := a)
  exact Measure.pi.isAddHaarMeasure (fun _ : Fin a => (volume : Measure (Fin a → Cinf E)))
end GlobalTheory.AltConv
