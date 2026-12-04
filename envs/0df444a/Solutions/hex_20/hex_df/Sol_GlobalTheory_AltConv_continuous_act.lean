-- Prove2me | solution 1 for GlobalTheory.AltConv.continuous_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:25:41.156876+00:00
-- url     : https://prove2.me/submissions/2b32aaf7-c7c4-4982-8f44-5365c86fc591

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq
import Theorems.hex_2b.hex_7b.Thm_GlobalTheory_AltConv_continuous_of_lie
import Theorems.hex_e3.hex_43.Thm_GlobalTheory_AltConv_continuous_toL
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add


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
theorem _root_.solution : Continuous (act (E := E) (a := a)) :=
  continuous_toL.comp ((continuous_const.add (continuous_of_lie.comp continuous_fst)).matrix_mul
    (continuous_of_lie.comp continuous_snd))
end GlobalTheory.AltConv
