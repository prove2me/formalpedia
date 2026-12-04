-- Prove2me | solution 1 for P2M_GlobalTheory_SplitLift_proj__s_4573995aec43
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:14.380325+00:00
-- url     : https://prove2.me/submissions/9f9bd571-ac0f-4030-baaf-aca8b5122a5e

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_f7.hex_c0.Thm_GlobalTheory_SplitLift_proj_tmul
import Theorems.hex_f1.hex_72.Thm_GlobalTheory_InertUmax_sgl_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitLift
theorem _root_.solution (s : SplitPlace L) (a : s.v.adicCompletion L⁺) : s.proj (ιs s a) = a := by
  rw [ιs, proj_tmul, map_one, one_mul, sgl_same]
end GlobalTheory.SplitLift
