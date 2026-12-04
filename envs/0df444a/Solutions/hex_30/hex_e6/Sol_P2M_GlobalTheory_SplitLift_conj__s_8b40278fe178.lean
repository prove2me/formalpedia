-- Prove2me | solution 1 for P2M_GlobalTheory_SplitLift_conj__s_8b40278fe178
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:37:24.139215+00:00
-- url     : https://prove2.me/submissions/bb9114b7-4180-41f3-822e-11707ba19ef0

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_19.hex_8d.Thm_GlobalTheory_SplitLift_conjAL_tmul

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
theorem _root_.solution (s : SplitPlace L) (a : s.v.adicCompletion L⁺) : conjAL L (ιs s a) = ιs s a := by
  rw [ιs, conjAL_tmul, map_one]
end GlobalTheory.SplitLift
