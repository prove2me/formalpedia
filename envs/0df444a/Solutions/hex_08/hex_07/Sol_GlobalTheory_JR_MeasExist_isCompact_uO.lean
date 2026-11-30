-- Prove2me | solution 1 for GlobalTheory.JR.MeasExist.isCompact_uO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:44.18904+00:00
-- url     : https://prove2.me/submissions/c7bffa65-0c4e-44cb-a6b7-25507036f67e

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Theorems.hex_d1.hex_1f.Thm_GlobalTheory_JR_MeasExist_isCompact_intMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.MeasExist
namespace GlobalTheory.JR.MeasExist
theorem _root_.solution (r : ℕ) (k : Type) [NontriviallyNormedField k] [LocallyCompactSpace k] [StarRing k]
    [ContinuousStar k] : IsCompact (uO r k) :=
  (isClosed_unitary (R := Matrix (Fin r) (Fin r) k)).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_intMatrix r k)
end GlobalTheory.JR.MeasExist
