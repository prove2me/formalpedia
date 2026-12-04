-- Prove2me | solution 1 for GlobalTheory.SchurExt.AdBridge.Yof_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:04:59.704226+00:00
-- url     : https://prove2.me/submissions/75a2f6a8-e0d9-4ec1-851d-0e7d29c53141

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogIdealSupportFinite
import Theorems.hex_aa.hex_c0.Thm_GlobalTheory_SchurExt_AdBridge_Cof_map
import Theorems.hex_a5.hex_6d.Thm_GlobalTheory_SchurExt_AdBridge_Dof_map
import Theorems.hex_09.hex_7f.Thm_GlobalTheory_SchurExt_AdBridge_inv_map_of_isUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.AdBridge
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m r : ℕ}
namespace GlobalTheory.SchurExt.AdBridge
theorem _root_.solution (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) (h : IsUnit (Dof M).det) :
    Yof (M.map f) = (Yof M).map f := by
  rw [Yof, Yof, Matrix.map_mul, Dof_map, Cof_map, inv_map_of_isUnit f _ h]
end GlobalTheory.SchurExt.AdBridge
