-- Prove2me | solution 1 for GlobalTheory.KFinLinkPort.kFiniteVectors_irreducibleUnitary_unitaryGroupPQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:26.812499+00:00
-- url     : https://prove2.me/submissions/5c2a2c63-4557-4c02-ab08-409b9dfb7e3c

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_52.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteVectorsIrreducibleUnitaryUnitaryGroupPQ
import Theorems.hex_a3.hex_c5.Thm_GlobalTheory_KFinLinkPort_isAdmissible_of
import Theorems.hex_13.hex_b4.Thm_GlobalTheory_KFinLinkPort_isLieStable_of
import Theorems.hex_fe.hex_1e.Thm_GlobalTheory_KFinLinkPort_lieIrr_of
import Theorems.hex_40.hex_66.Thm_GlobalTheory_HcPort_kFiniteVectors_analytic_indefiniteUnitary
import Theorems.hex_9c.hex_af.Thm_GlobalTheory_T_dense_kFinite_vectors_unitaryGroupRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.KFinLinkPort
namespace GlobalTheory.KFinLinkPort
theorem _root_.solution : GlobalTheory.Published.KFiniteVectorsUnitary := by
  intro n ε H _ _ _ _ σ hσ hirr
  exact ⟨GlobalTheory.KFinLinkPort.isAdmissible_of hσ hirr,
    GlobalTheory.HcPort.kFiniteVectors_analytic_indefiniteUnitary n ε H σ hσ hirr,
    GlobalTheory.T.dense_kFinite_vectors_unitaryGroupRep n ε H σ hσ,
    GlobalTheory.KFinLinkPort.isLieStable_of hσ hirr,
    fun S hS hL => GlobalTheory.KFinLinkPort.lieIrr_of hσ hirr S hS hL⟩
end GlobalTheory.KFinLinkPort
