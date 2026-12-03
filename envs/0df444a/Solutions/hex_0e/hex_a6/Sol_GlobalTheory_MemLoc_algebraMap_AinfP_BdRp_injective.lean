-- Prove2me | solution 1 for GlobalTheory.MemLoc.algebraMap_AinfP_BdRp_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:54.12678+00:00
-- url     : https://prove2.me/submissions/18adb546-844b-4ed8-87bb-7daf203290e1

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_46.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadic
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_e6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfForallXiPowDvd
import Definitions.hex_c3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapAinfInvPrimeBdRPlusInjective
import Theorems.hex_21.hex_fe.Thm_GlobalTheory_MemLoc_exists_isEps_for_inj
import Theorems.hex_b2.hex_18.Thm_GlobalTheory_MemLoc_eq_zero_of_mem_span_pow_away
import Theorems.hex_ba.hex_58.Thm_EvaluationAlgebra_Bridge_ev_alg
import Theorems.hex_d3.hex_90.Thm_GlobalTheory_MemLoc_XiHaus_xi_sat
import Theorems.hex_32.hex_c1.Thm_GlobalTheory_MemLoc_eq_zero_of_forall_xi_pow_dvd
import Theorems.hex_03.hex_36.Thm_GlobalTheory_RingIface_ev_alg
import Theorems.hex_4b.hex_fd.Thm_GlobalTheory_T_kerThetaLocalized_eq_span_fontaineXiElement
import Theorems.hex_bb.hex_8c.Thm_Reformulated_AutPerF_Ainf_eq_zero_of_forall_xi_pow_dvd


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
open GlobalTheory GlobalTheory.MemLoc
namespace GlobalTheory.MemLoc
theorem _root_.solution (l : ℕ) [Fact l.Prime] :
    Function.Injective (algebraMap (Per.AinfP l) (Per.BdRp l)) := by
  obtain ⟨e, he⟩ := exists_isEps_for_inj l
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine eq_zero_of_mem_span_pow_away (l : Per.Ainf l) (xi e)
    (fun n a h => XiHaus.xi_sat he n a h) (GlobalTheory.MemLoc.eq_zero_of_forall_xi_pow_dvd l e he) x fun n => ?_
  rw [← GlobalTheory.T.kerThetaLocalized_eq_span_fontaineXiElement l e he, ← Ideal.Quotient.eq_zero_iff_mem]
  have h1 : Per.ev l n (algebraMap (Per.AinfP l) (Per.BdRp l) x) = Ideal.Quotient.mk _ x :=
    GlobalTheory.RingIface.ev_alg l n x
  rw [← h1, hx, map_zero]
end GlobalTheory.MemLoc
