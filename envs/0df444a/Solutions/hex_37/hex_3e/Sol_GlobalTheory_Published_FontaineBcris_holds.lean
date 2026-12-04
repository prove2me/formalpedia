-- Prove2me | solution 1 for GlobalTheory.Published.FontaineBcris_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:29:34.177932+00:00
-- url     : https://prove2.me/submissions/a2d0ffd8-4eb2-4b56-add7-74840030bbce

import Mathlib
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_80.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisFrobeniusFixedFilZeroEqQp
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_83.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInjStatement
import Definitions.hex_13.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjectiveStatement
import Definitions.hex_07.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBcrisHolds
import Theorems.hex_a5.hex_fc.Thm_GlobalTheory_Published_FontaineBcris_fund_holds
import Theorems.hex_e7.hex_9c.Thm_GlobalTheory_MemLoc_FundOnto_fundOnto
import Theorems.hex_eb.hex_dd.Thm_GlobalTheory_Published_FontaineBcris_fundOnto
import Theorems.hex_b0.hex_a1.Thm_GlobalTheory_Published_FontaineBcris_of_rest
import Theorems.hex_bc.hex_db.Thm_GlobalTheory_T_algClosure_tensor_bcris_to_bdR_injective
import Theorems.hex_60.hex_ce.Thm_GlobalTheory_T_bcris_regular_of_tensorInj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution : FontaineBcris :=
  FontaineBcris.of_rest fun l _ C =>
    ⟨GlobalTheory.T.algClosure_tensor_bcris_to_bdR_injective l C, FontaineBcris.fund_holds l C, GlobalTheory.MemLoc.FundOnto.fundOnto l C,
      GlobalTheory.T.bcris_regular_of_tensorInj l C (GlobalTheory.T.algClosure_tensor_bcris_to_bdR_injective l C)⟩
end GlobalTheory.Published
