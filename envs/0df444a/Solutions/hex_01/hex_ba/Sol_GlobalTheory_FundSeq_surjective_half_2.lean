-- Prove2me | solution 2 for GlobalTheory.FundSeq.surjective_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:41.028028+00:00
-- url     : https://prove2.me/submissions/8d05811f-8640-47f6-8da2-7cf5eccc9fc1

import Mathlib
import Definitions.hex_15.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsCrisPOfIsCrisDR
import Definitions.hex_c2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsDataStatement
import Definitions.hex_c7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjectiveStatement
import Definitions.hex_2a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjectiveStatement
import Definitions.hex_b6.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SurjectiveHalf
import Theorems.hex_6d.hex_1a.Thm_GlobalTheory_FundSeq_ontoAt
import Theorems.hex_14.hex_85.Thm_GlobalTheory_FundSeq_surjective_half_of_onto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open GlobalTheory GlobalTheory.FundSeq
namespace GlobalTheory.FundSeq
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.LocalSituation.adm1 D :=
  surjective_half_of_onto (fun l _ => ontoAt l) D
end GlobalTheory.FundSeq
