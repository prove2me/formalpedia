-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AmbEx.nonempty_isoK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:45:54.120751+00:00
-- url     : https://prove2.me/submissions/e8d99528-378a-4631-bc59-d21ba9f52653

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_a6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKGStatement
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexLinearExtensionOfTraceIsometryStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMemStatement
import Definitions.hex_b3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrimeStatement
import Definitions.hex_6b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualLatticeStandardAtRationalPrimeStatement
import Definitions.hex_0f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeOverSplitNotMemConjStatement
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapSingleSpanAlgebraMapNumberFieldStatement
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteExtensionCapitulationComplexStatement
import Definitions.hex_c5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLatticeStatement
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_Mem_Col2_HostK_card_tau
import Theorems.hex_c4.hex_6a.Thm_GlobalTheory_Mem_Col2_HostK_trace_conj
import Theorems.hex_a3.hex_f1.Thm_GlobalTheory_Mem_Col2_HostK_trace_pos
import Theorems.hex_36.hex_b9.Thm_GlobalTheory_QuadSubfield_conj_conj
import Theorems.hex_34.hex_cc.Thm_GlobalTheory_QuadSubfield_trace_conj
import Theorems.hex_a6.hex_42.Thm_GlobalTheory_QuadSubfield_trace_pos
import Theorems.hex_67.hex_01.Thm_GlobalTheory_T_nonempty_isoKG_of_trace_positive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory.Mem.Col2.AmbEx
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.Col2.AmbEx
theorem _root_.solution : Nonempty (Th.IsoK H (Tau R)) :=
  GlobalTheory.T.nonempty_isoKG_of_trace_positive H.K H.E (H.conj : H.E →+* H.E) (HostK.conjK H) (Tau R) (HostK.card_tau H) (fun _ => rfl)
    (UnusedSlot33.HK.conj_conj H) (HostK.trace_conj H) (HostK.trace_pos H)
end GlobalTheory.Mem.Col2.AmbEx
