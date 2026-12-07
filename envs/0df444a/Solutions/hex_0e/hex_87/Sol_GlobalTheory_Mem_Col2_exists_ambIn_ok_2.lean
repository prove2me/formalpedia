-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.exists_ambIn_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:16.931119+00:00
-- url     : https://prove2.me/submissions/bb9bdd17-36dd-4261-b3a8-3c09022e84da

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
import Theorems.hex_2a.hex_82.Thm_GlobalTheory_Mem_Col2_AmbEx_nonempty_isoK
import Theorems.hex_9f.hex_a5.Thm_GlobalTheory_Mem_Col2_AmbEx_exists_dgen
import Theorems.hex_ed.hex_a3.Thm_GlobalTheory_Mem_Col2_AmbEx_nonempty_kapIn
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e8.hex_70.Thm_GlobalTheory_Mem_Col2_HostK_embT_K
import Theorems.hex_5f.hex_67.Thm_GlobalTheory_Mem_Col2_HostK_emb_conj
import Theorems.hex_08.hex_d7.Thm_GlobalTheory_Mem_Col2_HostK_sum_embT
import Theorems.hex_ee.hex_e3.Thm_GlobalTheory_QuadSubfield_emb_conj
import Theorems.hex_e9.hex_73.Thm_GlobalTheory_T_exists_periodPair_lattice_eq_lamOf
import Theorems.hex_bf.hex_e8.Thm_P2M_GlobalTheory_T_exists_complexLinear_extension_of_traceIsometry__8c36fc7c18a4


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
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {R : Ranks} (H : Host R) : ∃ J : AmbIn H, J.Ok := by
  obtain ⟨δ, L, ω₀, hδ, hL, ht⟩ := GlobalTheory.T.exists_periodPair_lattice_eq_lamOf R H
  obtain ⟨γ₀⟩ := AmbEx.nonempty_isoK H
  obtain ⟨gC, hgC⟩ := GlobalTheory.T.exists_complexLinear_extension_of_traceIsometry' H.K H.E H.conj (Tau R) H.φ₀ (embT H) (HostK.emb_conj H _) (fun _ => HostK.emb_conj H _)
    (HostK.embT_K H) (HostK.sum_embT H) γ₀
  obtain ⟨kc⟩ := AmbEx.nonempty_kapIn H γ₀
  obtain ⟨cD, hc⟩ := AmbEx.exists_dgen H
  exact ⟨⟨δ, ⟨L, hL, ω₀, ht, γ₀, gC, hgC, kc⟩, cD⟩, hδ, hc⟩
end GlobalTheory.Mem.Col2
