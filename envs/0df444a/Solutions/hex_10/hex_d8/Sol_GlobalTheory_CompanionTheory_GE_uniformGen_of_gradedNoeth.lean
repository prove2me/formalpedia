-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.uniformGen_of_gradedNoeth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:31.661995+00:00
-- url     : https://prove2.me/submissions/e92052c9-011f-4528-bb0d-93ab183ed09d

import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_62.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OperatorSequenceSumEpiStatement
import Definitions.hex_1e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSequenceCoherentStatement
import Definitions.hex_f1.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsSpanEventuallyStatement
import Definitions.hex_03.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformSpanEventuallyStatement
import Definitions.hex_23.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedVanishingSectionsSpanStatement
import Definitions.hex_23.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformGenerationOfVanishing
import Theorems.hex_63.hex_3b.Thm_GlobalTheory_CompanionTheory_GE_KerSeq_kerOp_comm
import Theorems.hex_73.hex_6c.Thm_GlobalTheory_CompanionTheory_GE_KerSeq_kerSC_shortExact
import Theorems.hex_18.hex_3e.Thm_GlobalTheory_T_kernel_operators_span_eventually
import Theorems.hex_ee.hex_f9.Thm_GlobalTheory_T_kernel_sequence_coherent
import Theorems.hex_74.hex_6a.Thm_GlobalTheory_T_operator_sequence_sum_epi
import Theorems.hex_16.hex_12.Thm_GlobalTheory_T_twisted_vanishing_sections_span
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_T_uniform_span_eventually
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution : GradedNoeth → UniformVanishing → UniformGen := by
  intro hN hV A _ _ X _ _ H hH k M T d hM
  have hln : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  have hcs : CompactSpace X := hH.compactSpace
  have hcoh := GlobalTheory.T.kernel_sequence_coherent hM
  obtain ⟨d', hd'⟩ := GlobalTheory.T.uniform_span_eventually (KerSeq.kerOp T hM.comm d) (fun e => (hcoh e).1)
    (GlobalTheory.T.kernel_operators_span_eventually hN hM)
  have hK : OpSeq k (KerSeq.kerSeq T d) (KerSeq.kerOp T hM.comm d) d' :=
    ⟨hcoh, KerSeq.kerOp_comm T hM.comm d, hd'⟩
  obtain ⟨n₀, hn₀⟩ := hV (A := A) H hH k _ _ d' hK
  refine ⟨n₀, fun n hn e he => ?_⟩
  obtain ⟨e₀, rfl⟩ := Nat.exists_eq_add_of_le he
  haveI := GlobalTheory.T.operator_sequence_sum_epi hM e₀
  exact GlobalTheory.T.twisted_vanishing_sections_span (GlobalTheory.lbZPow H n) (GlobalTheory.Twist.isLB_lbZPow hH.isLB n) (fun i => T i (d + e₀))
    (kernel.ι _) (kernel.condition _) (KerSeq.kerSC_shortExact T d e₀) (hn₀ n hn e₀ 1 one_pos)
end GlobalTheory.CompanionTheory.GE
