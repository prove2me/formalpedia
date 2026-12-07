-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.kernelsOver_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:25:16.408427+00:00
-- url     : https://prove2.me/submissions/6e6f046e-8b9c-484c-a1f8-d320078875a6

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChThOkOfColIn
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Theorems.hex_88.hex_f2.Thm_GlobalTheory_Mem_Col2_KerRat_chF_ok
import Theorems.hex_a5.hex_61.Thm_GlobalTheory_Mem_Col2_KerRat_ybHyp
import Theorems.hex_bf.hex_10.Thm_GlobalTheory_Mem_Col2_KerRat_kerEquivC
import Theorems.hex_df.hex_92.Thm_GlobalTheory_Mem_Col2_KerRat_kAt_top_heq
import Theorems.hex_f4.hex_49.Thm_GlobalTheory_Mem_Col2_KerRat_readsAt
import Theorems.hex_96.hex_94.Thm_GlobalTheory_Mem_Col2_KerRat_eqTarget_true
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_Mem_Col2_KerRat_kRat_true
import Theorems.hex_81.hex_e1.Thm_GlobalTheory_Mem_Col2_KerRat_pRat_true
import Theorems.hex_ab.hex_79.Thm_GlobalTheory_Mem_Col2_KerRat_period_true
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_4a.hex_8f.Thm_Formalism_L2_Col_mtildeOk
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CharValCompare_T_mem
import Theorems.hex_ae.hex_85.Thm_GlobalTheory_GO_TwEquiv_kerEquivC
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_KerT_Hyp_g_mem
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_Mem_Col2_Idx_of_get
import Theorems.hex_45.hex_a9.Thm_GlobalTheory_Mem_Col2_KerRat_k2top_tilF
import Theorems.hex_bd.hex_74.Thm_GlobalTheory_Mem_Col2_KerRat_kAt_mat
import Theorems.hex_27.hex_64.Thm_GlobalTheory_Mem_Col2_KerRat_kernelAtPoint_penultimateStep_firstCoupledKernel
import Theorems.hex_df.hex_de.Thm_GlobalTheory_Mem_Col2_eq_tilAt_iff
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem
import Theorems.hex_10.hex_a5.Thm_GlobalTheory_TopStep_tameFr_chTh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open GlobalTheory.Mem GlobalTheory.Mem.Chr Formalism.MainNotions
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
variable (I) (l : I.Laws)
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution (h : I.Ok) (hJ : I.JetsIn) (u : B.Word) (a : I.ι)
    (hT : ChTh.Ok (Ch := I.Ch) (I.cst a) (thTrue I u a (B.R.m - 2)))
    (hA : ∀ i, i < B.R.m → I.A.LaHyp (B.R.N i) (B.R.N (i + 1)) (I.Sb a u) ∧ I.A.ESmooth (B.R.N i) (B.R.N (i + 1))) :
    KernelsOver I l h u a := by
  have hX := (base_fields_primes_ok B X).1
  have hm := h.hm
  have hL := h.idx_ok a
  have hR : ∀ i, i < B.R.m → ReadsAt B.fields.emb B.embLL (l.ch u a) (kTrue I u a) i := fun i hi =>
    readsAt h hJ u a (l.ch u a) hi (hA i hi).1 (hA i hi).2
  have hE := eqTarget_true h hT
  refine ⟨fun i hi c c' x => ?_, fun c c' x => ?_, fun c c' x q e => ?_, fun c c' x d e => ?_,
    fun i hi => kRat_true l (hR i hi) (hE i hi), pRat_true l u a, ⟨hL.last_uniq.choose⟩, fun b => ?_⟩
  · rw [← kAt_mat (Pr := B.primes X) B.wts I.Ch I.A u hL hi, Idx.of_get, Idx.of_get]
    exact hR i (by omega) c c' x
  · rw [← kernelAtPoint_penultimateStep_firstCoupledKernel (Pr := B.primes X) B.wts I.Ch I.A u hL _ c'.1, Idx.of_get]
    exact hR _ (by omega) c c' x
  · exact ⟨_, hR (B.R.m - 2 + 1) (by omega) c c' x, kAt_top_heq (Pr := B.primes X) B.wts I.A u hL c.1 c'.1 _ _ q e x⟩
  · rw [← k2top_tilF hX l.pr h.sel_ok hm hL.cst_ok (tilOk I h u a)
      (tameFr_chTh (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) I.A u _)]
    exact ⟨_, hR (B.R.m - 2 + 1) (by omega) c c' x,
      kAt_top_heq (Pr := B.primes X) B.wts I.A u hL c.1 c'.1 _ _ _ ((eq_tilAt_iff I.sel (I.tup a) _ _ d).1 e) x⟩
  · have hY := ybHyp (Pr := B.primes X) (cst := I.cst a) u hm b
    have hK := kerEquivC (Pr := B.primes X) B.wts I.A u hX l.pr h.sel_ok ⟨h.T_mem u, h.g_mem⟩ hL (h.sharp a) hT b hY
    have hF := chF_ok (Pr := B.primes X) B.wts u hX hL
    have hM := mtildeOk (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) hX I.Ps
    exact ⟨hY, hK, hF, hM, period_true l h hR hE hY hK hF hM⟩
end GlobalTheory.Mem.Col2.KerRat
