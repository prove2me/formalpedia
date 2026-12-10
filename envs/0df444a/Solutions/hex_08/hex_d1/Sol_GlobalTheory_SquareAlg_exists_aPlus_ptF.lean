-- Prove2me | solution 1 for GlobalTheory.SquareAlg.exists_aPlus_ptF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T09:48:24.588008+00:00
-- url     : https://prove2.me/submissions/04b70fbb-0ba5-4184-9888-3ebd6b9684f4

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_e4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFockPureTensorMapNegFormSpaceEq
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_2c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLowestKTypeFockMapThetaVectors
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_eb.hex_d2.Thm_GlobalTheory_SquareAlg_eq_sum_unitMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_10.hex_ce.Thm_GlobalTheory_ArchRec_DerFock_eq_sum_unitMap
import Theorems.hex_6e.hex_c8.Thm_GlobalTheory_CompactFockAction_Jm_single
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_7b.hex_9d.Thm_GlobalTheory_Dec_FormF_Jm_single
import Theorems.hex_ee.hex_a0.Thm_GlobalTheory_FockAdjoint_ptF_X_mul
import Theorems.hex_48.hex_1f.Thm_GlobalTheory_FockAdjoint_ptF_theta
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_6d.hex_8c.Thm_GlobalTheory_FockSubst_aPlus_dir_smul
import Theorems.hex_4f.hex_6b.Thm_GlobalTheory_FockSubst_aPlus_dir_sum
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.SquareAlg
open GlobalTheory.MixModel GlobalTheory.FockAdjoint
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
namespace GlobalTheory.SquareAlg
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {S T : HSp D} (A : Fr S) (B : Fr T)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ)
    (Q : PolF D T.rank S.rank) :
    ∃ R, aPlus (heisO ψ S T) θ τ (cplxO (A.cart τ) (B.cart τ)) z (ptF ψ θ A B f Q) = ptF ψ θ A B f R := by
  have hg := ptF_theta hψ hθ A B hf Q
  refine ⟨∑ p : Fin T.rank × Fin S.rank, (if decide (B.ε τ p.1 = A.ε τ p.2) then (B.fr τ * z * A.onb τ) p.1 p.2 else
    starRingEnd ℂ ((B.fr τ * z * A.onb τ) p.1 p.2)) • (MvPolynomial.X (τ, p.1, p.2) * Q), ?_⟩
  conv_lhs => rw [eq_sum_unitMap A B τ z]
  rw [GlobalTheory.FockSubst.aPlus_dir_sum hψ hθ τ _ _ hg]
  conv_rhs => unfold ptF
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [GlobalTheory.FockSubst.aPlus_dir_smul hψ hθ τ _ _ hg _ _ (GlobalTheory.CompactFockAction.Jm_single A B τ p.1 p.2), map_smul]
  congr 1
  exact (ptF_X_mul hψ hθ A B hf Q (τ, p.1, p.2)).symm
end GlobalTheory.SquareAlg
