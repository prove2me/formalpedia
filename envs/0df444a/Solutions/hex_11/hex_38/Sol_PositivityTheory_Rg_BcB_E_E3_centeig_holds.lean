-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E.E3.centeig_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:41:34.943808+00:00
-- url     : https://prove2.me/submissions/4efb9f9a-fafc-432e-9d57-55ced02445c4

import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_ef.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTrace
import Definitions.hex_dd.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceOperatorEigenvalueSum
import Definitions.hex_94.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralEigenExponential
import Definitions.hex_12.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_CentralEigenvalues_CenteigHolds
import Theorems.hex_cc.hex_c8.Thm_PositivityTheory_Rg_BcB_E_E3_centeig_trace_eq
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_61.hex_f7.Thm_GlobalTheory_CompanionTheory_ClozelLie_lie_oneL_eq_sum_Eop
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_CompanionTheory_Clozel_eigen_along_splitCentre
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_OneRep_Repr_sum
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC PositivityTheory.S2.Clozel
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
namespace PositivityTheory.Rg.BcB.E.E3
theorem _root_.solution : CentEig := by
  intro E _ _ _ N V m hm
  refine ⟨∑ τ : E →+* ℂ, (m τ).sum, fun φ hφ t g => ?_⟩
  refine GlobalTheory.CompanionTheory.Clozel.eigen_along_splitCentre E N φ _ ?_ t g
  rw [GlobalTheory.CompanionTheory.ClozelLie.lie_oneL_eq_sum_Eop, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun τ _ => centeig.trace_eq V τ (m τ) (hm τ) φ hφ
end PositivityTheory.Rg.BcB.E.E3
