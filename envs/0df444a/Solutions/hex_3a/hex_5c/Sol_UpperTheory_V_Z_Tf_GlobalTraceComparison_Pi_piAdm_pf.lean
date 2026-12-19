-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.piAdm_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:20:18.039773+00:00
-- url     : https://prove2.me/submissions/eea56787-6c0a-4570-b041-92132ad035c1

import Definitions.hex_7d.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_EvalBasis
import Definitions.hex_6f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_OrthZero
import Definitions.hex_b9.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_FiniteTypes_FintypeHolds
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PPiAdm
import Theorems.hex_5a.hex_0f.Thm_GlobalTheory_AlgInfChar_exists_scalar
import Theorems.hex_f9.hex_a7.Thm_GlobalTheory_CapAdInv_cap_commute_rt_infGL
import Theorems.hex_3d.hex_61.Thm_GlobalTheory_CuspRep_CuspSub_exists_scalar
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_CuspRep_CuspidalL2GL_SpecModel_exists_scalar
import Theorems.hex_39.hex_f5.Thm_GlobalTheory_CuspRep_commute_cap_finRep
import Theorems.hex_df.hex_b8.Thm_GlobalTheory_CuspRep_commute_cap_lie
import Theorems.hex_e1.hex_3d.Thm_GlobalTheory_FinWeilForm_exists_scalar
import Theorems.hex_a8.hex_0a.Thm_GlobalTheory_FrobInj_coeff_mem
import Theorems.hex_89.hex_72.Thm_GlobalTheory_IdemModTwo_SplitAt_exists_scalar
import Theorems.hex_7c.hex_f8.Thm_GlobalTheory_LFun_HeckeScalar_exists_scalar
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_12.hex_79.Thm_GlobalTheory_NormSum_VacMove_exists_scalar
import Theorems.hex_b4.hex_0e.Thm_GlobalTheory_SatInd_exists_scalar
import Theorems.hex_ec.hex_a4.Thm_GlobalTheory_SplitCentral_exists_scalar
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_16.hex_91.Thm_GlobalTheory_ThetaScalar_exists_scalar
import Theorems.hex_e5.hex_dc.Thm_GlobalTheory_VacuumEven_exists_scalar
import Theorems.hex_d9.hex_49.Thm_GlobalTheory_WeilUniq_exists_scalar
import Theorems.hex_11.hex_7f.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_coeff_mem
import Theorems.hex_0d.hex_97.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_sig_cont
import Theorems.hex_76.hex_c1.Thm_PositivityTheory_Rg_BcB_E_E3_fintype_wl_fin
import Theorems.hex_bf.hex_bf.Thm_PositivityTheory_Rg_HF_GL_automorphicFormsFiniteGL
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.Zero.ConvolutionTheory.EB
open NumberField GlobalTheory.CuspRep PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.RgBcC.Bridge PositivityTheory.Rg.BcB.Desc
open PositivityTheory.Rg.BcB.E.E3.fintype
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
theorem _root_.solution :
    PiAdm := by
  intro E _ _ _ n _ π _ K W hK hW
  have hs : ∀ (τ : E →+* ℂ) (z : ℂ), ∃ c : ℂ, ∀ φ ∈ π.V, cap τ z φ = c • φ := fun τ z =>
    π.exists_scalar (Algebra.subset_adjoin ⟨τ, z, rfl⟩) (by
      rintro (k | k | X)
      exacts [commute_cap_finRep τ z k, GlobalTheory.CapAdInv.cap_commute_rt_infGL E n τ z _, commute_cap_lie τ z X])
  choose c hc using hs
  haveI := wl_fin W
  haveI hF := PositivityTheory.Rg.HF.GL.automorphicFormsFiniteGL E n K hK _ (sig W) (sig_cont W) c
  refine ⟨π.V ⊓ Submodule.span ℂ (GlobalTheory.Published.AutFinGL.forms K (sig W) c), inf_le_left,
    Submodule.finiteDimensional_inf_right _ _, fun ψ hψ ht => ⟨hψ, Submodule.subset_span
      ⟨(π.cusp ψ hψ).1, fun k hk => Subtype.ext (funext fun g => ht.1 k hk g),
        coeff_mem W ψ ht.2, fun τ z => hc τ z ψ hψ⟩⟩⟩
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
