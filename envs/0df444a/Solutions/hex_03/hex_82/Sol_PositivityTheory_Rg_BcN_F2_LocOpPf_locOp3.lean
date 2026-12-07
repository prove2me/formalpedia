-- Prove2me | solution 1 for PositivityTheory.Rg.BcN.F2.LocOpPf.locOp3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:39:39.999553+00:00
-- url     : https://prove2.me/submissions/10cd213f-713c-41ec-a54b-efa304579c58

import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_9b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermConvolutionHecke
import Definitions.hex_e4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexEqCard
import Definitions.hex_ee.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalOperatorSums_LocOp3
import Theorems.hex_3d.hex_cc.Thm_GlobalTheory_CompanionTheory_ConvMat_constant_term_convolution
import Theorems.hex_f9.hex_cd.Thm_GlobalTheory_CompanionTheory_DiagAvg_ct_eq_diag
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_CompanionTheory_GL3BlockMatrixLocal_constant_term_locally_constant
import Theorems.hex_e6.hex_70.Thm_GlobalTheory_CompanionTheory_HeckeAct_hk_ind_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcN PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcN.F2.LocOpPf
namespace PositivityTheory.Rg.BcN.F2.LocOpPf
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] : LocOpUniformizer E := by
  intro n a b h w K' hK'o hK'le hK'n X hXK hX
  exact ⟨GlobalTheory.CompanionTheory.GL3BlockMatrixLocal.constant_term_locally_constant E n a b h w K' hK'o hK'le hK'n X hXK hX, GlobalTheory.CompanionTheory.DiagAvg.ct_eq_diag E n a b h w K' hK'o hK'le hK'n X hXK hX,
    GlobalTheory.CompanionTheory.ConvMat.constant_term_convolution E n a b h w K' hK'o hK'le hK'n X hXK hX, GlobalTheory.CompanionTheory.HeckeAct.hk_ind_apply E n a b h w K' hK'o hK'le hK'n X hXK hX⟩
end PositivityTheory.Rg.BcN.F2.LocOpPf
