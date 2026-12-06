-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G3.ClsNormP.phi_mul_transpose_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:25:29.649935+00:00
-- url     : https://prove2.me/submissions/9cbb6c45-fe0f-4ea5-9b42-1ec18d380d35

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_9a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDetUnitAndTwist
import Definitions.hex_9e.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsNorm
import Theorems.hex_ce.hex_ed.Thm_GlobalTheory_GramTwistNorm_phi_mul_transpose
import Theorems.hex_bb.hex_8e.Thm_UpperTheory_Reformulated_B_Yzd2_phi_mul_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.ClsNormP
namespace PositivityTheory.Rg.BcB.G3.ClsNormP
theorem _root_.solution {k : Type} [CommRing k] (n : ℕ) : GlobalTheory.Tw.Phi n k * (GlobalTheory.Tw.Phi n k)ᵀ = 1 :=
  GlobalTheory.GramTwistNorm.phi_mul_transpose n
end PositivityTheory.Rg.BcB.G3.ClsNormP
