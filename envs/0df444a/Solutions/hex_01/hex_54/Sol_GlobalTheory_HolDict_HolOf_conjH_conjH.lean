-- Prove2me | solution 1 for GlobalTheory.HolDict.HolOf.conjH_conjH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:08:02.356147+00:00
-- url     : https://prove2.me/submissions/aaeef472-0d07-44e9-b3dc-3cf23e057389

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_a4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagOfUpTOfPreserves
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeOfSmoothBorelKilled
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.HolOf
open TorusLaw
variable {n : ℕ}
namespace GlobalTheory.HolDict.HolOf
theorem _root_.solution {H : Mt n} (hH : H.IsHermitian) (hu : IsUnit H.det) (Z : Mt n) : conjH H (conjH H Z) = Z := by
  unfold conjH
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    hH.eq, Matrix.mul_neg, Matrix.neg_mul, neg_neg, nonsing_inv_mul_cancel_left _ _ hu, nonsing_inv_mul_cancel_right _ _ hu]
end GlobalTheory.HolDict.HolOf
