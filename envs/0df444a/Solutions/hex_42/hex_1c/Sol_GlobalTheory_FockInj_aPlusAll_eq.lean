-- Prove2me | solution 1 for GlobalTheory.FockInj.aPlusAll_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:25.287638+00:00
-- url     : https://prove2.me/submissions/7b41f9af-04fd-4555-8c51-a101d94e1016

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
import Theorems.hex_37.hex_89.Thm_GlobalTheory_FockInj_unitMap_eq
import Theorems.hex_9b.hex_e2.Thm_GlobalTheory_FockInj_cplxO_uv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockInj
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {P P' : D.what₂.Tau → SPar} (M : DSModel S P) (M' : DSModel T P')
namespace GlobalTheory.FockInj
theorem _root_.solution (p : FVar D T.rank S.rank) (f : WO S T → ℂ) :
    aPlusAll (heisO ψ S T) θ (fun τ => cplxO (cart M τ) (cart M' τ)) (onb M) (onb M') p f =
      ((fockScale D p.1 : ℂ)⁻¹) • op M M' ψ θ (-Complex.I) p f := by
  rw [aPlusAll, aPlus, crea, unitMap_eq, cplxO_uv, op, comb, neg_smul, sub_eq_add_neg]
end GlobalTheory.FockInj
