-- Prove2me | solution 1 for GlobalTheory.FockInj.injective_of_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:25:46.57709+00:00
-- url     : https://prove2.me/submissions/9b07c8bf-2591-4193-98d8-15f7ae03eccc

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8f.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelation
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
import Theorems.hex_d6.hex_59.Thm_ReciprocityTheory_MultiplicativeHeights_DerivationAlgebraicIndependence_eq_C_of_pderiv_eq_zero
import Theorems.hex_92.hex_54.Thm_ReciprocityTheory_MultiplicativeHeights_DerivationAlgebraicIndependence_totalDegree_pderiv_lt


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
variable {ι X : Type} {A B : ι → (X → ℂ) → (X → ℂ)} {P : (X → ℂ) → Prop}
namespace GlobalTheory.FockInj
theorem _root_.solution {Y : Type} [AddCommGroup Y] [Module ℂ Y] (L : MvPolynomial ι ℂ →ₗ[ℂ] Y)
    (hd : ∀ Q, L Q = 0 → ∀ i, L (MvPolynomial.pderiv i Q) = 0) (hC : ∀ c : ℂ, L (MvPolynomial.C c) = 0 → c = 0) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  have h0 : ∀ Q : MvPolynomial ι ℂ, Q.totalDegree = 0 → L Q = 0 → Q = 0 := by
    intro Q h hL
    have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h
    rw [e] at hL
    rw [e, hC _ hL, map_zero]
  intro Q
  induction hn : Q.totalDegree using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    intro hL
    by_cases h : Q.totalDegree = 0
    · exact h0 Q h hL
    · refine h0 Q (ReciprocityTheory.MultiplicativeHeights.DerivationAlgebraicIndependence.eq_C_of_pderiv_eq_zero Q fun i => ?_) hL
      exact ih _ (hn ▸ ReciprocityTheory.MultiplicativeHeights.DerivationAlgebraicIndependence.totalDegree_pderiv_lt Q i (Nat.pos_of_ne_zero h)) _ rfl (hd Q hL i)
end GlobalTheory.FockInj
