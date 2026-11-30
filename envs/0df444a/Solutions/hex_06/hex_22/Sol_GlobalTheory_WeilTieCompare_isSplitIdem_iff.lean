-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.isSplitIdem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:49.02517+00:00
-- url     : https://prove2.me/submissions/a2ec0162-ffa3-409b-9d36-3aaeb1ebe54e

import Mathlib
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution (e : AE D) : IsSplitIdem D e ↔ ∃ v, HeisenbergWeilMatrices.IsSplitIdem D v e := by
  classical
  constructor
  · rintro ⟨h1, h2, v, ε, ⟨α, rfl, hv, hv'⟩, h3⟩
    refine ⟨v, h1, h2, h3.trans ?_⟩
    have : α = singleV D.host.F v 1 := by
      refine RestrictedProduct.ext _ _ fun w => ?_
      by_cases hw : w = v
      · subst hw
        exact hv.trans (RestrictedProduct.single_eq_same _ _ _).symm
      · exact (hv' w hw).trans (RestrictedProduct.single_eq_of_ne _ _ hw).symm
    rw [this]; rfl
  · rintro ⟨v, h1, h2, h3⟩
    exact ⟨h1, h2, v, _, ⟨singleV D.host.F v 1, rfl,
      RestrictedProduct.single_eq_same (fun w : HeightOneSpectrum (𝓞 D.host.F) => w.adicCompletionIntegers D.host.F) v 1,
      fun w hw => RestrictedProduct.single_eq_of_ne
        (fun w : HeightOneSpectrum (𝓞 D.host.F) => w.adicCompletionIntegers D.host.F) 1 hw⟩, h3⟩
end GlobalTheory.WeilTieCompare
