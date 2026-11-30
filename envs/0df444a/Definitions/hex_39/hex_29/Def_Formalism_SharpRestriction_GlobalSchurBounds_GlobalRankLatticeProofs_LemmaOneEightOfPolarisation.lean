-- Prove2me | Definitions.hex_39.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfPolarisation
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfPolarisation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:17:50.268694+00:00
-- url     : https://prove2.me/theorems/39298639-08e7-4baa-80c8-4f80d43ab5f2
-- title:
--   Lemma One Eight Of Polarisation
-- statement:
--   Definitions and structural lemmas for Lemma One Eight Of Polarisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaOneEightOfPolarisation.lean

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal IntermediateField
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace CMIdealEquivalence
theorem map_KinE {L : Type} [Field L] [NumberField L] (ζ a b : L) :
    (KinE ζ a b).map (hostE ζ a b).val = Kd b := by
  have h := IntermediateField.adjoin_map (S := {bE ζ a b}) (f := (hostE ζ a b).val)
  rw [Set.image_singleton] at h
  exact h
def kEquiv {L : Type} [Field L] [NumberField L] (ζ a b : L) : KinE ζ a b ≃+* Kd b :=
  (((KinE ζ a b).equivMap (hostE ζ a b).val).trans
    (IntermediateField.equivOfEq (map_KinE ζ a b))).toRingEquiv
end CMIdealEquivalence
open CMIdealEquivalence
def PolPart (D : D7) : Prop :=
  ∀ cc : Ideal (𝓞 D.host.K), cc ≠ ⊥ →
    ∃ ξ : D.host.E, ξ ∈ D.host.K ∧ D.host.conj ξ = -ξ ∧ (∀ φ ∈ PhiEmb D, 0 < (φ ξ).im) ∧
      ∀ y : D.host.E,
        y ∈ ((Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) :
          FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) * D.host.AA0 ↔
        ∀ x ∈ ((Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) :
          FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) * D.host.AA0,
          Algebra.trace ℚ D.host.E (ξ * D.host.conj x * y) ∈ (algebraMap ℤ ℚ).range
end Formalism.MainNotions.UnusedSlot33
end


