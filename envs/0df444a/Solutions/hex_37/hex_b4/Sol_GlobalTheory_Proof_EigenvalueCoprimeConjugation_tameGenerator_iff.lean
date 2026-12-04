-- Prove2me | solution 1 for GlobalTheory.Proof.EigenvalueCoprimeConjugation.tameGenerator_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:48:50.974844+00:00
-- url     : https://prove2.me/submissions/fb0cfa0a-0f19-46c6-a1af-103d5dcabf40

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Theorems.hex_64.hex_11.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_first_iff
import Theorems.hex_b0.hex_c1.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_hypotheses_iff
import Theorems.hex_a4.hex_dc.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_conclusions_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EigenvalueCoprimeConjugation
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual Formalism.CyclotomicNorms ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.WeilDeligne GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
variable (D : D7)
namespace GlobalTheory.Proof.EigenvalueCoprimeConjugation
theorem _root_.solution : GlobalTheory.RowCopy.JointOccurrenceCondition D ↔ TameGeneratorAtTypePrime D := by
  rw [first_iff]
  constructor
  · intro h σ i k hG v
    obtain ⟨hc, ht, hl, ho, hg⟩ := (hypotheses_iff D σ i k v).2 hG
    exact (conclusions_iff D v hg hl).1 (h σ k v hc ht i hl ho hg)
  · intro h σ k v hc ht i hl ho hg
    exact (conclusions_iff D v hg hl).2 (h σ i k ((hypotheses_iff D σ i k v).1 ⟨hc, ht, hl, ho, hg⟩) v)
end GlobalTheory.Proof.EigenvalueCoprimeConjugation
