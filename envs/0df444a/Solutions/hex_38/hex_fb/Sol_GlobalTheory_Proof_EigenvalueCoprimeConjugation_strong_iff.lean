-- Prove2me | solution 1 for GlobalTheory.Proof.EigenvalueCoprimeConjugation.strong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:07.6763+00:00
-- url     : https://prove2.me/submissions/e0428146-1cb3-45af-a54a-2376c0c2c088

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Theorems.hex_62.hex_0d.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_normV_plGw
import Theorems.hex_d6.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameEigenvaluesTypePrimes_tameGenerator_of_strong
import Theorems.hex_43.hex_8c.Thm_GlobalTheory_TameLabels_wild_of_frob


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
theorem _root_.solution : TameAtTypePrimeStrong D ↔ TameGeneratorAtTypePrime D ∧
    ∀ (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2), Guard D σ i k → ∀ (v : D.nd.PlG k)
      (s : G D.host.E D.nd.Om), IsWildAtType D k v s → D.ntypes.rbar σ (D.nd.w i) s = 1 := by
  refine ⟨fun h => ⟨tameGenerator_of_strong D h, fun σ i k hG v => (h σ i k hG v).1⟩,
    fun ⟨h, hw⟩ σ i k hG v => ⟨hw σ i k hG v, (h σ i k hG v).1, fun φ hφ => ?_⟩⟩
  unfold IsFrobAtType at hφ
  rw [normV_plGw] at hφ
  have h3 := hw σ i k hG v _ (wild_of_frob (D.ntypes.tg_mem k v) hφ)
  rw [map_mul, map_inv, inv_mul_eq_one, map_pow] at h3
  exact h3.symm
end GlobalTheory.Proof.EigenvalueCoprimeConjugation
