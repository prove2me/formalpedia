-- Prove2me | solution 1 for GlobalTheory.AdmClasses.finite_quot_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:30:21.880458+00:00
-- url     : https://prove2.me/submissions/eeb24a08-45d3-4752-a352-64d27bf5f5b0

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Theorems.hex_1a.hex_27.Thm_GlobalTheory_AdmClasses_lower_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.AdmClasses
theorem _root_.solution {lam p : O} (hl : Irreducible lam) (hp : ¬ IsUnit p) (a : ℕ)
    [Finite (O ⧸ Ideal.span {p ^ a})] : Finite (O ⧸ Ideal.span {lam ^ a}) := by
  have hdvd : lam ∣ p := by
    have hm : p ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal p).mpr hp
    rwa [(IsDiscreteValuationRing.irreducible_iff_uniformizer lam).mp hl, Ideal.mem_span_singleton] at hm
  have hs : Function.Surjective (lower (pow_dvd_pow_of_dvd hdvd a)) := by
    intro q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk _ y, lower_mk _ y⟩
  exact Finite.of_surjective _ hs
end GlobalTheory.AdmClasses
