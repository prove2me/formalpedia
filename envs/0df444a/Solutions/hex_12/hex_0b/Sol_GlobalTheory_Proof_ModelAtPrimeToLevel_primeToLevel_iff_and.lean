-- Prove2me | solution 1 for GlobalTheory.Proof.ModelAtPrimeToLevel.primeToLevel_iff_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:29.96021+00:00
-- url     : https://prove2.me/submissions/a6c370d5-7784-44be-a901-4ed2327fcfcf

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_22.hex_f8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationClosedSplit_PrimeToLevel_not_mem_M


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ModelAtPrimeToLevel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.UniformizationClosedSplit
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.Proof.ModelAtPrimeToLevel
theorem _root_.solution (c : Coeff l) (la : HeightOneSpectrum (𝓞 c.F)) :
    PrimeToLevel c la ↔ ((l.M : ℕ) : 𝓞 c.F) ∉ la.asIdeal ∧ ((l.A : ℕ) : 𝓞 c.F) ∉ la.asIdeal := by
  constructor
  · intro h
    refine ⟨h.not_mem_M, fun hA => h ?_⟩
    obtain ⟨k, hk⟩ : l.A ∣ l.M' := Nat.dvd_lcm_right _ _
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hA
  · rintro ⟨hM, hA⟩ h
    obtain ⟨k, hk⟩ : l.M' ∣ l.M * l.A := Nat.lcm_dvd_mul _ _
    have h2 : ((l.M : ℕ) : 𝓞 c.F) * ((l.A : ℕ) : 𝓞 c.F) ∈ la.asIdeal := by
      rw [← Nat.cast_mul, hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ h
    exact (la.isPrime.mem_or_mem h2).elim hM hA
end GlobalTheory.Proof.ModelAtPrimeToLevel
