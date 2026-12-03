-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.exists_pow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T02:25:37.986195+00:00
-- url     : https://prove2.me/submissions/200b078b-91b1-4eb4-85b6-164e849f8682

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_44.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_chart_point
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (κ : Type)
    (x : κ → Ω) (A : Type) [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime] (O : Type) [CommRing O] [Algebra A O]
    [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω] (hT : CoordTie ℤ ξ x) (c : κ) (hc : x c ≠ 0)
    (hA : ∀ a : A, algebraMap A Ω a ∈ chartRing ℤ x c) (f : Ω) (hf : f ∈ chartRing O x c) (a : Ω)
    (ha : ∀ q : Cpt ξ, InChart ξ x c q → (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) → unitAt ξ q f → a ∈ regAt ξ q) :
    ∃ n : ℕ, f ^ n * a ∈ chartRing O x c := by
  classical
  let I : Ideal (chartRing O x c) :=
    { carrier := {s | (s : Ω) * a ∈ chartRing O x c}
      add_mem' := fun {s t} hs ht => by
        show ((s + t : chartRing O x c) : Ω) * a ∈ chartRing O x c
        have := add_mem (show (s : Ω) * a ∈ chartRing O x c from hs) (show (t : Ω) * a ∈ chartRing O x c from ht)
        simpa [add_mul] using this
      zero_mem' := by
        show ((0 : chartRing O x c) : Ω) * a ∈ chartRing O x c
        simp
      smul_mem' := fun b s hs => by
        show ((b * s : chartRing O x c) : Ω) * a ∈ chartRing O x c
        have := mul_mem b.2 (show (s : Ω) * a ∈ chartRing O x c from hs)
        simpa [_root_.mul_assoc] using this }
  have hmem : (⟨f, hf⟩ : chartRing O x c) ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hIP, hP⟩
    by_contra hfP
    obtain ⟨q, hq, hO, hu, hfr⟩ := chart_point X Ω ξ κ x A m O hT c hc hA P hP
    obtain ⟨s, hs, hsa⟩ := hfr a (ha q hq hO (hu _ hfP))
    exact hs (hIP hsa)
  obtain ⟨n, hn⟩ := hmem
  have hn' : (((⟨f, hf⟩ : chartRing O x c) ^ n : chartRing O x c) : Ω) * a ∈ chartRing O x c := hn
  exact ⟨n, by simpa using hn'⟩
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
