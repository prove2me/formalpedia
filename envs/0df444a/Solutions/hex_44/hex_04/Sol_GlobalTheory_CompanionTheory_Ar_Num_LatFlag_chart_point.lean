-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.chart_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:44:45.025451+00:00
-- url     : https://prove2.me/submissions/bc1f6ba1-5b74-40e2-9e11-c76bf8eda016

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_9f.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_unitAt_mul
import Theorems.hex_96.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_chart_point_of_prime_alt
import Theorems.hex_72.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_unitAt_inv
import Theorems.hex_61.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_exists_den
import Theorems.hex_c2.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_chartRing_int_le
import Theorems.hex_95.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_unitAt_mul
import Theorems.hex_cc.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_regAt_iff_exists_chart_fraction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (κ : Type) (x : κ → Ω)
    (A : Type) [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime] (O : Type) [CommRing O] [Algebra A O]
    [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω] (hT : CoordTie ℤ ξ x) (c : κ) (hc : x c ≠ 0)
    (hA : ∀ a : A, algebraMap A Ω a ∈ chartRing ℤ x c) (P : Ideal (chartRing O x c)) (hP : P.IsPrime) :
    ∃ q : Cpt ξ, InChart ξ x c q ∧ (∀ o : O, algebraMap O Ω o ∈ regAt ξ q) ∧
      (∀ s : chartRing O x c, s ∉ P → unitAt ξ q (s : Ω)) ∧
      ∀ a ∈ regAt ξ q, ∃ s : chartRing O x c, s ∉ P ∧ (s : Ω) * a ∈ chartRing O x c := by
  classical
  obtain ⟨q, hq, hqu⟩ := chart_point_of_prime_alt X Ω ξ κ x O hT c hc P hP
  have hRreg : ∀ a ∈ chartRing ℤ x c, a ∈ regAt ξ q := fun a ha => (hT.ring c hc a).1 ha q hq
  have hAu : ∀ t : A, t ∉ m → (⟨_, chartRing_int_le Ω κ x O c (hA t)⟩ : chartRing O x c) ∉ P := by
    intro t ht hmem
    obtain ⟨v, hv⟩ := IsLocalization.map_units O (⟨t, ht⟩ : m.primeCompl)
    have hv' : (v : O) = algebraMap A O t := hv
    let i : chartRing O x c := ⟨algebraMap O Ω ((v⁻¹ : Oˣ) : O), Subalgebra.algebraMap_mem _ _⟩
    have h1 : i * (⟨_, chartRing_int_le Ω κ x O c (hA t)⟩ : chartRing O x c) = 1 := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, OneMemClass.coe_one]
      show algebraMap O Ω ((v⁻¹ : Oˣ) : O) * algebraMap A Ω t = 1
      rw [IsScalarTower.algebraMap_apply A O Ω, ← hv', ← map_mul, Units.inv_mul, map_one]
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ P.mul_mem_left i hmem))
  have hden := fun (s : chartRing O x c) => exists_den Ω κ x A m O c hA s.2
  have hreg : ∀ s : chartRing O x c, (s : Ω) ∈ regAt ξ q := by
    intro s
    obtain ⟨t, ht, hts⟩ := hden s
    have hu := (hqu _ (hA t)).1 (hAu t ht)
    have e : (s : Ω) = (algebraMap A Ω t)⁻¹ * (algebraMap A Ω t * s) := by
      rw [inv_mul_cancel_left₀ hu.1]
    rw [e]
    exact mul_mem hu.2.2 (hRreg _ hts)
  refine ⟨q, hq, fun o => hreg ⟨_, Subalgebra.algebraMap_mem _ o⟩, fun s hs => ?_, fun a ha => ?_⟩
  · obtain ⟨t, ht, hts⟩ := hden s
    have hn := hAu t ht
    have hu := (hqu _ (hA t)).1 hn
    have hnot : (⟨_, chartRing_int_le Ω κ x O c hts⟩ : chartRing O x c) ∉ P := by
      intro hmem
      have h3 : (⟨_, chartRing_int_le Ω κ x O c hts⟩ : chartRing O x c) =
          (⟨_, chartRing_int_le Ω κ x O c (hA t)⟩ : chartRing O x c) * s :=
        Subtype.ext (by rw [MulMemClass.coe_mul])
      rw [h3] at hmem
      exact (hP.mem_or_mem hmem).elim hn hs
    have hu2 : unitAt ξ q (algebraMap A Ω t * s) := (hqu _ hts).1 hnot
    have e : (s : Ω) = (algebraMap A Ω t)⁻¹ * (algebraMap A Ω t * s) := by
      rw [inv_mul_cancel_left₀ hu.1]
    rw [e]
    exact unitAt_mul (unitAt_inv hu) hu2
  · obtain ⟨s, hs, hsu, hsa⟩ := (GlobalTheory.CompanionTheory.Ar.regAt_iff_exists_chart_fraction X Ω ξ ℤ κ x hT c q hq a).1 ha
    exact ⟨⟨s, chartRing_int_le Ω κ x O c hs⟩, (hqu s hs).2 hsu, chartRing_int_le Ω κ x O c hsa⟩
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
