-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.chart_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:46:05.822273+00:00
-- url     : https://prove2.me/submissions/34aeec96-c718-4330-ba5e-32ac478884fd

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_70.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_point_of_prime
import Theorems.hex_05.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_inv_of_notMem
import Theorems.hex_c2.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_chartRing_int_le
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_b5.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_mem_regAt_of_mem
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul
import Theorems.hex_b9.hex_70.Thm_GlobalTheory_T_chart_ring_localization_membership
import Theorems.hex_30.hex_83.Thm_GlobalTheory_T_prime_chart_existsUnique_point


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {A : Type} [CommRing A] [Algebra A Ω] (m : Ideal A) [m.IsPrime]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O]
  [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω]
include m
namespace GlobalTheory.CompanionTheory.Ar.Num.LatChart
theorem _root_.solution (hT : CoordTie ℤ ξ (segreVec y)) (hC : HasConstants ℤ A y) {c : ∀ k, J k}
    (hc : segreVec y c ≠ 0) (P : Ideal (chartRing O (segreVec y) c).toSubring) (hP : P.IsPrime) :
    ∃ q ∈ chartPts ξ O (segreVec y) c, ∀ s : (chartRing O (segreVec y) c).toSubring,
      s ∉ P ↔ unitAt ξ q (s : Ω) := by
  obtain ⟨q, hqc, hAu, hiff⟩ := exists_point_of_prime (W := {q : Cpt ξ | InChart ξ (segreVec y) c q})
    (Algebra.adjoin ℤ (Set.range fun j => segreVec y j / segreVec y c))
    (chartRing O (segreVec y) c).toSubring {a | ∃ s : A, s ∉ m ∧ a = algebraMap A Ω s}
    (fun z hz => chartRing_int_le m hC hc hz)
    (fun q hq z hz => ChartTie.mem_regAt_of_mem hT hz hq)
    (by
      rintro _ ⟨s, -, rfl⟩
      exact hC c hc s)
    (by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨o, ho⟩ := exists_inv_of_notMem m (O := O) (Ω := Ω) hs
      exact ⟨_, Subalgebra.algebraMap_mem _ o, ho⟩)
    (fun t ht => by
      obtain ⟨b, hb, hz⟩ := (GlobalTheory.T.chart_ring_localization_membership K J Ω y A hC m O c hc t).1 ht
      exact ⟨_, ⟨b, hb, rfl⟩, hz⟩)
    (fun I hI => by
      obtain ⟨q, ⟨hqc, hqu⟩, -⟩ := GlobalTheory.T.prime_chart_existsUnique_point X Ω ξ ℤ _ (segreVec y) hT c hc I hI
      exact ⟨q, hqc, hqu⟩)
    P hP
  have hO : ∀ o : O, algebraMap O Ω o ∈ regAt ξ q := by
    intro o
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj m.primeCompl o
    have h1 : algebraMap O Ω o * algebraMap A Ω s = algebraMap A Ω a := by
      rw [IsScalarTower.algebraMap_apply A O Ω s, IsScalarTower.algebraMap_apply A O Ω a, ← map_mul, h]
    have hu := hAu _ ⟨s, s.2, rfl⟩
    have h2 : algebraMap O Ω o = algebraMap A Ω a * (algebraMap A Ω s)⁻¹ := by
      rw [← h1]
      field_simp [hu.1]
    rw [h2]
    exact mul_mem (ChartTie.mem_regAt_of_mem hT (hC c hc a) hqc) hu.2.2
  exact ⟨q, ⟨hqc, hO⟩, hiff⟩
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
