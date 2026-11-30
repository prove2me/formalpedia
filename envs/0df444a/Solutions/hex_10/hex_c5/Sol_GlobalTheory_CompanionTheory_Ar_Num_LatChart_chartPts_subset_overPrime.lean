-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.chartPts_subset_overPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:32:49.589342+00:00
-- url     : https://prove2.me/submissions/f32d2ccc-8c25-4cba-a5c5-f12db42714a8

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_05.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatChart_exists_inv_of_notMem
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul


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
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hpm : (p : A) ∈ m) {κ : Type} {x : κ → Ω} {c : κ} :
    chartPts ξ O x c ⊆ overPrime ξ p := by
  intro q hq p' hp' hne hfib
  refine hfib ?_
  have hcop : IsCoprime (p : ℤ) (p' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hp').2 hne.symm)
  have hnot : (p' : A) ∉ m := by
    intro hp'm
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (u : A) * (p : A) + (v : A) * (p' : A) = 1 := by
      have := congrArg (Int.cast : ℤ → A) huv
      push_cast at this
      exact this
    exact (Ideal.ne_top_iff_one m).1 Ideal.IsPrime.ne_top'
      (h1 ▸ add_mem (m.mul_mem_left _ hpm) (m.mul_mem_left _ hp'm))
  obtain ⟨o, ho⟩ := exists_inv_of_notMem m (O := O) (Ω := Ω) hnot
  rw [map_natCast] at ho
  have h0 : (p' : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one ho
  refine ⟨h0, natCast_mem _ _, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ho]
  exact hq.2 o
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
