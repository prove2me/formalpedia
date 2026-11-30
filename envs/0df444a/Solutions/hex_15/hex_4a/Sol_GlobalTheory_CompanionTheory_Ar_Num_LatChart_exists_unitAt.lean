-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatChart.exists_unitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:32:05.416527+00:00
-- url     : https://prove2.me/submissions/db6be27f-1e81-4e08-a2d9-bcc18025e4c2

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Definitions.hex_52.hex_27.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ChartRingLocalizationMembershipStatement
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOne
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul
import Theorems.hex_a1.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_regAt_isLocalRing_isFractionRing_stalk
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatChart
open GlobalTheory.CompanionTheory.Ar.ChartTie (unitAt_of_mul smul_mem_lat coord_mem exists_coords frame_mem)
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {R : Subring Ω} {T : Set (Cpt ξ)}
namespace GlobalTheory.CompanionTheory.Ar.Num.LatChart
theorem _root_.solution (hgen : IsCptGen ξ) (hle : ∀ q ∈ T, R ≤ regAt ξ q)
    {k : ℕ} {f g : Fin k → Ω} (hf : ∀ l, f l ∈ R)
    (hg : ∀ l, g l ∈ R) (hsum : ∑ l, g l * f l = 1) {p : Cpt ξ} (hp : p ∈ T) :
    ∃ l, unitAt ξ p (f l) := by
  obtain ⟨hloc, -, -⟩ := regAt_isLocalRing_isFractionRing_stalk X Ω ξ hgen p
  by_contra hno
  let ff : Fin k → regAt ξ p := fun l => ⟨f l, hle p hp (hf l)⟩
  let gg : Fin k → regAt ξ p := fun l => ⟨g l, hle p hp (hg l)⟩
  have h1 : ∑ l, gg l * ff l = 1 := Subtype.ext (by simpa [ff, gg] using hsum)
  have hmem : (1 : regAt ξ p) ∈ IsLocalRing.maximalIdeal (regAt ξ p) := by
    rw [← h1]
    refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_)
    obtain ⟨t, ht⟩ := hu.exists_right_inv
    have ht' : f l * (t : Ω) = 1 := congrArg Subtype.val ht
    refine hno ⟨l, left_ne_zero_of_mul_eq_one ht', (ff l).2, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right ht']
    exact t.2
  exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal _).ne_top hmem
end GlobalTheory.CompanionTheory.Ar.Num.LatChart
