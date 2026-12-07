-- Prove2me | Definitions.hex_78.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRational
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRational
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:14:51.411252+00:00
-- url     : https://prove2.me/theorems/78ab7217-92f2-56dd-ac8e-bee0ae9fe9a8
-- title:
--   Mixed Cycle Of Rational
-- statement:
--   Definitions and structural lemmas for Mixed Cycle Of Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedCycleOfRational.lean

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_82.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemPointIdealIffEvalCoordsZero
import Definitions.hex_cc.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecializesIffPointIdealLe
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
import Definitions.hex_5a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticone
import Definitions.hex_18.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedFormNonzeroOnGenericPoint
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
import Definitions.hex_aa.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMult
import Definitions.hex_fd.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MinimalPrimesMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_CompanionTheory_MixZ_Holo_affine_surj
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsMultiHomog IsMultiHomogIdeal IsRelevant IsMultiProjPrime divSupp multAt)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
namespace GlobalTheory.CompanionTheory.MixZ.CycleRat
variable {m : ℕ} {n : Fin (m + 1) → ℕ} {X : Scheme.{0}} [IsIntegral X] {i : X ⟶ MP ℤ m n}
section Points
variable [IsClosedImmersion i]
end Points
section Krull
end Krull
section Codim
variable [IsClosedImmersion i]
end Codim
section Chart
def phi (i : X ⟶ MP ℤ m n) (c : ∀ k, Bk n k) : Pol n →+* Γ(X, i ⁻¹ᵁ mchart c) :=
  (i.app (mchart c)).hom.comp (dehomog c)
variable (c : ∀ k, Bk n k)
variable [IsClosedImmersion i]
theorem isAffineOpen_preimage : IsAffineOpen (i ⁻¹ᵁ mchart c) := (Holo.affine_surj c).1.preimage i
end Chart
section Cone
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.OrbitChartMult
variable {D : Type} [CommRing D] (ε : Pol n →+* D)
def cone : Pol n →+* MvPolynomial (Fin (m + 1)) D :=
  eval₂Hom (Int.castRingHom _) fun p => C (ε (MvPolynomial.X p)) * MvPolynomial.X p.1
end Cone
section Ord
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.OrbitChartMult
variable [IsClosedImmersion i] (c : ∀ k, Bk n k)
abbrev qOf {z : X} (hz : z ∈ i ⁻¹ᵁ mchart c) : Ideal Γ(X, i ⁻¹ᵁ mchart c) :=
  ((isAffineOpen_preimage c).primeIdealOf ⟨z, hz⟩).asIdeal
variable [IsLocallyNoetherian X]
end Ord
section Mult
variable [IsClosedImmersion i] [IsLocallyNoetherian X]
end Mult
section Sum
open Classical in

def oS (i : X ⟶ MP ℤ m n) (s : Pol n) (z : X) : ℝ :=
  if Order.coheight z = 1 then (multAt (ptIdeal (i (genericPoint X)) ⊔ Ideal.span {s}) (ptIdeal (i z)) : ℝ) else 0
variable [IsClosedImmersion i]
end Sum
end GlobalTheory.CompanionTheory.MixZ.CycleRat


