-- Prove2me | Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:27:53.927338+00:00
-- url     : https://prove2.me/theorems/e59a5f40-0687-48ef-ac04-7abac8ef7070
-- title:
--   Specializes Of Units
-- statement:
--   Definitions and structural lemmas for Specializes Of Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SpecializesOfUnits.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_d0.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_exists_chart_3cad6f9af78e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
section Forms
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
def cMon (c : ∀ k, J k) (d : K → ℕ) : MRing J := ∏ k, X ⟨k, c k⟩ ^ d k
end Forms
section Ratios
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
def dh (y : (Σ k, J k) → Ω) (c : ∀ k, J k) : MRing J →ₐ[ℤ] Ω :=
  aeval fun p => y p / y ⟨p.1, c p.1⟩
end Ratios
end GlobalTheory.CompanionTheory.Ar.TiePrimes
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
section Local
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
instance isLocalRing_regAt (p : Cpt ξ) : IsLocalRing (regAt ξ p) := by
  haveI : Nontrivial (regAt ξ p) := (regAt ξ p).toSubsemiring.nontrivial
  exact IsLocalRing.of_surjective' (genMap ξ p).rangeRestrict (genMap ξ p).rangeRestrict_surjective
variable {ξ}
end Local
end GlobalTheory.CompanionTheory.Ar.TiePrimes
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
section Chart
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
abbrev seg (y : (Σ k, J k) → Ω) : ((k : K) → J k) → Ω := fun c' => ∏ k, y ⟨k, c' k⟩
omit [∀ k, Fintype (J k)] in
theorem ne_of_seg {y : (Σ k, J k) → Ω} {c : ∀ k, J k} (h : seg y c ≠ 0) (k : K) : y ⟨k, c k⟩ ≠ 0 :=
  Finset.prod_ne_zero_iff.1 h k (Finset.mem_univ k)
omit [∀ k, Fintype (J k)] in
theorem seg_div (y : (Σ k, J k) → Ω) (c j : ∀ k, J k) :
    seg y j / seg y c = ∏ k, y ⟨k, j k⟩ / y ⟨k, c k⟩ :=
  by rw [Finset.prod_div_distrib]
omit [∀ k, Fintype (J k)] in
theorem ratio_eq [DecidableEq K] {y : (Σ k, J k) → Ω} {c : ∀ k, J k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (q : Σ k, J k) :
    y q / y ⟨q.1, c q.1⟩ = seg y (Function.update c q.1 q.2) / seg y c := by
  rw [seg_div, Finset.prod_eq_single q.1]
  · simp
  · intro k _ hk
    simp [Function.update_of_ne hk, hc k]
  · simp
variable {Sc : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ Sc} {y : (Σ k, J k) → Ω}
theorem ratio_mem {c : ∀ k, J k} {p : Cpt ξ} (h : InChart ξ (seg y) c p) (q : Σ k, J k) :
    y q / y ⟨q.1, c q.1⟩ ∈ regAt ξ p := by
  classical
  rw [ratio_eq (ne_of_seg h.1)]
  exact h.2 _
def dhP {c : ∀ k, J k} {p : Cpt ξ} (h : InChart ξ (seg y) c p) : MRing J →+* regAt ξ p :=
  eval₂Hom (Int.castRingHom _) fun q => ⟨_, ratio_mem h q⟩
def rv {c : ∀ k, J k} {p : Cpt ξ} (h : InChart ξ (seg y) c p) :
    (Σ k, J k) → IsLocalRing.ResidueField (regAt ξ p) :=
  fun q => IsLocalRing.residue _ ⟨_, ratio_mem h q⟩
variable (tie : CoordTie ℤ ξ (seg y))
include tie in
theorem exists_chart (p : Cpt ξ) : ∃ c, InChart ξ (seg y) c p := tie.cover p
def Wp (p : Cpt ξ) : Ideal (MRing J) :=
  mCoordIdeal (rv (Classical.choose_spec (exists_chart tie p)))
end Chart
end GlobalTheory.CompanionTheory.Ar.TiePrimes
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
section Points
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {Sc : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ Sc} {y : (Σ k, J k) → Ω}
end Points
end GlobalTheory.CompanionTheory.Ar.TiePrimes


