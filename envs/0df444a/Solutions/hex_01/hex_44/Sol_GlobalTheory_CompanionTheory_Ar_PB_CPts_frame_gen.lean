-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CPts.frame_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:49:10.312151+00:00
-- url     : https://prove2.me/submissions/b83538ea-50c1-43e0-bbd8-832a33ae3baf

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2c.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPtsA
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_5a.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorSumIdentityBaseChangeStatement
import Definitions.hex_79.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagValuationNormalizationStatement
import Definitions.hex_4f.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValuationRingExtensionSpecializationStatement
import Definitions.hex_fc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StepRowsInverseNonzeroEntryStatement
import Definitions.hex_1b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericFlagAlgebraicallyIndependentStatement
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_map
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorAny_minorIJ_map
import Theorems.hex_48.hex_65.Thm_GlobalTheory_T_block_diagonal_minor_vanishing
import Theorems.hex_42.hex_8f.Thm_GlobalTheory_T_minor_sum_identity_base_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CPts
open GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace GlobalTheory.CompanionTheory.Ar.PB.CPts
theorem _root_.solution {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) {S : Type} [CommRing S] (f : Φ →+* S)
    {p : Ψ × Fin N} {k : K} (hp : M.blk p = some k) (m : ι k) {G bb : Matrix (Fin N) (Fin N) S}
    (hG : IsBlockDiag j G) (hbb : IsBlockDiag j bb) (hbt : bb.BlockTriangular id)
    (e : (F.T p.1).map (f.comp (algebraMap M.Ω Φ)) * G = (M.g p.1).map f * bb) :
    f (algebraMap M.Ω Φ (detFac j p.2 (F.T p.1))) * (∏ c ∈ stepCols N j p.2, bb c c) * f (y ⟨k, m⟩) =
      f (algebraMap M.Ω Φ (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b p k')) *
        ∑ I, f (algebraMap M.Ω Φ (F.u ⟨k, m⟩ I)) * minorIJ G I (stepCols N j p.2) := by
  haveI : Infinite M.Ω := Infinite.of_injective (Nat.cast : ℕ → M.Ω) Nat.cast_injective
  letI : Algebra M.Ω S := (f.comp (algebraMap M.Ω Φ)).toAlgebra
  have h1 := GlobalTheory.T.minor_sum_identity_base_change M.Ω N j (F.T p.1) _ _ (M.coef ⟨k, m⟩) (F.u ⟨k, m⟩) (stepCols N j p.2)
    (hF.2.1 p k hp m) S G hG
  have e' : (F.T p.1).map (algebraMap M.Ω S) * G = (M.g p.1).map f * bb := e
  rw [e'] at h1
  have h2 : ∀ I, minorIJ ((M.g p.1).map f * bb) I (stepCols N j p.2) =
      f (minorIJ (M.g p.1) I (stepCols N j p.2)) * ∏ c ∈ stepCols N j p.2, bb c c := fun I => by
    rw [(GlobalTheory.T.block_diagonal_minor_vanishing S N j p.2 M.j_le).2.2.1 _ bb I hbb hbt, minorIJ_map]
  simp only [h2] at h1
  have h3 : f (y ⟨k, m⟩) = ∑ I, algebraMap M.Ω S (M.coef ⟨k, m⟩ I) * f (minorIJ (M.g p.1) I (stepCols N j p.2)) := by
    rw [M.y_step p k hp m, map_sum]
    exact Finset.sum_congr rfl fun I _ => by rw [map_mul]; rfl
  have ha : algebraMap M.Ω S (detFac j p.2 (F.T p.1)) = f (algebraMap M.Ω Φ (detFac j p.2 (F.T p.1))) := rfl
  rw [h3, Finset.mul_sum]
  refine Eq.trans ?_ h1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [ha]
  ring
end GlobalTheory.CompanionTheory.Ar.PB.CPts
