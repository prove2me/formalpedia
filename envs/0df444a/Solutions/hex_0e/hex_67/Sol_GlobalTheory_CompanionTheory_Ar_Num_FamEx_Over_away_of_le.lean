-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over.away_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:29:11.571082+00:00
-- url     : https://prove2.me/submissions/8983a48c-7bf0-47a5-94e4-563a3e9b73d6

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_d3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderFlatBaseChangeStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Definitions.hex_a8.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChange
import Definitions.hex_84.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPointsStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_5f.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeSpanStatement
import Definitions.hex_82.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSubgroupBaseChangeStatement
import Definitions.hex_c6.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorsionInjectiveStatement
import Definitions.hex_81.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralPointsEqOfGenericStatement
import Definitions.hex_a7.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeRelayStatement
import Definitions.hex_99.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionNoetherianChartStatement
import Definitions.hex_5e.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeTotal
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
theorem _root_.solution (C B : Subalgebra O Ω) (hCB : C ≤ B) (h : Ω) (hC : h ∈ C) (hi : h⁻¹ ∈ B) (h0 : h ≠ 0)
    (hs : B ≤ powSat C h hC) :
    letI := (Subalgebra.inclusion hCB).toRingHom.toAlgebra
    IsLocalization.Away (⟨h, hC⟩ : C) B := by
  letI := (Subalgebra.inclusion hCB).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨h⁻¹ ^ m, B.pow_mem hi m⟩, Subtype.ext ?_⟩
    show h ^ m * h⁻¹ ^ m = 1
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  · intro z
    obtain ⟨m, hm⟩ := hs z.2
    refine ⟨(⟨h ^ m * z, hm⟩, ⟨⟨h, hC⟩ ^ m, m, rfl⟩), Subtype.ext ?_⟩
    show (z : Ω) * h ^ m = h ^ m * z
    ring
  · intro x y hxy
    exact ⟨1, by rw [Subalgebra.inclusion_injective hCB hxy]⟩
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.Over
