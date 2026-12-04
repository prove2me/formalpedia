-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GeoDeg.ResDeg.ker_theta_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:58:43.90415+00:00
-- url     : https://prove2.me/submissions/bb9eae69-e249-4849-a84e-a7436f97859e

import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_a2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricNumberZeroFinrank
import Theorems.hex_eb.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_ResDeg_ker_theta
import Theorems.hex_78.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_ResDeg_coe_chartHom
import Theorems.hex_4f.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_ResDeg_chartHom_surjective
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_ResDeg_ker_chartHom_le
import Theorems.hex_6a.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_X_mem_iff
import Theorems.hex_af.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_chart_prime_isMaximal
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_4a.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Closed_Inter_regularityLocalFlat_holds_83340c0a2582
import Theorems.hex_5b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_X_15a021df7335
import Theorems.hex_c1.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_chartMono_3e4635141f83
import Theorems.hex_df.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_chartMono_078570dcb3b2
import Theorems.hex_3a.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_mem_mCoordIdeal_of_aeval_eq_zero_ec494e73ff2d
import Theorems.hex_8f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
import Theorems.hex_01.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_chartMono_c4a5b89c464f
import Theorems.hex_6c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_mem_mCoordIdeal_of_aeval_eq_zero_dc89286f7623
import Theorems.hex_b7.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalFlat_holds_homog_X_910d45ab2133
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_d8.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartMono_notMem_e27d82674c5e
import Theorems.hex_6d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointResidue_aeval_div_9aece51c76e3
import Theorems.hex_c9.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointResidue_exists_homog_b690ef546a3c
import Theorems.hex_ec.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointResidue_exists_homog_mem_360ac4de18c0
import Theorems.hex_68.hex_d2.Thm_Reformulated_AutPerF_Ainf_ker_theta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoDeg GlobalTheory.CompanionTheory.Ar.GeoDeg.ResDeg
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointResidue (exists_homog exists_homog_mem aeval_div)
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero (chartMono isMultiHomog_chartMono mem_mCoordIdeal_of_aeval_eq_zero)
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart (chartMono_notMem)
open GroundTheory.Heights₂.Heights.Inter.regularityLocalFlat_holds (homog_X fracHom fracHom_apply fracHom_eq_zero_iff mem_locRing_iff div_mem_locRing)
attribute [local instance 2000] Ring.toIntAlgebra
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
variable {P W : Ideal (MRing J)} [P.IsPrime] [W.IsPrime]
variable [IsLocalRing (locRing P W)]
namespace GlobalTheory.CompanionTheory.Ar.GeoDeg.ResDeg
theorem _root_.solution {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [IsFunctionField (ZMod p) K] {w : (Σ k, J k) → K} {W : Ideal (MRing J)} [(mCoordIdeal w).IsPrime] [W.IsPrime]
    [IsLocalRing (locRing (mCoordIdeal w) W)] (hbir : Birational w) (hPW : mCoordIdeal w ≤ W)
    {c : ∀ k, J k} (hc : ∀ k, (X ⟨k, c k⟩ : MRing J) ∉ W) (hWh : IsMultiHomogIdeal W)
    {k : B} {i : J k} (hw : w ⟨k, i⟩ ≠ 0) (hX : (X ⟨k, i⟩ : MRing J) ∈ W) :
    (RingHom.ker (theta hPW c hc)).IsMaximal := by
  have hwc : ∀ k, w ⟨k, c k⟩ ≠ 0 := fun k h => hc k (hPW ((X_mem_iff w k _).2 h))
  have hs := chartHom_surjective w c
  have hker := ker_theta hPW hc hWh
  have hle : RingHom.ker (chartHom w c) ≤ RingHom.ker (theta hPW c hc) := by
    rw [hker]
    exact ker_chartHom_le hPW hwc
  haveI : (RingHom.ker (theta hPW c hc)).IsPrime := RingHom.ker_isPrime _
  have hq : (Ideal.map (chartHom w c) (RingHom.ker (theta hPW c hc))).IsPrime :=
    Ideal.map_isPrime_of_surjective hs hle
  have h0 : Ideal.map (chartHom w c) (RingHom.ker (theta hPW c hc)) ≠ ⊥ := by
    intro h
    have hx : (X ⟨k, i⟩ : MRing J) ∈ RingHom.ker (theta hPW c hc) := by
      rw [hker]
      exact Ideal.mem_sup_left hX
    have h1 := Ideal.mem_map_of_mem (chartHom w c) hx
    rw [h, Ideal.mem_bot] at h1
    have h2 := congrArg Subtype.val h1
    rw [coe_chartHom, aeval_X] at h2
    exact div_ne_zero hw (hwc k) h2
  haveI := chart_prime_isMaximal (p := p) w hbir c hwc _ hq h0
  have h3 := Ideal.comap_isMaximal_of_surjective (chartHom w c) hs
    (K := Ideal.map (chartHom w c) (RingHom.ker (theta hPW c hc)))
  have hle' : Ideal.comap (chartHom w c) ⊥ ≤ RingHom.ker (theta hPW c hc) := hle
  rwa [Ideal.comap_map_of_surjective (chartHom w c) hs, sup_eq_left.2 hle'] at h3
end GlobalTheory.CompanionTheory.Ar.GeoDeg.ResDeg
