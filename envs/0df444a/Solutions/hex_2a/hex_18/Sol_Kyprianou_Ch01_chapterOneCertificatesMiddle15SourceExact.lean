-- Prove2me | solution 1 for Kyprianou.Ch01.chapterOneCertificatesMiddle15SourceExact
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-16T20:12:35.947296+00:00
-- url     : https://prove2.me/submissions/766452d3-ac61-4ea4-a0df-f2aadf41dd05
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ce.hex_62.Def_Kyprianou_Ch01_All67CertificatesTargetedV3
import Theorems.hex_31.hex_8a.Thm_Kyprianou_Ch01_lampertiBranchingToCompoundPoissonPathLawWithoutMoment
import Theorems.hex_a2.hex_26.Thm_Kyprianou_Ch01_generalFrullaniImproper
import Theorems.hex_9b.hex_3f.Thm_Kyprianou_Ch01_stableAlphaOneCosineIntegral
import Theorems.hex_28.hex_df.Thm_Kyprianou_Ch01_stableAlphaAboveOneIntegral
import Theorems.hex_f8.hex_b1.Thm_Kyprianou_Ch01_inverseGaussianDensityLaplace
import Theorems.hex_09.hex_a9.Thm_Kyprianou_Ch01_brownianDiscountedLowerPassage
import Theorems.hex_b2.hex_84.Thm_Kyprianou_Ch01_queueLaplaceExponentStrictConvexAndRoot
import Theorems.hex_84.hex_0d.Thm_Kyprianou_Ch01_queueExponentialMartingaleAndPassage
import Theorems.hex_be.hex_a9.Thm_Kyprianou_Ch01_mckeanBarrierCalculusOptimality
import Theorems.hex_e3.hex_de.Thm_Kyprianou_Ch01_stableAlphaOneLogPhase
import Theorems.hex_d7.hex_05.Thm_Kyprianou_Ch01_inverseGaussianLevyExponent
import Theorems.hex_d3.hex_c1.Thm_Kyprianou_Ch01_firstWeakDescendingRenewalPotential
import Theorems.hex_3a.hex_cd.Thm_Kyprianou_Ch01_riskEmbeddedRandomWalkTails
import Theorems.hex_3d.hex_f4.Thm_Kyprianou_Ch01_exponentialAscendingLadderRenewal
import Theorems.hex_71.hex_20.Thm_Kyprianou_Ch01_brownianPassageHalfStableLevyProcess
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

set_option maxRecDepth 4000
open Kyprianou.Ch01
set_option autoImplicit false
universe u v

theorem solution :
    certificate_lampertiBranchingToCompoundPoissonPathLawWithoutMoment.{u,v} ∧
    certificate_generalFrullaniImproper ∧ certificate_stableAlphaOneCosineIntegral ∧
    certificate_stableAlphaAboveOneIntegral ∧ certificate_inverseGaussianDensityLaplace ∧
    certificate_brownianDiscountedLowerPassage.{u} ∧
    certificate_queueLaplaceExponentStrictConvexAndRoot ∧
    certificate_queueExponentialMartingaleAndPassage.{u} ∧
    certificate_mckeanBarrierCalculusOptimality ∧ certificate_stableAlphaOneLogPhase ∧
    certificate_inverseGaussianLevyExponent ∧
    certificate_firstWeakDescendingRenewalPotential.{u} ∧
    certificate_riskEmbeddedRandomWalkTails ∧ certificate_exponentialAscendingLadderRenewal ∧
    certificate_brownianPassageHalfStableLevyProcess.{u} := by
  exact ⟨
    @lampertiBranchingToCompoundPoissonPathLawWithoutMoment, @generalFrullaniImproper,
    @stableAlphaOneCosineIntegral, @stableAlphaAboveOneIntegral,
    @inverseGaussianDensityLaplace, @brownianDiscountedLowerPassage,
    @queueLaplaceExponentStrictConvexAndRoot, @queueExponentialMartingaleAndPassage,
    @mckeanBarrierCalculusOptimality, @stableAlphaOneLogPhase, @inverseGaussianLevyExponent,
    @firstWeakDescendingRenewalPotential, @riskEmbeddedRandomWalkTails,
    @exponentialAscendingLadderRenewal, @brownianPassageHalfStableLevyProcess
  ⟩
