-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeSum.norm_mixedEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:20.865776+00:00
-- url     : https://prove2.me/submissions/75075205-ade7-43c5-bbb6-51bce95b4f00

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLattice
import Theorems.hex_8c.hex_5a.Thm_GlobalTheory_CompanionTheory_LatticeSum_infinitePlace_eq
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeSum
open NumberField.mixedEmbedding
open scoped Classical
namespace GlobalTheory.CompanionTheory.LatticeSum
theorem _root_.solution (K : Type) [Field K] [NumberField K] (h2 : Module.finrank ℚ K = 2)
    (hc : IsTotallyComplex K) (x : K) : ‖mixedEmbedding K x‖ = ‖embC K x‖ := by
  rw [norm_eq_sup'_normAtPlace]
  unfold embC
  rw [InfinitePlace.norm_embedding_eq]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun w _ => ?_
    rw [normAtPlace_apply, infinitePlace_eq K h2 hc w (Classical.arbitrary _)]
  · refine le_trans (le_of_eq (normAtPlace_apply _ x).symm) ?_
    exact Finset.le_sup' (fun w => normAtPlace w (mixedEmbedding K x)) (Finset.mem_univ _)
end GlobalTheory.CompanionTheory.LatticeSum
