-- Prove2me | solution 1 for GlobalTheory.IsoPull.cFin_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:02:36.909807+00:00
-- url     : https://prove2.me/submissions/8ec5daa4-873e-4ead-ae13-c7b91c3aa5df

import Mathlib
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Theorems.hex_c7.hex_59.Thm_GlobalTheory_IsoPull_ringEquivPlaceCorrespondence_placeUnder
import Theorems.hex_54.hex_5f.Thm_GlobalTheory_IsoPull_pLoc_cFin
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.IsoPull
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
variable {e : K ≃+* M} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 M)}
namespace GlobalTheory.IsoPull
theorem _root_.solution (e : K ≃+* M) (x : Af K) : cFin e.symm (cFin e x) = x :=
  FiniteAdeleRing.ext _ fun v => by
    have h := ringEquivPlaceCorrespondence_placeUnder e.symm v
    exact (pLoc_cFin h _).trans ((congrArg _ (pLoc_cFin (e := e) h.symm x)).trans (cLoc_symm (e := e) h.symm h _))
end GlobalTheory.IsoPull
