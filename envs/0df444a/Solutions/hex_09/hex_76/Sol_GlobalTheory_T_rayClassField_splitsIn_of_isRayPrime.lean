-- Prove2me | solution 1 for GlobalTheory.T.rayClassField_splitsIn_of_isRayPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:27.64966+00:00
-- url     : https://prove2.me/submissions/757b6955-3972-47e5-b3d3-42d67da6c361

import Mathlib
import Definitions.hex_32.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldSplitsInOfIsRayPrime
import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_df.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOfFinOrderFbar
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Definitions.hex_39.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldSplitsInOfIsRayPrimeStatement
import Theorems.hex_52.hex_c5.Thm_GlobalTheory_ParRay_nfOf
import Theorems.hex_48.hex_92.Thm_GlobalTheory_ParRay_rayField_splitsIn_of_isRayPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (jE : D.host.E →+* Qb) (M : Fld) (h : KQbar D jE ≤ M) (hf : FiniteDimensional ℚ M),
    letI := GlobalTheory.ParRay.algK D jE h
    haveI := GlobalTheory.ParRay.nfOf hf
    GlobalTheory.Mem.Fld.IsRayField D.host.K M (GlobalTheory.Mem.RaySplit.condIdeal D.host) →
      ∀ p, IsRayPrime (KQbar D jE) (D.host.QS * D.host.q * D.host.d) p → SplitsIn M p := by
  first | exact @GlobalTheory.ParRay.rayField_splitsIn_of_isRayPrime | exact GlobalTheory.ParRay.rayField_splitsIn_of_isRayPrime | (intros; apply GlobalTheory.ParRay.rayField_splitsIn_of_isRayPrime <;> assumption)
end _root_.GlobalTheory.T
