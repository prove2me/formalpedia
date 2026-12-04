-- Prove2me | solution 1 for GlobalTheory.FlagZ.plSec_mem_smallSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:21.527947+00:00
-- url     : https://prove2.me/submissions/73a9c87b-5d61-4a20-9ac5-54f0d2b5efca

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Theorems.hex_17.hex_f7.Thm_GlobalTheory_FlagZ_sum_nsq_plSec
import Theorems.hex_ad.hex_c7.Thm_GlobalTheory_Weight_nsq_nonneg
import Theorems.hex_e7.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_nsq_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))
  {A B : Type} [CommRing A] [CommRing B]
namespace GlobalTheory.FlagZ
theorem _root_.solution (k : κ) (I : Rows N (l k)) : plSec a l k I ∈ (detDual a l k).smallSec :=
  fun σ y => le_of_le_of_eq (Finset.single_le_sum
    (f := fun I => ((detDual a l k).φ σ).nsq (secVal _ σ (plSec a l k I)) y)
    (fun _ _ => Weight.nsq_nonneg _ _ y) (Finset.mem_univ I)) (sum_nsq_plSec a l σ k y)
end GlobalTheory.FlagZ
