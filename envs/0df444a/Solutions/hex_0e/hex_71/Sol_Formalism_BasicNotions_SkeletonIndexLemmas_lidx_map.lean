-- Prove2me | solution 1 for Formalism.BasicNotions.SkeletonIndexLemmas.lidx_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:09:18.591975+00:00
-- url     : https://prove2.me/submissions/825c7c83-4f89-4c91-982d-24311b9004d9

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_fa.hex_1b.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_locLen_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.SkeletonIndexLemmas
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
open scoped Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace Formalism.BasicNotions.SkeletonIndexLemmas
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) (f : V →ₗ[K] V') (hf : Function.Injective f)
    (A B : Submodule (𝓞 K) V) :
    lidx w.asIdeal (A.map (f.restrictScalars (𝓞 K))) (B.map (f.restrictScalars (𝓞 K))) = lidx w.asIdeal A B := by
  unfold lidx
  rw [← Submodule.map_inf (f.restrictScalars (𝓞 K)) hf, locLen_map w f hf, locLen_map w f hf]
end Formalism.BasicNotions.SkeletonIndexLemmas
