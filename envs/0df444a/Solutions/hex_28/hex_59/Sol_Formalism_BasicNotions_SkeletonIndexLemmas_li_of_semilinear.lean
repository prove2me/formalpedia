-- Prove2me | solution 1 for Formalism.BasicNotions.SkeletonIndexLemmas.li_of_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:35:33.343642+00:00
-- url     : https://prove2.me/submissions/fc4443dc-e6e1-482f-91d1-cf7710859156

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem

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
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] {σ : K →+* ℂ} (e : V →ₛₗ[σ] M) {ι : Type}
    [Fintype ι] (v : ι → V) (h : LinearIndependent ℂ (fun i => e (v i))) : LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : ∑ i, σ (g i) • e (v i) = 0 := by
    have := congrArg e hg
    rw [map_sum, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ]
  have := Fintype.linearIndependent_iff.1 h _ h1 i
  exact (map_eq_zero σ).1 this
end Formalism.BasicNotions.SkeletonIndexLemmas
