-- Prove2me | solution 1 for GlobalTheory.Mum.AdicSum.sum_sub_sum_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T06:39:44.626515+00:00
-- url     : https://prove2.me/submissions/92fdcd99-d05d-4e51-af93-59866e7b6e05

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_4b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkOfInjective
import Definitions.hex_21.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrigVal
import Definitions.hex_42.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumNullFamilyCompleteLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.AdicSum
open Classical
theorem _root_.solution {R : Type} [CommRing R] (J : Ideal R) {X : Type} (v : X → R)
    (S T : Finset X) (hS : ∀ α ∉ S, v α ∈ J) (hT : ∀ α ∉ T, v α ∈ J) :
    ∑ α ∈ S, v α - ∑ α ∈ T, v α ∈ J := by
  classical
  have h1 := Finset.sum_sdiff (f := v) (Finset.inter_subset_left : S ∩ T ⊆ S)
  have h2 := Finset.sum_sdiff (f := v) (Finset.inter_subset_right : S ∩ T ⊆ T)
  have e : ∑ α ∈ S, v α - ∑ α ∈ T, v α = ∑ α ∈ S \ (S ∩ T), v α - ∑ α ∈ T \ (S ∩ T), v α := by
    rw [← h1, ← h2]
    ring
  rw [e]
  refine J.sub_mem (Ideal.sum_mem J fun α hα => hT α ?_) (Ideal.sum_mem J fun α hα => hS α ?_)
  · simp only [Finset.mem_sdiff, Finset.mem_inter] at hα
    tauto
  · simp only [Finset.mem_sdiff, Finset.mem_inter] at hα
    tauto
