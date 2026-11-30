-- Prove2me | solution 1 for GlobalTheory.BasePairs.IsTrace.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:04:38.988684+00:00
-- url     : https://prove2.me/submissions/a3de51a8-30f1-4dc4-b16c-3c66abcdeca2

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {k G : Type} [Field k] [Group G] {l n : ℕ} {R : RingPG k l}
namespace GlobalTheory.BasePairs
namespace IsTrace
theorem _root_.solution {F : DFun R n G} {A B C : Ob k G} (hC : F.Obj C) {N : Lats k n A.m} {M : Lats k n B.m}
    {L : Lats k n C.m} (h : IsTrace F A N B M) (h' : IsTrace F B M C L) : IsTrace F A N C L := by
  obtain ⟨a, ha, hi, rfl⟩ := h
  obtain ⟨b, hb, hj, rfl⟩ := h'
  have hB := F.obj_sub B C b hb hj hC
  have hA := F.obj_sub A B a ha hi hB
  refine ⟨b ∘ₗ a, fun g x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, ha, hb], hj.comp hi, ?_⟩
  funext i; ext x
  change _ ↔ F.map A C (b ∘ₗ a) i x ∈ L i
  rw [F.map_comp A B C a b hA hB hC ha hb]
  rfl
end IsTrace
end GlobalTheory.BasePairs
