-- Prove2me | solution 1 for GlobalTheory.Points.isClosedEmbedding_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:29:13.837676+00:00
-- url     : https://prove2.me/submissions/fd7f92b3-d628-4f61-994d-bdd929445c0e

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C] (A : Type) [CommRing A] [Algebra R A]
variable [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
variable {A}
namespace GlobalTheory.Points
theorem _root_.solution [T1Space C] {t : Sp C ⟶ Sp R} (ht : t = spMap (algebraMap R C)) {σ : Type*}
    (a : σ → A) (ha : Function.Surjective (MvPolynomial.aeval (R := R) a)) :
    IsClosedEmbedding
      fun (x : PtsOver (spMap (algebraMap R A)) t) (i : σ) => ptsOverEquivAlgHom A ht x (a i) := by
  refine ⟨isEmbedding_coord ht a ha, ?_⟩
  rw [range_coord ht a ha, Set.setOf_forall]
  refine isClosed_iInter fun q => ?_
  rw [Set.setOf_forall]
  refine isClosed_iInter fun _ => ?_
  have : Continuous fun z : σ → C => MvPolynomial.aeval z q := by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    fun_prop
  exact isClosed_singleton.preimage this
end GlobalTheory.Points
