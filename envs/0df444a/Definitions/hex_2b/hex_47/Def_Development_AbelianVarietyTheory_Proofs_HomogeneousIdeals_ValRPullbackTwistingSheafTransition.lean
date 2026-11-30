-- Prove2me | Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
-- name    : Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:43:09.672365+00:00
-- url     : https://prove2.me/theorems/2b47abd9-2033-471d-b861-521bc5827b4a
-- title:
--   Val RPullback Twisting Sheaf Transition
-- statement:
--   Definitions and structural lemmas for Val RPullback Twisting Sheaf Transition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ValRPullbackTwistingSheafTransition.lean

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
theorem map_irrelevant_eq_top (o : Type) [CommRing o] [Algebra o L] {t : Fin (r + 1) → L}
    (ht : t ≠ 0) : (HomogeneousIdeal.irrelevant (grading o r)).toIdeal.map
      (aeval (R := o) t).toRingHom = ⊤ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
    (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (X_mem o r i))) ?_
  simpa using hi
def point (o : Type) [CommRing o] [Algebra o L] (t : Fin (r + 1) → L) (ht : t ≠ 0) :
    Sp L ⟶ PSpace o r :=
  ProjPoint.ofHom (grading o r) (aeval (R := o) t).toRingHom (map_irrelevant_eq_top o ht)
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}
section
variable {η : Sp L ⟶ X} {π : X ⟶ PSpace o r} (hπ : η ≫ π = point o t ht)
include hπ
end
section Units
variable (η : Sp L ⟶ X) {U V : X.Opens}
end Units
end GlobalTheory.TuplePoint


