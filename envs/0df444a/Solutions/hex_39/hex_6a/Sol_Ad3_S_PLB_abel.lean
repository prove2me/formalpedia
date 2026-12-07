-- Prove2me | solution 1 for Ad3.S.PLB.abel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:32.677922+00:00
-- url     : https://prove2.me/submissions/37b53070-b088-44f1-a4db-ea0e93d771ce

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.PLB
namespace Ad3.S.PLB
theorem _root_.solution (A w : ℕ → ℂ) (B : ℝ) (hA0 : A 0 = 0) (hA : ∀ n, ‖A n‖ ≤ B) (hw : Summable fun n => ‖w n‖) :
    ∑' n, (A (n + 1) - A n) * w n = ∑' n, A (n + 1) * (w n - w (n + 1)) := by
  have sm : ∀ (g u : ℕ → ℂ), (∀ n, ‖g n‖ ≤ B) → Summable (fun n => ‖u n‖) → Summable fun n => g n * u n := by
    intro g u hg hu
    refine Summable.of_norm_bounded (hu.mul_left B) (fun n => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hg n) (norm_nonneg _)
  have hw1 : Summable fun n => ‖w (n + 1)‖ := (summable_nat_add_iff 1).2 hw
  have s1 := sm (fun n => A (n + 1)) w (fun n => hA _) hw
  have s2 := sm A w hA hw
  have s3 := sm (fun n => A (n + 1)) (fun n => w (n + 1)) (fun n => hA _) hw1
  have e1 : ∑' n, A n * w n = ∑' n, A (n + 1) * w (n + 1) := by
    rw [s2.tsum_eq_zero_add, hA0, zero_mul, zero_add]
  calc ∑' n, (A (n + 1) - A n) * w n = ∑' n, (A (n + 1) * w n - A n * w n) := by congr 1; ext n; ring
    _ = ∑' n, A (n + 1) * w n - ∑' n, A n * w n := s1.tsum_sub s2
    _ = ∑' n, A (n + 1) * w n - ∑' n, A (n + 1) * w (n + 1) := by rw [e1]
    _ = ∑' n, (A (n + 1) * w n - A (n + 1) * w (n + 1)) := (s1.tsum_sub s3).symm
    _ = _ := by congr 1; ext n; ring
end Ad3.S.PLB
