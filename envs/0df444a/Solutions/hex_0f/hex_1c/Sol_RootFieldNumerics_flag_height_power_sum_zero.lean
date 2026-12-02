-- Prove2me | solution 1 for RootFieldNumerics.flag_height_power_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:24:22.82203+00:00
-- url     : https://prove2.me/submissions/9f3664d7-09be-4882-80c8-ba1d957bda80

import Definitions.hex_07.hex_7f.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsWord
import Definitions.hex_74.hex_0f.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagHeightPowerSumZero
import Theorems.hex_42.hex_93.Thm_RootFieldNumerics_HH_sum_xDeg
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagHeightMultilinear_fsMultilin_apply_b7db3b48315c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_41.hex_e0.Thm_RootFieldNumerics_HH_exists_word
import Theorems.hex_46.hex_6b.Thm_RootFieldNumerics_HH_hhFl_word
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagHeightMultilinear
namespace RootFieldNumerics
theorem _root_.solution : ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (τ : Ψ) (Q : RP Ψ N), 2 ≤ N → IsArithVar (GroundTheory.Heights₂.Heights.LowerBoundFree.PFl Ψ N) (dimFl Ψ N + 1) → Q.IsHomogeneous (dimFl Ψ N) → hhFl Ψ N II (pk τ 1 * Q) = 0 := by
  intro II hII Ψ _ _ N τ Q hN hP hQ
  have key : ∀ (w : Fin (dimFl Ψ N) → Ψ × Fin N),
      ∑ i : Fin N, II (GroundTheory.Heights₂.Heights.LowerBoundFree.FlBlock Ψ N)
        (GroundTheory.Heights₂.Heights.LowerBoundFree.FlIdx Ψ N) (GroundTheory.Heights₂.Heights.LowerBoundFree.PFl Ψ N)
        (dimFl Ψ N + 1)
        (fun k => GroundTheory.Heights₂.Heights.LowerBoundFree.xLine Ψ N
          (Fin.snoc (α := fun _ => Ψ × Fin N) w (τ, i) k)) = 0 := by
    intro w
    let f := GroundTheory.Heights₂.Heights.LowerBoundFree.FlagHeightMultilinear.fsMultilin
      (hII.1 (GroundTheory.Heights₂.Heights.LowerBoundFree.FlBlock Ψ N) (GroundTheory.Heights₂.Heights.LowerBoundFree.FlIdx Ψ N)) hP
    let u : Fin (dimFl Ψ N + 1) → GroundTheory.Heights₂.Heights.LowerBoundFree.FlBlock Ψ N → ℤ :=
      Fin.snoc (α := fun _ => GroundTheory.Heights₂.Heights.LowerBoundFree.FlBlock Ψ N → ℤ)
        (fun k => GroundTheory.Heights₂.Heights.LowerBoundFree.xDeg Ψ N (w k)) 0
    have h1 : ∀ i : Fin N, II (GroundTheory.Heights₂.Heights.LowerBoundFree.FlBlock Ψ N)
        (GroundTheory.Heights₂.Heights.LowerBoundFree.FlIdx Ψ N) (GroundTheory.Heights₂.Heights.LowerBoundFree.PFl Ψ N)
        (dimFl Ψ N + 1)
        (fun k => GroundTheory.Heights₂.Heights.LowerBoundFree.xLine Ψ N
          (Fin.snoc (α := fun _ => Ψ × Fin N) w (τ, i) k)) =
        f.toLinearMap u (Fin.last _) (GroundTheory.Heights₂.Heights.LowerBoundFree.xDeg Ψ N (τ, i)) := by
      intro i
      rw [MultilinearMap.toLinearMap_apply,
        GroundTheory.Heights₂.Heights.LowerBoundFree.FlagHeightMultilinear.fsMultilin_apply]
      congr 1
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [u, GroundTheory.Heights₂.Heights.LowerBoundFree.xLine]
      · simp [u, GroundTheory.Heights₂.Heights.LowerBoundFree.xLine]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← map_sum, HH.sum_xDeg (N := N) τ, map_zero]
  rw [MvPolynomial.as_sum Q, Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hdeg : Finsupp.degree m = dimFl Ψ N := by
    have := hQ (mem_support_iff.mp hm)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  obtain ⟨w, hw⟩ := HH.exists_word (dimFl Ψ N) m hdeg
  have hprod : pk τ 1 * monomial m (coeff m Q) =
      ∑ i : Fin N, monomial (∑ k : Fin (dimFl Ψ N + 1),
        Finsupp.single (Fin.snoc (α := fun _ => Ψ × Fin N) w (τ, i) k) 1) (coeff m Q) := by
    unfold pk
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_one, X, monomial_mul, one_mul, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [← hw, add_comm (Finsupp.single (τ, i) 1)]
  rw [hprod, map_sum,
    Finset.sum_congr rfl (fun i _ => HH.hhFl_word II hII.1 hP
      (Fin.snoc (α := fun _ => Ψ × Fin N) w (τ, i)) (coeff m Q)),
    ← Finset.mul_sum, ← Finset.mul_sum, key w, mul_zero, mul_zero]
end RootFieldNumerics
