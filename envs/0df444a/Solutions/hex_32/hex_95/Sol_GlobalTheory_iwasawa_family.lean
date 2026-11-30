-- Prove2me | solution 1 for GlobalTheory.iwasawa_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:01:37.737482+00:00
-- url     : https://prove2.me/submissions/9ea47972-7058-43bd-9db2-36efe8d2e504

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_80.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleAdelicMatrixFamilyOrdersFiniteStatement
import Definitions.hex_5e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceOrderCalculusStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdmissibleFamily
import Theorems.hex_cc.hex_c3.Thm_GlobalTheory_IwaFam_val_det_le_one
import Theorems.hex_70.hex_9d.Thm_GlobalTheory_IwaFam_eq_one_of_mul
import Theorems.hex_e4.hex_c2.Thm_GlobalTheory_IwaFam_exists_u
import Theorems.hex_91.hex_f0.Thm_GlobalTheory_IwaFam_exists_h
import Theorems.hex_f6.hex_48.Thm_GlobalTheory_IwaFam_unimod_ae
import Theorems.hex_37.hex_7c.Thm_GlobalTheory_IwaFam_ordVec_pull
import Theorems.hex_ef.hex_9a.Thm_GlobalTheory_T_admissibleAdelicMatrixFamily_orders_finite
import Theorems.hex_b5.hex_a7.Thm_GlobalTheory_T_functionFieldPlaceOrder_calculus
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_T_functionField_finite_support_sum_order_eq_zero
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
open Matrix
namespace GlobalTheory
theorem _root_.solution : ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F →
  ∀ (r : ℕ) (g : Place k F → Matrix (Fin (r + 1)) (Fin (r + 1)) F), admitted g → ∀ x : Fin (r + 1) → F, x ≠ 0 → ∃ (h : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (u : Place k F → Matrix (Fin (r + 1)) (Fin (r + 1)) F), h.det ≠ 0 ∧ (∀ v, Unimod v (u v)) ∧ (∀ (v : Place k F) (i : Fin r), (u v * g v * h) i.succ 0 = 0) ∧ admitted (fun v => u v * g v * h) ∧ admitted (fun v => (u v * g v * h).submatrix Fin.succ Fin.succ) ∧ deg g = degLine g x + deg (fun v => (u v * g v * h).submatrix Fin.succ Fin.succ) ∧ ∑ᶠ v, ord v ((u v * g v * h) 0 0) = degLine g x ∧ ∀ b : ℝ, LinesLE g b → LinesLE (fun v => u v * g v * h) b := by
  intro k F _ _ _ _ _ hF r g hg x hx
  obtain ⟨h, hdet, hcol⟩ := GlobalTheory.IwaFam.exists_h x hx
  have hy : ∀ v, g v *ᵥ x ≠ 0 := fun v h0 => (hg.1 v) (Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, hx, h0⟩)
  choose u hu hz using fun v => GlobalTheory.IwaFam.exists_u v (g v *ᵥ x) (hy v)
  have hcol0 : ∀ v a, (u v * g v * h) a 0 = (u v *ᵥ (g v *ᵥ x)) a := by
    intro v a
    rw [Matrix.mulVec_mulVec, Matrix.mul_apply]
    simp only [hcol]
    rfl
  have hz' : ∀ v (i : Fin r), (u v * g v * h) i.succ 0 = 0 := fun v i => by rw [hcol0]; exact hz v i
  have hdetA : ∀ v, (u v * g v * h).det = (u v * g v * h) 0 0 * ((u v * g v * h).submatrix Fin.succ Fin.succ).det := by
    intro v
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [hz', Fin.succAbove_zero]
  have hdu : ∀ v, (u v).det ≠ 0 := fun v h0 => by
    have := (hu v).2; rw [h0, Valuation.map_zero] at this; exact zero_ne_one this
  have hdA : ∀ v, (u v * g v * h).det ≠ 0 := fun v => by
    rw [Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero (hdu v) (hg.1 v)) hdet
  have h00 : ∀ v, (u v * g v * h) 0 0 ≠ 0 := fun v h0 => hdA v (by rw [hdetA, h0, zero_mul])
  have hdS : ∀ v, ((u v * g v * h).submatrix Fin.succ Fin.succ).det ≠ 0 := fun v h0 => hdA v (by rw [hdetA, h0, mul_zero])

  have hov : ∀ v, ordVec v (g v *ᵥ x) = ord v ((u v * g v * h) 0 0) := by
    intro v
    obtain ⟨-, -, -, -, -, -, hmax, -, hnrm, -⟩ := GlobalTheory.T.functionFieldPlaceOrder_calculus k F v
    have hzne : u v *ᵥ (g v *ᵥ x) ≠ 0 := fun h0 => hdu v (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hy v, h0⟩)
    obtain ⟨i, hi, -, hoi, -⟩ := hmax _ _ hzne
    have hi0 : i = 0 := by
      induction i using Fin.cases with
      | zero => rfl
      | succ j => exact absurd (hz v j) hi
    subst hi0
    have e1 : ordVec v (g v *ᵥ x) = ordVec v (u v *ᵥ (g v *ᵥ x)) := by
      simp only [ordVec, hnrm _ _ _ (hu v)]
    rw [e1, hoi, hcol0]

  have hpt : ∀ v, ord v (g v).det + ord v h.det = ord v ((u v * g v * h) 0 0) + ord v ((u v * g v * h).submatrix Fin.succ Fin.succ).det := by
    intro v
    obtain ⟨hmul, -, -, hord1, -⟩ := GlobalTheory.T.functionFieldPlaceOrder_calculus k F v
    have e1 := hmul _ _ (h00 v) (hdS v)
    rw [← hdetA, Matrix.det_mul, Matrix.det_mul, hmul _ _ (mul_ne_zero (hdu v) (hg.1 v)) hdet,
      hmul _ _ (hdu v) (hg.1 v), (hord1 _ (hdu v)).1 (hu v).2, zero_add] at e1
    exact e1
  have fg : (Function.support fun v => ord v (g v).det).Finite := (GlobalTheory.T.admissibleAdelicMatrixFamily_orders_finite k F hF _ g hg).1
  have fh : (Function.support fun v : Place k F => ord v h.det).Finite := by
    refine (GlobalTheory.T.functionField_finite_support_sum_order_eq_zero k F hF _ hdet).1.subset fun v hv h1 => hv ?_
    exact ((GlobalTheory.T.functionFieldPlaceOrder_calculus k F v).2.2.2.1 _ hdet).1 h1
  have fc : (Function.support fun v => ord v ((u v * g v * h) 0 0)).Finite := by
    refine ((GlobalTheory.T.admissibleAdelicMatrixFamily_orders_finite k F hF _ g hg).2 x hx).1.subset fun v hv h1 => hv ?_
    show ord v ((u v * g v * h) 0 0) = 0
    rw [← hov, ordVec, h1]; simp
  have fd : (Function.support fun v => ord v ((u v * g v * h).submatrix Fin.succ Fin.succ).det).Finite := by
    refine ((fg.union fh).union fc).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc hv
    have := hpt v
    rw [hc.1.1, hc.1.2, hc.2] at this
    exact hv (by linarith)
  have hline : ∑ᶠ v, ord v ((u v * g v * h) 0 0) = degLine g x := by
    unfold degLine; exact finsum_congr fun v => (hov v).symm
  refine ⟨h, u, hdet, hu, hz', ⟨hdA, ?_⟩, ⟨hdS, ?_⟩, ?_, hline, ?_⟩
  · refine ((hg.2).union (GlobalTheory.IwaFam.unimod_ae hF h hdet)).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hv
    obtain ⟨-, -, -, -, -, -, -, -, -, hprod⟩ := GlobalTheory.T.functionFieldPlaceOrder_calculus k F v
    exact hv ((hprod _ _ _ ((hprod _ _ _ (hu v) hc.1).1) hc.2).1)
  · refine ((hg.2).union (GlobalTheory.IwaFam.unimod_ae hF h hdet)).subset fun v hv => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hv
    obtain ⟨-, -, -, -, -, -, -, -, -, hprod⟩ := GlobalTheory.T.functionFieldPlaceOrder_calculus k F v
    have hA := (hprod _ _ _ ((hprod _ _ _ (hu v) hc.1).1) hc.2).1
    refine hv ⟨fun i j => hA.1 i.succ j.succ, ?_⟩
    have e := hA.2
    rw [hdetA, Valuation.map_mul] at e
    exact GlobalTheory.IwaFam.eq_one_of_mul (hA.1 0 0)
      (GlobalTheory.IwaFam.val_det_le_one v _ fun i j => hA.1 i.succ j.succ) e
  · unfold deg
    rw [← hline, ← finsum_add_distrib fc fd, ← add_zero (∑ᶠ v, ord v (g v).det), ← (GlobalTheory.T.functionField_finite_support_sum_order_eq_zero k F hF _ hdet).2,
      ← finsum_add_distrib fg fh]
    exact finsum_congr hpt
  · intro b hb E _ _ _ _ _ ρ hρ w hw
    let h' := h.map (algebraMap F E)
    have hne : h' *ᵥ w ≠ 0 := fun h0 => by
      have e : h'.det = algebraMap F E h.det := (RingHom.map_det _ _).symm
      exact (map_ne_zero _).2 hdet (e ▸ Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, h0⟩)
    have e : degLine (pullAd ρ fun v => u v * g v * h) w = degLine (pullAd ρ g) (h' *ᵥ w) := by
      unfold degLine
      exact finsum_congr fun p => GlobalTheory.IwaFam.ordVec_pull ρ hρ u g (fun _ => h) hu p w
    rw [e]
    exact hb E ρ hρ _ hne
end GlobalTheory
