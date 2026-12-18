-- Prove2me | solution 1 for ChoresWMMS.rescale_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:50:12.709937+00:00
-- url     : https://prove2.me/submissions/4c257269-d4da-4b88-a79f-74f7585d0e2d

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

namespace RSC

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem unfairness_scale (I J : Instance N M) (i : N) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : ∀ j, J.w j = a * I.w j) (hv : ∀ e, J.v i e = b * I.v i e) (A : M → N) :
    unfairness J i A = (b / a) * unfairness I i A := by
  unfold unfairness
  have hmono : Monotone (fun x : ℝ => (b / a) * x) :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (div_nonneg hb ha.le)
  rw [Finset.apply_sup'_eq_sup'_comp _ _ (fun x y => Monotone.map_sup hmono x y)]
  congr 1; ext j
  simp only [Function.comp, Instance.cost, hv, hw, ← Finset.mul_sum]
  field_simp

theorem wmms_scale (I J : Instance N M) (i : N) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : ∀ j, J.w j = a * I.w j) (hv : ∀ e, J.v i e = b * I.v i e) :
    WMMS J i = b * WMMS I i := by
  unfold WMMS
  simp only [unfairness_scale I J i a b ha hb hw hv]
  have hmono : Monotone (fun x : ℝ => (b / a) * x) :=
    fun x y hxy => mul_le_mul_of_nonneg_left hxy (div_nonneg hb ha.le)
  rw [show (fun A : M → N => b / a * unfairness I i A) = (fun x => b / a * x) ∘
    (fun A => unfairness I i A) from rfl,
    ← Finset.apply_inf'_eq_inf'_comp _ _ (fun x y => Monotone.map_inf hmono x y), hw i]
  field_simp



end RSC
end ChoresWMMS

open ChoresWMMS ChoresWMMS.RSC Finset in
theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (i : N) (hc : 0 < I.cost i univ)
    (h2 : WMMS I i = I.w i * I.cost i univ / ∑ l, I.w l) :
    (rescale I).Valid ∧ (rescale I).Normalized ∧ (rescale I).cost i univ = 1 ∧
    WMMS (rescale I) i = (rescale I).w i * (rescale I).cost i univ / ∑ l, (rescale I).w l ∧
    WMMS (rescale I) i = (rescale I).w i := by
  have hS : 0 < ∑ l, I.w l := Finset.sum_pos (fun l _ => hI.1 l) univ_nonempty
  have hval : (rescale I).Valid := by
    refine ⟨fun j => div_pos (hI.1 j) hS, fun k e => ?_⟩
    exact div_nonneg (hI.2 k e) (Finset.sum_nonneg (fun e _ => hI.2 k e))
  have hnorm : (rescale I).Normalized := by
    unfold Instance.Normalized
    simp only [rescale, ← Finset.sum_div]
    exact div_self hS.ne'
  have hcost : (rescale I).cost i univ = 1 := by
    unfold Instance.cost
    simp only [rescale, ← Finset.sum_div]
    exact div_self hc.ne'
  have hw : ∀ j, (rescale I).w j = (∑ l, I.w l)⁻¹ * I.w j := fun j => by
    simp [rescale, div_eq_inv_mul]
  have hv : ∀ e, (rescale I).v i e = (I.cost i univ)⁻¹ * I.v i e := fun e => by
    simp [rescale, div_eq_inv_mul]
  have hW := wmms_scale I (rescale I) i _ _ (inv_pos.mpr hS) (inv_nonneg.mpr hc.le) hw hv
  have hfin : WMMS (rescale I) i = (rescale I).w i := by
    rw [hW, h2, hw i]; field_simp
  refine ⟨hval, hnorm, hcost, ?_, hfin⟩
  rw [hfin, hcost, show ∑ l, (rescale I).w l = 1 from hnorm]; ring
