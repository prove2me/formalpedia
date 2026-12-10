-- Prove2me | solution 1 for GongMSD.construction_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T00:29:54.249652+00:00
-- url     : https://prove2.me/submissions/81daa497-bdbc-4626-874e-d800e282c6e5

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
namespace GongMSD

theorem g45_inj (α : BinField 3) (hα : α ^ 3 = α + 1) : Function.Injective (rsPoints8 α) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [rsPoints8] at h ⊢ <;> grind

theorem g45_cons8 {F : Type*} (x : F) (f : Fin 8 → F) :
    (Fin.cons x f : Fin 9 → F) 8 = f 7 :=
  Fin.cons_succ (α := fun _ => F) _ _ (7 : Fin 8)

theorem g45_xgen (α : BinField 3) : IsXGenerator (mat45 α) 1 := by
  refine ⟨le_refl _, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e1 := congrFun hg (Fin.succ 0)
  have e8 := congrFun hg (Fin.succ 7)
  simp [mat45, rsPoints8, Fin.sum_univ_succ, g45_cons8] at e0 e1 e8
  intro i
  fin_cases i <;> simp <;> grind


theorem g45_eq41 (α : BinField 3) (hα : α ^ 3 = α + 1) : Eq41 (mat45 α) 1 := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [mat45, rsPoints8, Fin.sum_univ_succ] <;> grind

theorem g45_two_supp {F : Type*} [Field F] [DecidableEq F] (v : Fin 9 → F)
    (h : hammingNorm v ≤ 2) : ∃ i j : Fin 9, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  set s := Finset.univ.filter (fun i => v i ≠ 0) with hs
  have hc : s.card ≤ 2 := h
  have key : ∀ k, k ∉ s → v k = 0 := by
    intro k hk; simpa [hs] using hk
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs
    exact ⟨0, 0, fun k _ _ => key k (by simp [hcs])⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcs
    exact ⟨a, a, fun k hk _ => key k (by simp [ha, hk])⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hcs
    exact ⟨a, b, fun k hk hk' => key k (by simp [hab, hk, hk'])⟩

theorem g45_low {F : Type*} [Field F] [DecidableEq F] (p : Fin 8 → F)
    (hp : Function.Injective p) (v : Fin 9 → F)
    (h1 : v ⬝ᵥ (Fin.cons 1 p : Fin 9 → F) = 0)
    (h2 : v ⬝ᵥ (Fin.cons 0 (fun _ => 1) : Fin 9 → F) = 0)
    (h0 : v ⬝ᵥ (Fin.cons 0 (fun i => p i ^ 2) : Fin 9 → F) ≠ 0) : 3 ≤ hammingNorm v := by
  by_contra hlt
  obtain ⟨i, j, hij⟩ := g45_two_supp v (by omega)
  have hsum : ∀ w : Fin 9 → F, v ⬝ᵥ w = ∑ k ∈ ({i, j} : Finset (Fin 9)), v k * w k := by
    intro w
    rw [dotProduct]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hij k hk.1 hk.2]
  rw [hsum] at h1 h2 h0
  by_cases he : i = j
  · subst he
    simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton] at h1 h2 h0
    cases i using Fin.cases with
    | zero => simp_all
    | succ m => simp_all
  · rw [Finset.sum_pair he] at h1 h2 h0
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact he rfl
      | succ n => simp_all
    | succ m =>
      cases j using Fin.cases with
      | zero => simp_all
      | succ n =>
        simp only [Fin.cons_succ, mul_one] at h1 h2 h0
        have hmn : p m - p n ≠ 0 := sub_ne_zero.mpr (fun h => he (by rw [hp h]))
        have hb : v n.succ = - v m.succ := by linear_combination h2
        have ha : v m.succ = 0 := by
          have : v m.succ * (p m - p n) = 0 := by rw [hb] at h1; linear_combination h1
          exact (mul_eq_zero.mp this).resolve_right hmn
        apply h0
        rw [hb, ha]; ring

theorem g45_zdist (α : BinField 3) (hα : α ^ 3 = α + 1) : zDistance (mat45 α) 1 = 3 := by
  have r1 : mat45 α 1 = Fin.cons 1 (rsPoints8 α) := rfl
  have r2 : mat45 α 2 = Fin.cons 0 (fun _ => 1) := rfl
  have r0 : mat45 α 0 = Fin.cons 0 (fun i => rsPoints8 α i ^ 2) := rfl
  have m1 : mat45 α 1 ∈ stabSpace (mat45 α) 1 := Submodule.subset_span ⟨1, by decide, rfl⟩
  have m2 : mat45 α 2 ∈ stabSpace (mat45 α) 1 := Submodule.subset_span ⟨2, by decide, rfl⟩
  have m0 : mat45 α 0 ∈ rowSpace (mat45 α) := Submodule.subset_span ⟨0, rfl⟩
  apply le_antisymm
  · set v0 : Fin 9 → BinField 3 := ![1, 1, 0, 0, 0, 0, 0, 0, 1] with hv0
    have hS : IsOrthTo v0 (stabSpace (mat45 α) 1) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        fin_cases a
        · simp at ha
        · simp [hv0, mat45, rsPoints8, dotProduct, Fin.sum_univ_succ]
          exact CharTwo.add_self_eq_zero 1
        · simp [hv0, mat45, rsPoints8, dotProduct, Fin.sum_univ_succ]
          exact CharTwo.add_self_eq_zero 1
      | zero => simp
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
    have hL : ¬ IsOrthTo v0 (rowSpace (mat45 α)) := by
      intro h
      have := h _ m0
      simp [hv0, mat45, rsPoints8, dotProduct, Fin.sum_univ_succ] at this
    have hw : hammingNorm v0 = 3 := by
      have : Finset.univ.filter (fun k => v0 k ≠ 0) = ({0, 1, 8} : Finset (Fin 9)) := by
        ext k; fin_cases k <;> simp [hv0]
      rw [hammingNorm, this]; rfl
    refine (iInf_le _ v0).trans ((iInf_le _ hS).trans ((iInf_le _ hL).trans ?_))
    rw [hw]; rfl
  · refine le_iInf fun v => le_iInf fun hS => le_iInf fun hL => ?_
    have h1 := hS _ m1
    have h2 := hS _ m2
    rw [r1] at h1; rw [r2] at h2
    have h0 : v ⬝ᵥ (Fin.cons 0 (fun i => rsPoints8 α i ^ 2) : Fin 9 → BinField 3) ≠ 0 := by
      intro h0
      apply hL
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        fin_cases a
        · exact h0
        · exact h1
        · exact h2
      | zero => simp
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
    exact_mod_cast g45_low _ (g45_inj α hα) v h1 h2 h0

end GongMSD

open GongMSD in
theorem solution (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat45 α) 1 ∧ Eq41 (mat45 α) 1 ∧ zDistance (mat45 α) 1 = 3 :=
  ⟨g45_xgen α, g45_eq41 α hα, g45_zdist α hα⟩
