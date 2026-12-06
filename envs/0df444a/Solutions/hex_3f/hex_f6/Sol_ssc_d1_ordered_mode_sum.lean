-- Prove2me | solution 1 for ssc_d1_ordered_mode_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:06.80665+00:00
-- url     : https://prove2.me/submissions/2900b9b7-b6e0-4c76-ba4b-144444fb3b69

import Definitions.hex_61.hex_d2.Def_SscModeCodes
import Definitions.hex_d6.hex_39.Def_SscModeEnumeration
import Theorems.hex_fa.hex_0b.Thm_ssc_d1_visit_budget_sum

open Ssc.D1

theorem solution {R : Type} [AddCommMonoid R] {r n p : ℕ} {m : Fin r→Fin r→ℕ}
    (tier : ∀t s,Fin (m t s)→ℕ) (order : Fin n≃Σt,Incoming m t) (hp : 0<p) (term : ModeCode m p→R) :
    visitExponents (fun acc xs=>acc+term (readModeWord p order xs))
      (List.ofFn (fun i=>tier (order i).1 (order i).2.1 (order i).2.2)) (p-1) [] 0=
    (Finset.univ.filter (fun b : ModeCode m p=>codeWeight (fun t s z=>tier t s z+1) b<p)).sum term := by
  classical
  let w := fun t s z=>tier t s z+1
  let level := fun i : Fin n=>tier (order i).1 (order i).2.1 (order i).2.2
  let label := fun (x : Fin n → Fin (p+1)) (t : Fin r) (z : Ssc.D1.Incoming m t) =>
    x (order.symm ⟨t,z⟩)
  have cost (x : Fin n → Fin (p+1)) :
      Finset.univ.sum (fun i => (level i+1)*(x i).val) = Ssc.D1.codeWeight w (label x) := by
    let atSlot := fun z : Σ t, Ssc.D1.Incoming m t => w z.1 z.2.1 z.2.2 * (label x z.1 z.2).val
    calc
      _ = Finset.univ.sum atSlot := by
        apply Fintype.sum_equiv order
        intro i
        simp [level,w,label]
      _ = _ := by
        dsimp only [atSlot]
        rw [Fintype.sum_sigma]
        simp_rw [Fintype.sum_sigma]
        exact Finset.sum_comm
  have read (x : Fin n → Fin (p+1)) : Ssc.D1.readModeWord p order (List.ofFn (fun i => (x i).val)) =
      label x := by
    funext t z
    apply Fin.ext
    simp [Ssc.D1.readModeWord,label,(order.symm ⟨t,z⟩).isLt]
  rw [ssc_d1_visit_budget_sum hp level (fun xs=>term (readModeWord p order xs))]
  apply Finset.sum_bij (fun x _ => label x)
  · intro x hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (cost x) ▸ (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ same
    funext i
    have h := congrFun (congrFun same (order i).1) (order i).2
    simpa [label] using h
  · intro code hc
    let x := fun i : Fin n => code (order i).1 (order i).2
    have eq : label x = code := by
      funext t z
      exact congrArg (fun u : Σ t, Ssc.D1.Incoming m t => code u.1 u.2)
        (order.apply_symm_apply ⟨t,z⟩)
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,eq⟩
    rw [cost,eq]
    exact (Finset.mem_filter.mp hc).2
  · intro x _
    rw [read]
