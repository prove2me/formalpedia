-- Prove2me | solution 1 for OrientedLatticeShift.continuous_number
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T07:48:38.404705+00:00
-- url     : https://prove2.me/submissions/c6aa7711-3d7b-4e97-b790-b2a3a493001b

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
import Mathlib.Data.Fin.Tuple.Basic
import Theorems.hex_06.hex_a7.Thm_OrientedLatticeShift_plane_lower
import Theorems.hex_d4.hex_52.Thm_OrientedLatticeShift_plane_upper
import Theorems.hex_cf.hex_58.Thm_OrientedLatticeShift_three_lower
import Theorems.hex_a6.hex_9b.Thm_OrientedLatticeShift_higher_upper

set_option autoImplicit false

namespace OrientedLatticeShift

variable {d k : ℕ}

/-- Place the configuration on the slice with first coordinate zero. -/
def zeroExt (x : Config d) : Config (d + 1) :=
  fun h => if h 0 = 0 then x (fun i => h i.succ) else 0

theorem nonzero_config (hd : 0 < d) (x : FreePart d) : ∃ h, x.val h ≠ 0 := by
  by_contra! hx
  let i : Fin d := ⟨0, hd⟩
  have hi : basis i = 0 := x.property _ (by
    funext g
    change x.val (g + basis i) = x.val g
    rw [hx, hx])
  have hi' := congrFun hi i
  simp [basis] at hi'

theorem free_zeroExt (hd : 0 < d) (x : FreePart d) : Free (zeroExt x.val) := by
  intro g hg
  have h0 : g 0 = 0 := by
    by_contra h
    obtain ⟨v, hv⟩ := nonzero_config hd x
    have e := congrFun hg (Fin.cons (0 : ℤ) v)
    simp [shift, zeroExt, h] at e
    exact hv e.symm
  have ht : (fun i : Fin d => g i.succ) = 0 := by
    apply x.property
    funext v
    have e := congrFun hg (Fin.cons (0 : ℤ) v)
    simpa [shift, zeroExt, h0, Pi.add_def] using e
  funext i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun ht j

def includeFree (hd : 0 < d) (x : FreePart d) : FreePart (d + 1) :=
  ⟨zeroExt x.val, free_zeroExt hd x⟩

theorem continuous_includeFree (hd : 0 < d) : Continuous (includeFree hd) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  by_cases h : v 0 = 0
  · simpa [zeroExt, h, Function.comp_def] using ((continuous_apply (fun i : Fin d => v i.succ)).comp
        (continuous_subtype_val : Continuous (fun x : FreePart d => x.val)))
  · simpa [zeroExt, h] using (continuous_const : Continuous (fun _ : FreePart d => (0 : Fin 2)))

theorem includeFree_arc (hd : 0 < d) {x y : FreePart d} (hxy : Arc x y) :
    Arc (includeFree hd x) (includeFree hd y) := by
  obtain ⟨i, rfl⟩ := hxy
  refine ⟨i.succ, Subtype.ext ?_⟩
  funext v
  simp [includeFree, zeroExt, translate, shift, basis, Pi.add_def, Ne.symm (Fin.succ_ne_zero i)]

theorem restrict_continuous (hd : 0 < d) (h : HasContinuous (d + 1) k) : HasContinuous d k := by
  obtain ⟨R, hR, c, hc, he⟩ := h
  refine ⟨R, hR, c ∘ includeFree hd, hc.comp (continuous_includeFree hd), ?_⟩
  exact fun x y hxy => he _ _ (includeFree_arc hd hxy)

theorem reduce_to_three (hd : 3 ≤ d) (h : HasContinuous d k) : HasContinuous 3 k := by
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact ih (restrict_continuous (by omega) h)

theorem continuous_from_milestones
    (lower2 : ∀ k, HasContinuous 2 k → 7 ≤ k)
    (upper2 : ContinuousTo 2 R7)
    (lower3 : ∀ k, HasContinuous 3 k → 8 ≤ k)
    (upper : ∀ n, 3 ≤ n → ContinuousTo n T8)
    (n : ℕ) (hn : 1 < n) :
    IsLeast {j : ℕ | HasContinuous n j} (if n = 2 then 7 else 8) := by
  by_cases h : n = 2
  · subst n
    rw [if_pos rfl]
    exact ⟨⟨R7, oriented_R7, upper2⟩, fun _ hc => lower2 _ hc⟩
  · rw [if_neg h]
    have hn3 : 3 ≤ n := by omega
    exact ⟨⟨T8, oriented_T8, upper _ hn3⟩, fun _ hc => lower3 _ (reduce_to_three hn3 hc)⟩

end OrientedLatticeShift

open OrientedLatticeShift

theorem solution (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasContinuous d k} (if d = 2 then 7 else 8) :=
  continuous_from_milestones plane_lower plane_upper three_lower higher_upper d hd
