-- Prove2me | solution 1 for Cycbp.lol_path_end
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:07:17.945728+00:00
-- url     : https://prove2.me/submissions/17cb390b-cd00-4d9f-bcc3-1686a1d20390

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_d9.hex_7b.Thm_Cycbp_IsPathFn_interior
import Theorems.hex_04.hex_e0.Thm_Cycbp_lol_forced

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Reversal. -/
theorem IsPathFn.reverse {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) :
    IsPathFn G k (fun i => f (k - 1 - i)) y x where
  pos := h.pos
  start := by simpa using h.stop
  stop := by simpa [Nat.sub_self] using h.start
  adj i hi := by
    have := h.adj (k - 1 - (i + 1)) (by omega)
    rw [show k - 1 - (i + 1) + 1 = k - 1 - i by omega] at this
    exact this.symm
  inj i j hi hj e := by
    have := h.inj _ _ (by omega) (by omega) e
    omega

/-- On exactly `k` vertices a `k`-vertex path visits every vertex. -/
theorem IsPathFn.surj [Fintype V] {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y)
    (hV : Fintype.card V = k) (v : V) : ∃ i, i < k ∧ f i = v := by
  let g : Fin k → V := fun i => f i
  have hg : Function.Injective g := fun i j e => Fin.ext (h.inj _ _ i.2 j.2 e)
  have hb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp [hV]⟩
  obtain ⟨i, hi⟩ := hb.2 v
  exact ⟨i, i.2, hi⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lollipop_adj {k : ℕ} {x y : Fin k} :
    (lollipop k).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)) :=
  Iff.rfl

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- In `L_k`, a `k`-path between non-adjacent vertices joins `p_k` to `p_1` or `p_2`. -/
theorem solution {k : ℕ} (hk : 5 ≤ k) {f : ℕ → Fin k} {x y : Fin k}
    (hf : IsPathFn (lollipop k) k f x y) :
    (x.val = k - 1 ∧ y.val ≤ 1) ∨ (y.val = k - 1 ∧ x.val ≤ 1) := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  -- the end vertex p_k (value k-1) has a single neighbour, so it is an end of the path
  obtain ⟨i, hi, hfi⟩ := hf.surj hV ⟨k - 1, by omega⟩
  have hend : i = 0 ∨ i = k - 1 := by
    by_contra hc
    push Not at hc
    have hint := hf.interior (i := i) (by omega) (by omega)
      (a := ⟨k - 2, by omega⟩) (b := ⟨k - 2, by omega⟩) (fun w hw => by
        rw [hfi, lollipop_adj] at hw
        left; ext; simp only at hw ⊢; omega)
    have e : f (i - 1) = f (i + 1) := by
      rcases hint with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    have := hf.inj _ _ (by omega) (by omega) e
    omega
  -- the other end: the vertex after the forced run p_k, …, p_3
  have last : ∀ {g : ℕ → Fin k} {z w : Fin k}, IsPathFn (lollipop k) k g z w → z.val = k - 1 →
      w.val ≤ 1 := by
    intro g z w hg hz
    have hforced := lol_forced hk hg hz
    by_contra hw
    push Not at hw
    have hwk := w.isLt
    have e := hforced (k - 1 - w.val) (by omega)
    have e' : g (k - 1 - w.val) = g (k - 1) := by
      rw [hg.stop]; ext; rw [e]; omega
    have := hg.inj _ _ (by omega) (by omega) e'
    omega
  rcases hend with rfl | rfl
  · left
    rw [hf.start] at hfi
    exact ⟨by rw [hfi], last hf (by rw [hfi])⟩
  · right
    rw [hf.stop] at hfi
    exact ⟨by rw [hfi], last hf.reverse (by rw [hfi])⟩
