-- Prove2me | solution 1 for SpikedWishart.LastPassage.eq_313
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:41.57338+00:00
-- url     : https://prove2.me/submissions/e4ff81bb-5470-4160-9fbf-30779c7734f8

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_3c.hex_a8.Def_SpikedWishart_LastPassage_LPP

open SpikedWishart.LastPassage
set_option autoImplicit false
namespace LastPassageProof
variable {N M : ℕ}

private def step (x y : Fin N × Fin M) : Prop :=
  (y.1.val = x.1.val + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2.val = x.2.val + 1)

private def valid (a : Fin N) (b : Fin M) {n : ℕ} (p : Fin (n+1) → Fin N × Fin M) : Prop :=
  (p 0).1.val = 0 ∧ (p 0).2.val = 0 ∧ p (Fin.last _) = (a, b) ∧
    ∀ k : Fin n, step (p k.castSucc) (p k.succ)

private theorem existsPath (a : Fin N) (b : Fin M) : Nonempty (UpRightPath a b) := by
  let p : Fin (a.val + b.val + 1) → Fin N × Fin M :=
    fun i => (⟨min i.val a.val, by omega⟩, ⟨i.val - a.val, by omega⟩)
  refine ⟨⟨p, ?_, ?_, ?_, ?_⟩⟩
  · simp [p]
  · simp [p]
  · ext <;> simp [p]
  · intro i
    by_cases hi : i.val < a.val
    · left
      constructor
      · simp only [p, Fin.val_succ, Fin.val_castSucc]; omega
      · apply Fin.ext
        simp only [p, Fin.val_succ, Fin.val_castSucc]; omega
    · right
      constructor
      · apply Fin.ext
        simp only [p, Fin.val_succ, Fin.val_castSucc]; omega
      · simp only [p, Fin.val_succ, Fin.val_castSucc]; omega

private theorem pathBound (X : Fin N → Fin M → ℝ) (a : Fin N) (b : Fin M)
    {n : ℕ} (hlen : n = a.val + b.val)
    (p : Fin (n+1) → Fin N × Fin M) (hp : valid a b p) :
    ∑ k, X (p k).1 (p k).2 ≤ lpp X a b := by
  subst n
  let q : UpRightPath a b := ⟨p, hp⟩
  exact le_ciSup (f := fun r : UpRightPath a b => ∑ k, X (r.1 k).1 (r.1 k).2)
    ((Set.finite_range _).bddAbove) q

private theorem appendBound (X : Fin N → Fin M → ℝ) (a u : Fin N) (b v : Fin M)
    (h : step (u,v) (a,b)) : lpp X u v + X a b ≤ lpp X a b := by
  have hlen : u.val + v.val + 1 = a.val + b.val := by
    simp only [step] at h
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
  let _ := existsPath u v
  apply (le_sub_iff_add_le).mp
  unfold lpp
  apply ciSup_le
  intro q
  apply (le_sub_iff_add_le).mpr
  let p : Fin (u.val + v.val + 1 + 1) → Fin N × Fin M := Fin.snoc q.1 (a,b)
  have hcast (i : Fin (u.val + v.val + 1)) : p i.castSucc = q.1 i :=
    Fin.snoc_castSucc _ _ _
  have hlast : p (Fin.last _) = (a,b) := Fin.snoc_last _ _
  have hv : valid a b p := by
    have hzero : p 0 = q.1 0 := hcast 0
    refine ⟨by rw [hzero]; exact q.2.1, by rw [hzero]; exact q.2.2.1, hlast, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change step (p (Fin.last _).castSucc) (p (Fin.last _))
      rw [hlast, hcast, q.2.2.2.1]
      exact h
    · change step (p j.castSucc.castSucc) (p j.succ.castSucc)
      rw [hcast, hcast]
      exact q.2.2.2.2 j
  have hb := pathBound X a b hlen p hv
  rw [Fin.sum_univ_castSucc] at hb
  simp only [hcast, hlast] at hb
  exact hb

private theorem trimBound (X : Fin N → Fin M → ℝ) (a : Fin N) (b : Fin M)
    (ha : 0 < a.val) (hb : 0 < b.val) {n : ℕ} (hlen : n+1 = a.val+b.val)
    (p : Fin (n+1+1) → Fin N × Fin M) (hp : valid a b p) :
    ∑ k, X (p k).1 (p k).2 ≤
      max (lpp X ⟨a.val-1, by omega⟩ b) (lpp X a ⟨b.val-1, by omega⟩) + X a b := by
  let q := fun i : Fin (n+1) => p i.castSucc
  have hlast : p (Fin.last _) = (a,b) := hp.2.2.1
  have hstep : step (q (Fin.last _)) (p (Fin.last _)) := hp.2.2.2 (Fin.last _)
  rw [hlast] at hstep
  have hvalid (u : Fin N) (v : Fin M) (he : q (Fin.last _) = (u,v)) : valid u v q :=
    ⟨hp.1,hp.2.1,he,fun i => hp.2.2.2 i.castSucc⟩
  rw [Fin.sum_univ_castSucc, hlast]
  apply add_le_add_left
  rcases hstep with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · apply le_max_of_le_left
    have he : q (Fin.last _) = (⟨a.val-1, by omega⟩,b) :=
      Prod.ext (Fin.ext (show (q (Fin.last _)).1.val = a.val - 1 from by
        change a.val = (q (Fin.last _)).1.val + 1 at h1
        omega)) h2.symm
    exact pathBound X _ _ (by dsimp; omega) q (hvalid _ _ he)
  · apply le_max_of_le_right
    have he : q (Fin.last _) = (a,⟨b.val-1, by omega⟩) :=
      Prod.ext h1.symm (Fin.ext (show (q (Fin.last _)).2.val = b.val - 1 from by
        change b.val = (q (Fin.last _)).2.val + 1 at h2
        omega))
    exact pathBound X _ _ (by dsimp; omega) q (hvalid _ _ he)

private theorem upper (X : Fin N → Fin M → ℝ) (a : Fin N) (b : Fin M)
    (ha : 0 < a.val) (hb : 0 < b.val) {n : ℕ} (hlen : n = a.val+b.val)
    (p : Fin (n+1) → Fin N × Fin M) (hp : valid a b p) :
    ∑ k, X (p k).1 (p k).2 ≤
      max (lpp X ⟨a.val-1, by omega⟩ b) (lpp X a ⟨b.val-1, by omega⟩) + X a b := by
  cases n with
  | zero => omega
  | succ n => exact trimBound X a b ha hb hlen p hp
end LastPassageProof

open LastPassageProof
theorem solution {N M : ℕ} (X : Fin N → Fin M → ℝ) (a : Fin N) (b : Fin M)
    (ha : 0 < (a : ℕ)) (hb : 0 < (b : ℕ)) :
    lpp X a b =
      max (lpp X ⟨(a : ℕ) - 1, by omega⟩ b) (lpp X a ⟨(b : ℕ) - 1, by omega⟩) + X a b := by
  apply le_antisymm
  · let _ := existsPath a b
    unfold lpp
    apply ciSup_le
    exact fun p => upper X a b ha hb rfl p.1 p.2
  · rw [← max_add_add_right]
    apply max_le
    · exact appendBound X a _ b _ (.inl ⟨by dsimp; omega, rfl⟩)
    · exact appendBound X a _ b _ (.inr ⟨rfl, by dsimp; omega⟩)
