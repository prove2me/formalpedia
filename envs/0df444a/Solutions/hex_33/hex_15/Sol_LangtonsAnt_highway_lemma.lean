-- Prove2me | solution 1 for LangtonsAnt.highway_lemma
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:49.208922+00:00
-- url     : https://prove2.me/submissions/edeffd3d-96cf-4372-972e-d1d7a80ce1bd

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_f3.hex_34.Thm_LangtonsAnt_run_shift

/-
The Highway Lemma: if, inside a region `R` with `R + v ⊆ R`, the world after
one period is the old world shifted by `v`, and the ant did not leave `R`
during that period, then the ant's motion is periodic with drift `v` forever.
-/

namespace LangtonsAnt

/-! ### Cell arithmetic -/

/-! ### Translation covariance -/

/-! ### Locality -/

theorem Agree.symm {R : Cell → Prop} {s t : State} (h : Agree R s t) : Agree R t s :=
  ⟨h.pos.symm, h.dir.symm, fun z hz => (h.col z hz).symm⟩

/-! ### The induction -/

/-- If `R + v ⊆ R`, the translates of `R` are nested. -/
theorem shiftRegion_anti {R : Cell → Prop} {v : Cell} (hR : ∀ z, R z → R (z + v)) (k : Nat) :
    ∀ z, shiftRegion R v (k + 1) z → shiftRegion R v k z := by
  induction k with
  | zero =>
    intro z hz
    have := hR (z - v) hz
    rwa [Cell.sub_add_cancel] at this
  | succ k ih =>
    intro z hz
    exact ih (z - v) hz

/-- One period of the induction. `Q` is the current region and `Q'` its translate by `v`.
If the ant stays in `Q` for one period and the world after the period is the shifted
world on `Q'`, then the next period is the shifted copy of this one, and the same
two facts hold again, one period later, with `Q'` in the role of `Q`. -/
theorem next_period {P : Nat} {v : Cell} {Q Q' : Cell → Prop} {u : State}
    (hQ : ∀ z, Q' z ↔ Q (z - v))
    (path : ∀ j, j < P → Q (run j u).pos)
    (agree : Agree Q' (run P u) (shift v u)) :
    (∀ n, n ≤ P → (run n (run P u)).pos = (run n u).pos + v) ∧
    (∀ j, j < P → Q' (run j (run P u)).pos) ∧
    Agree Q' (run P (run P u)) (shift v (run P u)) := by
  -- The shifted ant stays in `Q'` during its period.
  have path' : ∀ j, j < P → Q' (run j (shift v u)).pos := by
    intro j hj
    rw [run_shift, hQ]
    simp only [shift, Cell.add_sub_cancel]
    exact path j hj
  -- So the real ant, which agrees with the shifted ant on `Q'`, copies it step by step.
  have copy : ∀ n, n ≤ P → Agree Q' (run n (shift v u)) (run n (run P u)) := by
    intro n hn
    exact agree.symm.run n (fun j hj => path' j (by omega))
  have pos : ∀ n, n ≤ P → (run n (run P u)).pos = (run n u).pos + v := by
    intro n hn
    have := (copy n hn).pos
    rw [run_shift] at this
    exact this.symm
  refine ⟨pos, ?_, ?_⟩
  · intro j hj
    rw [pos j (by omega), hQ, Cell.add_sub_cancel]
    exact path j hj
  · have := (copy P (Nat.le_refl P)).symm
    rwa [run_shift] at this

end LangtonsAnt

open LangtonsAnt in
theorem solution (s : State) (P : Nat) (v : Cell) (R : Cell → Prop)
    (hP : 0 < P)
    (hR : ∀ z, R z → R (z + v))
    (hpath : ∀ j, j < P → R (run j s).pos)
    (hdir : (run P s).dir = s.dir)
    (hpos : (run P s).pos = s.pos + v)
    (hcol : ∀ z, R z → (run P s).col (z + v) = s.col z) :
    ∀ n, (run (n + P) s).pos = (run n s).pos + v := by
  -- The invariant: after `k` periods, the hypotheses hold again on the `k`-th translate of `R`.
  have inv : ∀ k,
      (∀ j, j < P → shiftRegion R v k (run j (run (k * P) s)).pos) ∧
      Agree (shiftRegion R v (k + 1)) (run P (run (k * P) s)) (shift v (run (k * P) s)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa [run, shiftRegion] using hpath, ?_⟩
      simp only [Nat.zero_mul, run]
      refine ⟨hpos, hdir, ?_⟩
      intro z hz
      have := hcol (z - v) hz
      rw [Cell.sub_add_cancel] at this
      simpa [shift] using this
    | succ k ih =>
      have hk : (k + 1) * P = k * P + P := by rw [Nat.succ_mul]
      rw [hk, run_add]
      obtain ⟨_, path', agree'⟩ := next_period (fun z => Iff.rfl) ih.1 ih.2
      exact ⟨path', agree'.mono (shiftRegion_anti hR (k + 1))⟩
  -- Split `n` into whole periods plus a remainder.
  intro n
  obtain ⟨pos, _, _⟩ := next_period (fun z => Iff.rfl) (inv (n / P)).1 (inv (n / P)).2
  have hn : n = n / P * P + n % P := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n P).symm
  have hlt : n % P < P := Nat.mod_lt n hP
  have h := pos (n % P) (by omega)
  rw [← run_add, ← run_add, ← run_add] at h
  have e1 : n / P * P + (P + n % P) = n + P := by omega
  have e2 : n / P * P + n % P = n := by omega
  rwa [e1, e2] at h
