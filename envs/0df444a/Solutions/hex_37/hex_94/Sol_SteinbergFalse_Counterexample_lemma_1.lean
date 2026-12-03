-- Prove2me | solution 1 for SteinbergFalse.Counterexample.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:58.34632+00:00
-- url     : https://prove2.me/submissions/cd88af7e-9cdd-4473-920d-1058f547a234

import Mathlib
import Definitions.hex_aa.hex_89.Def_SteinbergFalse_Counterexample_NoFourFiveCycle
import Definitions.hex_39.hex_e4.Def_SteinbergFalse_Counterexample_G1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace SteinbergFiniteCheck

open SteinbergFalse.Counterexample

instance : DecidableRel G1.Adj := by
  intro u v
  unfold G1
  change Decidable (s(u, v) ∈ _ ∧ u ≠ v)
  infer_instance

theorem four_walk_repeats :
    ∀ a b : Fin 15, G1.Adj a b →
      ∀ c : Fin 15, G1.Adj b c →
        ∀ d : Fin 15, G1.Adj c d → G1.Adj d a → a = c ∨ b = d := by
  decide +kernel

theorem five_walk_repeats :
    ∀ a b : Fin 15, G1.Adj a b →
      ∀ c : Fin 15, G1.Adj b c →
        ∀ d : Fin 15, G1.Adj c d →
          ∀ e : Fin 15, G1.Adj d e → G1.Adj e a →
            a = c ∨ a = d ∨ b = d ∨ b = e ∨ c = e := by
  decide +kernel

theorem no_four_five : NoFourFiveCycle G1 := by
  intro v p hp
  have hne (i j : ℕ) (hi : i < p.length) (hj : j < p.length) (hij : i ≠ j) :
      p.getVert i ≠ p.getVert j := by
    intro heq
    exact hij (hp.getVert_injOn'
      (by change i ≤ p.length - 1; omega)
      (by change j ≤ p.length - 1; omega) heq)
  constructor
  · intro hlen
    have hend : p.getVert 4 = p.getVert 0 := by
      simpa only [hlen, SimpleGraph.Walk.getVert_zero] using p.getVert_length
    have hlast : G1.Adj (p.getVert 3) (p.getVert 0) := by
      simpa only [hend] using p.adj_getVert_succ (i := 3) (by omega)
    rcases four_walk_repeats
      (p.getVert 0) (p.getVert 1) (p.adj_getVert_succ (i := 0) (by omega))
      (p.getVert 2) (p.adj_getVert_succ (i := 1) (by omega))
      (p.getVert 3) (p.adj_getVert_succ (i := 2) (by omega)) hlast with h | h
    · exact hne 0 2 (by omega) (by omega) (by decide) h
    · exact hne 1 3 (by omega) (by omega) (by decide) h
  · intro hlen
    have hend : p.getVert 5 = p.getVert 0 := by
      simpa only [hlen, SimpleGraph.Walk.getVert_zero] using p.getVert_length
    have hlast : G1.Adj (p.getVert 4) (p.getVert 0) := by
      simpa only [hend] using p.adj_getVert_succ (i := 4) (by omega)
    rcases five_walk_repeats
      (p.getVert 0) (p.getVert 1) (p.adj_getVert_succ (i := 0) (by omega))
      (p.getVert 2) (p.adj_getVert_succ (i := 1) (by omega))
      (p.getVert 3) (p.adj_getVert_succ (i := 2) (by omega))
      (p.getVert 4) (p.adj_getVert_succ (i := 3) (by omega)) hlast with h | h | h | h | h
    · exact hne 0 2 (by omega) (by omega) (by decide) h
    · exact hne 0 3 (by omega) (by omega) (by decide) h
    · exact hne 1 3 (by omega) (by omega) (by decide) h
    · exact hne 1 4 (by omega) (by omega) (by decide) h
    · exact hne 2 4 (by omega) (by omega) (by decide) h

theorem unique_third_color :
    ∀ x y z w : Fin 3, y ≠ z → x ≠ y → x ≠ z → w ≠ y → w ≠ z → w = x := by
  intro x y z w hyz hxy hxz hwy hwz
  apply Fin.ext
  omega

theorem no_monochromatic_contacts (C : G1.Coloring (Fin 3)) :
    ¬ (C G1.a = C G1.b ∧ C G1.b = C G1.c) := by
  rintro ⟨hab, hbc⟩
  have hac : C 0 = C 2 := hab.trans hbc
  have h0d : C 0 ≠ C 3 := by
    simpa only [hab] using C.valid (by decide : G1.Adj 1 3)
  have h0e : C 0 ≠ C 4 := by
    simpa only [hab] using C.valid (by decide : G1.Adj 1 4)
  have h0f : C 0 ≠ C 5 := C.valid (by decide : G1.Adj 0 5)
  have h0g : C 0 ≠ C 6 := C.valid (by decide : G1.Adj 0 6)
  have h0h : C 0 ≠ C 7 := by
    simpa only [← hac] using C.valid (by decide : G1.Adj 2 7)
  have h0i : C 0 ≠ C 8 := by
    simpa only [← hac] using C.valid (by decide : G1.Adj 2 8)
  have hde : C 3 ≠ C 4 := C.valid (by decide : G1.Adj 3 4)
  have hef : C 4 ≠ C 5 := C.valid (by decide : G1.Adj 4 5)
  have hfg : C 5 ≠ C 6 := C.valid (by decide : G1.Adj 5 6)
  have hgh : C 6 ≠ C 7 := C.valid (by decide : G1.Adj 6 7)
  have hhi : C 7 ≠ C 8 := C.valid (by decide : G1.Adj 7 8)
  have hf : C 5 = C 3 := unique_third_color (C 3) (C 0) (C 4) (C 5)
    h0e h0d.symm hde h0f.symm hef.symm
  have hg : C 6 = C 4 := unique_third_color (C 4) (C 0) (C 3) (C 6)
    h0d h0e.symm hde.symm h0g.symm (by simpa only [hf] using hfg.symm)
  have hh : C 7 = C 3 := unique_third_color (C 3) (C 0) (C 4) (C 7)
    h0e h0d.symm hde h0h.symm (by simpa only [hg] using hgh.symm)
  have hi : C 8 = C 4 := unique_third_color (C 4) (C 0) (C 3) (C 8)
    h0d h0e.symm hde.symm h0i.symm (by simpa only [hh] using hhi.symm)
  have hj : C 9 = C 0 := unique_third_color (C 0) (C 3) (C 4) (C 9)
    hde h0d h0e (C.valid (by decide : G1.Adj 3 9)).symm
    (by simpa only [hi] using (C.valid (by decide : G1.Adj 8 9)).symm)
  have hk : C 10 = C 0 := unique_third_color (C 0) (C 3) (C 4) (C 10)
    hde h0d h0e
    (by simpa only [hf] using (C.valid (by decide : G1.Adj 5 10)).symm)
    (C.valid (by decide : G1.Adj 4 10)).symm
  have hl : C 11 = C 0 := unique_third_color (C 0) (C 3) (C 4) (C 11)
    hde h0d h0e
    (by simpa only [hh] using (C.valid (by decide : G1.Adj 7 11)).symm)
    (by simpa only [hg] using (C.valid (by decide : G1.Adj 6 11)).symm)
  have h0m : C 0 ≠ C 12 := by
    simpa only [hj] using C.valid (by decide : G1.Adj 9 12)
  have h0n : C 0 ≠ C 13 := by
    simpa only [hk] using C.valid (by decide : G1.Adj 10 13)
  have h0o : C 0 ≠ C 14 := by
    simpa only [hl] using C.valid (by decide : G1.Adj 11 14)
  have hmn : C 12 ≠ C 13 := C.valid (by decide : G1.Adj 12 13)
  have hno : C 13 ≠ C 14 := C.valid (by decide : G1.Adj 13 14)
  have hmo : C 12 ≠ C 14 := C.valid (by decide : G1.Adj 12 14)
  exact hmo (unique_third_color (C 12) (C 0) (C 13) (C 14)
    h0n h0m.symm hmn h0o.symm hno.symm).symm

theorem potential_bound {V : Type*} (G : SimpleGraph V) (d : V → ℕ)
    (hstep : ∀ u v, G.Adj u v → d v ≤ d u + 1)
    {u v : V} (p : G.Walk u v) : d v ≤ d u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hs := hstep _ _ h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem dist_eq_of_potential {V : Type*} (G : SimpleGraph V) (d : V → ℕ)
    (hstep : ∀ u v, G.Adj u v → d v ≤ d u + 1)
    {u v : V} (p : G.Walk u v) (hu : d u = 0) (hv : d v = p.length) :
    G.dist u v = p.length := by
  apply le_antisymm (SimpleGraph.dist_le p)
  have hr : G.Reachable u v := ⟨p⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have h := potential_bound G d hstep q
  rw [hu, hv, zero_add, hq] at h
  exact h

def distanceA : Fin 15 → ℕ := ![0, 3, 3, 3, 2, 1, 1, 2, 3, 4, 2, 2, 4, 3, 3]
def distanceB : Fin 15 → ℕ := ![3, 0, 4, 1, 1, 2, 3, 4, 3, 2, 2, 4, 3, 3, 4]

theorem distanceA_step : ∀ u v : Fin 15, G1.Adj u v → distanceA v ≤ distanceA u + 1 := by
  decide +kernel

theorem distanceB_step : ∀ u v : Fin 15, G1.Adj u v → distanceB v ≤ distanceB u + 1 := by
  decide +kernel

def pathAB : G1.Walk G1.a G1.b :=
  .cons (by decide : G1.Adj 0 5)
    (.cons (by decide : G1.Adj 5 4) (.cons (by decide : G1.Adj 4 1) .nil))

def pathAC : G1.Walk G1.a G1.c :=
  .cons (by decide : G1.Adj 0 6)
    (.cons (by decide : G1.Adj 6 7) (.cons (by decide : G1.Adj 7 2) .nil))

def pathBC : G1.Walk G1.b G1.c :=
  .cons (by decide : G1.Adj 1 3) (.cons (by decide : G1.Adj 3 9)
    (.cons (by decide : G1.Adj 9 8) (.cons (by decide : G1.Adj 8 2) .nil)))

theorem distance_ab : G1.dist G1.a G1.b = 3 :=
  dist_eq_of_potential G1 distanceA distanceA_step pathAB rfl rfl

theorem distance_ac : G1.dist G1.a G1.c = 3 :=
  dist_eq_of_potential G1 distanceA distanceA_step pathAC rfl rfl

theorem distance_bc : G1.dist G1.b G1.c = 4 :=
  dist_eq_of_potential G1 distanceB distanceB_step pathBC rfl rfl

end SteinbergFiniteCheck

open SteinbergFalse.Counterexample SteinbergFiniteCheck

theorem solution :
    NoFourFiveCycle G1 ∧
      (∀ C : G1.Coloring (Fin 3), ¬ (C G1.a = C G1.b ∧ C G1.b = C G1.c)) ∧
      G1.dist G1.a G1.b = 3 ∧ G1.dist G1.a G1.c = 3 ∧ G1.dist G1.b G1.c = 4 := by
  exact ⟨no_four_five, no_monochromatic_contacts, distance_ab, distance_ac, distance_bc⟩

#print axioms solution
