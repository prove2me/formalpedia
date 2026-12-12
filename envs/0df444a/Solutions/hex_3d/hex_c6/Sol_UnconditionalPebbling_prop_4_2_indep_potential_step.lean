-- Prove2me | solution 1 for UnconditionalPebbling.prop_4_2_indep_potential_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:00:26.754626+00:00
-- url     : https://prove2.me/submissions/9e6a66d4-4709-4919-94fe-45c97a33d939

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_7b.hex_66.Thm_UnconditionalPebbling_natSum_weighted_step

open UnconditionalPebbling

theorem solution {n : Nat} {G : SimpleGraph n}
    (I : Nat → Bool) (hind : ∀ u v, u < n → v < n → G.adj u v → I u = true → I v = false)
    {c c' : Config} (hs : PebStep G c c') :
    (I hs.u = true ∧ indepWeight n I c' = indepWeight n I c) ∨
    (I hs.u = false ∧ I hs.v = true ∧ indepWeight n I c' + 3 = indepWeight n I c) ∨
    (I hs.u = false ∧ I hs.v = false ∧ indepWeight n I c' + 2 = indepWeight n I c) := by
  have hne : hs.u ≠ hs.v := fun h => G.loopless hs.u (h ▸ hs.hadj)
  have hw := natSum_weighted_step hs.hu hs.hv hne c (fun i => if I i then 1 else 2) hs.hge
  have hceq : indepWeight n I c' =
      natSum n (fun i => (if I i then 1 else 2) * moveCfg c hs.u hs.v i) := by
    unfold indepWeight
    apply natSum_congr; intro i hi; rw [hs.heq i hi]
  unfold moveCfg at hceq
  rw [← hceq] at hw
  cases huI : I hs.u
  · cases hvI : I hs.v
    · right; right; refine ⟨rfl, rfl, ?_⟩
      simp only [huI, hvI, Bool.false_eq_true, ↓reduceIte] at hw
      unfold indepWeight at *; omega
    · right; left; refine ⟨rfl, rfl, ?_⟩
      simp only [huI, hvI, Bool.false_eq_true, ↓reduceIte] at hw
      unfold indepWeight at *; omega
  · have hvI : I hs.v = false := hind hs.u hs.v hs.hu hs.hv hs.hadj huI
    left; refine ⟨rfl, ?_⟩
    simp only [huI, hvI, Bool.false_eq_true, ↓reduceIte] at hw
    unfold indepWeight at *; omega
