-- Prove2me | solution 1 for P07ContractionShearAB23
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T17:14:36.192822+00:00
-- url     : https://prove2.me/submissions/a96845cb-fd04-49eb-856e-c8d20cf7480f

import Definitions.hex_a2.hex_fd.Def_P07ContractionShear
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FourForm.Normalize

theorem contraction_shear_a2 (g : Support → Field) (x : Fin 8 → Field)
    (s : Support) (b : Fin 8) (hb : b ∉ A) (c : Field) :
    contractionCoeffs (shear g 2 b c) x s =
      shear (contractionCoeffs g (vectorShear x 2 b c)) 2 b c s := by
  have htwo : (2 : Field) = 0 := by decide
  have hite (p : Prop) [Decidable p] (u v : Field) :
      (if p then 0 else u + v) = (if p then 0 else u) + (if p then 0 else v) := by
    split_ifs <;> simp
  by_cases hc : c = 0
  · simp [hc, shear, contractionCoeffs, vectorShear]
  · have hc1 : c = 1 := by
      have hd : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hd.resolve_left hc
    subst c
    by_cases h0 : (2 : Fin 8) ∈ s <;> by_cases hbs : b ∈ s <;>
      fin_cases b <;> simp_all [A, shear, contractionCoeffs, vectorShear, Fin.sum_univ_succ,
        Finset.insert_comm, Finset.erase_insert_of_ne]
    all_goals
      (try simp only [add_mul, hite]) <;> (try ring_nf) <;> (try simp [htwo])

theorem contraction_shear_a3 (g : Support → Field) (x : Fin 8 → Field)
    (s : Support) (b : Fin 8) (hb : b ∉ A) (c : Field) :
    contractionCoeffs (shear g 3 b c) x s =
      shear (contractionCoeffs g (vectorShear x 3 b c)) 3 b c s := by
  have htwo : (2 : Field) = 0 := by decide
  have hite (p : Prop) [Decidable p] (u v : Field) :
      (if p then 0 else u + v) = (if p then 0 else u) + (if p then 0 else v) := by
    split_ifs <;> simp
  by_cases hc : c = 0
  · simp [hc, shear, contractionCoeffs, vectorShear]
  · have hc1 : c = 1 := by
      have hd : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hd.resolve_left hc
    subst c
    by_cases h0 : (3 : Fin 8) ∈ s <;> by_cases hbs : b ∈ s <;>
      fin_cases b <;> simp_all [A, shear, contractionCoeffs, vectorShear, Fin.sum_univ_succ,
        Finset.insert_comm, Finset.erase_insert_of_ne]
    all_goals
      (try simp only [add_mul, hite]) <;> (try ring_nf) <;> (try simp [htwo])

end P07FourForm.Normalize

theorem solution : ∀ (g : P07FourForm.Normalize.Support → ZMod 2) (x : Fin 8 → ZMod 2)
    (s : P07FourForm.Normalize.Support) (a b : Fin 8) (c : ZMod 2)
    (ha : a = 2 ∨ a = 3) (hb : b ∉ P07FourForm.Normalize.A),
    P07FourForm.Normalize.contractionCoeffs (P07FourForm.Normalize.shear g a b c) x s =
      P07FourForm.Normalize.shear
        (P07FourForm.Normalize.contractionCoeffs g (P07FourForm.Normalize.vectorShear x a b c)) a b c s := by
  intro g x s a b c ha hb
  rcases ha with rfl | rfl
  · exact P07FourForm.Normalize.contraction_shear_a2 g x s b hb c
  · exact P07FourForm.Normalize.contraction_shear_a3 g x s b hb c

#print axioms solution
