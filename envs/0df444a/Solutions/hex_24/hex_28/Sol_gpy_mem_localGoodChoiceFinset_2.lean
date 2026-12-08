-- Prove2me | solution 2 for gpy_mem_localGoodChoiceFinset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:20:22.434866+00:00
-- url     : https://prove2.me/submissions/143f5e35-6676-4375-a974-090437903244

import Mathlib
open Classical
theorem solution {k : ℕ} {h : Fin k → ℕ} {i : Fin k}
    {p : ℕ} {hd he : Prop} [Decidable hd] [Decidable he]
    {ab : Option (Fin k) × Option (Fin k)} :
    ab ∈ (Finset.univ : Finset (Option (Fin k) × Option (Fin k))).filter (fun ab =>
      (ab.1.isSome ↔ hd) ∧ (ab.2.isSome ↔ he) ∧
      (∀ j j', (ab.1 = some j ∨ ab.2 = some j) →
        (ab.1 = some j' ∨ ab.2 = some j') → h j ≡ h j' [MOD p]) ∧
      (∀ j, (ab.1 = some j ∨ ab.2 = some j) → ¬ h i ≡ h j [MOD p])) ↔
      (ab.1.isSome ↔ hd) ∧ (ab.2.isSome ↔ he) ∧
      (∀ j j', (ab.1 = some j ∨ ab.2 = some j) →
        (ab.1 = some j' ∨ ab.2 = some j') → h j ≡ h j' [MOD p]) ∧
      (∀ j, (ab.1 = some j ∨ ab.2 = some j) → ¬ h i ≡ h j [MOD p]) := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
