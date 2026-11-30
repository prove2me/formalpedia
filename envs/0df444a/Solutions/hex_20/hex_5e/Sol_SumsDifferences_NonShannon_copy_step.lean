-- Prove2me | solution 1 for SumsDifferences.NonShannon.copy_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:51.632802+00:00
-- url     : https://prove2.me/submissions/d878d01e-1359-4381-a8b0-40cabe46c877

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_90.hex_6b.Thm_SumsDifferences_NonShannon_copyW_sum
public import Theorems.hex_e9.hex_d3.Thm_SumsDifferences_NonShannon_HS_copy_fst
public import Theorems.hex_d2.hex_1e.Thm_SumsDifferences_NonShannon_HS_copy_snd
public import Theorems.hex_db.hex_81.Thm_SumsDifferences_NonShannon_HS_copy_ci
public import Theorems.hex_80.hex_0d.Thm_SumsDifferences_NonShannon_copyW_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {ι : Type*} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : Fin 5 → ι → G) :
    ∃ (s' : Finset (ι × ι)) (p' : ι × ι → ℝ) (v' : Fin 5 → ι × ι → G),
      (∀ q ∈ s', 0 ≤ p' q) ∧ ∑ q ∈ s', p' q = 1 ∧
      (∀ S : Finset (Fin 5), (4 : Fin 5) ∉ S → HS s' p' v' S = HS s p v S) ∧
      (∀ S : Finset (Fin 5), S ⊆ {0, 1, 4} → HS s' p' v' S = HS s p v S) ∧
      HS s' p' v' {0, 1, 2, 3, 4} + HS s' p' v' {0, 1}
        = HS s' p' v' {0, 1, 2, 3} + HS s' p' v' {0, 1, 4} := by
  refine ⟨copySet s (keyAB v), copyW s p (keyAB v), copyFam v,
    fun q hq => copyW_nonneg hp _ hq, copyW_sum hp hsum _,
    fun S hS => HS_copy_fst hp v hS, fun S hS => HS_copy_snd hp v hS, ?_⟩
  have CI := HS_copy_ci hp v
  rw [HS_copy_fst hp v (S := {0, 1}) (by decide), HS_copy_fst hp v (S := {0, 1, 2, 3}) (by decide),
    HS_copy_snd hp v (S := {0, 1, 4}) (by decide)]
  exact CI
end SumsDifferences.NonShannon
