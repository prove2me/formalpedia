-- Prove2me | solution 1 for Erdos307.num_insert_two
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:54:17.412668+00:00
-- url     : https://prove2.me/submissions/61cce0f8-50dd-487a-b12a-d25151a82e6c

import Mathlib
import Definitions.hex_24.hex_2e.Def_E307_Basic

section
namespace Erdos307

open Finset

lemma num_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    num (insert p S) = p * num S + ∏ t ∈ S, t := by
  unfold num
  rw [sum_insert hp, erase_insert hp, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hne : s ≠ p := fun h => hp (h ▸ hs)
  rw [erase_insert_of_ne hne.symm, prod_insert (fun h => hp (mem_of_mem_erase h))]

end Erdos307
end

open Erdos307
open Finset
theorem solution {r : ℕ} {R : Finset ℕ} (hr : r ∉ R) :
    ((num (insert r R) : ℤ) + 2 * ∏ t ∈ insert r R, (t : ℤ) =
        r * ((num R : ℤ) + 2 * ∏ t ∈ R, (t : ℤ)) + ∏ t ∈ R, (t : ℤ)) ∧
    ((num (insert r R) : ℤ) - 2 * ∏ t ∈ insert r R, (t : ℤ) =
        r * ((num R : ℤ) - 2 * ∏ t ∈ R, (t : ℤ)) + ∏ t ∈ R, (t : ℤ)) := by
  rw [num_insert hr, prod_insert hr]
  push_cast
  constructor <;> ring
