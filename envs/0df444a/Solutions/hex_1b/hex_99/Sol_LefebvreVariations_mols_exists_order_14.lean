-- Prove2me | solution 1 for LefebvreVariations.mols_exists_order_14
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:07:08.978135+00:00
-- url     : https://prove2.me/submissions/3912a995-4c51-4c8e-8528-0cb473099dec

import Mathlib

namespace MOLS14

/-- Cell `(r, c)` holds `14 * L1(r, c) + L2(r, c)`, row-major. See `mols_14.json`. -/
def table : List ℕ :=
  [86, 182, 147, 41, 164, 121, 62, 130, 3, 82, 109, 173, 50, 15,
   65, 101, 183, 162, 55, 179, 136, 77, 145, 18, 84, 124, 6, 30,
   21, 80, 116, 184, 177, 69, 12, 151, 92, 160, 33, 99, 126, 45,
   141, 36, 95, 131, 185, 10, 83, 14, 166, 107, 175, 48, 114, 60,
   129, 156, 51, 110, 146, 186, 25, 97, 29, 168, 122, 8, 63, 75,
   78, 144, 171, 66, 112, 161, 187, 40, 111, 44, 1, 137, 23, 90,
   38, 93, 159, 4, 81, 127, 176, 188, 42, 125, 59, 16, 152, 105,
   154, 53, 108, 174, 19, 96, 142, 9, 189, 57, 139, 74, 31, 120,
   46, 169, 68, 123, 7, 34, 98, 157, 24, 190, 72, 153, 89, 135,
   104, 61, 2, 70, 138, 22, 49, 113, 172, 39, 191, 87, 167, 150,
   181, 119, 76, 17, 85, 140, 37, 64, 128, 5, 54, 192, 102, 165,
   117, 13, 134, 91, 32, 100, 155, 52, 79, 143, 20, 56, 193, 180,
   194, 132, 27, 149, 106, 47, 115, 170, 67, 94, 158, 35, 71, 0,
   11, 26, 28, 43, 58, 73, 88, 103, 118, 133, 148, 163, 178, 195]

def f (p : Fin 14 × Fin 14) : Fin 14 × Fin 14 :=
  let k := table.getD (14 * p.1.val + p.2.val) 0
  (Fin.ofNat 14 (k / 14), Fin.ofNat 14 k)

end MOLS14

open MOLS14 in
theorem solution :
    ∃ f : Fin 14 × Fin 14 → Fin 14 × Fin 14,
      Function.Injective f ∧
      (∀ r, Function.Injective fun c => (f (r, c)).1) ∧
      (∀ r, Function.Injective fun c => (f (r, c)).2) ∧
      (∀ c, Function.Injective fun r => (f (r, c)).1) ∧
      (∀ c, Function.Injective fun r => (f (r, c)).2) :=
  ⟨f, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
