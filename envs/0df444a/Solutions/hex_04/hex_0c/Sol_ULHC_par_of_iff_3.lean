-- Prove2me | solution 3 for ULHC.par_of_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:32:08.947559+00:00
-- url     : https://prove2.me/submissions/375fca64-d2c4-443a-947f-ddd754d96564

import Definitions.hex_ff.hex_4b.Def_ULHC_Near
import Definitions.hex_b2.hex_ee.Def_ULHC_Touch
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {F : Finset Edge} {c : Pt} {s : Side} {k : ℕ}
  (hF : Deg2 V F) (hT : NoTypeIII V F) (hk : k % 2 = 0)
  (hcell : ∀ j ≤ k + 1, IsCell V (cellJ c s j)) (hpat : StripPat F c s (k + 2))
  (hsep : ¬ Conn F (back1 c s) (front1 c s))
  {z : Pt} {tf : Side} {m i i0 : ℕ} (hz : SigFrom F z tf m i0) (hi0 : i0 ≤ i) (hi : i < m)
theorem solution {a b : ℕ} (h : a % 2 = 1 ↔ b % 2 = 1) : a % 2 = b % 2 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
