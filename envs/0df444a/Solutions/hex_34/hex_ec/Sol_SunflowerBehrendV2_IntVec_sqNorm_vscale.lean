-- Prove2me | solution 1 for SunflowerBehrendV2.IntVec.sqNorm_vscale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:52:46.999738+00:00
-- url     : https://prove2.me/submissions/62e9b56d-dbbc-45ee-9f9b-4c910e8efcfa

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (c : Int) {m : Nat} (x : IntVec m) :
    sqNorm (vscale c x) = c * c * sqNorm x := by
  induction x with
  | nil => simp [sqNorm, vscale, dot]
  | cons a rest ih =>
      unfold sqNorm at ih ⊢
      simp only [vscale, dot]
      rw [ih, Int.mul_add]
      have h1 : (c * a) * (c * a) = (c * c) * (a * a) := by
        calc (c * a) * (c * a)
            = c * (a * (c * a)) := Int.mul_assoc _ _ _
          _ = c * ((a * c) * a) := by rw [← Int.mul_assoc a]
          _ = c * ((c * a) * a) := by rw [Int.mul_comm a c]
          _ = c * (c * (a * a)) := by rw [Int.mul_assoc c]
          _ = (c * c) * (a * a) := (Int.mul_assoc _ _ _).symm
      rw [h1]
