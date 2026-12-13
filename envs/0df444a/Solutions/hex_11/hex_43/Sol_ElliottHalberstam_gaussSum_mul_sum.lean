-- Prove2me | solution 1 for ElliottHalberstam.gaussSum_mul_sum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:28.982844+00:00
-- url     : https://prove2.me/submissions/94f52d89-eb1c-4178-a34c-f644b809752a

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

section
open Finset

namespace ElliottHalberstam

section zmod

variable {q : ℕ} [NeZero q]

theorem sum_stdAddChar_mul_char {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (k : ZMod q) :
    ∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) * χ j =
      χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar := by
  have h := hχ.fourierTransform_eq_inv_mul_gaussSum k
  rw [ZMod.dft_apply] at h
  simpa only [smul_eq_mul] using h

end zmod

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {κ : Type*}
    (t : Finset κ) (a : κ → ℂ) (c : κ → ZMod q) :
    gaussSum χ ZMod.stdAddChar * ∑ n ∈ t, a n * χ⁻¹ (-(c n)) =
      ∑ j : ZMod q, χ j * ∑ n ∈ t, a n * ZMod.stdAddChar (-(j * c n)) := by
  calc gaussSum χ ZMod.stdAddChar * ∑ n ∈ t, a n * χ⁻¹ (-(c n))
      = ∑ n ∈ t, a n * (χ⁻¹ (-(c n)) * gaussSum χ ZMod.stdAddChar) := by
        rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
    _ = ∑ n ∈ t, a n * ∑ j : ZMod q, ZMod.stdAddChar (-(j * c n)) * χ j := by
        simp_rw [sum_stdAddChar_mul_char hχ]
    _ = ∑ n ∈ t, ∑ j : ZMod q, χ j * (a n * ZMod.stdAddChar (-(j * c n))) :=
        sum_congr rfl fun n _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : ZMod q, ∑ n ∈ t, χ j * (a n * ZMod.stdAddChar (-(j * c n))) := sum_comm
    _ = ∑ j : ZMod q, χ j * ∑ n ∈ t, a n * ZMod.stdAddChar (-(j * c n)) :=
        sum_congr rfl fun j _ ↦ by rw [mul_sum]
