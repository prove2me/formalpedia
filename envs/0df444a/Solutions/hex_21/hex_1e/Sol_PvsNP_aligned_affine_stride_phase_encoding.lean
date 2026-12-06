-- Prove2me | solution 1 for PvsNP.aligned_affine_stride_phase_encoding
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:16:28.293633+00:00
-- url     : https://prove2.me/submissions/421804f3-746b-4bad-8068-75712175ea46

import Mathlib

set_option autoImplicit false

namespace PvsNP.DyadicAffineWindows

variable {A : Type*}

def blockAgrees (left right : ℕ → A) (width a b : ℕ) : Prop :=
  ∀ i < width, left (a * width + i) = right (b * width + i)

/-- Two adjacent source words and an equal local offset determine a
sample window. The time indices and source starts may differ. -/
theorem samples_agree_from_two_blocks (left right : ℕ → A) (width a b offset shift : ℕ)
    (offsetBound : offset < width) (shiftBound : shift < width)
    (first : blockAgrees left right width a b)
    (next : blockAgrees left right width (a + 1) (b + 1)) :
    left (a * width + offset + shift) = right (b * width + offset + shift) := by
  by_cases stays : offset + shift < width
  · simpa only [Nat.add_assoc] using first (offset + shift) stays
  · have localBound : offset + shift - width < width := by omega
    have hl : a * width + offset + shift =
        (a + 1) * width + (offset + shift - width) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hr : b * width + offset + shift =
        (b + 1) * width + (offset + shift - width) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hl, hr]
    exact next _ localBound

theorem affine_window_span {stride samples block : ℕ} (blockPositive : 0 < block)
    (cap : stride * samples ≤ block) {i : ℕ} (index : i < samples) :
    stride * i < block := by
  rcases Nat.eq_zero_or_pos stride with zero | positive
  · simpa [zero] using blockPositive
  · exact (Nat.mul_lt_mul_of_pos_left index positive).trans_le cap

/-- Reducing a physical start address modulo a tape block leaves the
prescribed residue modulo the base. -/
theorem affine_phase_residue (base phases drift origin index : ℕ)
    (basePositive : 0 < base) (phasePositive : 0 < phases) :
    let offset := (origin + (drift * index) * base) % (base * phases)
    offset = offset / base * base + origin % base ∧ offset / base < phases := by
  dsimp only
  let x := (origin + (drift * index) * base) % (base * phases)
  change x = x / base * base + origin % base ∧ x / base < phases
  have reduced : x % base = origin % base := by
    change ((origin + (drift * index) * base) % (base * phases)) % base = origin % base
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    simp
  have within : x < base * phases := Nat.mod_lt _ (Nat.mul_pos basePositive phasePositive)
  refine ⟨?_, ?_⟩
  · have divided := Nat.mod_add_div x base
    rw [reduced, Nat.mul_comm base, Nat.add_comm] at divided
    exact divided.symm
  · exact (Nat.div_lt_iff_lt_mul basePositive).2 (by simpa only [Nat.mul_comm] using within)

/-- For a fixed stride, all possible offsets have one common inner
remainder and a bounded phase quotient. -/
theorem aligned_stride_phase_encoding (factor timeWidth oddPart phases origin index : ℕ)
    (factorPositive : 0 < factor) (timePositive : 0 < timeWidth)
    (phasePositive : 0 < phases) :
    let base := factor * timeWidth
    let offset := (origin + (factor * oddPart) * (timeWidth * index)) % (base * phases)
    ∃ q < phases, offset = q * base + origin % base := by
  dsimp only
  rw [show (factor * oddPart) * (timeWidth * index) =
      (oddPart * index) * (factor * timeWidth) by ac_rfl]
  obtain ⟨shape, bound⟩ :=
    affine_phase_residue (factor * timeWidth) phases oddPart origin index
      (Nat.mul_pos factorPositive timePositive) phasePositive
  exact ⟨_, bound, shape⟩

/-- A child of a sampled window starts early enough that its pair of
source nodes occurs among the four halves of its parent's source pair. -/
theorem child_window_fits_four_ancestors (half offset advance : ℕ)
    (positive : 0 < half) (offsetBound : offset < 2 * half)
    (advanceBound : advance ≤ half) :
    (offset + advance) / half + 1 < 4 := by
  have lt : offset + advance < 3 * half := by omega
  have cut : (offset + advance) / half < 3 :=
    (Nat.div_lt_iff_lt_mul positive).2 (by simpa only [Nat.mul_comm] using lt)
  omega

/-- A large odd stride through a simple periodic tape can expose modular addition. -/
theorem stride_shear_middle_digit (radix x y : ℕ) (positive : 0 < radix) (yBound : y < radix) :
    (((radix + 1) * (x * radix + y)) / radix) % radix = (x + y) % radix := by
  have shape : (radix + 1) * (x * radix + y) =
      y + (x + y + x * radix) * radix := by ring
  rw [shape, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt yBound, Nat.zero_add]
  simp

def middleZero (radix address : ℕ) : Bool :=
  decide (address / radix % radix = 0)

theorem middle_zero_sampled_blocks {radix : ℕ} (positive : 0 < radix) :
    Function.Injective (fun x : Fin radix => fun y : Fin radix =>
      middleZero radix ((radix + 1) * (x.val * radix + y.val))) := by
  intro x x' same
  let y : Fin radix := ⟨(radix - x.val) % radix, Nat.mod_lt _ positive⟩
  have h := congrFun same y
  simp only [middleZero, stride_shear_middle_digit _ _ _ positive y.isLt] at h
  have matched : (x.val + y.val) % radix = 0 := by
    change (x.val + (radix - x.val) % radix) % radix = 0
    rw [Nat.add_mod_mod, Nat.add_sub_of_le x.isLt.le, Nat.mod_self]
  have other : (x'.val + y.val) % radix = 0 := by
    have accept : decide ((x'.val + y.val) % radix = 0) = true :=
      h.symm.trans (decide_eq_true matched)
    exact of_decide_eq_true accept
  have agrees : x.val + y.val ≡ x'.val + y.val [MOD radix] := matched.trans other.symm
  have base : x.val ≡ x'.val [MOD radix] := Nat.ModEq.add_right_cancel' y.val agrees
  exact Fin.ext (by
    unfold Nat.ModEq at base
    simpa only [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt] using base)

end PvsNP.DyadicAffineWindows

theorem solution (factor timeWidth oddPart phases origin index : ℕ)
    (factorPositive : 0 < factor) (timePositive : 0 < timeWidth) (phasePositive : 0 < phases) :
    let base := factor * timeWidth
    let offset := (origin + (factor * oddPart) * (timeWidth * index)) % (base * phases)
    ∃ q < phases, offset = q * base + origin % base := by
  exact PvsNP.DyadicAffineWindows.aligned_stride_phase_encoding factor timeWidth oddPart phases origin index factorPositive timePositive phasePositive
