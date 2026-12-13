-- Prove2me | Definitions.hex_6a.hex_32.Def_DSubmissionAdaptiveEnvelopeRoots
-- name    : DSubmissionAdaptiveEnvelopeRoots
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:44:56.690696+00:00
-- url     : https://prove2.me/theorems/6a320cb6-b4ce-5507-80dc-cf8381d74e5e
-- title:
--   D module Submission.AdaptiveEnvelopeRoots
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a5.hex_67.Def_DSubmissionReelMachinery

/-! A single dyadic extension contains the Fourier reduction's roots and a
primitive root of order 2^(k+5) at every binary width reached on the large
branch. The order program pays its complete length-dependent preparation. -/
namespace OAI.PowerSaving
open RAM RAM.Bench RAM.Ty Modulus
noncomputable section
namespace AdaptiveEnvelope

def seedOrder (k : ℕ) := 2 ^ (k+5)
def seed (k : ℕ) := root (seedOrder k)
def library (l : ℕ) : T (p sc (a sc)) := (Complex.I, Tape.tab (l+1) seed)

def largeOrder (n : ℕ) := (2*n)*(modulusAxes n).vol*seedOrder (axisBudget n)
def order (n : ℕ) := if IsLargeLen n then largeOrder n else n

lemma seedOrder_le (n : ℕ) (hn : 0 < n) : seedOrder (axisBudget n) ≤ 128*n := by
  unfold seedOrder
  rw [pow_add]
  nlinarith [stack_pow n hn]

theorem receipt (n : ℕ) (hn : 0 < n) : 0 < order n ∧ order n < 1024*n^3 := by
  unfold order
  split
  · have hv := (modulusAxes_spec n hn).upper
    have hl := (modulusAxes_spec n hn).lower
    have hp : 0 < seedOrder (axisBudget n) := pow_pos (by decide) _
    unfold largeOrder
    constructor
    · exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp
    · calc
        _ ≤ (2*n)*(modulusAxes n).vol*(128*n) := Nat.mul_le_mul_left _ (seedOrder_le n hn)
        _ < (2*n)*(4*n)*(128*n) := by gcongr
        _ = _ := by ring
  · exact ⟨hn, by have := Nat.le_self_pow (by decide : 3 ≠ 0) n; omega⟩

lemma old_dvd {n : ℕ} (h : IsLargeLen n) : largeWorkModulus n ∣ largeOrder n := by
  have hb := stack_above n
  have hg : 2^axisLogBound n ≤ n := h
  have hx : axisLogBound n ≤ axisBudget n :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (show axisLogBound n ≤ axisBudget n+5 by omega))

theorem seed_dvd {n k : ℕ} (h : k ≤ axisBudget n) : seedOrder k ∣ largeOrder n :=
  (pow_dvd_pow 2 (Nat.add_le_add_right h 5)).trans (dvd_mul_left _ _)

end AdaptiveEnvelope
namespace RAM.Bench
open AdaptiveEnvelope
universe U
variable {ι : Type U} {m : Bool} {b : Bench m ι} {S n : ι → ℕ}

lemma LenCtx.adaptiveOrder_grain (h : b.LenCtx S n) :
    b.Grain S fun i => order (n i) := by
  have hpow : Small b.size (fun i => seedOrder (S i)) :=
    ((Small.const _ 32).mul h.stackPow).mono fun i => by simp [seedOrder, pow_add, Nat.mul_comm]
  have hp := ((h.tidal.grain S).add (Grain.wc 5)).twoPow ((Small.self S).add (Small.const _ 5)) hpow
  have hg := h.num.grain S
  have hbig := ((((Grain.wc 2).mul hg).mul h.modulusAxes_lade.volL).mul hp)
  refine ⟨(Dry.branch h.portG.dry hbig.dry hg.dry).congr (fun i => ?_),
    ((Small.const _ 1024).mul (h.num.small.pow 3)).mono fun i => (receipt _ (h.pos i)).2.le⟩
  unfold order largeOrder
  by_cases hl : IsLargeLen (n i) <;> simp [hl, h.stack_eq, seedOrder]

lemma Nick.adaptiveOrder_moves (h : b.Nick n) (g : ∀ i, 0<n i) :
    ∃ d : ℕ, b.Moves (fun i => n i + (axisBudget (n i)+2)^d) w fun i => order (n i) := by
  obtain ⟨mv, ctx⟩ := h.axisBudget_moves g
  obtain ⟨d, hd⟩ := ctx.adaptiveOrder_grain.dry
  exact ⟨d, caseM (mv.weaken (Dom.of_le fun i => Nat.le_add_right _ _))
    (Can.mono hd fun i => Nat.le_add_left _ _)⟩

end RAM.Bench
end
end OAI.PowerSaving


