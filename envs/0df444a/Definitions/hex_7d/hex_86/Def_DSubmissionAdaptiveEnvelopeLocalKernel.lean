-- Prove2me | Definitions.hex_7d.hex_86.Def_DSubmissionAdaptiveEnvelopeLocalKernel
-- name    : DSubmissionAdaptiveEnvelopeLocalKernel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:54:47.195096+00:00
-- url     : https://prove2.me/theorems/7d8656ff-629b-534c-8b72-857edf4e7beb
-- title:
--   D module Submission.AdaptiveEnvelopeLocalKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_33.hex_cb.Def_DSubmissionAdaptiveEnvelopePolicy
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_4b.hex_8e.Def_DSubmissionRootFreePaintRAM
import Mathlib.Data.Nat.Choose.Bounds

/-! The adaptive Walsh solver can ask precisely for its local planned root.
Changing from the outer seed to that order costs polynomial work in k,
which is uniformly absorbed by the volume 2^k. -/
namespace OAI.PowerSaving.AdaptiveEnvelope
open AdaptiveDFT.AdaptiveWalshRecurrence RAM RAM.Ty Binary RAM.Bench Filter Asymptotics
noncomputable section

theorem local_dvd_seed (k : ℕ) : rootOrder k ∣ seedOrder k := by
  unfold rootOrder seedOrder
  split
  · exact one_dvd _
  · exact pow_dvd_pow _ (by have := queryCount_le k; omega)

lemma local_root {ι : Type} {m : Bool} {b : Bench m ι} {k : ι → ℕ}
    (hk : b.Grain k k) (hw : Small b.size fun i => 2^k i)
    (hz : b.Dry k sc fun i => seed (k i)) : b.Dry k sc fun i => root (rootOrder (k i)) := by
  have hsmall : Small b.size (fun i => seedOrder (k i)) :=
    ((Small.const _ 32).mul hw).mono fun i => by simp [seedOrder,pow_add,Nat.mul_comm]
  have hseed := (hk.add (Grain.wc 5)).twoPow ((Small.self k).add (Small.const _ 5)) hsmall
  have hroot := rootOrder_ram hk (Small.self k) hw
  have h := halveP (hseed.div hroot) (hk.add (Grain.wc 6))
    ((Small.self k).add (Small.const _ 6)) (fun i => ?_) hz
  · exact h.congr fun i => Spectral.root_factor (pow_pos (by decide : 0 < 2) _) (local_dvd_seed _)
  · refine lt_of_le_of_lt (Nat.div_le_self ..) ?_
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

lemma poly_width_le_volume (d k : ℕ) :
    (k+2)^d ≤ (d.factorial*2^(d+1))*2^k := by
  calc
    _ ≤ (k+2).ascFactorial d := Nat.pow_succ_le_ascFactorial _ _
    _ = d.factorial * (k+1+d).choose d := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ d.factorial * 2^(k+1+d) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [show k+1+d=d+1+k by omega, pow_add]; ring

abbrev LocalKernel (z : WidthRate) := ∀ (cl : Paint) (m : Bool) {ι : Type}
    (k : ι → ℕ) (v : ∀ i, Bits (k i) → ℂ),
    Can m (fun i => 2^k i) (p sc (simIn cl)) (bundle cl)
      (fun i => (root (rootOrder (k i)), givenBits cl (k i) (v i)))
      (fun i => (bits (k i)).tape (WalshBridge.walsh (k i) (v i)))
      (fun i => 2^k i * z.cost (k i))

theorem of_local_kernel {z : WidthRate} (h : LocalKernel z) : WalshBridge.Kernel.{0} z := by
  intro cl m ι k v
  let B i := 2^k i
  let W i := B i * z.cost (k i)
  let b : Bench m ι := ⟨B, p sc (simIn cl), fun i => (seed (k i), givenBits cl (k i) (v i))⟩
  have ks : Small B k := (Small.self B).mono fun i => Nat.lt_two_pow_self.le
  have hk : b.Nick k := ⟨Can.second.fst, ks⟩
  have hz : b.Moves (fun _ => 0) sc (fun i => seed (k i)) := Can.first
  obtain ⟨d, hd⟩ := local_root (hk.grain k) (Small.self B) (hz.dunes k)
  have hdom : Dom W (fun i => (k i + 2)^d) := by
    refine ⟨d.factorial*2^(d+1)+1, fun i => ?_⟩
    have hcut : B i ≤ W i := Nat.le_mul_of_pos_right _ (z.positive _)
    have hp := (poly_width_le_volume d (k i)).trans (Nat.mul_le_mul_left _ hcut)
    change (k i + 2)^d + 1 ≤ (d.factorial*2^(d+1)+1)*(W i+1)
    exact (Nat.add_le_add_right hp 1).trans (by rw [Nat.add_mul, Nat.mul_add]; omega)
  exact (Can.pair (hd.weaken hdom) Can.second).then_do (h cl m k v)

/-- One local planned-root Walsh solver implies one all-length scalar/index
DFT program at the displayed envelope, with a charged root receipt. -/
theorem dft_of_local_walsh {C : ℝ} (hc : 0 ≤ C) (h : LocalKernel (rate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] dftTime (2*C+2) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = order n :=
  dft_of_walsh hc (of_local_kernel h)

/-- The same two programs and the same work allowance satisfy all positive
exponent slacks simultaneously. -/
theorem dft_of_local_walsh_all_exponents {C : ℝ} (hc : 0 ≤ C) (h : LocalKernel (rate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] dftTime (2*C+2) ∧
      (∀ ε : ℝ, 0 < ε → (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n:ℝ) * (Real.log (n:ℝ))^(1/2 + ε))) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = order n := by
  obtain ⟨p, s, W, prog, work, receipt⟩ := dft_of_local_walsh hc h
  exact ⟨p, s, W, prog, work, fun ε he => work.trans (subpower (by linarith) he), receipt⟩

/-- One local Walsh solver at the weighted-cover rate gives one all-length
DFT solver. The witnesses precede all length and exponent quantifiers. -/
theorem dft_of_local_cover_walsh {C : ℝ} (hc : 0 ≤ C) (h : LocalKernel (coverRate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] coverTime (2*C+2) ∧
      (∀ ε : ℝ, 0 < ε → (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n:ℝ) * (Real.log (n:ℝ))^(1/2 + ε))) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = order n := by
  obtain ⟨p, s, W, prog, work, receipt⟩ := dft_of_cover_walsh hc (of_local_kernel h)
  exact ⟨p, s, W, prog, work, fun ε he => work.trans (coverTime_subpower (by linarith) he), receipt⟩

theorem dft_of_local_cover_walsh_margins {C : ℝ} (hc : 0 ≤ C)
    (h : LocalKernel (coverRate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (∀ D : ℝ, C < D → (fun n : ℕ => (W n : ℝ)) =O[atTop] coverTime D) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = order n :=
  dft_of_cover_walsh_margins hc (of_local_kernel h)

/-- A repair-free Walsh program receives only the bit width and a data tape. -/
abbrev RootFreeKernel (z : WidthRate) := ∀ (cl : Paint) (m : Bool) {ι : Type}
    (k : ι → ℕ) (v : ∀ i, Bits (k i) → ℂ),
    Can m (fun i => 2^k i) (p w (bundle cl)) (bundle cl)
      (fun i => (k i, (bits (k i)).tape (v i)))
      (fun i => (bits (k i)).tape (WalshBridge.walsh (k i) (v i)))
      (fun i => 2^k i * z.cost (k i))

/-- A single product-free, left-lane Walsh program and two constants must
work simultaneously for every width and every data tape in the canonical layout. -/
def UniformLeftKernel (z : WidthRate) : Prop :=
  ∃ (f : Prog false (p w (bundle .left)) (bundle .left)) (C d : ℕ),
    ∀ (k : ℕ) (v : Bits k → ℂ),
      (run f (k, (bits k).tape v)).OK ((bits k).tape (WalshBridge.walsh k v))
        (C * (2^k * z.cost k + 1)) ((2^k + 2)^d)

/-- Repainting the fixed program supplies all colors and both modes. Conversely,
one index family containing all inputs recovers a single left-lane witness. -/
theorem root_free_kernel_iff_uniform_left {z : WidthRate} :
    RootFreeKernel z ↔ UniformLeftKernel z := by
  constructor
  · intro h
    let Input := Σ k : ℕ, Bits k → ℂ
    obtain ⟨f,C,d,hf⟩ := h .left false (fun i : Input => i.1) (fun i => i.2)
    exact ⟨f,C,d,fun k v => by simpa [run, Bank.cap, Bank.closed] using hf ⟨k,v⟩⟩
  · rintro ⟨f,C,d,hf⟩ cl m ι k v
    apply AdaptiveDFT.RootFreePaintRAM.signal_can (k := k) cl m
    exact ⟨f,C,d,fun i => by simpa [run, Bank.cap, Bank.closed] using hf (k i) (v i)⟩


theorem dft_of_root_free_walsh_margins {C : ℝ} (hc : 0 ≤ C)
    (h : RootFreeKernel (coverRate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (∀ D : ℝ, C < D → (fun n : ℕ => (W n : ℝ)) =O[atTop] coverTime D) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = order n := by
  apply dft_of_cover_walsh_margins hc
  intro cl m ι k v
  exact (Can.second.fst.pair Can.second.snd.snd).then_do (h cl m k v)

/-- Specialization for an all-width repair-free Walsh coefficient below seven. -/
theorem dft_of_root_free_walsh_seven {C : ℝ} (hc : 0 ≤ C) (h7 : C < 7)
    (h : RootFreeKernel (coverRate C hc)) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] coverTime 7 ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = order n := by
  obtain ⟨p, s, W, prog, bounds, roots⟩ := dft_of_root_free_walsh_margins hc h
  exact ⟨p, s, W, prog, bounds 7 h7, roots⟩

/-- The tight repair-free recurrence coefficient transfers to the stated
all-length coefficient with the same official order and DFT program. -/
theorem dft_of_root_free_walsh_tight
    (h : RootFreeKernel (coverRate (6717/1000 : ℝ) (by norm_num))) :
    ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop] coverTime (168/25) ∧
      ∀ n : ℕ, 0 < n → (run planner n).val = order n := by
  obtain ⟨p, s, W, prog, bounds, roots⟩ :=
    dft_of_root_free_walsh_margins (C := 6717/1000) (by norm_num) h
  exact ⟨p, s, W, prog, bounds (168/25) (by norm_num), roots⟩

end
end OAI.PowerSaving.AdaptiveEnvelope


