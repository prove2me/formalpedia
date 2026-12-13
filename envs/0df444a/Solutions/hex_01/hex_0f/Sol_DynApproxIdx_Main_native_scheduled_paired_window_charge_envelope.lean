-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_paired_window_charge_envelope
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T23:19:37.22299+00:00
-- url     : https://prove2.me/submissions/a7b87f6a-d1f2-4faf-9031-16c54edde2a5

import Definitions.hex_5b.hex_13.Def_DynApproxIdx_Main_NativeScheduledPairedWindowChargeEnvelope
import Theorems.hex_e2.hex_a7.Thm_DynApproxIdx_Main_native_paired_window_charge_envelope
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size

open DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch
open NativePairedWindowChargeEnvelope NativePublishedOldCount NativeReadyWindowSize
open NativeScheduledPairedWindowChargeEnvelope

theorem solution : NativeScheduledPairedWindowChargeEnvelope.Spec := by
  intro bits σ B top root H rawOld rawNew e x y w side t L c words start root' L' g d
    hold hnew hpub hNext hOldText hNewText hedge
  let M := count (t 0) + H*(rawOld + 2*H + 2) + rawOld + rawNew + 4*H + 4
  have hcount : ∀ j, j < H → count (t j) ≤ count (t 0) + j*(rawOld + 2*H + 2) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        have hjlt : j < H := by omega
        have hprev := ih hjlt
        have hready := hold j hjlt
        have hpublished := hpub j hjlt
        have hstep := native_published_old_count σ B top root (e j) (x j)
          (w j) (side j) (t j) (L j) (c j) hready
          (words j) (start j) (root' j) (L' j) (g j) (d j) hpublished
        have hsize := native_ready_window_size σ B top root .old (e j) (x j)
          (w j) (side j) (t j) (L j) (c j) hready
        have htext := hOldText j hjlt
        rcases hedge j hjlt with ⟨hlower, hupper⟩
        have hOldBound : (x j).size (e j) ≤ rawOld + 2*H + 2 := by omega
        have hnext := hNext j (by omega)
        rw [hnext]
        calc
          count (pack (t j) ((x j).rows (e j) (side j))).2 ≤ count (t j) + (x j).size (e j) := hstep
          _ ≤ (count (t 0) + j*(rawOld + 2*H + 2)) + (rawOld + 2*H + 2) := Nat.add_le_add hprev hOldBound
          _ = count (t 0) + (j+1)*(rawOld + 2*H + 2) := by simp [Nat.succ_mul, Nat.add_assoc]
  have hM : ∀ j, j < H → count (t j) + (x j).size (e j) + (y j).size (e j) ≤ M := by
    intro j hj
    have hcountj := hcount j hj
    have hOldReady := hold j hj
    have hNewReady := hnew j hj
    have hOldSize := native_ready_window_size σ B top root .old (e j) (x j)
      (w j) (side j) (t j) (L j) (c j) hOldReady
    have hNewSize := native_ready_window_size σ B top root .new (e j) (y j)
      (w j) (side j) (t j) (L j) (c j) hNewReady
    have hOldText' := hOldText j hj
    have hNewText' := hNewText j hj
    rcases hedge j hj with ⟨hlower, hupper⟩
    have hOldBound : (x j).size (e j) ≤ rawOld + 2*j + 2 := by omega
    have hNewBound : (y j).size (e j) ≤ rawNew + 2*j + 2 := by omega
    have hMul : j*(rawOld + 2*H + 2) ≤ H*(rawOld + 2*H + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
    dsimp [M]
    omega
  dsimp [NativeScheduledPairedWindowChargeEnvelope.Spec, M]
  exact native_paired_window_charge_envelope σ B top root H
    (count (t 0) + H*(rawOld + 2*H + 2) + rawOld + rawNew + 4*H + 4)
    rawOld rawNew e x y w side t L c words start root' L' g d
    hold hnew hpub hOldText hNewText hedge hM
