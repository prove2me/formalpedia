-- Prove2me | solution 2 for SunflowerBehrendV2.two_head_ie_false_tie_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:59:05.703114+00:00
-- url     : https://prove2.me/submissions/e197efa9-6b31-456a-b762-8f9d05b6432d

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_ae.hex_4f.Thm_SunflowerBehrendV2_filter_partition_length

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {α β : Type}
    (I0 : List α) (I1 : List β) (isTrue0 : α → Bool) (isTrue1 : β → Bool) :
    let n0 := I0.length
    let n1 := I1.length
    let t0 := (I0.filter isTrue0).length
    let f0 := (I0.filter (fun x => !isTrue0 x)).length
    let t1 := (I1.filter isTrue1).length
    let f1 := (I1.filter (fun y => !isTrue1 y)).length
    t0 + f0 = n0 ∧ t1 + f1 = n1 ∧
    n0 * n1 = f0 * f1 + t0 * n1 + f0 * t1 ∧
    n0 * n1 - f0 * f1 = t0 * n1 + f0 * t1 ∧
    (n0 * n1 - f0 * f1) + t0 * t1 = t0 * n1 + n0 * t1 := by
  have hp0 := filter_partition_length isTrue0 I0
  have hp1 := filter_partition_length isTrue1 I1
  generalize (I0.filter isTrue0).length = t0 at hp0 ⊢
  generalize (I0.filter (fun x => !isTrue0 x)).length = f0 at hp0 ⊢
  generalize (I1.filter isTrue1).length = t1 at hp1 ⊢
  generalize (I1.filter (fun y => !isTrue1 y)).length = f1 at hp1 ⊢
  have hexp1 : I0.length * I1.length = f0 * f1 + t0 * I1.length + f0 * t1 := by
    calc I0.length * I1.length
        = (t0 + f0) * I1.length := by rw [← hp0]
      _ = t0 * I1.length + f0 * I1.length := Nat.add_mul _ _ _
      _ = t0 * I1.length + f0 * (t1 + f1) := by rw [← hp1]
      _ = t0 * I1.length + (f0 * t1 + f0 * f1) := by rw [Nat.mul_add]
      _ = f0 * f1 + t0 * I1.length + f0 * t1 := by omega
  have hexp2 : t0 * t1 + f0 * t1 = I0.length * t1 := by
    rw [← Nat.add_mul, hp0]
  refine ⟨hp0, hp1, hexp1, by omega, by omega⟩
