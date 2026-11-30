-- Prove2me | solution 1 for RamanujanNested.targetRadicalN_step_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:58.817806+00:00
-- url     : https://prove2.me/submissions/0b7ab0b6-5cf3-467a-8a45-2f8ce6760b0b

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
public import Theorems.hex_df.hex_a8.Thm_RamanujanNested_targetCoeffN_nonneg
public import Theorems.hex_a6.hex_1a.Thm_RamanujanNested_targetRadicalN_bounded
public import Theorems.hex_f8.hex_be.Thm_RamanujanNested_rollUpN_succ


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) (d : ℕ) :
    (rollUpN n (fun _ => targetCoeffN n t) T (d + 1)) ^ n =
      1 + targetCoeffN n t * rollUpN n (fun _ => targetCoeffN n t) T d := by
  have hA : 0 ≤ targetCoeffN n t := targetCoeffN_nonneg ht
  have hV_nonneg := (targetRadicalN_bounded hn ht hT0 hTt d).1
  have hrad_nonneg : 0 ≤ 1 + targetCoeffN n t * rollUpN n (fun _ => targetCoeffN n t) T d :=
    add_nonneg zero_le_one (mul_nonneg hA hV_nonneg)
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hstep_eq : rollUpN n (fun _ => targetCoeffN n t) T (d + 1) =
      (1 + targetCoeffN n t * rollUpN n (fun _ => targetCoeffN n t) T d) ^ (1 / (n : ℝ)) :=
    rollUpN_succ n (fun _ => targetCoeffN n t) T d
  have hexp1 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hn_ne]
  rw [hstep_eq, ← Real.rpow_natCast _ n, ← Real.rpow_mul hrad_nonneg, hexp1, Real.rpow_one]
end RamanujanNested
