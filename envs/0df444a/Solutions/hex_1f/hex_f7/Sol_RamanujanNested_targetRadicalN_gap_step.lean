-- Prove2me | solution 1 for RamanujanNested.targetRadicalN_gap_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:03:11.995933+00:00
-- url     : https://prove2.me/submissions/0b5f8321-898b-4169-9f22-49948e5cdb56

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
public import Theorems.hex_f8.hex_b9.Thm_RamanujanNested_targetCoeffN_key
public import Theorems.hex_a6.hex_1a.Thm_RamanujanNested_targetRadicalN_bounded
public import Theorems.hex_1c.hex_7f.Thm_RamanujanNested_targetRadicalN_step_pow

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) (d : ℕ) :
    t - rollUpN n (fun _ => targetCoeffN n t) T (d + 1) ≤
      (targetCoeffN n t / t ^ (n - 1)) * (t - rollUpN n (fun _ => targetCoeffN n t) T d) := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hV_bd := targetRadicalN_bounded hn ht hT0 hTt d
  have hV'_bd := targetRadicalN_bounded hn ht hT0 hTt (d + 1)
  have hV'pow := targetRadicalN_step_pow hn ht hT0 hTt d
  have htpow : 1 + targetCoeffN n t * t = t ^ n := targetCoeffN_key (ne_of_gt htpos)
  set V := rollUpN n (fun _ => targetCoeffN n t) T d with hVdef
  set V' := rollUpN n (fun _ => targetCoeffN n t) T (d + 1) with hV'def
  have hns : t ^ n - V' ^ n = targetCoeffN n t * (t - V) := by
    rw [hV'pow]; rw [← htpow]; ring
  -- t^(n-1)*(t-V') ≤ t^n - V'^n, from V' ≤ t and pow_le_pow_left₀
  have hn1 : n - 1 + 1 = n := by omega
  have hpow_le : V' ^ (n - 1) ≤ t ^ (n - 1) := pow_le_pow_left₀ hV'_bd.1 hV'_bd.2 (n - 1)
  have hlb : t ^ (n - 1) * (t - V') ≤ t ^ n - V' ^ n := by
    have hexp_t : t ^ n = t ^ (n - 1) * t := by
      conv_lhs => rw [← hn1]
      rw [pow_succ]
    have hexp_V' : V' ^ n = V' ^ (n - 1) * V' := by
      conv_lhs => rw [← hn1]
      rw [pow_succ]
    have hkey : t ^ n - V' ^ n - t ^ (n - 1) * (t - V') = V' * (t ^ (n - 1) - V' ^ (n - 1)) := by
      rw [hexp_t, hexp_V']; ring
    have hprod_nonneg : 0 ≤ V' * (t ^ (n - 1) - V' ^ (n - 1)) :=
      mul_nonneg hV'_bd.1 (by linarith [hpow_le])
    linarith [hkey, hprod_nonneg]
  have htpow1_pos : 0 < t ^ (n - 1) := pow_pos htpos (n - 1)
  have hcomb : t ^ (n - 1) * (t - V') ≤ targetCoeffN n t * (t - V) := by
    rw [← hns]; exact hlb
  rw [div_mul_eq_mul_div, le_div_iff₀ htpow1_pos]
  nlinarith [hcomb]
end RamanujanNested
