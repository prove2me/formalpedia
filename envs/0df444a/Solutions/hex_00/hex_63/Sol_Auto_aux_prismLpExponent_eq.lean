-- Prove2me | solution 1 for Auto.aux_prismLpExponent_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:10:37.587404+00:00
-- url     : https://prove2.me/submissions/56f83b59-a013-4ff1-8f36-3c899a765f2d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin (n - k + 1)) :
    aux_prismLpExponent n k hk hkn i =
      if i.1 < n - k then 2 ^ (k + i.1 + 1) else 2 ^ (k + (n - k)) := by
  by_cases hi : i.1 < n - k
  · rw [if_pos hi]
    change 2 ^ (k - 1 + i.1 + min (n - (k - 1 + i.1)) 2) = 2 ^ (k + i.1 + 1)
    congr 1
    have hmin : min (n - (k - 1 + i.1)) 2 = 2 := by omega
    omega
  · rw [if_neg hi]
    have hilast : i.1 = n - k := by omega
    change 2 ^ (k - 1 + i.1 + min (n - (k - 1 + i.1)) 2) = 2 ^ (k + (n - k))
    congr 1
    have hmin : min (n - (k - 1 + i.1)) 2 = 1 := by omega
    omega
end Auto
