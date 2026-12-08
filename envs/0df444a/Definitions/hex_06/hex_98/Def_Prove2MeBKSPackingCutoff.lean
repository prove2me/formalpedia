-- Prove2me | Definitions.hex_06.hex_98.Def_Prove2MeBKSPackingCutoff
-- name    : Prove2MeBKSPackingCutoff
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:35.040864+00:00
-- url     : https://prove2.me/theorems/069878c2-d86f-5b17-b9ea-a340071cc734
-- title:
--   Arbitrarily delayed differences in permutation-pattern packing counts — definitions
-- statement:
--   Admissibility means the prefix and suffix after shift have the same relative order. Each packing is an actual permutation in which all prescribed equally spaced windows have comparisons matching the pattern. Extra occurrences are allowed.
-- source:
--   Blitvić–Kammoun–Steingrímsson, Part I, §7 item 8 and Definition 2.6, https://arxiv.org/html/2610.29846v1#S7

import Mathlib

namespace Prove2MeBKSPackingCutoff

def Admissible {K : ℕ} (P : Equiv.Perm (Fin K)) (step : ℕ) : Prop :=
  0 < step ∧ step < K ∧
  ∀ i j : Fin K, ∀ hi : i.val+step < K, ∀ hj : j.val+step < K,
    P i < P j ↔ P ⟨i.val+step,hi⟩ < P ⟨j.val+step,hj⟩

def HasWindow {K N : ℕ} (P : Equiv.Perm (Fin K)) (w : Equiv.Perm (Fin N)) (offset : ℕ) : Prop :=
  ∀ i j : Fin K, ∃ u v : Fin N, u.val=offset+i.val ∧ v.val=offset+j.val ∧
    (P i < P j ↔ w u < w v)

noncomputable def packCount {K : ℕ} (P : Equiv.Perm (Fin K)) (step k : ℕ) : ℕ :=
  Set.ncard {w : Equiv.Perm (Fin (K+(k-1)*step)) | ∀ j : ℕ, j < k → HasWindow P w (j*step)}

def catalan (j : ℕ) : ℕ := (2*j).choose j/(j+1)

end Prove2MeBKSPackingCutoff


