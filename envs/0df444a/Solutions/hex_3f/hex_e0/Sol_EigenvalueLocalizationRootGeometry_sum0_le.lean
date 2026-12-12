-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sum0_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:04:49.562035+00:00
-- url     : https://prove2.me/submissions/efcd12cc-9f65-4d23-929d-e8cdce6866b4

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, k < n → f k ≤ g k) → sum0 f n ≤ sum0 g n
  | 0, _ => by simp [sum0]
  | n + 1, h => by
    simp only [sum0]
    have h1 := solution n (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    omega
