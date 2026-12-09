-- Prove2me | solution 1 for SignlessLaplacianCore.chebV_mono_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:19:40.508742+00:00
-- url     : https://prove2.me/submissions/6da84add-4459-42db-9ec6-7332724ab133

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (m : Nat) :
    chebV m ≤ chebV (m + 1) ∧ chebV m % 2 = m % 2 ∧ chebV (m + 1) % 2 = (m + 1) % 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have e : chebV (m + 1 + 1) = 4 * chebV (m + 1) - chebV m := rfl
    exact ⟨by omega, ih.2.2, by omega⟩
