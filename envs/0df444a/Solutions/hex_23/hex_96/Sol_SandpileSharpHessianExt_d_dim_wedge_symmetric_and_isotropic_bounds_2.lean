-- Prove2me | solution 2 for SandpileSharpHessianExt.d_dim_wedge_symmetric_and_isotropic_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:16:15.471545+00:00
-- url     : https://prove2.me/submissions/375967c8-ec51-4313-82ab-a29e10aee6a2

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution
    (S c ε lam : Int) (hS : 1 ≤ S) (hε : 0 < ε) (h4c : 4 * c + ε < S) (hlam : 2 * lam < S) :
    -- Pairwise cylindrical wedge barrier in ANY dimension d >= 2 (zero transverse entries):
    ((-S < -2 * c) ∧ (-S < 2 * (-2 * c)) ∧ (-2 * S < -8 * c - 2 * ε) ∧ (0 < 2 * ε) ∧ (-S < -2 * c)) ∧
    -- Full all-coordinate symmetric barrier in d >= 3 under 8c + 2eps < S (c < 1/8):
    (8 * c + 2 * ε < S → (-S < -8 * c - 2 * ε) ∧ (-S < 2 * ε)) ∧
    -- Isotropic 4x threshold B > -I/2 in every dimension d >= 2:
    ((-2 * S < -lam - S) ∧ (-2 * S < -2 * lam - S) ∧ (-2 * S < -4 * lam)) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ?_, ⟨by omega, by omega, by omega⟩⟩
  intro h8c
  exact ⟨by omega, by omega⟩
