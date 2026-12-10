-- Prove2me | solution 1 for F140GrassmannPolarSNF.dual_q4q_split_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:38:07.860113+00:00
-- url     : https://prove2.me/submissions/24b76abb-7807-4b22-b972-0f8795d8682f

import Mathlib.Tactic

theorem solution (q : Int) :
    q * (q * q + 1) - 2 * (q * q) = q * (q - 1) * (q - 1) := by
  ring
