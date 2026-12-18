-- Prove2me | solution 1 for MlDsaJose.b64_length
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:57:38.943669+00:00
-- url     : https://prove2.me/submissions/f106319f-41e6-45a0-9d31-762dfe7c4806

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose

open MlDsaJose

private theorem b64_length_aux (l : List Byte) : (b64 l).length = (4 * l.length + 2) / 3 := by
  induction l using b64.induct with
  | case1 a b c rest ih => simp only [b64, List.length_cons, ih]; omega
  | case2 a b => simp [b64]
  | case3 a => simp [b64]
  | case4 => simp [b64]

theorem solution (l : List Byte) : (b64 l).length = (4 * l.length + 2) / 3 := b64_length_aux l
