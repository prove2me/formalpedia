-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm24_even_double_partition_balanced
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:38:16.321042+00:00
-- url     : https://prove2.me/submissions/fb638021-db45-46da-b074-2df217454b1a

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (halfParts : List Nat) :
    (listSum (halfParts.map (fun b => (2 * b + 1) / 2)) : Int) -
    (listSum (halfParts.map (fun b => (2 * b) / 2)) : Int) = 0 := by
  induction halfParts with
  | nil =>
    simp [listSum]
  | cons b bs ih =>
    simp only [List.map_cons, listSum]
    have h1 : (2 * b + 1) / 2 = b := by omega
    have h2 : (2 * b) / 2 = b := by omega
    rw [h1, h2]
    omega
