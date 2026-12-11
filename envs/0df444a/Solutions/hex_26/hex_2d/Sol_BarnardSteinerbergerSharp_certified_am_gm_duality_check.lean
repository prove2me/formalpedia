-- Prove2me | solution 1 for BarnardSteinerbergerSharp.certified_am_gm_duality_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:53:48.46507+00:00
-- url     : https://prove2.me/submissions/ea7924c1-a83b-48c3-914f-d6fd66fd5f03

theorem solution :
    (4 : Int) * 3770711952 * 2891848214 * 10000000000 >
      8055898500 * 8055898500 * 6720953175 ∧
    (4 : Int) * 3770711953 * 2891848215 * 10000000000 <
      8055898540 * 8055898540 * 6720953174 := by decide
