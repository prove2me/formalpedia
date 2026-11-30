-- Prove2me | Definitions.hex_42.hex_37.Def_RealPinwheel_FiveSixths_WitnessP9_287
-- name    : RealPinwheel_FiveSixths_WitnessP9_287
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-18T09:17:16.983867+00:00
-- url     : https://prove2.me/theorems/42373c41-6e8f-4ce7-9491-ab1f94e35b31
-- title:
--   Exact witness block P9_287
-- statement:
--   These exact witnesses represent words 4808 through 4851 of source certificate file P9. They store the task word, prefix counts, and prefix and suffix discrepancy minima as balanced step-function trees.
--
--   $$D_i(t)=p_i t-q_i C_i(t).$$
--
--   The tables carry no correctness assumption. A separate theorem checks their local recurrences and inequalities in the Lean kernel, and witness soundness transfers those checks to all-window validity.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate P9, entries 4808–4851; https://github.com/grzegorz-gutowski/pinwheel_scheduling/blob/c133a7159fc26d41612111a412ee3e57c720414d/packing_plans/proof_5_6/P9.txt

import Definitions.hex_f4.hex_e0.Def_RealPinwheel_FiveSixths_Witness
import Definitions.hex_4d.hex_45.Def_RealPinwheel_FiveSixths_CertificateP9
namespace RealPinwheel.FiveSixths
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def witnessP9_287_4807 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (3)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (4))) (.branch 7 (.leaf (1)) (.leaf (5))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (2)) (.leaf (0))) (.branch 11 (.leaf (7)) (.leaf (3)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (4)) (.branch 16 (.leaf (2)) (.leaf (1))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (3))) (.branch 20 (.leaf (6)) (.leaf (1)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (2))) (.branch 24 (.leaf (4)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (3)) (.leaf (1))) (.branch 28 (.leaf (8)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (5))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (4)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (3)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (4))) (.branch 41 (.leaf (1)) (.leaf (6))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (2)) (.leaf (0))) (.branch 45 (.leaf (7)) (.leaf (3)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (4)) (.branch 50 (.leaf (2)) (.leaf (1))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (3))) (.branch 54 (.leaf (5)) (.leaf (1)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (2))) (.branch 58 (.leaf (4)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (3)) (.leaf (1))) (.branch 62 (.leaf (8)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (6))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (4)) (.leaf (3)))))))))
  code := certificateP9_4807
  counts := ![(.branch 30 (.branch 14 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 25 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 59 (.leaf (14)) (.branch 64 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 21 (.branch 17 (.leaf (3)) (.leaf (4))) (.branch 27 (.leaf (5)) (.leaf (6))))) (.branch 51 (.branch 41 (.branch 36 (.leaf (7)) (.leaf (8))) (.branch 47 (.leaf (9)) (.leaf (10)))) (.branch 61 (.branch 55 (.leaf (11)) (.leaf (12))) (.branch 66 (.leaf (13)) (.leaf (14)))))),
  (.branch 29 (.branch 9 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 16 (.leaf (2)) (.branch 23 (.leaf (3)) (.leaf (4))))) (.branch 50 (.branch 37 (.leaf (5)) (.branch 43 (.leaf (6)) (.leaf (7)))) (.branch 57 (.leaf (8)) (.branch 63 (.leaf (9)) (.leaf (10)))))),
  (.branch 34 (.branch 12 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 19 (.leaf (2)) (.branch 26 (.leaf (3)) (.leaf (4))))) (.branch 53 (.branch 38 (.leaf (5)) (.branch 46 (.leaf (6)) (.leaf (7)))) (.branch 60 (.leaf (8)) (.branch 68 (.leaf (9)) (.leaf (10)))))),
  (.branch 33 (.branch 15 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 49 (.branch 40 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 31 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (3)))),
  (.branch 42 (.branch 20 (.leaf (0)) (.leaf (1))) (.branch 65 (.leaf (2)) (.leaf (3)))),
  (.branch 11 (.leaf (0)) (.branch 45 (.leaf (1)) (.leaf (2)))),
  (.branch 28 (.leaf (0)) (.branch 62 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 22 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (-7))) (.branch 18 (.leaf (-8)) (.leaf (-9)))) (.branch 56 (.branch 25 (.leaf (-10)) (.leaf (-13))) (.branch 59 (.leaf (-14)) (.leaf (-17))))),
  (.branch 21 (.branch 2 (.leaf (0)) (.leaf (-3))) (.branch 55 (.leaf (-4)) (.leaf (-5)))),
  (.branch 9 (.branch 3 (.leaf (0)) (.leaf (-4))) (.branch 29 (.leaf (-5)) (.branch 63 (.leaf (-6)) (.leaf (-7))))),
  (.branch 4 (.leaf (0)) (.branch 38 (.leaf (-13)) (.leaf (-22)))),
  (.branch 6 (.leaf (0)) (.branch 40 (.leaf (-8)) (.leaf (-10)))),
  (.branch 8 (.leaf (0)) (.leaf (-44))),
  (.branch 20 (.leaf (0)) (.branch 42 (.leaf (-8)) (.leaf (-10)))),
  (.branch 11 (.leaf (0)) (.leaf (-23))),
  (.branch 28 (.leaf (0)) (.leaf (-6)))]
  high := ![(.branch 65 (.branch 60 (.leaf (-17)) (.leaf (-16))) (.branch 66 (.leaf (-14)) (.branch 67 (.leaf (-12)) (.leaf (-10))))),
  (.branch 56 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3)))),
  (.branch 65 (.branch 64 (.leaf (-7)) (.leaf (-6))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3))))),
  (.branch 63 (.branch 61 (.branch 39 (.leaf (-22)) (.leaf (-21))) (.branch 62 (.leaf (-17)) (.leaf (-13)))) (.branch 65 (.branch 64 (.leaf (-9)) (.leaf (-5))) (.branch 66 (.leaf (-1)) (.leaf (0))))),
  (.branch 50 (.branch 41 (.leaf (-10)) (.leaf (-9))) (.branch 59 (.leaf (-8)) (.leaf (-7)))),
  (.branch 60 (.branch 56 (.branch 32 (.branch 9 (.leaf (-44)) (.leaf (-43))) (.branch 55 (.leaf (-42)) (.leaf (-39)))) (.branch 58 (.branch 57 (.leaf (-36)) (.leaf (-33))) (.branch 59 (.leaf (-30)) (.leaf (-27))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-24)) (.leaf (-21))) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 66 (.branch 43 (.leaf (-10)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 56 (.branch 50 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))) (.branch 53 (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))]
def witnessP9_287_4808 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (3)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (7))) (.branch 7 (.leaf (1)) (.leaf (5))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (2))) (.branch 11 (.leaf (4)) (.leaf (1)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (3))) (.branch 15 (.leaf (6)) (.branch 16 (.leaf (0)) (.leaf (1))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (2)) (.leaf (8))) (.branch 20 (.leaf (0)) (.leaf (4)))) (.branch 23 (.branch 22 (.leaf (1)) (.leaf (5))) (.branch 24 (.leaf (0)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (1))) (.branch 28 (.leaf (0)) (.leaf (7)))) (.branch 31 (.branch 30 (.leaf (6)) (.leaf (0))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (4)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (3))) (.branch 37 (.leaf (1)) (.leaf (8)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (5))) (.branch 41 (.leaf (2)) (.leaf (1))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (4))) (.branch 45 (.leaf (3)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (2))) (.branch 49 (.leaf (6)) (.branch 50 (.leaf (0)) (.leaf (7))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (1)) (.leaf (3))) (.branch 54 (.leaf (0)) (.leaf (2)))) (.branch 57 (.branch 56 (.leaf (4)) (.leaf (1))) (.branch 58 (.leaf (0)) (.leaf (5))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (1)) (.leaf (3))) (.branch 62 (.leaf (0)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (8)) (.leaf (1))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (4)) (.leaf (6)))))))))
  code := certificateP9_4808
  counts := ![(.branch 31 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 20 (.branch 16 (.leaf (4)) (.leaf (5))) (.branch 24 (.leaf (6)) (.branch 28 (.leaf (7)) (.leaf (8)))))) (.branch 50 (.branch 39 (.branch 35 (.leaf (9)) (.leaf (10))) (.branch 43 (.leaf (11)) (.branch 46 (.leaf (12)) (.leaf (13))))) (.branch 58 (.branch 54 (.leaf (14)) (.leaf (15))) (.branch 62 (.leaf (16)) (.branch 66 (.leaf (17)) (.leaf (18))))))),
  (.branch 32 (.branch 12 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 22 (.branch 17 (.leaf (3)) (.leaf (4))) (.branch 27 (.leaf (5)) (.leaf (6))))) (.branch 52 (.branch 42 (.branch 37 (.leaf (7)) (.leaf (8))) (.branch 47 (.leaf (9)) (.leaf (10)))) (.branch 60 (.branch 57 (.leaf (11)) (.leaf (12))) (.branch 65 (.leaf (13)) (.leaf (14)))))),
  (.branch 34 (.branch 10 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 18 (.leaf (2)) (.branch 26 (.leaf (3)) (.leaf (4))))) (.branch 48 (.branch 41 (.leaf (5)) (.leaf (6))) (.branch 55 (.leaf (7)) (.branch 63 (.leaf (8)) (.leaf (9)))))),
  (.branch 36 (.branch 14 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 53 (.branch 45 (.leaf (4)) (.leaf (5))) (.branch 61 (.leaf (6)) (.leaf (7))))),
  (.branch 33 (.branch 11 (.leaf (0)) (.branch 21 (.leaf (1)) (.leaf (2)))) (.branch 56 (.branch 44 (.leaf (3)) (.leaf (4))) (.branch 67 (.leaf (5)) (.leaf (6))))),
  (.branch 23 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 40 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 30 (.branch 15 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.branch 68 (.leaf (3)) (.leaf (4))))),
  (.branch 29 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 51 (.leaf (2)) (.leaf (3)))),
  (.branch 38 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 64 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 16 (.branch 1 (.leaf (0)) (.leaf (-14))) (.branch 31 (.leaf (-15)) (.branch 46 (.leaf (-16)) (.leaf (-17))))),
  (.branch 2 (.leaf (0)) (.branch 60 (.leaf (-38)) (.leaf (-52)))),
  (.branch 10 (.branch 3 (.leaf (0)) (.leaf (-14))) (.branch 48 (.leaf (-16)) (.branch 55 (.leaf (-17)) (.leaf (-19))))),
  (.branch 45 (.branch 4 (.leaf (0)) (.branch 14 (.leaf (-13)) (.leaf (-14)))) (.branch 53 (.leaf (-15)) (.branch 61 (.leaf (-20)) (.leaf (-25))))),
  (.branch 11 (.leaf (0)) (.branch 21 (.leaf (-2)) (.leaf (-9)))),
  (.branch 23 (.branch 8 (.leaf (0)) (.leaf (-10))) (.branch 40 (.leaf (-13)) (.leaf (-14)))),
  (.branch 15 (.leaf (0)) (.branch 30 (.leaf (-7)) (.leaf (-14)))),
  (.branch 6 (.leaf (0)) (.branch 51 (.leaf (-50)) (.leaf (-51)))),
  (.branch 19 (.leaf (0)) (.branch 38 (.leaf (-6)) (.leaf (-12))))]
  high := ![(.branch 55 (.branch 47 (.leaf (-17)) (.branch 51 (.leaf (-16)) (.leaf (-15)))) (.branch 63 (.branch 59 (.leaf (-14)) (.leaf (-13))) (.branch 67 (.leaf (-12)) (.leaf (-7))))),
  (.branch 66 (.branch 61 (.leaf (-52)) (.leaf (-51))) (.branch 67 (.leaf (-38)) (.leaf (-25)))),
  (.branch 65 (.branch 56 (.leaf (-19)) (.branch 64 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.leaf (-12)) (.branch 67 (.leaf (-9)) (.leaf (-6))))),
  (.branch 64 (.branch 62 (.leaf (-25)) (.branch 63 (.leaf (-23)) (.leaf (-21)))) (.branch 66 (.branch 65 (.leaf (-19)) (.leaf (-17))) (.branch 67 (.leaf (-15)) (.leaf (-13))))),
  (.branch 22 (.leaf (-9)) (.branch 45 (.leaf (-8)) (.leaf (-7)))),
  (.branch 63 (.branch 60 (.branch 41 (.leaf (-14)) (.leaf (-13))) (.branch 61 (.leaf (-12)) (.branch 62 (.leaf (-11)) (.leaf (-10))))) (.branch 65 (.branch 64 (.leaf (-9)) (.leaf (-8))) (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))))),
  (.branch 52 (.branch 50 (.branch 31 (.leaf (-14)) (.leaf (-13))) (.branch 51 (.leaf (-11)) (.leaf (-9)))) (.branch 54 (.branch 53 (.leaf (-7)) (.leaf (-5))) (.branch 55 (.leaf (-3)) (.branch 56 (.leaf (-1)) (.leaf (0)))))),
  (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (-51)) (.leaf (-48))) (.branch 54 (.leaf (-45)) (.leaf (-42)))) (.branch 57 (.branch 56 (.leaf (-39)) (.leaf (-36))) (.branch 58 (.leaf (-33)) (.leaf (-30))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-27)) (.leaf (-24))) (.branch 62 (.leaf (-21)) (.leaf (-18)))) (.branch 65 (.branch 64 (.leaf (-15)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))))),
  (.branch 65 (.branch 39 (.leaf (-12)) (.leaf (-11))) (.branch 66 (.leaf (-10)) (.branch 67 (.leaf (-9)) (.leaf (-8)))))]
def witnessP9_287_4809 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (3)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (0))) (.branch 7 (.leaf (1)) (.leaf (6))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (2))) (.branch 11 (.leaf (3)) (.leaf (1)))) (.branch 14 (.branch 13 (.leaf (2)) (.leaf (0))) (.branch 15 (.leaf (5)) (.branch 16 (.leaf (1)) (.leaf (4))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (3)) (.leaf (0))) (.branch 20 (.leaf (2)) (.leaf (1)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (2))) (.branch 24 (.leaf (7)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (1)) (.leaf (0))) (.branch 28 (.leaf (4)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (1))) (.branch 32 (.leaf (3)) (.branch 33 (.leaf (5)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (3)))) (.branch 40 (.branch 39 (.leaf (4)) (.leaf (0))) (.branch 41 (.leaf (1)) (.leaf (6))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (2))) (.branch 45 (.leaf (3)) (.leaf (1)))) (.branch 48 (.branch 47 (.leaf (2)) (.leaf (0))) (.branch 49 (.leaf (5)) (.branch 50 (.leaf (1)) (.leaf (4))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (3)) (.leaf (0))) (.branch 54 (.leaf (2)) (.leaf (1)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (2))) (.branch 58 (.leaf (8)) (.leaf (3))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (1)) (.leaf (0))) (.branch 62 (.leaf (4)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (1))) (.branch 66 (.leaf (3)) (.branch 67 (.leaf (5)) (.leaf (2)))))))))
  code := certificateP9_4809
  counts := ![(.branch 30 (.branch 14 (.branch 6 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 43 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 64 (.leaf (15)) (.leaf (16))))))),
  (.branch 31 (.branch 12 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 21 (.branch 16 (.leaf (3)) (.leaf (4))) (.branch 26 (.leaf (5)) (.leaf (6))))) (.branch 50 (.branch 41 (.branch 36 (.leaf (7)) (.leaf (8))) (.branch 46 (.leaf (9)) (.leaf (10)))) (.branch 60 (.branch 55 (.leaf (11)) (.leaf (12))) (.branch 65 (.leaf (13)) (.leaf (14)))))),
  (.branch 34 (.branch 13 (.branch 3 (.leaf (0)) (.branch 10 (.leaf (1)) (.leaf (2)))) (.branch 23 (.branch 20 (.leaf (3)) (.leaf (4))) (.branch 29 (.leaf (5)) (.leaf (6))))) (.branch 54 (.branch 44 (.branch 37 (.leaf (7)) (.leaf (8))) (.branch 47 (.leaf (9)) (.leaf (10)))) (.branch 63 (.branch 57 (.leaf (11)) (.leaf (12))) (.branch 68 (.leaf (13)) (.leaf (14)))))),
  (.branch 32 (.branch 11 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 18 (.leaf (2)) (.branch 25 (.leaf (3)) (.leaf (4))))) (.branch 52 (.branch 38 (.leaf (5)) (.branch 45 (.leaf (6)) (.leaf (7)))) (.branch 59 (.leaf (8)) (.branch 66 (.leaf (9)) (.leaf (10)))))),
  (.branch 28 (.branch 5 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 39 (.leaf (3)) (.leaf (4))) (.branch 62 (.leaf (5)) (.leaf (6))))),
  (.branch 33 (.branch 15 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.branch 67 (.leaf (3)) (.leaf (4))))),
  (.branch 8 (.leaf (0)) (.branch 42 (.leaf (1)) (.leaf (2)))),
  (.branch 24 (.leaf (0)) (.leaf (1))),
  (.branch 58 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 30 (.branch 9 (.branch 1 (.leaf (0)) (.leaf (-7))) (.branch 22 (.leaf (-9)) (.leaf (-10)))) (.branch 56 (.branch 43 (.leaf (-12)) (.leaf (-13))) (.branch 64 (.leaf (-14)) (.leaf (-16))))),
  (.branch 2 (.leaf (0)) (.branch 16 (.leaf (-20)) (.leaf (-24)))),
  (.branch 34 (.branch 13 (.branch 3 (.leaf (0)) (.leaf (-3))) (.branch 23 (.leaf (-5)) (.leaf (-7)))) (.branch 47 (.branch 37 (.leaf (-8)) (.leaf (-11))) (.branch 57 (.leaf (-13)) (.leaf (-15))))),
  (.branch 4 (.leaf (0)) (.leaf (-14))),
  (.branch 5 (.leaf (0)) (.leaf (-19))),
  (.branch 15 (.leaf (0)) (.leaf (-2))),
  (.branch 8 (.leaf (0)) (.leaf (-26))),
  (.branch 24 (.leaf (0)) (.leaf (-44))),
  (.branch 58 (.leaf (0)) (.leaf (-10)))]
  high := ![(.branch 66 (.branch 65 (.leaf (-16)) (.leaf (-14))) (.branch 67 (.leaf (-12)) (.leaf (-10)))),
  (.branch 61 (.branch 51 (.leaf (-24)) (.branch 56 (.leaf (-23)) (.leaf (-22)))) (.branch 66 (.leaf (-21)) (.branch 67 (.leaf (-14)) (.leaf (-7))))),
  (.branch 65 (.branch 64 (.leaf (-15)) (.leaf (-14))) (.branch 66 (.leaf (-13)) (.branch 67 (.leaf (-12)) (.leaf (-11))))),
  (.branch 53 (.branch 39 (.leaf (-14)) (.branch 46 (.leaf (-13)) (.leaf (-12)))) (.branch 60 (.leaf (-11)) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.branch 64 (.branch 40 (.leaf (-19)) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 50 (.leaf (-2)) (.leaf (-1))),
  (.branch 55 (.branch 48 (.branch 45 (.branch 43 (.leaf (-26)) (.branch 44 (.leaf (-25)) (.leaf (-24)))) (.branch 46 (.leaf (-23)) (.branch 47 (.leaf (-22)) (.leaf (-21))))) (.branch 51 (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18)))) (.branch 53 (.branch 52 (.leaf (-17)) (.leaf (-16))) (.branch 54 (.leaf (-15)) (.leaf (-14)))))) (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 46 (.branch 35 (.branch 29 (.branch 26 (.branch 25 (.leaf (-44)) (.leaf (-43))) (.branch 27 (.leaf (-42)) (.branch 28 (.leaf (-41)) (.leaf (-40))))) (.branch 32 (.branch 30 (.leaf (-39)) (.branch 31 (.leaf (-38)) (.leaf (-37)))) (.branch 33 (.leaf (-36)) (.branch 34 (.leaf (-35)) (.leaf (-34)))))) (.branch 40 (.branch 37 (.branch 36 (.leaf (-33)) (.leaf (-32))) (.branch 38 (.leaf (-31)) (.branch 39 (.leaf (-30)) (.leaf (-29))))) (.branch 43 (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26)))) (.branch 44 (.leaf (-25)) (.branch 45 (.leaf (-24)) (.leaf (-23))))))) (.branch 57 (.branch 51 (.branch 48 (.branch 47 (.leaf (-22)) (.leaf (-21))) (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18))))) (.branch 54 (.branch 52 (.leaf (-17)) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4810 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (4)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (3)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (5)) (.leaf (1))) (.branch 11 (.leaf (0)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (7)) (.leaf (1))) (.branch 15 (.leaf (0)) (.branch 16 (.leaf (4)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (6)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (3)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (4)) (.leaf (1))) (.branch 28 (.leaf (0)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (8)) (.leaf (1))) (.branch 32 (.leaf (0)) (.branch 33 (.leaf (5)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (4)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (3)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (6)) (.leaf (1))) (.branch 45 (.leaf (0)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (7)) (.leaf (1))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (4)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (5)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (1))) (.branch 58 (.leaf (3)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (4)) (.leaf (1))) (.branch 62 (.leaf (0)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (8)) (.leaf (1))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (6)) (.leaf (3)))))))))
  code := certificateP9_4810
  counts := ![(.branch 32 (.branch 15 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 22 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 25 (.leaf (7)) (.branch 28 (.leaf (8)) (.leaf (9)))))) (.branch 49 (.branch 39 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 42 (.leaf (12)) (.branch 45 (.leaf (13)) (.leaf (14))))) (.branch 59 (.branch 52 (.leaf (15)) (.branch 56 (.leaf (16)) (.leaf (17)))) (.branch 62 (.leaf (18)) (.branch 66 (.leaf (19)) (.leaf (20))))))),
  (.branch 31 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 17 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 41 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 26 (.branch 4 (.leaf (0)) (.branch 16 (.leaf (1)) (.leaf (2)))) (.branch 50 (.branch 38 (.leaf (3)) (.leaf (4))) (.branch 60 (.leaf (5)) (.leaf (6))))),
  (.branch 33 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 55 (.leaf (2)) (.leaf (3)))),
  (.branch 43 (.branch 21 (.leaf (0)) (.leaf (1))) (.branch 67 (.leaf (2)) (.leaf (3)))),
  (.branch 13 (.leaf (0)) (.branch 47 (.leaf (1)) (.leaf (2)))),
  (.branch 30 (.leaf (0)) (.branch 64 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 11 (.leaf (-12)) (.leaf (-13)))),
  (.branch 6 (.branch 2 (.leaf (0)) (.leaf (-9))) (.branch 10 (.leaf (-10)) (.branch 14 (.leaf (-11)) (.leaf (-12))))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 24 (.branch 7 (.leaf (0)) (.leaf (-2))) (.branch 41 (.leaf (-3)) (.branch 58 (.leaf (-4)) (.leaf (-5))))),
  (.branch 26 (.branch 4 (.leaf (0)) (.leaf (-15))) (.branch 60 (.leaf (-17)) (.leaf (-18)))),
  (.branch 9 (.leaf (0)) (.leaf (-14))),
  (.branch 21 (.leaf (0)) (.branch 43 (.leaf (-2)) (.leaf (-3)))),
  (.branch 13 (.leaf (0)) (.leaf (-21))),
  (.branch 30 (.leaf (0)) (.leaf (-4)))]
  high := ![(.branch 63 (.leaf (-13)) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 66 (.leaf (-12)) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 61 (.branch 59 (.leaf (-5)) (.branch 60 (.leaf (-4)) (.leaf (-3)))) (.branch 62 (.leaf (-2)) (.branch 63 (.leaf (-1)) (.leaf (0))))),
  (.branch 64 (.branch 62 (.branch 61 (.leaf (-18)) (.leaf (-16))) (.branch 63 (.leaf (-14)) (.leaf (-12)))) (.branch 66 (.branch 65 (.leaf (-10)) (.leaf (-8))) (.branch 67 (.leaf (-6)) (.leaf (-4))))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-14)) (.branch 57 (.leaf (-13)) (.leaf (-12)))) (.branch 59 (.leaf (-11)) (.branch 60 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.leaf (-8)) (.branch 63 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.branch 65 (.leaf (-5)) (.leaf (-4))) (.branch 67 (.leaf (-3)) (.leaf (-2)))))),
  (.branch 44 (.leaf (-3)) (.leaf (-2))),
  (.branch 57 (.branch 52 (.branch 49 (.branch 48 (.leaf (-21)) (.leaf (-20))) (.branch 50 (.leaf (-19)) (.branch 51 (.leaf (-18)) (.leaf (-17))))) (.branch 54 (.branch 53 (.leaf (-16)) (.leaf (-15))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))]
def witnessP9_287_4811 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (4)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (3)) (.leaf (7))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (5))) (.branch 11 (.leaf (1)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (6)) (.leaf (0))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (1)) (.leaf (8))) (.branch 20 (.leaf (2)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (4)) (.leaf (1))) (.branch 24 (.leaf (3)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (5)) (.leaf (1))) (.branch 28 (.leaf (0)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (7)) (.leaf (0))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (3)) (.leaf (6)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (4)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (3)) (.leaf (8))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (5))) (.branch 45 (.leaf (1)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (6)) (.leaf (0))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (1)) (.leaf (7))) (.branch 54 (.leaf (2)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (4)) (.leaf (1))) (.branch 58 (.leaf (3)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (5)) (.leaf (1))) (.branch 62 (.leaf (0)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (8)) (.leaf (0))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (3)) (.leaf (6)))))))))
  code := certificateP9_4811
  counts := ![(.branch 31 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 21 (.branch 17 (.leaf (4)) (.leaf (5))) (.branch 25 (.leaf (6)) (.branch 28 (.leaf (7)) (.leaf (8)))))) (.branch 51 (.branch 39 (.branch 35 (.leaf (9)) (.leaf (10))) (.branch 43 (.leaf (11)) (.branch 47 (.leaf (12)) (.leaf (13))))) (.branch 59 (.branch 55 (.leaf (14)) (.leaf (15))) (.branch 62 (.leaf (16)) (.branch 65 (.leaf (17)) (.leaf (18))))))),
  (.branch 32 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 45 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 15 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 49 (.branch 41 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 22 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 38 (.leaf (2)) (.branch 56 (.leaf (3)) (.leaf (4))))),
  (.branch 26 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 44 (.leaf (2)) (.branch 60 (.leaf (3)) (.leaf (4))))),
  (.branch 34 (.branch 16 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 68 (.leaf (3)) (.leaf (4))))),
  (.branch 30 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 53 (.leaf (2)) (.leaf (3)))),
  (.branch 42 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 64 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 31 (.branch 1 (.leaf (0)) (.leaf (-20))) (.branch 65 (.leaf (-26)) (.leaf (-31)))),
  (.branch 14 (.branch 2 (.leaf (0)) (.branch 6 (.leaf (-7)) (.leaf (-8)))) (.branch 48 (.branch 18 (.leaf (-10)) (.leaf (-11))) (.branch 52 (.leaf (-12)) (.leaf (-13))))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 7 (.leaf (0)) (.branch 15 (.leaf (-3)) (.leaf (-4)))),
  (.branch 4 (.leaf (0)) (.leaf (-13))),
  (.branch 10 (.leaf (0)) (.branch 26 (.leaf (-7)) (.leaf (-8)))),
  (.branch 16 (.leaf (0)) (.leaf (-1))),
  (.branch 8 (.leaf (0)) (.branch 30 (.leaf (-44)) (.leaf (-46)))),
  (.branch 19 (.leaf (0)) (.branch 64 (.leaf (-11)) (.leaf (-12))))]
  high := ![(.branch 66 (.leaf (-31)) (.branch 67 (.leaf (-24)) (.leaf (-17)))),
  (.branch 62 (.branch 53 (.leaf (-13)) (.leaf (-12))) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 50 (.leaf (-4)) (.branch 59 (.leaf (-3)) (.leaf (-2)))),
  (.branch 61 (.branch 58 (.branch 39 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))),
  (.branch 51 (.leaf (-1)) (.leaf (0))),
  (.branch 60 (.branch 56 (.branch 54 (.branch 31 (.leaf (-46)) (.leaf (-45))) (.branch 55 (.leaf (-42)) (.leaf (-39)))) (.branch 58 (.branch 57 (.leaf (-36)) (.leaf (-33))) (.branch 59 (.leaf (-30)) (.leaf (-27))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-24)) (.leaf (-21))) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3))))]
def witnessP9_287_4812 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (4)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (5))) (.branch 7 (.leaf (3)) (.leaf (1))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (7))) (.branch 11 (.leaf (2)) (.leaf (4)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (6)) (.leaf (0))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (2)) (.leaf (1))) (.branch 20 (.leaf (0)) (.leaf (4)))) (.branch 23 (.branch 22 (.leaf (3)) (.leaf (5))) (.branch 24 (.leaf (0)) (.leaf (1))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (8))) (.branch 28 (.leaf (0)) (.leaf (4)))) (.branch 31 (.branch 30 (.leaf (3)) (.leaf (1))) (.branch 32 (.leaf (0)) (.branch 33 (.leaf (6)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (4)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (5))) (.branch 41 (.leaf (2)) (.leaf (1))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (7))) (.branch 45 (.leaf (3)) (.leaf (4)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.branch 50 (.leaf (6)) (.leaf (0))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (3)) (.leaf (1))) (.branch 54 (.leaf (0)) (.leaf (4)))) (.branch 57 (.branch 56 (.leaf (2)) (.leaf (5))) (.branch 58 (.leaf (0)) (.leaf (1))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (3)) (.leaf (8))) (.branch 62 (.leaf (0)) (.leaf (4)))) (.branch 65 (.branch 64 (.leaf (2)) (.leaf (1))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (6)) (.leaf (3)))))))))
  code := certificateP9_4812
  counts := ![(.branch 32 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 20 (.branch 17 (.leaf (4)) (.leaf (5))) (.branch 24 (.leaf (6)) (.branch 28 (.leaf (7)) (.leaf (8)))))) (.branch 51 (.branch 39 (.branch 35 (.leaf (9)) (.leaf (10))) (.branch 43 (.leaf (11)) (.branch 47 (.leaf (12)) (.leaf (13))))) (.branch 58 (.branch 54 (.leaf (14)) (.leaf (15))) (.branch 62 (.leaf (16)) (.branch 66 (.leaf (17)) (.leaf (18))))))),
  (.branch 31 (.branch 14 (.branch 2 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 25 (.leaf (4)) (.leaf (5))))) (.branch 48 (.branch 36 (.leaf (6)) (.branch 42 (.leaf (7)) (.leaf (8)))) (.branch 59 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 65 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 11 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 18 (.leaf (2)) (.branch 26 (.leaf (3)) (.leaf (4))))) (.branch 49 (.branch 41 (.leaf (5)) (.leaf (6))) (.branch 56 (.leaf (7)) (.branch 64 (.leaf (8)) (.leaf (9)))))),
  (.branch 37 (.branch 15 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 22 (.leaf (2)) (.branch 30 (.leaf (3)) (.leaf (4))))) (.branch 52 (.branch 45 (.leaf (5)) (.leaf (6))) (.branch 60 (.leaf (7)) (.branch 68 (.leaf (8)) (.leaf (9)))))),
  (.branch 29 (.branch 12 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 38 (.leaf (4)) (.leaf (5))) (.branch 55 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 23 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 40 (.leaf (2)) (.branch 57 (.leaf (3)) (.leaf (4))))),
  (.branch 33 (.branch 16 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 67 (.leaf (3)) (.leaf (4))))),
  (.branch 10 (.leaf (0)) (.branch 44 (.leaf (1)) (.leaf (2)))),
  (.branch 27 (.leaf (0)) (.branch 61 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-25))),
  (.branch 2 (.leaf (0)) (.leaf (-11))),
  (.branch 3 (.leaf (0)) (.branch 18 (.leaf (-41)) (.leaf (-42)))),
  (.branch 22 (.branch 7 (.leaf (0)) (.leaf (-5))) (.branch 37 (.leaf (-6)) (.branch 52 (.leaf (-7)) (.leaf (-8))))),
  (.branch 4 (.leaf (0)) (.branch 12 (.leaf (-9)) (.leaf (-10)))),
  (.branch 6 (.leaf (0)) (.leaf (-11))),
  (.branch 16 (.leaf (0)) (.leaf (-1))),
  (.branch 10 (.leaf (0)) (.leaf (-24))),
  (.branch 27 (.leaf (0)) (.leaf (-7)))]
  high := ![(.branch 59 (.branch 36 (.leaf (-25)) (.branch 55 (.leaf (-24)) (.leaf (-22)))) (.branch 63 (.leaf (-20)) (.branch 67 (.leaf (-18)) (.leaf (-9))))),
  (.branch 60 (.branch 54 (.leaf (-11)) (.leaf (-10))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 65 (.branch 19 (.leaf (-42)) (.branch 57 (.leaf (-40)) (.leaf (-36)))) (.branch 66 (.leaf (-27)) (.branch 67 (.leaf (-18)) (.leaf (-9))))),
  (.branch 53 (.leaf (-8)) (.branch 61 (.leaf (-4)) (.leaf (0)))),
  (.branch 65 (.branch 64 (.leaf (-10)) (.leaf (-8))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.leaf (-1)),
  (.branch 56 (.branch 50 (.branch 47 (.branch 45 (.leaf (-24)) (.branch 46 (.leaf (-23)) (.leaf (-22)))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))) (.branch 53 (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))]
def witnessP9_287_4813 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (4)))) (.branch 6 (.branch 5 (.leaf (6)) (.leaf (0))) (.branch 7 (.leaf (1)) (.leaf (3))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (5)) (.leaf (8))) (.branch 11 (.leaf (2)) (.leaf (0)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (4))) (.branch 15 (.leaf (7)) (.branch 16 (.leaf (0)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (5)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (6)) (.leaf (4))) (.branch 24 (.leaf (1)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (8))) (.branch 28 (.leaf (2)) (.leaf (5)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (7)) (.branch 33 (.leaf (4)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (5)))) (.branch 40 (.branch 39 (.leaf (6)) (.leaf (0))) (.branch 41 (.leaf (1)) (.leaf (3))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (4)) (.leaf (8))) (.branch 45 (.leaf (2)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (5))) (.branch 49 (.leaf (7)) (.branch 50 (.leaf (0)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (4)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (6)) (.leaf (5))) (.branch 58 (.leaf (1)) (.leaf (3))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (8))) (.branch 62 (.leaf (2)) (.leaf (4)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (7)) (.branch 67 (.leaf (5)) (.leaf (3)))))))))
  code := certificateP9_4813
  counts := ![(.branch 31 (.branch 12 (.branch 1 (.leaf (0)) (.branch 6 (.leaf (1)) (.leaf (2)))) (.branch 21 (.branch 16 (.leaf (3)) (.leaf (4))) (.branch 26 (.leaf (5)) (.leaf (6))))) (.branch 50 (.branch 40 (.branch 35 (.leaf (7)) (.leaf (8))) (.branch 46 (.leaf (9)) (.leaf (10)))) (.branch 60 (.branch 55 (.leaf (11)) (.leaf (12))) (.branch 65 (.leaf (13)) (.leaf (14)))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 28 (.branch 11 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 45 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 62 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 17 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 59 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 14 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 23 (.leaf (2)) (.leaf (3)))) (.branch 52 (.branch 43 (.leaf (4)) (.leaf (5))) (.branch 63 (.leaf (6)) (.leaf (7))))),
  (.branch 38 (.branch 18 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 29 (.leaf (2)) (.leaf (3)))) (.branch 57 (.branch 48 (.leaf (4)) (.leaf (5))) (.branch 67 (.leaf (6)) (.leaf (7))))),
  (.branch 22 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.branch 56 (.leaf (3)) (.leaf (4))))),
  (.branch 32 (.branch 15 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.branch 66 (.leaf (3)) (.leaf (4))))),
  (.branch 27 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 44 (.leaf (2)) (.branch 61 (.leaf (3)) (.leaf (4)))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 35 (.leaf (-4)) (.leaf (-5)))),
  (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-11)) (.leaf (-13)))),
  (.branch 3 (.leaf (0)) (.branch 11 (.leaf (-11)) (.leaf (-12)))),
  (.branch 8 (.leaf (0)) (.leaf (-1))),
  (.branch 23 (.branch 4 (.leaf (0)) (.leaf (-6))) (.branch 52 (.leaf (-7)) (.leaf (-8)))),
  (.branch 18 (.branch 9 (.leaf (0)) (.leaf (-1))) (.branch 57 (.leaf (-2)) (.leaf (-3)))),
  (.branch 5 (.leaf (0)) (.leaf (-12))),
  (.branch 15 (.leaf (0)) (.leaf (-2))),
  (.branch 10 (.leaf (0)) (.leaf (-7)))]
  high := ![(.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3)))),
  (.branch 65 (.branch 59 (.leaf (-13)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 65 (.branch 63 (.leaf (-12)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 60 (.leaf (-1)) (.leaf (0))),
  (.branch 65 (.branch 53 (.leaf (-8)) (.branch 64 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3))))),
  (.leaf (-3)),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 67 (.leaf (-2)) (.leaf (-1))),
  (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))]
def witnessP9_287_4814 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (4)))) (.branch 6 (.branch 5 (.leaf (8)) (.leaf (0))) (.branch 7 (.leaf (1)) (.leaf (5))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (3)) (.leaf (6))) (.branch 11 (.leaf (0)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (4)) (.leaf (1))) (.branch 15 (.leaf (7)) (.branch 16 (.leaf (0)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (5)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (8)) (.leaf (4))) (.branch 24 (.leaf (1)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (3)) (.leaf (6))) (.branch 28 (.leaf (5)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (1))) (.branch 32 (.leaf (7)) (.branch 33 (.leaf (4)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (5)))) (.branch 40 (.branch 39 (.leaf (8)) (.leaf (0))) (.branch 41 (.leaf (1)) (.leaf (4))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (3)) (.leaf (6))) (.branch 45 (.leaf (0)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (5)) (.leaf (1))) (.branch 49 (.leaf (7)) (.branch 50 (.leaf (0)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (4)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (8)) (.leaf (5))) (.branch 58 (.leaf (1)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (3)) (.leaf (6))) (.branch 62 (.leaf (4)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (1))) (.branch 66 (.leaf (7)) (.branch 67 (.leaf (5)) (.leaf (3)))))))))
  code := certificateP9_4814
  counts := ![(.branch 30 (.branch 11 (.branch 1 (.leaf (0)) (.branch 6 (.leaf (1)) (.leaf (2)))) (.branch 21 (.branch 16 (.leaf (3)) (.leaf (4))) (.branch 25 (.leaf (5)) (.leaf (6))))) (.branch 50 (.branch 40 (.branch 35 (.leaf (7)) (.leaf (8))) (.branch 45 (.leaf (9)) (.leaf (10)))) (.branch 59 (.branch 55 (.leaf (11)) (.leaf (12))) (.branch 64 (.leaf (13)) (.leaf (14)))))),
  (.branch 31 (.branch 14 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 48 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 65 (.leaf (11)) (.leaf (12)))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 17 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 26 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 43 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 13 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 23 (.leaf (2)) (.leaf (3)))) (.branch 52 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 62 (.leaf (6)) (.leaf (7))))),
  (.branch 38 (.branch 18 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 28 (.leaf (2)) (.leaf (3)))) (.branch 57 (.branch 47 (.leaf (4)) (.leaf (5))) (.branch 67 (.leaf (6)) (.leaf (7))))),
  (.branch 27 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 44 (.leaf (2)) (.branch 61 (.leaf (3)) (.leaf (4))))),
  (.branch 32 (.branch 15 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.branch 66 (.leaf (3)) (.leaf (4))))),
  (.branch 22 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.branch 56 (.leaf (3)) (.leaf (4)))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 25 (.leaf (-27)) (.leaf (-29)))),
  (.branch 24 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-4)) (.leaf (-5)))) (.branch 41 (.leaf (-6)) (.branch 58 (.leaf (-7)) (.leaf (-8))))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.leaf (0)),
  (.branch 13 (.branch 4 (.leaf (0)) (.leaf (-40))) (.branch 42 (.leaf (-45)) (.leaf (-46)))),
  (.branch 8 (.leaf (0)) (.leaf (-12))),
  (.branch 10 (.leaf (0)) (.leaf (-7))),
  (.branch 15 (.leaf (0)) (.leaf (-2))),
  (.branch 5 (.leaf (0)) (.leaf (-12)))]
  high := ![(.branch 65 (.branch 60 (.leaf (-29)) (.leaf (-28))) (.branch 66 (.leaf (-21)) (.branch 67 (.leaf (-14)) (.leaf (-7))))),
  (.branch 66 (.branch 59 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5)))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.leaf (0)),
  (.branch 64 (.branch 53 (.branch 43 (.leaf (-46)) (.leaf (-44))) (.branch 63 (.leaf (-42)) (.leaf (-35)))) (.branch 66 (.branch 65 (.leaf (-28)) (.leaf (-21))) (.branch 67 (.leaf (-14)) (.leaf (-7))))),
  (.branch 48 (.branch 9 (.leaf (-12)) (.leaf (-11))) (.branch 58 (.leaf (-9)) (.leaf (-7)))),
  (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))),
  (.branch 67 (.leaf (-2)) (.leaf (-1))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4815 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (5)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (3)) (.leaf (2))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (6)) (.leaf (4)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (2))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (3)) (.leaf (7))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (8)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (3)) (.leaf (2))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (1))) (.branch 28 (.leaf (5)) (.leaf (4)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (2))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (3)) (.leaf (6)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (7)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (3)) (.leaf (2))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (1))) (.branch 45 (.leaf (8)) (.leaf (4)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (2))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (3)) (.leaf (5))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (6)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (1))) (.branch 58 (.leaf (3)) (.leaf (2))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (1))) (.branch 62 (.leaf (7)) (.leaf (4)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (2))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (3)) (.leaf (8)))))))))
  code := certificateP9_4815
  counts := ![(.branch 30 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 26 (.leaf (6)) (.leaf (7))))) (.branch 47 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 43 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 60 (.leaf (14)) (.branch 64 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 15 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 49 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 31 (.branch 14 (.branch 3 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 25 (.leaf (4)) (.leaf (5))))) (.branch 48 (.branch 37 (.leaf (6)) (.branch 42 (.leaf (7)) (.leaf (8)))) (.branch 59 (.branch 54 (.leaf (9)) (.leaf (10))) (.branch 65 (.leaf (11)) (.leaf (12)))))),
  (.branch 33 (.branch 16 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 50 (.branch 41 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 29 (.branch 12 (.leaf (0)) (.leaf (1))) (.branch 46 (.leaf (2)) (.branch 63 (.leaf (3)) (.leaf (4))))),
  (.branch 28 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 51 (.leaf (2)) (.leaf (3)))),
  (.branch 34 (.branch 11 (.leaf (0)) (.leaf (1))) (.branch 55 (.leaf (2)) (.leaf (3)))),
  (.branch 38 (.branch 17 (.leaf (0)) (.leaf (1))) (.branch 62 (.leaf (2)) (.leaf (3)))),
  (.branch 45 (.branch 21 (.leaf (0)) (.leaf (1))) (.branch 68 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 9 (.leaf (-14)) (.branch 13 (.leaf (-15)) (.leaf (-16))))),
  (.branch 6 (.branch 2 (.leaf (0)) (.leaf (-9))) (.branch 10 (.leaf (-10)) (.leaf (-11)))),
  (.branch 3 (.leaf (0)) (.branch 8 (.leaf (-8)) (.leaf (-10)))),
  (.branch 7 (.leaf (0)) (.leaf (-3))),
  (.branch 12 (.leaf (0)) (.leaf (-5))),
  (.branch 4 (.leaf (0)) (.leaf (-19))),
  (.branch 11 (.leaf (0)) (.branch 55 (.leaf (-12)) (.leaf (-14)))),
  (.branch 17 (.leaf (0)) (.branch 38 (.leaf (-6)) (.leaf (-8)))),
  (.branch 21 (.leaf (0)) (.leaf (-2)))]
  high := ![(.branch 66 (.branch 65 (.leaf (-16)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 62 (.leaf (-11)) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 66 (.branch 60 (.leaf (-10)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 59 (.leaf (-3)) (.leaf (-2))),
  (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))),
  (.branch 59 (.branch 54 (.branch 52 (.branch 5 (.leaf (-19)) (.leaf (-18))) (.branch 53 (.leaf (-17)) (.leaf (-16)))) (.branch 56 (.branch 55 (.leaf (-15)) (.leaf (-14))) (.branch 57 (.leaf (-13)) (.branch 58 (.leaf (-12)) (.leaf (-11)))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-10)) (.leaf (-9))) (.branch 62 (.leaf (-8)) (.leaf (-7)))) (.branch 65 (.branch 64 (.leaf (-6)) (.leaf (-5))) (.branch 66 (.leaf (-4)) (.branch 67 (.leaf (-3)) (.leaf (-2))))))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-14)) (.branch 57 (.leaf (-13)) (.leaf (-12)))) (.branch 59 (.leaf (-11)) (.branch 60 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.leaf (-8)) (.branch 63 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.branch 65 (.leaf (-5)) (.leaf (-4))) (.branch 67 (.leaf (-3)) (.leaf (-2)))))),
  (.branch 64 (.branch 39 (.leaf (-8)) (.branch 63 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.branch 65 (.leaf (-5)) (.leaf (-4))) (.branch 67 (.leaf (-3)) (.leaf (-2))))),
  (.branch 22 (.leaf (-2)) (.branch 46 (.leaf (-1)) (.leaf (0))))]
def witnessP9_287_4816 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (5)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (3))) (.branch 7 (.leaf (2)) (.leaf (1))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (6)) (.leaf (7))) (.branch 11 (.leaf (0)) (.leaf (4)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (3))) (.branch 15 (.leaf (2)) (.branch 16 (.leaf (0)) (.leaf (5))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (1)) (.leaf (2))) (.branch 20 (.leaf (0)) (.leaf (8)))) (.branch 23 (.branch 22 (.leaf (4)) (.leaf (3))) (.branch 24 (.leaf (1)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (6)) (.leaf (2))) (.branch 28 (.leaf (5)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (3)) (.branch 33 (.leaf (7)) (.leaf (4)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (5)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (3))) (.branch 41 (.leaf (2)) (.leaf (1))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (6)) (.leaf (8))) (.branch 45 (.leaf (0)) (.leaf (4)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (3))) (.branch 49 (.leaf (2)) (.branch 50 (.leaf (0)) (.leaf (5))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (1)) (.leaf (2))) (.branch 54 (.leaf (0)) (.leaf (7)))) (.branch 57 (.branch 56 (.leaf (4)) (.leaf (3))) (.branch 58 (.leaf (1)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (6)) (.leaf (2))) (.branch 62 (.leaf (5)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (3)) (.branch 67 (.leaf (8)) (.leaf (4)))))))))
  code := certificateP9_4816
  counts := ![(.branch 31 (.branch 11 (.branch 1 (.leaf (0)) (.branch 5 (.leaf (1)) (.leaf (2)))) (.branch 20 (.branch 16 (.leaf (3)) (.leaf (4))) (.branch 25 (.leaf (5)) (.leaf (6))))) (.branch 50 (.branch 39 (.branch 35 (.leaf (7)) (.leaf (8))) (.branch 45 (.leaf (9)) (.leaf (10)))) (.branch 59 (.branch 54 (.leaf (11)) (.leaf (12))) (.branch 65 (.leaf (13)) (.leaf (14)))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 18 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 42 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 52 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 29 (.branch 15 (.branch 3 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 49 (.branch 37 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 61 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 63 (.leaf (11)) (.leaf (12)))))),
  (.branch 32 (.branch 14 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 23 (.leaf (2)) (.leaf (3)))) (.branch 48 (.branch 40 (.leaf (4)) (.leaf (5))) (.branch 57 (.leaf (6)) (.branch 66 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 12 (.leaf (0)) (.branch 22 (.leaf (1)) (.leaf (2)))) (.branch 56 (.branch 46 (.leaf (3)) (.leaf (4))) (.branch 68 (.leaf (5)) (.leaf (6))))),
  (.branch 28 (.branch 4 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 38 (.leaf (3)) (.leaf (4))) (.branch 62 (.leaf (5)) (.leaf (6))))),
  (.branch 26 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 43 (.leaf (2)) (.branch 60 (.leaf (3)) (.leaf (4))))),
  (.branch 33 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 55 (.leaf (2)) (.leaf (3)))),
  (.branch 44 (.branch 21 (.leaf (0)) (.leaf (1))) (.branch 67 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-4))) (.branch 39 (.leaf (-5)) (.leaf (-6)))),
  (.branch 13 (.branch 2 (.leaf (0)) (.leaf (-15))) (.branch 18 (.leaf (-17)) (.branch 52 (.leaf (-20)) (.leaf (-22))))),
  (.branch 29 (.branch 7 (.branch 3 (.leaf (0)) (.leaf (-4))) (.branch 19 (.leaf (-7)) (.leaf (-9)))) (.branch 53 (.branch 41 (.leaf (-13)) (.leaf (-15))) (.branch 63 (.leaf (-17)) (.leaf (-21))))),
  (.branch 6 (.leaf (0)) (.branch 14 (.leaf (-5)) (.leaf (-6)))),
  (.branch 22 (.leaf (0)) (.branch 56 (.leaf (-2)) (.leaf (-3)))),
  (.branch 4 (.leaf (0)) (.branch 38 (.leaf (-8)) (.leaf (-10)))),
  (.branch 9 (.leaf (0)) (.leaf (-8))),
  (.branch 10 (.leaf (0)) (.branch 55 (.leaf (-38)) (.leaf (-39)))),
  (.branch 21 (.leaf (0)) (.leaf (-5)))]
  high := ![(.branch 66 (.branch 60 (.leaf (-6)) (.leaf (-5))) (.branch 67 (.leaf (-4)) (.leaf (-3)))),
  (.branch 65 (.branch 53 (.leaf (-22)) (.branch 59 (.leaf (-21)) (.leaf (-20)))) (.branch 66 (.leaf (-16)) (.branch 67 (.leaf (-12)) (.leaf (-8))))),
  (.branch 65 (.branch 64 (.leaf (-21)) (.leaf (-20))) (.branch 66 (.leaf (-19)) (.branch 67 (.leaf (-18)) (.leaf (-17))))),
  (.branch 58 (.branch 49 (.leaf (-6)) (.leaf (-5))) (.branch 67 (.leaf (-4)) (.leaf (-2)))),
  (.branch 57 (.leaf (-3)) (.branch 58 (.leaf (-1)) (.leaf (0)))),
  (.branch 65 (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8)))) (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-39)) (.branch 57 (.leaf (-36)) (.leaf (-33)))) (.branch 59 (.leaf (-30)) (.branch 60 (.leaf (-27)) (.leaf (-24))))) (.branch 64 (.branch 62 (.leaf (-21)) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 22 (.leaf (-5)) (.branch 45 (.leaf (-4)) (.leaf (-3))))]
def witnessP9_287_4817 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (5)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (3))) (.branch 7 (.leaf (7)) (.leaf (1))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (2)) (.leaf (0))) (.branch 11 (.leaf (6)) (.leaf (1)))) (.branch 14 (.branch 13 (.leaf (4)) (.leaf (0))) (.branch 15 (.leaf (2)) (.branch 16 (.leaf (1)) (.leaf (8))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (5)) (.leaf (0))) (.branch 20 (.leaf (3)) (.leaf (2)))) (.branch 23 (.branch 22 (.leaf (1)) (.leaf (0))) (.branch 24 (.leaf (6)) (.leaf (2))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (1)) (.leaf (4))) (.branch 28 (.leaf (0)) (.leaf (7)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (2))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (5)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (6)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (4))) (.branch 41 (.leaf (8)) (.leaf (1))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (2)) (.leaf (0))) (.branch 45 (.leaf (5)) (.leaf (1)))) (.branch 48 (.branch 47 (.leaf (3)) (.leaf (0))) (.branch 49 (.leaf (2)) (.branch 50 (.leaf (1)) (.leaf (7))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (6)) (.leaf (0))) (.branch 54 (.leaf (4)) (.leaf (2)))) (.branch 57 (.branch 56 (.leaf (1)) (.leaf (0))) (.branch 58 (.leaf (5)) (.leaf (2))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (1)) (.leaf (3))) (.branch 62 (.leaf (0)) (.leaf (8)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (2))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (6)) (.leaf (4)))))))))
  code := certificateP9_4817
  counts := ![(.branch 30 (.branch 14 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 28 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 62 (.leaf (14)) (.branch 64 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 12 (.branch 2 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 22 (.branch 16 (.leaf (3)) (.leaf (4))) (.branch 26 (.leaf (5)) (.leaf (6))))) (.branch 50 (.branch 42 (.branch 36 (.leaf (7)) (.leaf (8))) (.branch 46 (.leaf (9)) (.leaf (10)))) (.branch 60 (.branch 56 (.leaf (11)) (.leaf (12))) (.branch 66 (.leaf (13)) (.leaf (14)))))),
  (.branch 31 (.branch 15 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 21 (.leaf (3)) (.branch 25 (.leaf (4)) (.leaf (5))))) (.branch 49 (.branch 37 (.leaf (6)) (.branch 43 (.leaf (7)) (.leaf (8)))) (.branch 59 (.branch 55 (.leaf (9)) (.leaf (10))) (.branch 65 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 6 (.leaf (0)) (.branch 20 (.leaf (1)) (.leaf (2)))) (.branch 47 (.leaf (3)) (.branch 61 (.leaf (4)) (.leaf (5))))),
  (.branch 40 (.branch 13 (.leaf (0)) (.branch 27 (.leaf (1)) (.leaf (2)))) (.branch 54 (.leaf (3)) (.branch 68 (.leaf (4)) (.leaf (5))))),
  (.branch 33 (.branch 4 (.leaf (0)) (.branch 18 (.leaf (1)) (.leaf (2)))) (.branch 45 (.leaf (3)) (.branch 58 (.leaf (4)) (.leaf (5))))),
  (.branch 38 (.branch 11 (.leaf (0)) (.branch 24 (.leaf (1)) (.leaf (2)))) (.branch 52 (.leaf (3)) (.branch 67 (.leaf (4)) (.leaf (5))))),
  (.branch 29 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 51 (.leaf (2)) (.leaf (3)))),
  (.branch 41 (.branch 17 (.leaf (0)) (.leaf (1))) (.branch 63 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-24))) (.branch 30 (.leaf (-27)) (.branch 64 (.leaf (-38)) (.leaf (-48))))),
  (.branch 16 (.branch 2 (.leaf (0)) (.leaf (-3))) (.branch 50 (.leaf (-4)) (.leaf (-5)))),
  (.branch 25 (.branch 3 (.leaf (0)) (.leaf (-14))) (.branch 59 (.leaf (-20)) (.leaf (-24)))),
  (.branch 6 (.leaf (0)) (.leaf (-38))),
  (.branch 13 (.leaf (0)) (.branch 40 (.leaf (-3)) (.leaf (-4)))),
  (.branch 45 (.branch 4 (.leaf (0)) (.leaf (-10))) (.branch 58 (.leaf (-11)) (.leaf (-12)))),
  (.branch 11 (.leaf (0)) (.branch 24 (.leaf (-3)) (.leaf (-4)))),
  (.branch 29 (.branch 7 (.leaf (0)) (.leaf (-16))) (.branch 51 (.leaf (-17)) (.leaf (-18)))),
  (.branch 17 (.leaf (0)) (.leaf (-6)))]
  high := ![(.branch 66 (.branch 65 (.leaf (-48)) (.leaf (-41))) (.branch 67 (.leaf (-34)) (.leaf (-27)))),
  (.branch 61 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3)))),
  (.branch 66 (.branch 60 (.leaf (-24)) (.leaf (-23))) (.branch 67 (.leaf (-18)) (.leaf (-13)))),
  (.branch 63 (.branch 48 (.branch 7 (.leaf (-38)) (.leaf (-37))) (.branch 62 (.leaf (-35)) (.leaf (-30)))) (.branch 65 (.branch 64 (.leaf (-25)) (.leaf (-20))) (.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5)))))),
  (.branch 41 (.leaf (-4)) (.branch 55 (.leaf (-2)) (.leaf (0)))),
  (.branch 63 (.branch 60 (.branch 59 (.leaf (-12)) (.leaf (-11))) (.branch 61 (.leaf (-10)) (.branch 62 (.leaf (-9)) (.leaf (-8))))) (.branch 65 (.branch 64 (.leaf (-7)) (.leaf (-6))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3)))))),
  (.branch 53 (.leaf (-4)) (.leaf (-3))),
  (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (-18)) (.leaf (-17))) (.branch 54 (.leaf (-16)) (.leaf (-15)))) (.branch 57 (.branch 56 (.leaf (-14)) (.leaf (-13))) (.branch 58 (.leaf (-12)) (.leaf (-11))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-10)) (.leaf (-9))) (.branch 62 (.leaf (-8)) (.leaf (-7)))) (.branch 65 (.branch 64 (.leaf (-6)) (.leaf (-5))) (.branch 66 (.leaf (-4)) (.branch 67 (.leaf (-3)) (.leaf (-2))))))),
  (.branch 65 (.branch 64 (.leaf (-6)) (.leaf (-5))) (.branch 66 (.leaf (-4)) (.branch 67 (.leaf (-3)) (.leaf (-2)))))]
def witnessP9_287_4818 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (5)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (4))) (.branch 7 (.leaf (0)) (.leaf (6))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (3)) (.leaf (1))) (.branch 11 (.leaf (0)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (4))) (.branch 15 (.leaf (5)) (.branch 16 (.leaf (0)) (.leaf (7))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (1)) (.leaf (3))) (.branch 20 (.leaf (0)) (.leaf (2)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (4))) (.branch 24 (.leaf (1)) (.leaf (6))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (5))) (.branch 28 (.leaf (0)) (.leaf (3)))) (.branch 31 (.branch 30 (.leaf (2)) (.leaf (0))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (4)) (.leaf (8)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (2))) (.branch 37 (.leaf (0)) (.leaf (3)))) (.branch 40 (.branch 39 (.leaf (5)) (.leaf (1))) (.branch 41 (.leaf (0)) (.leaf (6))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (4))) (.branch 45 (.leaf (2)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (3))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (5)) (.leaf (7))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (2))) (.branch 54 (.leaf (4)) (.leaf (1)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (3))) (.branch 58 (.leaf (0)) (.leaf (6))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (5))) (.branch 62 (.leaf (2)) (.leaf (1)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (4))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (3)) (.leaf (8)))))))))
  code := certificateP9_4818
  counts := ![(.branch 35 (.branch 16 (.branch 7 (.branch 1 (.leaf (0)) (.branch 5 (.leaf (1)) (.leaf (2)))) (.branch 11 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 26 (.branch 20 (.leaf (6)) (.branch 22 (.leaf (7)) (.leaf (8)))) (.branch 28 (.leaf (9)) (.branch 31 (.leaf (10)) (.leaf (11)))))) (.branch 52 (.branch 43 (.branch 37 (.leaf (12)) (.branch 41 (.leaf (13)) (.leaf (14)))) (.branch 46 (.leaf (15)) (.branch 49 (.leaf (16)) (.leaf (17))))) (.branch 60 (.branch 56 (.leaf (18)) (.branch 58 (.leaf (19)) (.leaf (20)))) (.branch 64 (.leaf (21)) (.branch 66 (.leaf (22)) (.leaf (23))))))),
  (.branch 32 (.branch 10 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 18 (.leaf (2)) (.branch 24 (.leaf (3)) (.leaf (4))))) (.branch 47 (.branch 40 (.leaf (5)) (.leaf (6))) (.branch 55 (.leaf (7)) (.branch 63 (.leaf (8)) (.leaf (9)))))),
  (.branch 30 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (3)))) (.branch 45 (.branch 36 (.leaf (4)) (.leaf (5))) (.branch 53 (.leaf (6)) (.branch 62 (.leaf (7)) (.leaf (8)))))),
  (.branch 38 (.branch 19 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 29 (.leaf (2)) (.leaf (3)))) (.branch 57 (.branch 48 (.leaf (4)) (.leaf (5))) (.branch 67 (.leaf (6)) (.leaf (7))))),
  (.branch 33 (.branch 14 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 23 (.leaf (2)) (.leaf (3)))) (.branch 54 (.branch 44 (.leaf (4)) (.leaf (5))) (.branch 65 (.leaf (6)) (.leaf (7))))),
  (.branch 27 (.branch 4 (.leaf (0)) (.branch 15 (.leaf (1)) (.leaf (2)))) (.branch 50 (.branch 39 (.leaf (3)) (.leaf (4))) (.branch 61 (.leaf (5)) (.leaf (6))))),
  (.branch 25 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 42 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 17 (.leaf (0)) (.branch 51 (.leaf (1)) (.leaf (2)))),
  (.branch 34 (.leaf (0)) (.branch 68 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 60 (.leaf (-2)) (.leaf (-3)))),
  (.branch 2 (.leaf (0)) (.branch 24 (.leaf (-45)) (.leaf (-52)))),
  (.branch 36 (.branch 3 (.leaf (0)) (.leaf (-29))) (.branch 53 (.leaf (-40)) (.leaf (-43)))),
  (.branch 38 (.branch 9 (.leaf (0)) (.leaf (-3))) (.branch 57 (.leaf (-4)) (.leaf (-6)))),
  (.branch 14 (.branch 6 (.leaf (0)) (.leaf (-13))) (.branch 23 (.leaf (-20)) (.branch 33 (.leaf (-24)) (.leaf (-25))))),
  (.branch 4 (.leaf (0)) (.branch 15 (.leaf (-15)) (.leaf (-16)))),
  (.branch 8 (.leaf (0)) (.leaf (-9))),
  (.branch 17 (.leaf (0)) (.leaf (-17))),
  (.leaf (0))]
  high := ![(.branch 67 (.leaf (-3)) (.leaf (-2))),
  (.branch 64 (.branch 48 (.branch 25 (.leaf (-52)) (.leaf (-51))) (.branch 56 (.leaf (-48)) (.leaf (-45)))) (.branch 66 (.branch 65 (.leaf (-37)) (.leaf (-29))) (.branch 67 (.leaf (-21)) (.leaf (-13))))),
  (.branch 64 (.branch 54 (.leaf (-43)) (.branch 63 (.leaf (-42)) (.leaf (-37)))) (.branch 66 (.branch 65 (.leaf (-32)) (.leaf (-27))) (.branch 67 (.leaf (-22)) (.leaf (-17))))),
  (.branch 58 (.leaf (-6)) (.leaf (-5))),
  (.branch 55 (.branch 34 (.leaf (-25)) (.leaf (-24))) (.branch 66 (.leaf (-22)) (.branch 67 (.leaf (-19)) (.leaf (-16))))),
  (.branch 64 (.branch 62 (.leaf (-16)) (.branch 63 (.leaf (-14)) (.leaf (-12)))) (.branch 66 (.branch 65 (.leaf (-10)) (.leaf (-8))) (.branch 67 (.leaf (-6)) (.leaf (-4))))),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (-17)) (.leaf (-16))) (.branch 54 (.leaf (-15)) (.leaf (-14)))) (.branch 57 (.branch 56 (.leaf (-13)) (.leaf (-12))) (.branch 58 (.leaf (-11)) (.leaf (-10))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.leaf (0))]
def witnessP9_287_4819 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (5)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (4))) (.branch 7 (.leaf (1)) (.leaf (3))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (7))) (.branch 11 (.leaf (2)) (.leaf (1)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (3))) (.branch 15 (.leaf (6)) (.branch 16 (.leaf (0)) (.leaf (1))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (4)) (.leaf (2))) (.branch 20 (.leaf (0)) (.leaf (5)))) (.branch 23 (.branch 22 (.leaf (1)) (.leaf (3))) (.branch 24 (.leaf (0)) (.leaf (8))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (1))) (.branch 28 (.leaf (0)) (.leaf (4)))) (.branch 31 (.branch 30 (.leaf (3)) (.leaf (0))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (2)) (.leaf (6)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (3))) (.branch 37 (.leaf (1)) (.leaf (5)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (2))) (.branch 41 (.leaf (4)) (.leaf (1))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (7))) (.branch 45 (.leaf (3)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (2))) (.branch 49 (.leaf (6)) (.branch 50 (.leaf (0)) (.leaf (4))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (1)) (.leaf (3))) (.branch 54 (.leaf (0)) (.leaf (5)))) (.branch 57 (.branch 56 (.leaf (2)) (.leaf (1))) (.branch 58 (.leaf (0)) (.leaf (8))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (1)) (.leaf (3))) (.branch 62 (.leaf (0)) (.leaf (4)))) (.branch 65 (.branch 64 (.leaf (2)) (.leaf (1))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (3)) (.leaf (6)))))))))
  code := certificateP9_4819
  counts := ![(.branch 31 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 20 (.branch 16 (.leaf (4)) (.leaf (5))) (.branch 24 (.leaf (6)) (.branch 28 (.leaf (7)) (.leaf (8)))))) (.branch 50 (.branch 39 (.branch 35 (.leaf (9)) (.leaf (10))) (.branch 43 (.leaf (11)) (.branch 46 (.leaf (12)) (.leaf (13))))) (.branch 58 (.branch 54 (.leaf (14)) (.leaf (15))) (.branch 62 (.leaf (16)) (.branch 66 (.leaf (17)) (.leaf (18))))))),
  (.branch 32 (.branch 12 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 22 (.branch 17 (.leaf (3)) (.leaf (4))) (.branch 27 (.leaf (5)) (.leaf (6))))) (.branch 52 (.branch 42 (.branch 37 (.leaf (7)) (.leaf (8))) (.branch 47 (.leaf (9)) (.leaf (10)))) (.branch 60 (.branch 57 (.leaf (11)) (.leaf (12))) (.branch 65 (.leaf (13)) (.leaf (14)))))),
  (.branch 33 (.branch 11 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 19 (.leaf (2)) (.branch 26 (.leaf (3)) (.leaf (4))))) (.branch 48 (.branch 40 (.leaf (5)) (.leaf (6))) (.branch 56 (.leaf (7)) (.branch 64 (.leaf (8)) (.leaf (9)))))),
  (.branch 36 (.branch 14 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 23 (.leaf (2)) (.branch 30 (.leaf (3)) (.leaf (4))))) (.branch 53 (.branch 45 (.leaf (5)) (.leaf (6))) (.branch 61 (.leaf (7)) (.branch 67 (.leaf (8)) (.leaf (9)))))),
  (.branch 29 (.branch 6 (.leaf (0)) (.branch 18 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 41 (.leaf (3)) (.leaf (4))) (.branch 63 (.leaf (5)) (.leaf (6))))),
  (.branch 21 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 38 (.leaf (2)) (.branch 55 (.leaf (3)) (.leaf (4))))),
  (.branch 34 (.branch 15 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.branch 68 (.leaf (3)) (.leaf (4))))),
  (.branch 10 (.leaf (0)) (.branch 44 (.leaf (1)) (.leaf (2)))),
  (.branch 25 (.leaf (0)) (.branch 59 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 16 (.branch 1 (.leaf (0)) (.leaf (-14))) (.branch 31 (.leaf (-15)) (.branch 46 (.leaf (-16)) (.leaf (-17))))),
  (.branch 2 (.leaf (0)) (.branch 60 (.leaf (-38)) (.leaf (-52)))),
  (.branch 33 (.branch 3 (.leaf (0)) (.leaf (-14))) (.branch 40 (.leaf (-16)) (.leaf (-18)))),
  (.branch 36 (.branch 14 (.leaf (0)) (.leaf (-2))) (.branch 67 (.leaf (-4)) (.leaf (-5)))),
  (.branch 6 (.leaf (0)) (.branch 51 (.leaf (-27)) (.leaf (-30)))),
  (.branch 4 (.leaf (0)) (.leaf (-13))),
  (.branch 15 (.leaf (0)) (.branch 49 (.leaf (-3)) (.leaf (-5)))),
  (.branch 10 (.leaf (0)) (.leaf (-24))),
  (.branch 25 (.leaf (0)) (.leaf (-9)))]
  high := ![(.branch 55 (.branch 47 (.leaf (-17)) (.branch 51 (.leaf (-16)) (.leaf (-15)))) (.branch 63 (.branch 59 (.leaf (-14)) (.leaf (-13))) (.branch 67 (.leaf (-12)) (.leaf (-7))))),
  (.branch 66 (.branch 61 (.leaf (-52)) (.leaf (-51))) (.branch 67 (.leaf (-38)) (.leaf (-25)))),
  (.branch 57 (.branch 41 (.leaf (-18)) (.branch 49 (.leaf (-17)) (.leaf (-16)))) (.branch 66 (.branch 65 (.leaf (-15)) (.leaf (-12))) (.branch 67 (.leaf (-9)) (.leaf (-6))))),
  (.leaf (-5)),
  (.branch 65 (.branch 52 (.leaf (-30)) (.branch 64 (.leaf (-27)) (.leaf (-22)))) (.branch 66 (.leaf (-17)) (.branch 67 (.leaf (-12)) (.leaf (-7))))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 52 (.branch 50 (.leaf (-5)) (.branch 51 (.leaf (-4)) (.leaf (-3)))) (.branch 53 (.leaf (-2)) (.branch 54 (.leaf (-1)) (.leaf (0))))),
  (.branch 56 (.branch 50 (.branch 47 (.branch 45 (.leaf (-24)) (.branch 46 (.leaf (-23)) (.leaf (-22)))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))) (.branch 53 (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4820 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (5)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (4))) (.branch 7 (.leaf (1)) (.leaf (8))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (3))) (.branch 11 (.leaf (6)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (7)) (.branch 16 (.leaf (4)) (.leaf (5))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (8)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (3))) (.branch 24 (.leaf (1)) (.leaf (6))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (4))) (.branch 28 (.leaf (7)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (5)) (.branch 33 (.leaf (3)) (.leaf (8)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (6)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (4))) (.branch 41 (.leaf (1)) (.leaf (7))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (3))) (.branch 45 (.leaf (5)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (8)) (.branch 50 (.leaf (4)) (.leaf (6))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (7)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (3))) (.branch 58 (.leaf (1)) (.leaf (5))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (4))) (.branch 62 (.leaf (8)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (6)) (.branch 67 (.leaf (3)) (.leaf (7)))))))))
  code := certificateP9_4820
  counts := ![(.branch 31 (.branch 14 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 26 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 43 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 60 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 10 (.leaf (0)) (.branch 23 (.leaf (1)) (.leaf (2)))) (.branch 57 (.branch 44 (.leaf (3)) (.leaf (4))) (.branch 67 (.leaf (5)) (.leaf (6))))),
  (.branch 27 (.branch 6 (.leaf (0)) (.branch 16 (.leaf (1)) (.leaf (2)))) (.branch 50 (.branch 40 (.leaf (3)) (.leaf (4))) (.branch 61 (.leaf (5)) (.leaf (6))))),
  (.branch 32 (.branch 4 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 45 (.leaf (3)) (.branch 59 (.leaf (4)) (.leaf (5))))),
  (.branch 38 (.branch 11 (.leaf (0)) (.branch 25 (.leaf (1)) (.leaf (2)))) (.branch 51 (.leaf (3)) (.branch 66 (.leaf (4)) (.leaf (5))))),
  (.branch 42 (.branch 15 (.leaf (0)) (.branch 28 (.leaf (1)) (.leaf (2)))) (.branch 55 (.leaf (3)) (.branch 68 (.leaf (4)) (.leaf (5))))),
  (.branch 34 (.branch 8 (.leaf (0)) (.branch 21 (.leaf (1)) (.leaf (2)))) (.branch 49 (.leaf (3)) (.branch 62 (.leaf (4)) (.leaf (5)))))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 9 (.leaf (-14)) (.leaf (-15)))),
  (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-11)) (.leaf (-13)))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 33 (.branch 10 (.leaf (0)) (.leaf (-2))) (.branch 44 (.leaf (-3)) (.branch 67 (.leaf (-4)) (.leaf (-5))))),
  (.branch 27 (.branch 6 (.leaf (0)) (.branch 16 (.leaf (-6)) (.leaf (-8)))) (.branch 50 (.leaf (-9)) (.branch 61 (.leaf (-10)) (.leaf (-11))))),
  (.branch 4 (.leaf (0)) (.branch 17 (.leaf (-10)) (.leaf (-11)))),
  (.branch 38 (.branch 11 (.leaf (0)) (.leaf (-3))) (.branch 51 (.leaf (-4)) (.leaf (-5)))),
  (.branch 55 (.leaf (0)) (.leaf (-1))),
  (.branch 21 (.branch 8 (.leaf (0)) (.leaf (-6))) (.branch 34 (.leaf (-7)) (.leaf (-8))))]
  high := ![(.branch 66 (.branch 61 (.leaf (-15)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 65 (.branch 59 (.leaf (-13)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.leaf (-5)),
  (.branch 64 (.branch 62 (.leaf (-11)) (.branch 63 (.leaf (-10)) (.leaf (-9)))) (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-11)) (.leaf (-10))) (.branch 62 (.leaf (-9)) (.leaf (-8)))) (.branch 65 (.branch 64 (.leaf (-7)) (.leaf (-6))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3)))))),
  (.branch 52 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3)))),
  (.branch 56 (.leaf (-1)) (.leaf (0))),
  (.branch 65 (.branch 63 (.leaf (-8)) (.branch 64 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3)))))]
def witnessP9_287_4821 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (5)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (7))) (.branch 7 (.leaf (4)) (.leaf (1))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (3))) (.branch 11 (.leaf (6)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (8))) (.branch 15 (.leaf (0)) (.branch 16 (.leaf (4)) (.leaf (1))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (5)) (.leaf (0))) (.branch 20 (.leaf (7)) (.leaf (2)))) (.branch 23 (.branch 22 (.leaf (3)) (.leaf (1))) (.branch 24 (.leaf (6)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (8)) (.leaf (1))) (.branch 28 (.leaf (4)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (2)) (.leaf (5))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (3)) (.leaf (7)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (6)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (8))) (.branch 41 (.leaf (4)) (.leaf (1))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (3))) (.branch 45 (.leaf (5)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (7))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (4)) (.leaf (1))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (6)) (.leaf (0))) (.branch 54 (.leaf (8)) (.leaf (2)))) (.branch 57 (.branch 56 (.leaf (3)) (.leaf (1))) (.branch 58 (.leaf (5)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (7)) (.leaf (1))) (.branch 62 (.leaf (4)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (2)) (.leaf (6))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (3)) (.leaf (8)))))))))
  code := certificateP9_4821
  counts := ![(.branch 29 (.branch 9 (.branch 1 (.leaf (0)) (.branch 5 (.leaf (1)) (.leaf (2)))) (.branch 19 (.branch 15 (.leaf (3)) (.leaf (4))) (.branch 25 (.leaf (5)) (.leaf (6))))) (.branch 49 (.branch 39 (.branch 35 (.leaf (7)) (.leaf (8))) (.branch 43 (.leaf (9)) (.leaf (10)))) (.branch 59 (.branch 53 (.leaf (11)) (.leaf (12))) (.branch 63 (.leaf (13)) (.leaf (14)))))),
  (.branch 32 (.branch 13 (.branch 2 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 23 (.branch 17 (.leaf (3)) (.leaf (4))) (.branch 27 (.leaf (5)) (.leaf (6))))) (.branch 51 (.branch 42 (.branch 36 (.leaf (7)) (.leaf (8))) (.branch 47 (.leaf (9)) (.leaf (10)))) (.branch 61 (.branch 57 (.leaf (11)) (.leaf (12))) (.branch 66 (.leaf (13)) (.leaf (14)))))),
  (.branch 30 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 55 (.leaf (6)) (.branch 64 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 10 (.leaf (0)) (.branch 22 (.leaf (1)) (.leaf (2)))) (.branch 56 (.branch 44 (.leaf (3)) (.leaf (4))) (.branch 67 (.leaf (5)) (.leaf (6))))),
  (.branch 28 (.branch 7 (.leaf (0)) (.branch 16 (.leaf (1)) (.leaf (2)))) (.branch 50 (.branch 41 (.leaf (3)) (.leaf (4))) (.branch 62 (.leaf (5)) (.leaf (6))))),
  (.branch 31 (.branch 4 (.leaf (0)) (.branch 18 (.leaf (1)) (.leaf (2)))) (.branch 45 (.leaf (3)) (.branch 58 (.leaf (4)) (.leaf (5))))),
  (.branch 38 (.branch 11 (.leaf (0)) (.branch 24 (.leaf (1)) (.leaf (2)))) (.branch 52 (.leaf (3)) (.branch 65 (.leaf (4)) (.leaf (5))))),
  (.branch 34 (.branch 6 (.leaf (0)) (.branch 20 (.leaf (1)) (.leaf (2)))) (.branch 48 (.leaf (3)) (.branch 60 (.leaf (4)) (.leaf (5))))),
  (.branch 40 (.branch 14 (.leaf (0)) (.branch 26 (.leaf (1)) (.leaf (2)))) (.branch 54 (.leaf (3)) (.branch 68 (.leaf (4)) (.leaf (5)))))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-4))) (.branch 9 (.leaf (-5)) (.branch 43 (.leaf (-6)) (.leaf (-7))))),
  (.branch 2 (.leaf (0)) (.branch 36 (.leaf (-3)) (.leaf (-4)))),
  (.branch 3 (.leaf (0)) (.branch 37 (.leaf (-17)) (.leaf (-19)))),
  (.branch 10 (.leaf (0)) (.leaf (-4))),
  (.branch 16 (.branch 7 (.leaf (0)) (.leaf (-5))) (.branch 50 (.leaf (-8)) (.leaf (-10)))),
  (.branch 31 (.branch 4 (.leaf (0)) (.leaf (-48))) (.branch 58 (.leaf (-49)) (.leaf (-50)))),
  (.branch 11 (.leaf (0)) (.branch 24 (.leaf (-13)) (.leaf (-16)))),
  (.branch 6 (.leaf (0)) (.branch 60 (.leaf (-31)) (.leaf (-35)))),
  (.branch 26 (.leaf (0)) (.leaf (-6)))]
  high := ![(.branch 65 (.branch 64 (.leaf (-7)) (.leaf (-6))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3))))),
  (.branch 67 (.leaf (-4)) (.leaf (-3))),
  (.branch 56 (.branch 38 (.leaf (-19)) (.branch 47 (.leaf (-18)) (.leaf (-17)))) (.branch 66 (.branch 65 (.leaf (-16)) (.leaf (-13))) (.branch 67 (.leaf (-10)) (.leaf (-7))))),
  (.branch 45 (.leaf (-4)) (.leaf (-3))),
  (.branch 65 (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8)))) (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 63 (.branch 60 (.branch 59 (.leaf (-50)) (.leaf (-45))) (.branch 61 (.leaf (-40)) (.branch 62 (.leaf (-35)) (.leaf (-30))))) (.branch 65 (.branch 64 (.leaf (-25)) (.leaf (-20))) (.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5)))))),
  (.branch 66 (.branch 25 (.leaf (-16)) (.leaf (-15))) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 64 (.branch 62 (.branch 61 (.leaf (-35)) (.leaf (-31))) (.branch 63 (.leaf (-27)) (.leaf (-23)))) (.branch 66 (.branch 65 (.leaf (-19)) (.leaf (-15))) (.branch 67 (.leaf (-11)) (.leaf (-7))))),
  (.branch 41 (.branch 27 (.leaf (-6)) (.leaf (-5))) (.branch 55 (.leaf (-4)) (.leaf (0))))]
def witnessP9_287_4822 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (5)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (0))) (.branch 7 (.leaf (1)) (.leaf (3))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (7)) (.leaf (0))) (.branch 11 (.leaf (2)) (.leaf (4)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (5)) (.branch 16 (.leaf (6)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (8)))) (.branch 23 (.branch 22 (.leaf (4)) (.leaf (0))) (.branch 24 (.leaf (1)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (5)) (.leaf (0))) (.branch 28 (.leaf (2)) (.leaf (4)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (7)) (.branch 33 (.leaf (6)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (5)))) (.branch 40 (.branch 39 (.leaf (4)) (.leaf (0))) (.branch 41 (.leaf (1)) (.leaf (3))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (8)) (.leaf (0))) (.branch 45 (.leaf (2)) (.leaf (4)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (5)) (.branch 50 (.leaf (6)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (7)))) (.branch 57 (.branch 56 (.leaf (4)) (.leaf (0))) (.branch 58 (.leaf (1)) (.leaf (3))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (5)) (.leaf (0))) (.branch 62 (.leaf (2)) (.leaf (4)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (8)) (.branch 67 (.leaf (6)) (.leaf (3)))))))))
  code := certificateP9_4822
  counts := ![(.branch 31 (.branch 14 (.branch 6 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 28 (.branch 11 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 45 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 62 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 17 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 59 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 29 (.branch 12 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 22 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 39 (.leaf (4)) (.leaf (5))) (.branch 56 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 26 (.branch 4 (.leaf (0)) (.branch 15 (.leaf (1)) (.leaf (2)))) (.branch 49 (.branch 38 (.leaf (3)) (.leaf (4))) (.branch 60 (.leaf (5)) (.leaf (6))))),
  (.branch 33 (.branch 16 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 67 (.leaf (3)) (.leaf (4))))),
  (.branch 32 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 55 (.leaf (2)) (.leaf (3)))),
  (.branch 43 (.branch 21 (.leaf (0)) (.leaf (1))) (.branch 66 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-13))),
  (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-11)) (.leaf (-13)))),
  (.branch 3 (.leaf (0)) (.branch 11 (.leaf (-11)) (.leaf (-12)))),
  (.branch 8 (.leaf (0)) (.leaf (-1))),
  (.branch 29 (.branch 5 (.leaf (0)) (.branch 12 (.leaf (-4)) (.leaf (-6)))) (.branch 46 (.leaf (-7)) (.branch 63 (.leaf (-8)) (.leaf (-9))))),
  (.branch 15 (.branch 4 (.leaf (0)) (.leaf (-22))) (.branch 26 (.leaf (-23)) (.leaf (-24)))),
  (.branch 16 (.leaf (0)) (.leaf (-1))),
  (.branch 9 (.leaf (0)) (.leaf (-41))),
  (.branch 21 (.leaf (0)) (.branch 43 (.leaf (-5)) (.leaf (-7))))]
  high := ![(.branch 66 (.branch 53 (.leaf (-13)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 65 (.branch 59 (.leaf (-13)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 65 (.branch 63 (.leaf (-12)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 60 (.leaf (-1)) (.leaf (0))),
  (.branch 65 (.branch 64 (.leaf (-9)) (.leaf (-8))) (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 64 (.branch 62 (.branch 61 (.leaf (-24)) (.leaf (-21))) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.leaf (-1)),
  (.branch 60 (.branch 56 (.branch 10 (.leaf (-41)) (.branch 33 (.leaf (-40)) (.leaf (-39)))) (.branch 58 (.branch 57 (.leaf (-36)) (.leaf (-33))) (.branch 59 (.leaf (-30)) (.leaf (-27))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-24)) (.leaf (-21))) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 44 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-3))))]
def witnessP9_287_4823 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (6)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (3)) (.leaf (5))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (4))) (.branch 11 (.leaf (1)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (4)) (.leaf (0))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (1)) (.leaf (5))) (.branch 20 (.leaf (2)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (7)) (.leaf (1))) (.branch 24 (.leaf (3)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (4)) (.leaf (1))) (.branch 28 (.leaf (0)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (5)) (.leaf (0))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (3)) (.leaf (4)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (6)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (3)) (.leaf (5))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (4))) (.branch 45 (.leaf (1)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (4)) (.leaf (0))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (1)) (.leaf (5))) (.branch 54 (.leaf (2)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (8)) (.leaf (1))) (.branch 58 (.leaf (3)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (4)) (.leaf (1))) (.branch 62 (.leaf (0)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (5)) (.leaf (0))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (3)) (.leaf (4)))))))))
  code := certificateP9_4823
  counts := ![(.branch 31 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 21 (.branch 17 (.leaf (4)) (.leaf (5))) (.branch 25 (.leaf (6)) (.branch 28 (.leaf (7)) (.leaf (8)))))) (.branch 51 (.branch 39 (.branch 35 (.leaf (9)) (.leaf (10))) (.branch 43 (.leaf (11)) (.branch 47 (.leaf (12)) (.leaf (13))))) (.branch 59 (.branch 55 (.leaf (14)) (.leaf (15))) (.branch 62 (.leaf (16)) (.branch 65 (.leaf (17)) (.leaf (18))))))),
  (.branch 32 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 45 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 15 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 49 (.branch 41 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 16 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 26 (.leaf (2)) (.leaf (3)))) (.branch 50 (.branch 44 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 30 (.branch 8 (.leaf (0)) (.branch 19 (.leaf (1)) (.leaf (2)))) (.branch 53 (.branch 42 (.leaf (3)) (.leaf (4))) (.branch 64 (.leaf (5)) (.leaf (6))))),
  (.branch 4 (.leaf (0)) (.branch 38 (.leaf (1)) (.leaf (2)))),
  (.branch 22 (.leaf (0)) (.leaf (1))),
  (.branch 56 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 31 (.branch 1 (.leaf (0)) (.leaf (-20))) (.branch 65 (.leaf (-26)) (.leaf (-31)))),
  (.branch 14 (.branch 2 (.leaf (0)) (.branch 6 (.leaf (-7)) (.leaf (-8)))) (.branch 48 (.branch 18 (.leaf (-10)) (.leaf (-11))) (.branch 52 (.leaf (-12)) (.leaf (-13))))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 7 (.leaf (0)) (.branch 15 (.leaf (-3)) (.leaf (-4)))),
  (.branch 16 (.leaf (0)) (.branch 50 (.leaf (-2)) (.leaf (-4)))),
  (.branch 19 (.branch 8 (.leaf (0)) (.leaf (-10))) (.branch 30 (.leaf (-11)) (.leaf (-12)))),
  (.branch 4 (.leaf (0)) (.leaf (-30))),
  (.branch 22 (.leaf (0)) (.leaf (-46))),
  (.branch 56 (.leaf (0)) (.leaf (-12)))]
  high := ![(.branch 66 (.leaf (-31)) (.branch 67 (.leaf (-24)) (.leaf (-17)))),
  (.branch 62 (.branch 53 (.leaf (-13)) (.leaf (-12))) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 50 (.leaf (-4)) (.branch 59 (.leaf (-3)) (.leaf (-2)))),
  (.branch 61 (.branch 51 (.leaf (-4)) (.leaf (-3))) (.branch 62 (.leaf (-2)) (.branch 63 (.leaf (-1)) (.leaf (0))))),
  (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 53 (.branch 45 (.branch 41 (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))) (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.leaf (-20)))) (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))))) (.branch 60 (.branch 56 (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))) (.branch 58 (.branch 57 (.leaf (-12)) (.leaf (-11))) (.branch 59 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 45 (.branch 33 (.branch 27 (.branch 24 (.branch 23 (.leaf (-46)) (.leaf (-45))) (.branch 25 (.leaf (-44)) (.branch 26 (.leaf (-43)) (.leaf (-42))))) (.branch 30 (.branch 28 (.leaf (-41)) (.branch 29 (.leaf (-40)) (.leaf (-39)))) (.branch 31 (.leaf (-38)) (.branch 32 (.leaf (-37)) (.leaf (-36)))))) (.branch 39 (.branch 36 (.branch 34 (.leaf (-35)) (.branch 35 (.leaf (-34)) (.leaf (-33)))) (.branch 37 (.leaf (-32)) (.branch 38 (.leaf (-31)) (.leaf (-30))))) (.branch 42 (.branch 40 (.leaf (-29)) (.branch 41 (.leaf (-28)) (.leaf (-27)))) (.branch 43 (.leaf (-26)) (.branch 44 (.leaf (-25)) (.leaf (-24))))))) (.branch 56 (.branch 50 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))) (.branch 53 (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4824 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (6)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (4)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (3)) (.leaf (2))) (.branch 11 (.leaf (1)) (.leaf (0)))) (.branch 14 (.branch 13 (.leaf (5)) (.leaf (1))) (.branch 15 (.leaf (0)) (.branch 16 (.leaf (2)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (7)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (4)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (3)) (.leaf (2))) (.branch 28 (.leaf (1)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (5)) (.leaf (1))) (.branch 32 (.leaf (0)) (.branch 33 (.leaf (2)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (6)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (4)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (3)) (.leaf (2))) (.branch 45 (.leaf (1)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (5)) (.leaf (1))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (2)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (8)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (1))) (.branch 58 (.leaf (4)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (3)) (.leaf (2))) (.branch 62 (.leaf (1)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (5)) (.leaf (1))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (2)) (.leaf (3)))))))))
  code := certificateP9_4824
  counts := ![(.branch 32 (.branch 15 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 12 (.leaf (3)) (.leaf (4))))) (.branch 22 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 25 (.leaf (7)) (.branch 29 (.leaf (8)) (.leaf (9)))))) (.branch 49 (.branch 39 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 42 (.leaf (12)) (.branch 46 (.leaf (13)) (.leaf (14))))) (.branch 59 (.branch 52 (.leaf (15)) (.branch 56 (.leaf (16)) (.leaf (17)))) (.branch 63 (.leaf (18)) (.branch 66 (.leaf (19)) (.leaf (20))))))),
  (.branch 31 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 28 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 45 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 62 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 33 (.branch 16 (.branch 3 (.leaf (0)) (.branch 10 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 50 (.branch 37 (.leaf (6)) (.branch 44 (.leaf (7)) (.leaf (8)))) (.branch 61 (.branch 54 (.leaf (9)) (.leaf (10))) (.branch 67 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 17 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 26 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 43 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 24 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (2)) (.branch 58 (.leaf (3)) (.leaf (4))))),
  (.branch 30 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 47 (.leaf (2)) (.branch 64 (.leaf (3)) (.leaf (4))))),
  (.branch 4 (.leaf (0)) (.branch 38 (.leaf (1)) (.leaf (2)))),
  (.branch 21 (.leaf (0)) (.leaf (1))),
  (.branch 55 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-12))),
  (.branch 14 (.branch 2 (.leaf (0)) (.branch 6 (.leaf (-7)) (.leaf (-8)))) (.branch 48 (.branch 31 (.leaf (-10)) (.leaf (-11))) (.branch 65 (.leaf (-12)) (.leaf (-13))))),
  (.branch 20 (.branch 3 (.leaf (0)) (.leaf (-3))) (.branch 37 (.leaf (-4)) (.branch 54 (.leaf (-5)) (.leaf (-6))))),
  (.leaf (0)),
  (.branch 7 (.leaf (0)) (.leaf (-10))),
  (.branch 13 (.leaf (0)) (.leaf (-4))),
  (.branch 4 (.leaf (0)) (.leaf (-30))),
  (.branch 21 (.leaf (0)) (.leaf (-47))),
  (.branch 55 (.leaf (0)) (.leaf (-13)))]
  high := ![(.branch 60 (.branch 53 (.leaf (-12)) (.leaf (-11))) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 66 (.leaf (-13)) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.branch 55 (.leaf (-6)) (.leaf (-5))),
  (.leaf (0)),
  (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))),
  (.branch 53 (.branch 45 (.branch 41 (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))) (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.leaf (-20)))) (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))))) (.branch 60 (.branch 56 (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))) (.branch 58 (.branch 57 (.leaf (-12)) (.leaf (-11))) (.branch 59 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 44 (.branch 32 (.branch 26 (.branch 23 (.branch 22 (.leaf (-47)) (.leaf (-46))) (.branch 24 (.leaf (-45)) (.branch 25 (.leaf (-44)) (.leaf (-43))))) (.branch 29 (.branch 27 (.leaf (-42)) (.branch 28 (.leaf (-41)) (.leaf (-40)))) (.branch 30 (.leaf (-39)) (.branch 31 (.leaf (-38)) (.leaf (-37)))))) (.branch 38 (.branch 35 (.branch 33 (.leaf (-36)) (.branch 34 (.leaf (-35)) (.leaf (-34)))) (.branch 36 (.leaf (-33)) (.branch 37 (.leaf (-32)) (.leaf (-31))))) (.branch 41 (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))) (.branch 42 (.leaf (-27)) (.branch 43 (.leaf (-26)) (.leaf (-25))))))) (.branch 56 (.branch 50 (.branch 47 (.branch 45 (.leaf (-24)) (.branch 46 (.leaf (-23)) (.leaf (-22)))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))) (.branch 53 (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4825 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (6)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (3))) (.branch 7 (.leaf (1)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (2)) (.leaf (1))) (.branch 11 (.leaf (4)) (.leaf (0)))) (.branch 14 (.branch 13 (.leaf (5)) (.leaf (2))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (0)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (7)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (4))) (.branch 24 (.leaf (1)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (1))) (.branch 28 (.leaf (3)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (5)) (.leaf (2))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (0)) (.leaf (4)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (6)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (3))) (.branch 41 (.leaf (1)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (2)) (.leaf (1))) (.branch 45 (.leaf (4)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (5)) (.leaf (2))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (0)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (8)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (4))) (.branch 58 (.leaf (1)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (2)) (.leaf (1))) (.branch 62 (.leaf (3)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (5)) (.leaf (2))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (0)) (.leaf (4)))))))))
  code := certificateP9_4825
  counts := ![(.branch 33 (.branch 16 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 12 (.leaf (3)) (.leaf (4))))) (.branch 22 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 25 (.leaf (7)) (.branch 29 (.leaf (8)) (.leaf (9)))))) (.branch 50 (.branch 39 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 42 (.leaf (12)) (.branch 46 (.leaf (13)) (.leaf (14))))) (.branch 59 (.branch 52 (.leaf (15)) (.branch 56 (.leaf (16)) (.leaf (17)))) (.branch 63 (.leaf (18)) (.branch 67 (.leaf (19)) (.leaf (20))))))),
  (.branch 32 (.branch 15 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 49 (.branch 41 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 58 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 31 (.branch 14 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 48 (.branch 37 (.leaf (6)) (.branch 43 (.leaf (7)) (.leaf (8)))) (.branch 60 (.branch 54 (.leaf (9)) (.leaf (10))) (.branch 65 (.leaf (11)) (.leaf (12)))))),
  (.branch 28 (.branch 6 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 40 (.leaf (3)) (.leaf (4))) (.branch 62 (.leaf (5)) (.leaf (6))))),
  (.branch 34 (.branch 11 (.leaf (0)) (.branch 23 (.leaf (1)) (.leaf (2)))) (.branch 57 (.branch 45 (.leaf (3)) (.leaf (4))) (.branch 68 (.leaf (5)) (.leaf (6))))),
  (.branch 30 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 47 (.leaf (2)) (.branch 64 (.leaf (3)) (.leaf (4))))),
  (.branch 4 (.leaf (0)) (.branch 38 (.leaf (1)) (.leaf (2)))),
  (.branch 21 (.leaf (0)) (.leaf (1))),
  (.branch 55 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 18 (.branch 1 (.leaf (0)) (.leaf (-5))) (.branch 35 (.leaf (-6)) (.branch 52 (.leaf (-7)) (.leaf (-8))))),
  (.branch 27 (.branch 2 (.leaf (0)) (.branch 10 (.leaf (-7)) (.leaf (-9)))) (.branch 44 (.leaf (-10)) (.branch 61 (.leaf (-11)) (.leaf (-12))))),
  (.branch 3 (.leaf (0)) (.branch 14 (.leaf (-8)) (.leaf (-9)))),
  (.branch 17 (.branch 6 (.leaf (0)) (.leaf (-16))) (.branch 28 (.leaf (-17)) (.leaf (-18)))),
  (.branch 11 (.leaf (0)) (.leaf (-1))),
  (.branch 13 (.leaf (0)) (.leaf (-4))),
  (.branch 4 (.leaf (0)) (.leaf (-30))),
  (.branch 21 (.leaf (0)) (.leaf (-47))),
  (.branch 55 (.leaf (0)) (.leaf (-13)))]
  high := ![(.branch 60 (.leaf (-8)) (.branch 64 (.leaf (-7)) (.leaf (-6)))),
  (.branch 62 (.leaf (-12)) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 65 (.branch 63 (.leaf (-18)) (.branch 64 (.leaf (-15)) (.leaf (-12)))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 46 (.leaf (-1)) (.leaf (0))),
  (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))),
  (.branch 53 (.branch 45 (.branch 41 (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))) (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.leaf (-20)))) (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))))) (.branch 60 (.branch 56 (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))) (.branch 58 (.branch 57 (.leaf (-12)) (.leaf (-11))) (.branch 59 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 44 (.branch 32 (.branch 26 (.branch 23 (.branch 22 (.leaf (-47)) (.leaf (-46))) (.branch 24 (.leaf (-45)) (.branch 25 (.leaf (-44)) (.leaf (-43))))) (.branch 29 (.branch 27 (.leaf (-42)) (.branch 28 (.leaf (-41)) (.leaf (-40)))) (.branch 30 (.leaf (-39)) (.branch 31 (.leaf (-38)) (.leaf (-37)))))) (.branch 38 (.branch 35 (.branch 33 (.leaf (-36)) (.branch 34 (.leaf (-35)) (.leaf (-34)))) (.branch 36 (.leaf (-33)) (.branch 37 (.leaf (-32)) (.leaf (-31))))) (.branch 41 (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))) (.branch 42 (.leaf (-27)) (.branch 43 (.leaf (-26)) (.leaf (-25))))))) (.branch 56 (.branch 50 (.branch 47 (.branch 45 (.leaf (-24)) (.branch 46 (.leaf (-23)) (.leaf (-22)))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))) (.branch 53 (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4826 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (7)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (3)) (.leaf (5))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (4))) (.branch 11 (.leaf (1)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (4)) (.leaf (0))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (1)) (.leaf (6))) (.branch 20 (.leaf (2)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (8)) (.leaf (1))) (.branch 24 (.leaf (3)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (4)) (.leaf (1))) (.branch 28 (.leaf (0)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (5)) (.leaf (0))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (3)) (.leaf (4)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (7)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (3)) (.leaf (6))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (4))) (.branch 45 (.leaf (1)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (4)) (.leaf (0))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (1)) (.leaf (5))) (.branch 54 (.leaf (2)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (8)) (.leaf (1))) (.branch 58 (.leaf (3)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (4)) (.leaf (1))) (.branch 62 (.leaf (0)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (6)) (.leaf (0))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (3)) (.leaf (4)))))))))
  code := certificateP9_4826
  counts := ![(.branch 31 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 21 (.branch 17 (.leaf (4)) (.leaf (5))) (.branch 25 (.leaf (6)) (.branch 28 (.leaf (7)) (.leaf (8)))))) (.branch 51 (.branch 39 (.branch 35 (.leaf (9)) (.leaf (10))) (.branch 43 (.leaf (11)) (.branch 47 (.leaf (12)) (.leaf (13))))) (.branch 59 (.branch 55 (.leaf (14)) (.leaf (15))) (.branch 62 (.leaf (16)) (.branch 65 (.leaf (17)) (.leaf (18))))))),
  (.branch 32 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 45 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 15 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 49 (.branch 41 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 16 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 26 (.leaf (2)) (.leaf (3)))) (.branch 50 (.branch 44 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 30 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 53 (.leaf (2)) (.leaf (3)))),
  (.branch 42 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 64 (.leaf (2)) (.leaf (3)))),
  (.branch 4 (.leaf (0)) (.branch 38 (.leaf (1)) (.leaf (2)))),
  (.branch 22 (.leaf (0)) (.branch 56 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 31 (.branch 1 (.leaf (0)) (.leaf (-20))) (.branch 65 (.leaf (-26)) (.leaf (-31)))),
  (.branch 14 (.branch 2 (.leaf (0)) (.branch 6 (.leaf (-7)) (.leaf (-8)))) (.branch 48 (.branch 18 (.leaf (-10)) (.leaf (-11))) (.branch 52 (.leaf (-12)) (.leaf (-13))))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 7 (.leaf (0)) (.branch 15 (.leaf (-3)) (.leaf (-4)))),
  (.branch 16 (.leaf (0)) (.branch 50 (.leaf (-2)) (.leaf (-4)))),
  (.branch 8 (.leaf (0)) (.branch 30 (.leaf (-44)) (.leaf (-46)))),
  (.branch 19 (.leaf (0)) (.branch 64 (.leaf (-11)) (.leaf (-12)))),
  (.branch 4 (.leaf (0)) (.leaf (-30))),
  (.branch 22 (.leaf (0)) (.leaf (-12)))]
  high := ![(.branch 66 (.leaf (-31)) (.branch 67 (.leaf (-24)) (.leaf (-17)))),
  (.branch 62 (.branch 53 (.leaf (-13)) (.leaf (-12))) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 50 (.leaf (-4)) (.branch 59 (.leaf (-3)) (.leaf (-2)))),
  (.branch 61 (.branch 51 (.leaf (-4)) (.leaf (-3))) (.branch 62 (.leaf (-2)) (.branch 63 (.leaf (-1)) (.leaf (0))))),
  (.branch 60 (.branch 56 (.branch 54 (.branch 31 (.leaf (-46)) (.leaf (-45))) (.branch 55 (.leaf (-42)) (.leaf (-39)))) (.branch 58 (.branch 57 (.leaf (-36)) (.leaf (-33))) (.branch 59 (.leaf (-30)) (.leaf (-27))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-24)) (.leaf (-21))) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 53 (.branch 45 (.branch 41 (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))) (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.leaf (-20)))) (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))))) (.branch 60 (.branch 56 (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))) (.branch 58 (.branch 57 (.leaf (-12)) (.leaf (-11))) (.branch 59 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4827 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (7)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (3))) (.branch 7 (.leaf (1)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (2)) (.leaf (1))) (.branch 11 (.leaf (5)) (.leaf (0)))) (.branch 14 (.branch 13 (.leaf (4)) (.leaf (2))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (0)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (8)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (6))) (.branch 24 (.leaf (1)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (1))) (.branch 28 (.leaf (3)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (4)) (.leaf (2))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (0)) (.leaf (5)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (7)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (3))) (.branch 41 (.leaf (1)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (2)) (.leaf (1))) (.branch 45 (.leaf (6)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (4)) (.leaf (2))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (0)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (8)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (5))) (.branch 58 (.leaf (1)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (2)) (.leaf (1))) (.branch 62 (.leaf (3)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (4)) (.leaf (2))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (0)) (.leaf (6)))))))))
  code := certificateP9_4827
  counts := ![(.branch 33 (.branch 16 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 12 (.leaf (3)) (.leaf (4))))) (.branch 22 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 25 (.leaf (7)) (.branch 29 (.leaf (8)) (.leaf (9)))))) (.branch 50 (.branch 39 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 42 (.leaf (12)) (.branch 46 (.leaf (13)) (.leaf (14))))) (.branch 59 (.branch 52 (.leaf (15)) (.branch 56 (.leaf (16)) (.leaf (17)))) (.branch 63 (.leaf (18)) (.branch 67 (.leaf (19)) (.leaf (20))))))),
  (.branch 32 (.branch 15 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 49 (.branch 41 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 58 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 31 (.branch 14 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 48 (.branch 37 (.leaf (6)) (.branch 43 (.leaf (7)) (.leaf (8)))) (.branch 60 (.branch 54 (.leaf (9)) (.leaf (10))) (.branch 65 (.leaf (11)) (.leaf (12)))))),
  (.branch 28 (.branch 6 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 40 (.leaf (3)) (.leaf (4))) (.branch 62 (.leaf (5)) (.leaf (6))))),
  (.branch 30 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 47 (.leaf (2)) (.branch 64 (.leaf (3)) (.leaf (4))))),
  (.branch 34 (.branch 11 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (2)) (.leaf (3)))),
  (.branch 45 (.branch 23 (.leaf (0)) (.leaf (1))) (.branch 68 (.leaf (2)) (.leaf (3)))),
  (.branch 4 (.leaf (0)) (.branch 38 (.leaf (1)) (.leaf (2)))),
  (.branch 21 (.leaf (0)) (.branch 55 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 18 (.branch 1 (.leaf (0)) (.leaf (-5))) (.branch 35 (.leaf (-6)) (.branch 52 (.leaf (-7)) (.leaf (-8))))),
  (.branch 27 (.branch 2 (.leaf (0)) (.branch 10 (.leaf (-7)) (.leaf (-9)))) (.branch 44 (.leaf (-10)) (.branch 61 (.leaf (-11)) (.leaf (-12))))),
  (.branch 3 (.leaf (0)) (.branch 14 (.leaf (-8)) (.leaf (-9)))),
  (.branch 17 (.branch 6 (.leaf (0)) (.leaf (-16))) (.branch 28 (.leaf (-17)) (.leaf (-18)))),
  (.branch 13 (.leaf (0)) (.leaf (-4))),
  (.branch 11 (.leaf (0)) (.leaf (-35))),
  (.branch 45 (.leaf (0)) (.leaf (-1))),
  (.branch 4 (.leaf (0)) (.leaf (-30))),
  (.branch 21 (.leaf (0)) (.leaf (-13)))]
  high := ![(.branch 60 (.leaf (-8)) (.branch 64 (.leaf (-7)) (.leaf (-6)))),
  (.branch 62 (.leaf (-12)) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 65 (.branch 63 (.leaf (-18)) (.branch 64 (.leaf (-15)) (.leaf (-12)))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))),
  (.branch 61 (.branch 58 (.branch 12 (.leaf (-35)) (.branch 35 (.leaf (-34)) (.leaf (-33)))) (.branch 59 (.leaf (-30)) (.branch 60 (.leaf (-27)) (.leaf (-24))))) (.branch 64 (.branch 62 (.leaf (-21)) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 46 (.leaf (-1)) (.leaf (0))),
  (.branch 53 (.branch 45 (.branch 41 (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))) (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.leaf (-20)))) (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))))) (.branch 60 (.branch 56 (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))) (.branch 58 (.branch 57 (.leaf (-12)) (.leaf (-11))) (.branch 59 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4828 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (7)))) (.branch 6 (.branch 5 (.leaf (6)) (.leaf (0))) (.branch 7 (.leaf (3)) (.leaf (4))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (1)) (.leaf (2))) (.branch 11 (.leaf (5)) (.leaf (0)))) (.branch 14 (.branch 13 (.leaf (3)) (.leaf (1))) (.branch 15 (.leaf (8)) (.branch 16 (.leaf (4)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (5)))) (.branch 23 (.branch 22 (.leaf (6)) (.leaf (0))) (.branch 24 (.leaf (2)) (.leaf (4))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (1)) (.leaf (3))) (.branch 28 (.leaf (7)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (2)) (.leaf (1))) (.branch 32 (.leaf (5)) (.branch 33 (.leaf (4)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (8)))) (.branch 40 (.branch 39 (.leaf (6)) (.leaf (0))) (.branch 41 (.leaf (3)) (.leaf (4))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (1)) (.leaf (2))) (.branch 45 (.leaf (5)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (3)) (.leaf (1))) (.branch 49 (.leaf (7)) (.branch 50 (.leaf (4)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (5)))) (.branch 57 (.branch 56 (.leaf (6)) (.leaf (0))) (.branch 58 (.leaf (2)) (.leaf (4))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (1)) (.leaf (3))) (.branch 62 (.leaf (8)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (2)) (.leaf (1))) (.branch 66 (.leaf (5)) (.branch 67 (.leaf (4)) (.leaf (3)))))))))
  code := certificateP9_4828
  counts := ![(.branch 29 (.branch 12 (.branch 1 (.leaf (0)) (.branch 6 (.leaf (1)) (.leaf (2)))) (.branch 18 (.leaf (3)) (.branch 23 (.leaf (4)) (.leaf (5))))) (.branch 46 (.branch 35 (.leaf (6)) (.branch 40 (.leaf (7)) (.leaf (8)))) (.branch 57 (.branch 52 (.leaf (9)) (.leaf (10))) (.branch 63 (.leaf (11)) (.leaf (12)))))),
  (.branch 31 (.branch 14 (.branch 2 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 48 (.branch 36 (.leaf (6)) (.branch 43 (.leaf (7)) (.leaf (8)))) (.branch 60 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 65 (.leaf (11)) (.leaf (12)))))),
  (.branch 30 (.branch 10 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 17 (.leaf (2)) (.branch 24 (.leaf (3)) (.leaf (4))))) (.branch 51 (.branch 37 (.leaf (5)) (.branch 44 (.leaf (6)) (.leaf (7)))) (.branch 58 (.leaf (8)) (.branch 64 (.leaf (9)) (.leaf (10)))))),
  (.branch 34 (.branch 13 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.branch 27 (.leaf (3)) (.leaf (4))))) (.branch 54 (.branch 41 (.leaf (5)) (.branch 47 (.leaf (6)) (.leaf (7)))) (.branch 61 (.leaf (8)) (.branch 68 (.leaf (9)) (.leaf (10)))))),
  (.branch 33 (.branch 16 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 50 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 59 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 32 (.branch 11 (.leaf (0)) (.branch 21 (.leaf (1)) (.leaf (2)))) (.branch 55 (.branch 45 (.leaf (3)) (.leaf (4))) (.branch 66 (.leaf (5)) (.leaf (6))))),
  (.branch 22 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.branch 56 (.leaf (3)) (.leaf (4))))),
  (.branch 28 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.leaf (3)))),
  (.branch 38 (.branch 15 (.leaf (0)) (.leaf (1))) (.branch 62 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 6 (.leaf (-14)) (.leaf (-16)))),
  (.branch 19 (.branch 2 (.leaf (0)) (.leaf (-4))) (.branch 36 (.leaf (-5)) (.branch 53 (.leaf (-6)) (.leaf (-7))))),
  (.branch 3 (.leaf (0)) (.branch 30 (.leaf (-19)) (.leaf (-20)))),
  (.branch 13 (.leaf (0)) (.leaf (-3))),
  (.branch 8 (.leaf (0)) (.branch 16 (.leaf (-1)) (.leaf (-2)))),
  (.branch 32 (.branch 11 (.leaf (0)) (.branch 21 (.leaf (-1)) (.leaf (-3)))) (.branch 55 (.leaf (-4)) (.branch 66 (.leaf (-5)) (.leaf (-6))))),
  (.branch 5 (.leaf (0)) (.leaf (-12))),
  (.branch 4 (.leaf (0)) (.branch 49 (.leaf (-19)) (.leaf (-20)))),
  (.branch 15 (.leaf (0)) (.leaf (-8)))]
  high := ![(.branch 65 (.branch 58 (.leaf (-16)) (.branch 64 (.leaf (-15)) (.leaf (-12)))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))),
  (.branch 66 (.branch 65 (.leaf (-20)) (.leaf (-15))) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 55 (.branch 48 (.leaf (-3)) (.leaf (-2))) (.branch 62 (.leaf (-1)) (.leaf (0)))),
  (.leaf (-2)),
  (.branch 67 (.leaf (-6)) (.leaf (-5))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 58 (.branch 53 (.branch 51 (.branch 50 (.leaf (-20)) (.leaf (-19))) (.branch 52 (.leaf (-18)) (.leaf (-17)))) (.branch 55 (.branch 54 (.leaf (-16)) (.leaf (-15))) (.branch 56 (.leaf (-14)) (.branch 57 (.leaf (-13)) (.leaf (-12)))))) (.branch 63 (.branch 60 (.branch 59 (.leaf (-11)) (.leaf (-10))) (.branch 61 (.leaf (-9)) (.branch 62 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 64 (.leaf (-6)) (.leaf (-5))) (.branch 66 (.leaf (-4)) (.branch 67 (.leaf (-3)) (.leaf (-2))))))),
  (.branch 64 (.branch 39 (.leaf (-8)) (.branch 63 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.branch 65 (.leaf (-5)) (.leaf (-4))) (.branch 67 (.leaf (-3)) (.leaf (-2)))))]
def witnessP9_287_4829 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (7)))) (.branch 6 (.branch 5 (.leaf (6)) (.leaf (0))) (.branch 7 (.leaf (5)) (.leaf (3))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (1)) (.leaf (0))) (.branch 11 (.leaf (4)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (8)) (.leaf (3))) (.branch 15 (.leaf (0)) (.branch 16 (.leaf (1)) (.leaf (6))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (7)) (.leaf (5))) (.branch 20 (.leaf (0)) (.leaf (2)))) (.branch 23 (.branch 22 (.leaf (4)) (.leaf (1))) (.branch 24 (.leaf (3)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (8)) (.leaf (6))) (.branch 28 (.leaf (2)) (.leaf (1)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (5))) (.branch 32 (.leaf (7)) (.branch 33 (.leaf (4)) (.leaf (3)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (8)))) (.branch 40 (.branch 39 (.leaf (6)) (.leaf (0))) (.branch 41 (.leaf (5)) (.leaf (3))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (1)) (.leaf (0))) (.branch 45 (.leaf (4)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (7)) (.leaf (3))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (1)) (.leaf (6))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (8)) (.leaf (5))) (.branch 54 (.leaf (0)) (.leaf (2)))) (.branch 57 (.branch 56 (.leaf (4)) (.leaf (1))) (.branch 58 (.leaf (3)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (7)) (.leaf (6))) (.branch 62 (.leaf (2)) (.leaf (1)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (5))) (.branch 66 (.leaf (8)) (.branch 67 (.leaf (4)) (.leaf (3)))))))))
  code := certificateP9_4829
  counts := ![(.branch 30 (.branch 10 (.branch 1 (.leaf (0)) (.branch 6 (.leaf (1)) (.leaf (2)))) (.branch 20 (.branch 15 (.leaf (3)) (.leaf (4))) (.branch 25 (.leaf (5)) (.leaf (6))))) (.branch 49 (.branch 40 (.branch 35 (.leaf (7)) (.leaf (8))) (.branch 44 (.leaf (9)) (.leaf (10)))) (.branch 59 (.branch 54 (.leaf (11)) (.leaf (12))) (.branch 64 (.leaf (13)) (.leaf (14)))))),
  (.branch 29 (.branch 9 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 16 (.leaf (2)) (.branch 23 (.leaf (3)) (.leaf (4))))) (.branch 50 (.branch 36 (.leaf (5)) (.branch 43 (.leaf (6)) (.leaf (7)))) (.branch 57 (.leaf (8)) (.branch 63 (.leaf (9)) (.leaf (10)))))),
  (.branch 28 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 55 (.leaf (6)) (.branch 62 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 14 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 48 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 11 (.leaf (0)) (.branch 22 (.leaf (1)) (.leaf (2)))) (.branch 56 (.branch 45 (.leaf (3)) (.leaf (4))) (.branch 67 (.leaf (5)) (.leaf (6))))),
  (.branch 31 (.branch 7 (.leaf (0)) (.branch 19 (.leaf (1)) (.leaf (2)))) (.branch 53 (.branch 41 (.leaf (3)) (.leaf (4))) (.branch 65 (.leaf (5)) (.leaf (6))))),
  (.branch 27 (.branch 5 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 39 (.leaf (3)) (.leaf (4))) (.branch 61 (.leaf (5)) (.leaf (6))))),
  (.branch 32 (.branch 4 (.leaf (0)) (.branch 18 (.leaf (1)) (.leaf (2)))) (.branch 47 (.leaf (3)) (.branch 60 (.leaf (4)) (.leaf (5))))),
  (.branch 38 (.branch 13 (.leaf (0)) (.branch 26 (.leaf (1)) (.leaf (2)))) (.branch 52 (.leaf (3)) (.branch 66 (.leaf (4)) (.leaf (5)))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 10 (.leaf (-27)) (.leaf (-32)))),
  (.branch 2 (.leaf (0)) (.branch 29 (.leaf (-24)) (.leaf (-25)))),
  (.branch 28 (.branch 3 (.leaf (0)) (.leaf (-17))) (.branch 62 (.leaf (-20)) (.leaf (-22)))),
  (.branch 14 (.branch 8 (.leaf (0)) (.leaf (-3))) (.branch 42 (.leaf (-10)) (.branch 48 (.leaf (-11)) (.leaf (-18))))),
  (.branch 22 (.branch 11 (.leaf (0)) (.leaf (-1))) (.branch 33 (.leaf (-2)) (.leaf (-3)))),
  (.branch 7 (.leaf (0)) (.branch 41 (.leaf (-9)) (.leaf (-10)))),
  (.branch 27 (.branch 5 (.leaf (0)) (.leaf (-13))) (.branch 61 (.leaf (-15)) (.leaf (-16)))),
  (.branch 4 (.leaf (0)) (.leaf (-10))),
  (.branch 26 (.branch 13 (.leaf (0)) (.leaf (-1))) (.branch 38 (.leaf (-2)) (.leaf (-4))))]
  high := ![(.branch 60 (.branch 50 (.branch 45 (.leaf (-32)) (.leaf (-31))) (.branch 55 (.leaf (-30)) (.leaf (-29)))) (.branch 66 (.branch 65 (.leaf (-28)) (.leaf (-21))) (.branch 67 (.leaf (-14)) (.leaf (-7))))),
  (.branch 65 (.branch 64 (.leaf (-25)) (.leaf (-20))) (.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.branch 65 (.branch 63 (.leaf (-22)) (.branch 64 (.leaf (-19)) (.leaf (-16)))) (.branch 66 (.leaf (-13)) (.branch 67 (.leaf (-10)) (.leaf (-7))))),
  (.branch 62 (.branch 59 (.branch 49 (.leaf (-18)) (.leaf (-17))) (.branch 60 (.leaf (-15)) (.branch 61 (.leaf (-13)) (.leaf (-11))))) (.branch 65 (.branch 63 (.leaf (-9)) (.branch 64 (.leaf (-7)) (.leaf (-5)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-1)) (.leaf (0)))))),
  (.leaf (-3)),
  (.branch 54 (.branch 42 (.leaf (-10)) (.leaf (-9))) (.branch 66 (.leaf (-8)) (.branch 67 (.leaf (-6)) (.leaf (-4))))),
  (.branch 64 (.branch 62 (.leaf (-16)) (.branch 63 (.leaf (-14)) (.leaf (-12)))) (.branch 66 (.branch 65 (.leaf (-10)) (.leaf (-8))) (.branch 67 (.leaf (-6)) (.leaf (-4))))),
  (.branch 64 (.branch 62 (.branch 61 (.leaf (-10)) (.leaf (-9))) (.branch 63 (.leaf (-8)) (.leaf (-7)))) (.branch 66 (.branch 65 (.leaf (-6)) (.leaf (-5))) (.branch 67 (.leaf (-4)) (.leaf (-3))))),
  (.branch 67 (.leaf (-4)) (.leaf (-3)))]
def witnessP9_287_4830 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (8)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (6))) (.branch 7 (.leaf (4)) (.leaf (3))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (1)) (.leaf (0))) (.branch 11 (.leaf (2)) (.leaf (5)))) (.branch 14 (.branch 13 (.leaf (7)) (.leaf (0))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (1)) (.leaf (4))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (6))) (.branch 20 (.leaf (2)) (.leaf (8)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (5)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (7)) (.leaf (0))) (.branch 28 (.leaf (2)) (.leaf (4)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (3)) (.branch 33 (.leaf (6)) (.leaf (5)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.leaf (8)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (7))) (.branch 41 (.leaf (4)) (.leaf (3))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (1)) (.leaf (0))) (.branch 45 (.leaf (2)) (.leaf (5)))) (.branch 48 (.branch 47 (.leaf (6)) (.leaf (0))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (1)) (.leaf (4))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (7))) (.branch 54 (.leaf (2)) (.leaf (8)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (1))) (.branch 58 (.leaf (5)) (.leaf (3))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (6)) (.leaf (0))) (.branch 62 (.leaf (2)) (.leaf (4)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (3)) (.branch 67 (.leaf (7)) (.leaf (5)))))))))
  code := certificateP9_4830
  counts := ![(.branch 31 (.branch 14 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 30 (.branch 9 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 16 (.leaf (2)) (.branch 23 (.leaf (3)) (.leaf (4))))) (.branch 50 (.branch 36 (.leaf (5)) (.branch 43 (.leaf (6)) (.leaf (7)))) (.branch 57 (.leaf (8)) (.branch 64 (.leaf (9)) (.leaf (10)))))),
  (.branch 28 (.branch 11 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 45 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 62 (.leaf (7)) (.leaf (8)))))),
  (.branch 32 (.branch 15 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 49 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 59 (.leaf (6)) (.branch 66 (.leaf (7)) (.leaf (8)))))),
  (.branch 29 (.branch 7 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 41 (.leaf (3)) (.leaf (4))) (.branch 63 (.leaf (5)) (.leaf (6))))),
  (.branch 34 (.branch 12 (.leaf (0)) (.branch 24 (.leaf (1)) (.leaf (2)))) (.branch 58 (.branch 46 (.leaf (3)) (.leaf (4))) (.branch 68 (.leaf (5)) (.leaf (6))))),
  (.branch 33 (.branch 6 (.leaf (0)) (.branch 19 (.leaf (1)) (.leaf (2)))) (.branch 47 (.leaf (3)) (.branch 60 (.leaf (4)) (.leaf (5))))),
  (.branch 40 (.branch 13 (.leaf (0)) (.branch 26 (.leaf (1)) (.leaf (2)))) (.branch 53 (.leaf (3)) (.branch 67 (.leaf (4)) (.leaf (5))))),
  (.branch 21 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 38 (.leaf (2)) (.branch 55 (.leaf (3)) (.leaf (4)))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 5 (.leaf (-13)) (.leaf (-14)))),
  (.branch 2 (.leaf (0)) (.leaf (-24))),
  (.branch 3 (.leaf (0)) (.branch 11 (.leaf (-11)) (.leaf (-12)))),
  (.branch 32 (.branch 8 (.leaf (0)) (.branch 15 (.leaf (-1)) (.leaf (-3)))) (.branch 49 (.leaf (-4)) (.branch 66 (.leaf (-5)) (.leaf (-6))))),
  (.branch 17 (.branch 7 (.leaf (0)) (.leaf (-9))) (.branch 51 (.leaf (-12)) (.leaf (-13)))),
  (.branch 34 (.leaf (0)) (.leaf (-1))),
  (.branch 6 (.leaf (0)) (.branch 19 (.leaf (-38)) (.leaf (-41)))),
  (.branch 26 (.branch 13 (.leaf (0)) (.leaf (-3))) (.branch 53 (.leaf (-6)) (.leaf (-7)))),
  (.branch 4 (.leaf (0)) (.leaf (-13)))]
  high := ![(.branch 66 (.branch 57 (.leaf (-14)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 58 (.branch 44 (.branch 37 (.leaf (-24)) (.leaf (-23))) (.branch 51 (.leaf (-22)) (.leaf (-21)))) (.branch 66 (.branch 65 (.leaf (-20)) (.leaf (-15))) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.branch 65 (.branch 63 (.leaf (-12)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 67 (.leaf (-6)) (.leaf (-5))),
  (.branch 65 (.branch 52 (.leaf (-13)) (.branch 64 (.leaf (-12)) (.leaf (-10)))) (.branch 66 (.leaf (-8)) (.branch 67 (.leaf (-6)) (.leaf (-4))))),
  (.branch 35 (.leaf (-1)) (.leaf (0))),
  (.branch 63 (.branch 61 (.branch 20 (.leaf (-41)) (.leaf (-40))) (.branch 62 (.leaf (-35)) (.leaf (-30)))) (.branch 65 (.branch 64 (.leaf (-25)) (.leaf (-20))) (.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5)))))),
  (.branch 54 (.leaf (-7)) (.leaf (-5))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4831 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (2)) (.leaf (0))) (.branch 7 (.leaf (1)) (.leaf (4))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (2))) (.branch 11 (.leaf (0)) (.leaf (5)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (0)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (4)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (2)) (.leaf (0))) (.branch 24 (.leaf (1)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (2))) (.branch 28 (.leaf (0)) (.leaf (6)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (4)) (.branch 33 (.leaf (0)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (2)) (.leaf (0))) (.branch 41 (.leaf (1)) (.leaf (4))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (2))) (.branch 45 (.leaf (0)) (.leaf (7)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (0)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (4)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (2)) (.leaf (0))) (.branch 58 (.leaf (1)) (.leaf (3))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (2))) (.branch 62 (.leaf (0)) (.leaf (8)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (4)) (.branch 67 (.leaf (0)) (.leaf (2)))))))))
  code := certificateP9_4831
  counts := ![(.branch 33 (.branch 16 (.branch 6 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 11 (.branch 9 (.leaf (3)) (.leaf (4))) (.branch 14 (.leaf (5)) (.leaf (6))))) (.branch 23 (.branch 18 (.leaf (7)) (.branch 21 (.leaf (8)) (.leaf (9)))) (.branch 28 (.branch 26 (.leaf (10)) (.leaf (11))) (.branch 31 (.leaf (12)) (.leaf (13)))))) (.branch 50 (.branch 40 (.branch 35 (.leaf (14)) (.branch 38 (.leaf (15)) (.leaf (16)))) (.branch 45 (.branch 43 (.leaf (17)) (.leaf (18))) (.branch 48 (.leaf (19)) (.leaf (20))))) (.branch 60 (.branch 55 (.branch 52 (.leaf (21)) (.leaf (22))) (.branch 57 (.leaf (23)) (.leaf (24)))) (.branch 65 (.branch 62 (.leaf (25)) (.leaf (26))) (.branch 67 (.leaf (27)) (.leaf (28))))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 17 (.branch 5 (.leaf (0)) (.branch 10 (.leaf (1)) (.leaf (2)))) (.branch 22 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 39 (.leaf (6)) (.branch 44 (.leaf (7)) (.leaf (8)))) (.branch 61 (.branch 56 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 25 (.branch 3 (.leaf (0)) (.branch 15 (.leaf (1)) (.leaf (2)))) (.branch 49 (.branch 37 (.leaf (3)) (.leaf (4))) (.branch 59 (.leaf (5)) (.leaf (6))))),
  (.branch 32 (.branch 8 (.leaf (0)) (.branch 20 (.leaf (1)) (.leaf (2)))) (.branch 54 (.branch 42 (.leaf (3)) (.leaf (4))) (.branch 66 (.leaf (5)) (.leaf (6))))),
  (.branch 12 (.leaf (0)) (.leaf (1))),
  (.branch 29 (.leaf (0)) (.leaf (1))),
  (.branch 46 (.leaf (0)) (.leaf (1))),
  (.branch 63 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-10))),
  (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-11)) (.leaf (-13)))),
  (.branch 27 (.branch 5 (.leaf (0)) (.branch 10 (.leaf (-1)) (.leaf (-2)))) (.branch 44 (.leaf (-3)) (.branch 61 (.leaf (-4)) (.leaf (-5))))),
  (.branch 25 (.branch 3 (.leaf (0)) (.leaf (-17))) (.branch 59 (.leaf (-19)) (.leaf (-20)))),
  (.branch 8 (.leaf (0)) (.branch 42 (.leaf (-7)) (.leaf (-8)))),
  (.branch 12 (.leaf (0)) (.leaf (-56))),
  (.branch 29 (.leaf (0)) (.leaf (-39))),
  (.branch 46 (.leaf (0)) (.leaf (-22))),
  (.branch 63 (.leaf (0)) (.leaf (-5)))]
  high := ![(.branch 58 (.branch 53 (.leaf (-10)) (.leaf (-9))) (.branch 63 (.leaf (-8)) (.leaf (-7)))),
  (.branch 65 (.branch 59 (.leaf (-13)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 64 (.branch 62 (.leaf (-5)) (.branch 63 (.leaf (-4)) (.leaf (-3)))) (.branch 65 (.leaf (-2)) (.branch 66 (.leaf (-1)) (.leaf (0))))),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-20)) (.leaf (-18))) (.branch 62 (.leaf (-16)) (.leaf (-14)))) (.branch 65 (.branch 64 (.leaf (-12)) (.leaf (-10))) (.branch 66 (.leaf (-8)) (.branch 67 (.leaf (-6)) (.leaf (-4)))))),
  (.branch 55 (.branch 43 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-4)))),
  (.branch 40 (.branch 26 (.branch 19 (.branch 15 (.branch 13 (.leaf (-56)) (.branch 14 (.leaf (-55)) (.leaf (-54)))) (.branch 17 (.branch 16 (.leaf (-53)) (.leaf (-52))) (.branch 18 (.leaf (-51)) (.leaf (-50))))) (.branch 22 (.branch 20 (.leaf (-49)) (.branch 21 (.leaf (-48)) (.leaf (-47)))) (.branch 24 (.branch 23 (.leaf (-46)) (.leaf (-45))) (.branch 25 (.leaf (-44)) (.leaf (-43)))))) (.branch 33 (.branch 29 (.branch 27 (.leaf (-42)) (.branch 28 (.leaf (-41)) (.leaf (-40)))) (.branch 31 (.branch 30 (.leaf (-39)) (.leaf (-38))) (.branch 32 (.leaf (-37)) (.leaf (-36))))) (.branch 36 (.branch 34 (.leaf (-35)) (.branch 35 (.leaf (-34)) (.leaf (-33)))) (.branch 38 (.branch 37 (.leaf (-32)) (.leaf (-31))) (.branch 39 (.leaf (-30)) (.leaf (-29))))))) (.branch 54 (.branch 47 (.branch 43 (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26)))) (.branch 45 (.branch 44 (.leaf (-25)) (.leaf (-24))) (.branch 46 (.leaf (-23)) (.leaf (-22))))) (.branch 50 (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19)))) (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))))) (.branch 61 (.branch 57 (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))) (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 48 (.branch 38 (.branch 33 (.branch 31 (.branch 30 (.leaf (-39)) (.leaf (-38))) (.branch 32 (.leaf (-37)) (.leaf (-36)))) (.branch 35 (.branch 34 (.leaf (-35)) (.leaf (-34))) (.branch 36 (.leaf (-33)) (.branch 37 (.leaf (-32)) (.leaf (-31)))))) (.branch 43 (.branch 40 (.branch 39 (.leaf (-30)) (.leaf (-29))) (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26))))) (.branch 45 (.branch 44 (.leaf (-25)) (.leaf (-24))) (.branch 46 (.leaf (-23)) (.branch 47 (.leaf (-22)) (.leaf (-21))))))) (.branch 58 (.branch 53 (.branch 50 (.branch 49 (.leaf (-20)) (.leaf (-19))) (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16))))) (.branch 55 (.branch 54 (.leaf (-15)) (.leaf (-14))) (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))))) (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 57 (.branch 51 (.branch 48 (.branch 47 (.leaf (-22)) (.leaf (-21))) (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18))))) (.branch 54 (.branch 52 (.leaf (-17)) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))]
def witnessP9_287_4832 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (2)) (.leaf (1))) (.branch 7 (.leaf (0)) (.leaf (4))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (5)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (7))) (.branch 15 (.leaf (0)) (.branch 16 (.leaf (1)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (2))) (.branch 20 (.leaf (1)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (6)) (.leaf (4))) (.branch 24 (.leaf (0)) (.leaf (2))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (1)) (.leaf (0))) (.branch 28 (.leaf (3)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (8))) (.branch 32 (.leaf (2)) (.branch 33 (.leaf (0)) (.leaf (5)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (4)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (2)) (.leaf (1))) (.branch 41 (.leaf (0)) (.leaf (3))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (1))) (.branch 45 (.leaf (6)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (7))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (1)) (.leaf (4))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (2))) (.branch 54 (.leaf (1)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (5)) (.leaf (3))) (.branch 58 (.leaf (0)) (.leaf (2))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (1)) (.leaf (0))) (.branch 62 (.leaf (4)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (8))) (.branch 66 (.leaf (2)) (.branch 67 (.leaf (0)) (.leaf (6)))))))))
  code := certificateP9_4832
  counts := ![(.branch 33 (.branch 15 (.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 9 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 24 (.branch 18 (.leaf (6)) (.branch 21 (.leaf (7)) (.leaf (8)))) (.branch 27 (.leaf (9)) (.branch 29 (.leaf (10)) (.leaf (11)))))) (.branch 49 (.branch 41 (.branch 35 (.leaf (12)) (.branch 38 (.leaf (13)) (.leaf (14)))) (.branch 43 (.leaf (15)) (.branch 47 (.leaf (16)) (.leaf (17))))) (.branch 58 (.branch 52 (.leaf (18)) (.branch 55 (.leaf (19)) (.leaf (20)))) (.branch 63 (.branch 61 (.leaf (21)) (.leaf (22))) (.branch 67 (.leaf (23)) (.leaf (24))))))),
  (.branch 30 (.branch 10 (.branch 2 (.leaf (0)) (.branch 6 (.leaf (1)) (.leaf (2)))) (.branch 20 (.branch 16 (.leaf (3)) (.leaf (4))) (.branch 26 (.leaf (5)) (.leaf (6))))) (.branch 50 (.branch 40 (.branch 36 (.leaf (7)) (.leaf (8))) (.branch 44 (.leaf (9)) (.leaf (10)))) (.branch 60 (.branch 54 (.leaf (11)) (.leaf (12))) (.branch 64 (.leaf (13)) (.leaf (14)))))),
  (.branch 32 (.branch 12 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 19 (.leaf (2)) (.branch 25 (.leaf (3)) (.leaf (4))))) (.branch 53 (.branch 39 (.leaf (5)) (.branch 46 (.leaf (6)) (.leaf (7)))) (.branch 59 (.leaf (8)) (.branch 66 (.leaf (9)) (.leaf (10)))))),
  (.branch 28 (.branch 3 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 42 (.leaf (3)) (.branch 57 (.leaf (4)) (.leaf (5))))),
  (.branch 37 (.branch 8 (.leaf (0)) (.branch 23 (.leaf (1)) (.leaf (2)))) (.branch 51 (.leaf (3)) (.branch 62 (.leaf (4)) (.leaf (5))))),
  (.branch 34 (.branch 11 (.leaf (0)) (.leaf (1))) (.branch 56 (.leaf (2)) (.leaf (3)))),
  (.branch 45 (.branch 22 (.leaf (0)) (.leaf (1))) (.branch 68 (.leaf (2)) (.leaf (3)))),
  (.branch 14 (.leaf (0)) (.branch 48 (.leaf (1)) (.leaf (2)))),
  (.branch 31 (.leaf (0)) (.branch 65 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 29 (.branch 1 (.leaf (0)) (.branch 9 (.leaf (-2)) (.leaf (-3)))) (.branch 43 (.leaf (-4)) (.branch 63 (.leaf (-5)) (.leaf (-6))))),
  (.branch 6 (.branch 2 (.leaf (0)) (.leaf (-3))) (.branch 10 (.leaf (-4)) (.branch 44 (.leaf (-5)) (.leaf (-6))))),
  (.branch 5 (.leaf (0)) (.branch 25 (.leaf (-9)) (.leaf (-11)))),
  (.branch 3 (.leaf (0)) (.branch 28 (.leaf (-11)) (.leaf (-14)))),
  (.branch 8 (.leaf (0)) (.branch 62 (.leaf (-6)) (.leaf (-8)))),
  (.branch 11 (.leaf (0)) (.branch 56 (.leaf (-35)) (.leaf (-36)))),
  (.branch 22 (.leaf (0)) (.leaf (-2))),
  (.branch 14 (.leaf (0)) (.leaf (-20))),
  (.branch 31 (.leaf (0)) (.leaf (-3)))]
  high := ![(.branch 64 (.leaf (-6)) (.leaf (-5))),
  (.branch 66 (.branch 65 (.leaf (-6)) (.leaf (-5))) (.branch 67 (.leaf (-4)) (.leaf (-3)))),
  (.branch 60 (.leaf (-11)) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 62 (.branch 59 (.branch 43 (.leaf (-14)) (.branch 58 (.leaf (-13)) (.leaf (-12)))) (.branch 60 (.leaf (-11)) (.branch 61 (.leaf (-10)) (.leaf (-9))))) (.branch 65 (.branch 63 (.leaf (-8)) (.branch 64 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3)))))),
  (.branch 65 (.branch 63 (.leaf (-8)) (.branch 64 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3))))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-36)) (.branch 58 (.leaf (-33)) (.leaf (-30)))) (.branch 60 (.leaf (-27)) (.branch 61 (.leaf (-24)) (.leaf (-21))))) (.branch 65 (.branch 63 (.leaf (-18)) (.branch 64 (.leaf (-15)) (.leaf (-12)))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 23 (.leaf (-2)) (.branch 46 (.leaf (-1)) (.leaf (0)))),
  (.branch 58 (.branch 53 (.branch 50 (.branch 49 (.leaf (-20)) (.leaf (-19))) (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16))))) (.branch 55 (.branch 54 (.leaf (-15)) (.leaf (-14))) (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))))) (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))]
def witnessP9_287_4833 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (2)) (.leaf (1))) (.branch 7 (.leaf (0)) (.leaf (4))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (2)) (.leaf (1))) (.branch 11 (.leaf (0)) (.leaf (3)))) (.branch 14 (.branch 13 (.leaf (2)) (.leaf (1))) (.branch 15 (.leaf (0)) (.branch 16 (.leaf (5)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (2)) (.leaf (1))) (.branch 24 (.leaf (0)) (.leaf (7))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (1))) (.branch 28 (.leaf (0)) (.leaf (3)))) (.branch 31 (.branch 30 (.leaf (2)) (.leaf (1))) (.branch 32 (.leaf (0)) (.branch 33 (.leaf (6)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (2)) (.leaf (1))) (.branch 41 (.leaf (0)) (.leaf (4))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (2)) (.leaf (1))) (.branch 45 (.leaf (0)) (.leaf (3)))) (.branch 48 (.branch 47 (.leaf (2)) (.leaf (1))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (5)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (2)) (.leaf (1))) (.branch 58 (.leaf (0)) (.leaf (8))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (2)) (.leaf (1))) (.branch 62 (.leaf (0)) (.leaf (3)))) (.branch 65 (.branch 64 (.leaf (2)) (.leaf (1))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (6)) (.leaf (2)))))))))
  code := certificateP9_4833
  counts := ![(.branch 32 (.branch 15 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 21 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 24 (.leaf (7)) (.branch 28 (.leaf (8)) (.leaf (9)))))) (.branch 49 (.branch 38 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 41 (.leaf (12)) (.branch 45 (.leaf (13)) (.leaf (14))))) (.branch 58 (.branch 52 (.leaf (15)) (.branch 55 (.leaf (16)) (.leaf (17)))) (.branch 62 (.leaf (18)) (.branch 66 (.leaf (19)) (.leaf (20))))))),
  (.branch 31 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 17 (.branch 9 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 13 (.leaf (2)) (.leaf (3)))) (.branch 26 (.branch 22 (.leaf (4)) (.leaf (5))) (.branch 30 (.leaf (6)) (.leaf (7))))) (.branch 51 (.branch 43 (.branch 39 (.leaf (8)) (.leaf (9))) (.branch 47 (.leaf (10)) (.leaf (11)))) (.branch 60 (.branch 56 (.leaf (12)) (.leaf (13))) (.branch 64 (.leaf (14)) (.branch 68 (.leaf (15)) (.leaf (16))))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 8 (.leaf (0)) (.branch 42 (.leaf (1)) (.leaf (2)))),
  (.branch 16 (.leaf (0)) (.branch 50 (.leaf (1)) (.leaf (2)))),
  (.branch 33 (.leaf (0)) (.branch 67 (.leaf (1)) (.leaf (2)))),
  (.branch 25 (.leaf (0)) (.leaf (1))),
  (.branch 59 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (-5)) (.leaf (-6)))) (.branch 41 (.branch 24 (.leaf (-7)) (.leaf (-8))) (.branch 58 (.leaf (-9)) (.leaf (-10))))),
  (.branch 6 (.branch 2 (.leaf (0)) (.leaf (-9))) (.branch 10 (.leaf (-10)) (.branch 14 (.leaf (-11)) (.leaf (-12))))),
  (.leaf (0)),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 8 (.leaf (0)) (.leaf (-26))),
  (.branch 16 (.leaf (0)) (.leaf (-18))),
  (.branch 33 (.leaf (0)) (.leaf (-1))),
  (.branch 25 (.leaf (0)) (.leaf (-43))),
  (.branch 59 (.leaf (0)) (.leaf (-9)))]
  high := ![(.branch 63 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 67 (.leaf (-8)) (.leaf (-6)))),
  (.branch 66 (.leaf (-12)) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.leaf (0)),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 55 (.branch 48 (.branch 45 (.branch 43 (.leaf (-26)) (.branch 44 (.leaf (-25)) (.leaf (-24)))) (.branch 46 (.leaf (-23)) (.branch 47 (.leaf (-22)) (.leaf (-21))))) (.branch 51 (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18)))) (.branch 53 (.branch 52 (.leaf (-17)) (.leaf (-16))) (.branch 54 (.leaf (-15)) (.leaf (-14)))))) (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 59 (.branch 54 (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 56 (.branch 55 (.leaf (-14)) (.leaf (-13))) (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.leaf (-1)),
  (.branch 46 (.branch 35 (.branch 30 (.branch 27 (.branch 26 (.leaf (-43)) (.leaf (-42))) (.branch 28 (.leaf (-41)) (.branch 29 (.leaf (-40)) (.leaf (-39))))) (.branch 32 (.branch 31 (.leaf (-38)) (.leaf (-37))) (.branch 33 (.leaf (-36)) (.branch 34 (.leaf (-35)) (.leaf (-34)))))) (.branch 40 (.branch 37 (.branch 36 (.leaf (-33)) (.leaf (-32))) (.branch 38 (.leaf (-31)) (.branch 39 (.leaf (-30)) (.leaf (-29))))) (.branch 43 (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26)))) (.branch 44 (.leaf (-25)) (.branch 45 (.leaf (-24)) (.leaf (-23))))))) (.branch 57 (.branch 51 (.branch 48 (.branch 47 (.leaf (-22)) (.leaf (-21))) (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18))))) (.branch 54 (.branch 52 (.leaf (-17)) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4834 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (1))) (.branch 7 (.leaf (0)) (.leaf (5))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (2)) (.leaf (0))) (.branch 11 (.leaf (1)) (.leaf (7)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (3))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (0)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (6)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (4)) (.leaf (1))) (.branch 24 (.leaf (0)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (0))) (.branch 28 (.leaf (1)) (.leaf (8)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (5))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (0)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (4)) (.leaf (1))) (.branch 41 (.leaf (0)) (.leaf (6))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (2)) (.leaf (0))) (.branch 45 (.leaf (1)) (.leaf (7)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (3))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (0)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (5)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (4)) (.leaf (1))) (.branch 58 (.leaf (0)) (.leaf (3))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (2)) (.leaf (0))) (.branch 62 (.leaf (1)) (.leaf (8)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (6))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (0)) (.leaf (2)))))))))
  code := certificateP9_4834
  counts := ![(.branch 33 (.branch 16 (.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 10 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 24 (.branch 18 (.leaf (6)) (.branch 21 (.leaf (7)) (.leaf (8)))) (.branch 27 (.leaf (9)) (.branch 30 (.leaf (10)) (.leaf (11)))))) (.branch 50 (.branch 41 (.branch 35 (.leaf (12)) (.branch 38 (.leaf (13)) (.leaf (14)))) (.branch 44 (.leaf (15)) (.branch 47 (.leaf (16)) (.leaf (17))))) (.branch 58 (.branch 52 (.leaf (18)) (.branch 55 (.leaf (19)) (.leaf (20)))) (.branch 64 (.branch 61 (.leaf (21)) (.leaf (22))) (.branch 67 (.leaf (23)) (.leaf (24))))))),
  (.branch 32 (.branch 15 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 28 (.leaf (6)) (.leaf (7))))) (.branch 49 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 45 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 62 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 17 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 26 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 43 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 25 (.branch 3 (.leaf (0)) (.branch 14 (.leaf (1)) (.leaf (2)))) (.branch 48 (.branch 37 (.leaf (3)) (.leaf (4))) (.branch 59 (.leaf (5)) (.leaf (6))))),
  (.branch 22 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.branch 56 (.leaf (3)) (.leaf (4))))),
  (.branch 31 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (3)))),
  (.branch 42 (.branch 20 (.leaf (0)) (.leaf (1))) (.branch 65 (.leaf (2)) (.leaf (3)))),
  (.branch 12 (.leaf (0)) (.branch 46 (.leaf (1)) (.leaf (2)))),
  (.branch 29 (.leaf (0)) (.branch 63 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-11))),
  (.branch 2 (.leaf (0)) (.branch 6 (.leaf (-9)) (.leaf (-10)))),
  (.leaf (0)),
  (.branch 14 (.branch 3 (.leaf (0)) (.leaf (-25))) (.branch 25 (.leaf (-26)) (.leaf (-27)))),
  (.branch 5 (.leaf (0)) (.leaf (-12))),
  (.branch 8 (.leaf (0)) (.leaf (-44))),
  (.branch 20 (.leaf (0)) (.branch 42 (.leaf (-8)) (.leaf (-10)))),
  (.branch 12 (.leaf (0)) (.leaf (-22))),
  (.branch 29 (.leaf (0)) (.leaf (-5)))]
  high := ![(.branch 59 (.branch 53 (.leaf (-11)) (.branch 56 (.leaf (-10)) (.leaf (-9)))) (.branch 62 (.leaf (-8)) (.branch 65 (.leaf (-7)) (.leaf (-6))))),
  (.branch 58 (.leaf (-10)) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.leaf (0)),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-27)) (.leaf (-24))) (.branch 62 (.leaf (-21)) (.leaf (-18)))) (.branch 65 (.branch 64 (.leaf (-15)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 60 (.branch 56 (.branch 32 (.branch 9 (.leaf (-44)) (.leaf (-43))) (.branch 55 (.leaf (-42)) (.leaf (-39)))) (.branch 58 (.branch 57 (.leaf (-36)) (.leaf (-33))) (.branch 59 (.leaf (-30)) (.leaf (-27))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-24)) (.leaf (-21))) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 66 (.branch 43 (.leaf (-10)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 57 (.branch 51 (.branch 48 (.branch 47 (.leaf (-22)) (.leaf (-21))) (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18))))) (.branch 54 (.branch 52 (.leaf (-17)) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))]
def witnessP9_287_4835 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (2))) (.branch 7 (.leaf (0)) (.leaf (1))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (3)) (.leaf (6))) (.branch 11 (.leaf (0)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (5)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (4)) (.leaf (2))) (.branch 24 (.leaf (0)) (.leaf (1))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (3)) (.leaf (7))) (.branch 28 (.leaf (0)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (3)) (.branch 33 (.leaf (5)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (4)) (.leaf (2))) (.branch 41 (.leaf (0)) (.leaf (1))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (3)) (.leaf (6))) (.branch 45 (.leaf (0)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (5)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (4)) (.leaf (2))) (.branch 58 (.leaf (0)) (.leaf (1))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (3)) (.leaf (8))) (.branch 62 (.leaf (0)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (3)) (.branch 67 (.leaf (5)) (.leaf (2)))))))))
  code := certificateP9_4835
  counts := ![(.branch 31 (.branch 14 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 21 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 24 (.leaf (7)) (.branch 28 (.leaf (8)) (.leaf (9)))))) (.branch 48 (.branch 38 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 41 (.leaf (12)) (.branch 45 (.leaf (13)) (.leaf (14))))) (.branch 58 (.branch 52 (.leaf (15)) (.branch 55 (.leaf (16)) (.leaf (17)))) (.branch 62 (.leaf (18)) (.branch 65 (.leaf (19)) (.leaf (20))))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 25 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 42 (.leaf (7)) (.leaf (8)))) (.branch 59 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 17 (.branch 6 (.leaf (0)) (.branch 12 (.leaf (1)) (.leaf (2)))) (.branch 23 (.leaf (3)) (.branch 29 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 40 (.leaf (6)) (.branch 46 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 32 (.branch 15 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 49 (.branch 37 (.leaf (6)) (.branch 43 (.leaf (7)) (.leaf (8)))) (.branch 60 (.branch 54 (.leaf (9)) (.leaf (10))) (.branch 66 (.leaf (11)) (.leaf (12)))))),
  (.branch 22 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.branch 56 (.leaf (3)) (.leaf (4))))),
  (.branch 33 (.branch 16 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 67 (.leaf (3)) (.leaf (4))))),
  (.branch 10 (.leaf (0)) (.branch 44 (.leaf (1)) (.leaf (2)))),
  (.branch 27 (.leaf (0)) (.leaf (1))),
  (.branch 61 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-12))) (.branch 7 (.leaf (-14)) (.leaf (-16)))),
  (.branch 2 (.leaf (0)) (.branch 13 (.leaf (-11)) (.leaf (-12)))),
  (.leaf (0)),
  (.branch 3 (.leaf (0)) (.leaf (-8))),
  (.branch 5 (.leaf (0)) (.leaf (-12))),
  (.branch 16 (.leaf (0)) (.leaf (-1))),
  (.branch 10 (.leaf (0)) (.leaf (-24))),
  (.branch 27 (.leaf (0)) (.leaf (-41))),
  (.branch 61 (.leaf (0)) (.leaf (-7)))]
  high := ![(.branch 66 (.branch 59 (.leaf (-16)) (.leaf (-15))) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.leaf (0)),
  (.branch 61 (.branch 55 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.leaf (-1)),
  (.branch 56 (.branch 50 (.branch 47 (.branch 45 (.leaf (-24)) (.branch 46 (.leaf (-23)) (.leaf (-22)))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))) (.branch 53 (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 47 (.branch 37 (.branch 32 (.branch 29 (.branch 28 (.leaf (-41)) (.leaf (-40))) (.branch 30 (.leaf (-39)) (.branch 31 (.leaf (-38)) (.leaf (-37))))) (.branch 34 (.branch 33 (.leaf (-36)) (.leaf (-35))) (.branch 35 (.leaf (-34)) (.branch 36 (.leaf (-33)) (.leaf (-32)))))) (.branch 42 (.branch 39 (.branch 38 (.leaf (-31)) (.leaf (-30))) (.branch 40 (.leaf (-29)) (.branch 41 (.leaf (-28)) (.leaf (-27))))) (.branch 44 (.branch 43 (.leaf (-26)) (.leaf (-25))) (.branch 45 (.leaf (-24)) (.branch 46 (.leaf (-23)) (.leaf (-22))))))) (.branch 57 (.branch 52 (.branch 49 (.branch 48 (.leaf (-21)) (.leaf (-20))) (.branch 50 (.leaf (-19)) (.branch 51 (.leaf (-18)) (.leaf (-17))))) (.branch 54 (.branch 53 (.leaf (-16)) (.leaf (-15))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))]
def witnessP9_287_4836 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (2))) (.branch 7 (.leaf (1)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (5)) (.leaf (1))) (.branch 11 (.leaf (0)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (7)) (.leaf (0))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (3)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (6)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (4)) (.leaf (2))) (.branch 24 (.leaf (1)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (3)) (.leaf (1))) (.branch 28 (.leaf (0)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (8)) (.leaf (0))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (5)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (4)) (.leaf (2))) (.branch 41 (.leaf (1)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (6)) (.leaf (1))) (.branch 45 (.leaf (0)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (7)) (.leaf (0))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (3)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (5)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (4)) (.leaf (2))) (.branch 58 (.leaf (1)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (3)) (.leaf (1))) (.branch 62 (.leaf (0)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (8)) (.leaf (0))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (6)) (.leaf (2)))))))))
  code := certificateP9_4836
  counts := ![(.branch 31 (.branch 14 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 21 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 25 (.leaf (7)) (.branch 28 (.leaf (8)) (.leaf (9)))))) (.branch 48 (.branch 38 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 42 (.leaf (12)) (.branch 45 (.leaf (13)) (.leaf (14))))) (.branch 59 (.branch 52 (.leaf (15)) (.branch 55 (.leaf (16)) (.leaf (17)))) (.branch 62 (.leaf (18)) (.branch 65 (.leaf (19)) (.leaf (20))))))),
  (.branch 32 (.branch 15 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 49 (.branch 41 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 58 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 17 (.branch 6 (.leaf (0)) (.branch 12 (.leaf (1)) (.leaf (2)))) (.branch 23 (.leaf (3)) (.branch 29 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 40 (.leaf (6)) (.branch 46 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 26 (.branch 3 (.leaf (0)) (.branch 16 (.leaf (1)) (.leaf (2)))) (.branch 50 (.branch 37 (.leaf (3)) (.leaf (4))) (.branch 60 (.leaf (5)) (.leaf (6))))),
  (.branch 22 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.branch 56 (.leaf (3)) (.leaf (4))))),
  (.branch 33 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (3)))),
  (.branch 43 (.branch 20 (.leaf (0)) (.leaf (1))) (.branch 67 (.leaf (2)) (.leaf (3)))),
  (.branch 13 (.leaf (0)) (.branch 47 (.leaf (1)) (.leaf (2)))),
  (.branch 30 (.leaf (0)) (.branch 64 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-12))) (.branch 14 (.leaf (-14)) (.leaf (-15)))),
  (.branch 27 (.branch 2 (.leaf (0)) (.branch 10 (.leaf (-7)) (.leaf (-9)))) (.branch 44 (.leaf (-10)) (.branch 61 (.leaf (-11)) (.leaf (-12))))),
  (.leaf (0)),
  (.branch 26 (.branch 3 (.leaf (0)) (.leaf (-9))) (.branch 37 (.leaf (-10)) (.branch 60 (.leaf (-11)) (.leaf (-12))))),
  (.branch 5 (.leaf (0)) (.leaf (-12))),
  (.branch 9 (.leaf (0)) (.branch 54 (.leaf (-14)) (.leaf (-15)))),
  (.branch 20 (.leaf (0)) (.leaf (-3))),
  (.branch 13 (.leaf (0)) (.leaf (-21))),
  (.branch 30 (.leaf (0)) (.leaf (-4)))]
  high := ![(.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 62 (.leaf (-12)) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.leaf (0)),
  (.branch 64 (.branch 62 (.branch 61 (.leaf (-12)) (.leaf (-11))) (.branch 63 (.leaf (-10)) (.leaf (-9)))) (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 61 (.branch 57 (.branch 55 (.leaf (-15)) (.branch 56 (.leaf (-14)) (.leaf (-13)))) (.branch 59 (.branch 58 (.leaf (-12)) (.leaf (-11))) (.branch 60 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.leaf (-8)) (.branch 63 (.leaf (-7)) (.leaf (-6)))) (.branch 66 (.branch 65 (.leaf (-5)) (.leaf (-4))) (.branch 67 (.leaf (-3)) (.leaf (-2)))))),
  (.branch 44 (.leaf (-3)) (.leaf (-2))),
  (.branch 57 (.branch 52 (.branch 49 (.branch 48 (.leaf (-21)) (.leaf (-20))) (.branch 50 (.leaf (-19)) (.branch 51 (.leaf (-18)) (.leaf (-17))))) (.branch 54 (.branch 53 (.leaf (-16)) (.leaf (-15))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))]
def witnessP9_287_4837 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (6))) (.branch 7 (.leaf (0)) (.leaf (2))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (7)) (.leaf (0)))) (.branch 14 (.branch 13 (.leaf (3)) (.leaf (5))) (.branch 15 (.leaf (0)) (.branch 16 (.leaf (4)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (8)) (.leaf (6))) (.branch 24 (.leaf (0)) (.leaf (2))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (1))) (.branch 28 (.leaf (4)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (3)) (.leaf (5))) (.branch 32 (.leaf (0)) (.branch 33 (.leaf (7)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (4)) (.leaf (6))) (.branch 41 (.leaf (0)) (.leaf (2))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (1))) (.branch 45 (.leaf (8)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (3)) (.leaf (5))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (4)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (7)) (.leaf (6))) (.branch 58 (.leaf (0)) (.leaf (2))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (1))) (.branch 62 (.leaf (4)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (3)) (.leaf (5))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (8)) (.leaf (2)))))))))
  code := certificateP9_4837
  counts := ![(.branch 32 (.branch 15 (.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 9 (.leaf (3)) (.branch 12 (.leaf (4)) (.leaf (5))))) (.branch 24 (.branch 18 (.leaf (6)) (.branch 21 (.leaf (7)) (.leaf (8)))) (.branch 26 (.leaf (9)) (.branch 29 (.leaf (10)) (.leaf (11)))))) (.branch 49 (.branch 41 (.branch 35 (.leaf (12)) (.branch 38 (.leaf (13)) (.leaf (14)))) (.branch 43 (.leaf (15)) (.branch 46 (.leaf (16)) (.leaf (17))))) (.branch 58 (.branch 52 (.leaf (18)) (.branch 55 (.leaf (19)) (.leaf (20)))) (.branch 63 (.branch 60 (.leaf (21)) (.leaf (22))) (.branch 66 (.leaf (23)) (.leaf (24))))))),
  (.branch 27 (.branch 10 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 19 (.leaf (2)) (.leaf (3)))) (.branch 44 (.branch 36 (.leaf (4)) (.leaf (5))) (.branch 53 (.leaf (6)) (.branch 61 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 17 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 59 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 30 (.branch 13 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 47 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 64 (.leaf (7)) (.leaf (8)))))),
  (.branch 28 (.branch 5 (.leaf (0)) (.branch 16 (.leaf (1)) (.leaf (2)))) (.branch 50 (.branch 39 (.leaf (3)) (.leaf (4))) (.branch 62 (.leaf (5)) (.leaf (6))))),
  (.branch 31 (.branch 14 (.leaf (0)) (.leaf (1))) (.branch 48 (.leaf (2)) (.branch 65 (.leaf (3)) (.leaf (4))))),
  (.branch 23 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 40 (.leaf (2)) (.branch 57 (.leaf (3)) (.leaf (4))))),
  (.branch 33 (.branch 11 (.leaf (0)) (.leaf (1))) (.branch 56 (.leaf (2)) (.leaf (3)))),
  (.branch 45 (.branch 22 (.leaf (0)) (.leaf (1))) (.branch 67 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 9 (.leaf (-11)) (.leaf (-14)))),
  (.branch 2 (.leaf (0)) (.branch 10 (.leaf (-13)) (.leaf (-14)))),
  (.branch 8 (.leaf (0)) (.leaf (-1))),
  (.branch 20 (.branch 3 (.leaf (0)) (.leaf (-6))) (.branch 37 (.leaf (-7)) (.branch 54 (.leaf (-8)) (.leaf (-9))))),
  (.branch 5 (.leaf (0)) (.branch 16 (.leaf (-19)) (.leaf (-20)))),
  (.branch 14 (.leaf (0)) (.leaf (-3))),
  (.branch 6 (.leaf (0)) (.leaf (-11))),
  (.branch 11 (.leaf (0)) (.branch 33 (.leaf (-35)) (.leaf (-37)))),
  (.branch 22 (.leaf (0)) (.branch 67 (.leaf (-2)) (.leaf (-3))))]
  high := ![(.branch 64 (.branch 61 (.leaf (-14)) (.leaf (-13))) (.branch 67 (.leaf (-12)) (.leaf (-6)))),
  (.branch 64 (.branch 62 (.leaf (-14)) (.branch 63 (.leaf (-12)) (.leaf (-10)))) (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-6))) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 60 (.leaf (-1)) (.leaf (0))),
  (.branch 65 (.branch 55 (.leaf (-9)) (.leaf (-8))) (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 64 (.branch 51 (.leaf (-20)) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))),
  (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 61 (.branch 58 (.branch 34 (.leaf (-37)) (.branch 57 (.leaf (-36)) (.leaf (-33)))) (.branch 59 (.leaf (-30)) (.branch 60 (.leaf (-27)) (.leaf (-24))))) (.branch 64 (.branch 62 (.leaf (-21)) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.leaf (-3))]
def witnessP9_287_4838 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (5)) (.leaf (1))) (.branch 7 (.leaf (0)) (.leaf (2))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (8)) (.leaf (0)))) (.branch 14 (.branch 13 (.leaf (4)) (.leaf (1))) (.branch 15 (.leaf (0)) (.branch 16 (.leaf (6)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (7)) (.leaf (1))) (.branch 24 (.leaf (0)) (.leaf (2))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (1))) (.branch 28 (.leaf (5)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (4)) (.leaf (1))) (.branch 32 (.leaf (0)) (.branch 33 (.leaf (8)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (6)) (.leaf (1))) (.branch 41 (.leaf (0)) (.leaf (2))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (1))) (.branch 45 (.leaf (7)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (4)) (.leaf (1))) (.branch 49 (.leaf (0)) (.branch 50 (.leaf (5)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (8)) (.leaf (1))) (.branch 58 (.leaf (0)) (.leaf (2))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (1))) (.branch 62 (.leaf (6)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (4)) (.leaf (1))) (.branch 66 (.leaf (0)) (.branch 67 (.leaf (7)) (.leaf (2)))))))))
  code := certificateP9_4838
  counts := ![(.branch 32 (.branch 15 (.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 9 (.leaf (3)) (.branch 12 (.leaf (4)) (.leaf (5))))) (.branch 24 (.branch 18 (.leaf (6)) (.branch 21 (.leaf (7)) (.leaf (8)))) (.branch 26 (.leaf (9)) (.branch 29 (.leaf (10)) (.leaf (11)))))) (.branch 49 (.branch 41 (.branch 35 (.leaf (12)) (.branch 38 (.leaf (13)) (.leaf (14)))) (.branch 43 (.leaf (15)) (.branch 46 (.leaf (16)) (.leaf (17))))) (.branch 58 (.branch 52 (.leaf (18)) (.branch 55 (.leaf (19)) (.leaf (20)))) (.branch 63 (.branch 60 (.leaf (21)) (.leaf (22))) (.branch 66 (.leaf (23)) (.leaf (24))))))),
  (.branch 31 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 23 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 40 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 57 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 17 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 59 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 20 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (2)) (.branch 54 (.leaf (3)) (.leaf (4))))),
  (.branch 30 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 47 (.leaf (2)) (.branch 64 (.leaf (3)) (.leaf (4))))),
  (.branch 28 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.leaf (3)))),
  (.branch 39 (.branch 16 (.leaf (0)) (.leaf (1))) (.branch 62 (.leaf (2)) (.leaf (3)))),
  (.branch 45 (.branch 22 (.leaf (0)) (.leaf (1))) (.branch 67 (.leaf (2)) (.leaf (3)))),
  (.branch 33 (.branch 11 (.leaf (0)) (.leaf (1))) (.branch 56 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 9 (.leaf (-11)) (.leaf (-14)))),
  (.branch 6 (.branch 2 (.leaf (0)) (.leaf (-9))) (.branch 10 (.leaf (-10)) (.branch 14 (.leaf (-11)) (.leaf (-12))))),
  (.branch 8 (.leaf (0)) (.leaf (-1))),
  (.branch 3 (.leaf (0)) (.leaf (-14))),
  (.branch 13 (.leaf (0)) (.leaf (-4))),
  (.branch 5 (.leaf (0)) (.branch 50 (.leaf (-53)) (.leaf (-54)))),
  (.branch 16 (.leaf (0)) (.leaf (-20))),
  (.branch 22 (.leaf (0)) (.branch 67 (.leaf (-2)) (.leaf (-3)))),
  (.branch 11 (.leaf (0)) (.branch 33 (.leaf (-35)) (.leaf (-37))))]
  high := ![(.branch 64 (.branch 61 (.leaf (-14)) (.leaf (-13))) (.branch 67 (.leaf (-12)) (.leaf (-6)))),
  (.branch 66 (.leaf (-12)) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 60 (.leaf (-1)) (.leaf (0))),
  (.branch 61 (.branch 57 (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))) (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))),
  (.branch 59 (.branch 54 (.branch 52 (.branch 51 (.leaf (-54)) (.leaf (-51))) (.branch 53 (.leaf (-48)) (.leaf (-45)))) (.branch 56 (.branch 55 (.leaf (-42)) (.leaf (-39))) (.branch 57 (.leaf (-36)) (.branch 58 (.leaf (-33)) (.leaf (-30)))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-27)) (.leaf (-24))) (.branch 62 (.leaf (-21)) (.leaf (-18)))) (.branch 65 (.branch 64 (.leaf (-15)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))))),
  (.branch 64 (.branch 40 (.branch 17 (.leaf (-20)) (.leaf (-19))) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.leaf (-3)),
  (.branch 61 (.branch 58 (.branch 34 (.leaf (-37)) (.branch 57 (.leaf (-36)) (.leaf (-33)))) (.branch 59 (.leaf (-30)) (.branch 60 (.leaf (-27)) (.leaf (-24))))) (.branch 64 (.branch 62 (.leaf (-21)) (.branch 63 (.leaf (-18)) (.leaf (-15)))) (.branch 66 (.branch 65 (.leaf (-12)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3))))))]
def witnessP9_287_4839 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (5)) (.leaf (1))) (.branch 7 (.leaf (2)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (4)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (0)))) (.branch 14 (.branch 13 (.leaf (6)) (.leaf (1))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (0)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (1)) (.leaf (0))) (.branch 20 (.leaf (4)) (.leaf (1)))) (.branch 23 (.branch 22 (.leaf (5)) (.leaf (0))) (.branch 24 (.leaf (2)) (.leaf (1))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (3)) (.leaf (0))) (.branch 28 (.leaf (2)) (.leaf (1)))) (.branch 31 (.branch 30 (.leaf (7)) (.leaf (0))) (.branch 32 (.leaf (4)) (.branch 33 (.leaf (1)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (5)) (.leaf (1))) (.branch 41 (.leaf (2)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (4)) (.leaf (1))) (.branch 45 (.leaf (2)) (.leaf (0)))) (.branch 48 (.branch 47 (.leaf (6)) (.leaf (1))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (0)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (1)) (.leaf (0))) (.branch 54 (.leaf (4)) (.leaf (1)))) (.branch 57 (.branch 56 (.leaf (5)) (.leaf (0))) (.branch 58 (.leaf (2)) (.leaf (1))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (3)) (.leaf (0))) (.branch 62 (.leaf (2)) (.leaf (1)))) (.branch 65 (.branch 64 (.leaf (8)) (.leaf (0))) (.branch 66 (.leaf (4)) (.branch 67 (.leaf (1)) (.leaf (2)))))))))
  code := certificateP9_4839
  counts := ![(.branch 31 (.branch 12 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.leaf (3)))) (.branch 19 (.branch 16 (.leaf (4)) (.leaf (5))) (.branch 23 (.leaf (6)) (.branch 27 (.leaf (7)) (.leaf (8)))))) (.branch 50 (.branch 38 (.branch 35 (.leaf (9)) (.leaf (10))) (.branch 42 (.leaf (11)) (.branch 46 (.leaf (12)) (.leaf (13))))) (.branch 57 (.branch 53 (.leaf (14)) (.leaf (15))) (.branch 61 (.leaf (16)) (.branch 65 (.leaf (17)) (.leaf (18))))))),
  (.branch 33 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 21 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 25 (.leaf (6)) (.branch 29 (.leaf (7)) (.leaf (8)))))) (.branch 52 (.branch 40 (.branch 36 (.leaf (9)) (.leaf (10))) (.branch 44 (.leaf (11)) (.branch 48 (.leaf (12)) (.leaf (13))))) (.branch 59 (.branch 55 (.leaf (14)) (.leaf (15))) (.branch 63 (.leaf (16)) (.branch 67 (.leaf (17)) (.leaf (18))))))),
  (.branch 34 (.branch 17 (.branch 7 (.leaf (0)) (.branch 11 (.leaf (1)) (.leaf (2)))) (.branch 24 (.leaf (3)) (.branch 28 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 41 (.leaf (6)) (.branch 45 (.leaf (7)) (.leaf (8)))) (.branch 62 (.branch 58 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 26 (.branch 3 (.leaf (0)) (.branch 15 (.leaf (1)) (.leaf (2)))) (.branch 49 (.branch 37 (.leaf (3)) (.leaf (4))) (.branch 60 (.leaf (5)) (.leaf (6))))),
  (.branch 32 (.branch 9 (.leaf (0)) (.branch 20 (.leaf (1)) (.leaf (2)))) (.branch 54 (.branch 43 (.leaf (3)) (.leaf (4))) (.branch 66 (.leaf (5)) (.leaf (6))))),
  (.branch 22 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.branch 56 (.leaf (3)) (.leaf (4))))),
  (.branch 13 (.leaf (0)) (.branch 47 (.leaf (1)) (.leaf (2)))),
  (.branch 30 (.leaf (0)) (.leaf (1))),
  (.branch 64 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-25))) (.branch 19 (.leaf (-32)) (.leaf (-33)))),
  (.branch 2 (.leaf (0)) (.leaf (-16))),
  (.branch 28 (.branch 11 (.leaf (0)) (.leaf (-1))) (.branch 45 (.leaf (-2)) (.branch 62 (.leaf (-3)) (.leaf (-4))))),
  (.branch 3 (.leaf (0)) (.leaf (-25))),
  (.branch 9 (.leaf (0)) (.branch 20 (.leaf (-7)) (.leaf (-8)))),
  (.branch 5 (.leaf (0)) (.leaf (-12))),
  (.branch 13 (.leaf (0)) (.leaf (-21))),
  (.branch 30 (.leaf (0)) (.leaf (-38))),
  (.branch 64 (.leaf (0)) (.leaf (-4)))]
  high := ![(.branch 62 (.branch 54 (.leaf (-33)) (.branch 58 (.leaf (-31)) (.leaf (-29)))) (.branch 66 (.leaf (-27)) (.branch 67 (.leaf (-18)) (.leaf (-9))))),
  (.branch 56 (.branch 37 (.leaf (-16)) (.leaf (-15))) (.branch 60 (.leaf (-13)) (.branch 64 (.leaf (-11)) (.leaf (-9))))),
  (.branch 64 (.branch 63 (.leaf (-4)) (.leaf (-3))) (.branch 65 (.leaf (-2)) (.branch 66 (.leaf (-1)) (.leaf (0))))),
  (.branch 63 (.branch 61 (.branch 38 (.leaf (-25)) (.leaf (-24))) (.branch 62 (.leaf (-21)) (.leaf (-18)))) (.branch 65 (.branch 64 (.leaf (-15)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3)))))),
  (.branch 55 (.leaf (-8)) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 57 (.branch 52 (.branch 49 (.branch 48 (.leaf (-21)) (.leaf (-20))) (.branch 50 (.leaf (-19)) (.branch 51 (.leaf (-18)) (.leaf (-17))))) (.branch 54 (.branch 53 (.leaf (-16)) (.leaf (-15))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 49 (.branch 39 (.branch 34 (.branch 32 (.branch 31 (.leaf (-38)) (.leaf (-37))) (.branch 33 (.leaf (-36)) (.leaf (-35)))) (.branch 36 (.branch 35 (.leaf (-34)) (.leaf (-33))) (.branch 37 (.leaf (-32)) (.branch 38 (.leaf (-31)) (.leaf (-30)))))) (.branch 44 (.branch 41 (.branch 40 (.leaf (-29)) (.leaf (-28))) (.branch 42 (.leaf (-27)) (.branch 43 (.leaf (-26)) (.leaf (-25))))) (.branch 46 (.branch 45 (.leaf (-24)) (.leaf (-23))) (.branch 47 (.leaf (-22)) (.branch 48 (.leaf (-21)) (.leaf (-20))))))) (.branch 58 (.branch 53 (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 55 (.branch 54 (.leaf (-15)) (.leaf (-14))) (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))))) (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))]
def witnessP9_287_4840 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (5)) (.leaf (4))) (.branch 7 (.leaf (1)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (2)) (.leaf (3))) (.branch 11 (.leaf (0)) (.leaf (5)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (6)) (.branch 16 (.leaf (4)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (5)) (.leaf (4))) (.branch 24 (.leaf (1)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (3))) (.branch 28 (.leaf (0)) (.leaf (5)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (7)) (.branch 33 (.leaf (4)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (5)) (.leaf (4))) (.branch 41 (.leaf (1)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (2)) (.leaf (3))) (.branch 45 (.leaf (0)) (.leaf (5)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (6)) (.branch 50 (.leaf (4)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (5)) (.leaf (4))) (.branch 58 (.leaf (1)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (2)) (.leaf (3))) (.branch 62 (.leaf (0)) (.leaf (5)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (8)) (.branch 67 (.leaf (4)) (.leaf (2)))))))))
  code := certificateP9_4840
  counts := ![(.branch 31 (.branch 14 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 21 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 25 (.leaf (7)) (.branch 28 (.leaf (8)) (.leaf (9)))))) (.branch 48 (.branch 38 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 42 (.leaf (12)) (.branch 45 (.leaf (13)) (.leaf (14))))) (.branch 59 (.branch 52 (.leaf (15)) (.branch 55 (.leaf (16)) (.leaf (17)))) (.branch 62 (.leaf (18)) (.branch 65 (.leaf (19)) (.leaf (20))))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 17 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 26 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 43 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 27 (.branch 10 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 44 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 61 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 16 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 23 (.leaf (2)) (.leaf (3)))) (.branch 50 (.branch 40 (.leaf (4)) (.leaf (5))) (.branch 57 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 29 (.branch 12 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 22 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 39 (.leaf (4)) (.leaf (5))) (.branch 56 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 15 (.leaf (0)) (.branch 49 (.leaf (1)) (.leaf (2)))),
  (.branch 32 (.leaf (0)) (.leaf (1))),
  (.branch 66 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-12))) (.branch 14 (.leaf (-14)) (.leaf (-15)))),
  (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-11)) (.leaf (-13)))),
  (.leaf (0)),
  (.branch 27 (.branch 3 (.leaf (0)) (.branch 10 (.leaf (-6)) (.leaf (-8)))) (.branch 44 (.leaf (-9)) (.branch 61 (.leaf (-10)) (.leaf (-11))))),
  (.branch 23 (.branch 6 (.leaf (0)) (.leaf (-3))) (.branch 40 (.leaf (-4)) (.branch 57 (.leaf (-5)) (.leaf (-6))))),
  (.branch 29 (.branch 5 (.leaf (0)) (.branch 12 (.leaf (-4)) (.leaf (-6)))) (.branch 46 (.leaf (-7)) (.branch 63 (.leaf (-8)) (.leaf (-9))))),
  (.branch 15 (.leaf (0)) (.leaf (-19))),
  (.branch 32 (.leaf (0)) (.leaf (-36))),
  (.branch 66 (.leaf (0)) (.leaf (-2)))]
  high := ![(.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 65 (.branch 59 (.leaf (-13)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.leaf (0)),
  (.branch 64 (.branch 62 (.leaf (-11)) (.branch 63 (.leaf (-10)) (.leaf (-9)))) (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 58 (.leaf (-6)) (.leaf (-5))),
  (.branch 65 (.branch 64 (.leaf (-9)) (.leaf (-8))) (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 58 (.branch 53 (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 55 (.branch 54 (.leaf (-15)) (.leaf (-14))) (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))))) (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 50 (.branch 41 (.branch 36 (.branch 34 (.branch 33 (.leaf (-36)) (.leaf (-35))) (.branch 35 (.leaf (-34)) (.leaf (-33)))) (.branch 38 (.branch 37 (.leaf (-32)) (.leaf (-31))) (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))))) (.branch 45 (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24)))) (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))))) (.branch 59 (.branch 54 (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 56 (.branch 55 (.leaf (-14)) (.leaf (-13))) (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 67 (.leaf (-2)) (.leaf (-1)))]
def witnessP9_287_4841 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (5)) (.leaf (6))) (.branch 7 (.leaf (1)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (2)) (.leaf (4))) (.branch 11 (.leaf (0)) (.leaf (7)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (5)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (4)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (8)) (.leaf (6))) (.branch 24 (.leaf (1)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (3))) (.branch 28 (.leaf (0)) (.leaf (5)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (4)) (.branch 33 (.leaf (7)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (5)) (.leaf (6))) (.branch 41 (.leaf (1)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (2)) (.leaf (4))) (.branch 45 (.leaf (0)) (.leaf (8)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (5)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (4)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (7)) (.leaf (6))) (.branch 58 (.leaf (1)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (2)) (.leaf (3))) (.branch 62 (.leaf (0)) (.leaf (5)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (4)) (.branch 67 (.leaf (8)) (.leaf (2)))))))))
  code := certificateP9_4841
  counts := ![(.branch 31 (.branch 14 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 21 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 25 (.leaf (7)) (.branch 28 (.leaf (8)) (.leaf (9)))))) (.branch 48 (.branch 38 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 42 (.leaf (12)) (.branch 45 (.leaf (13)) (.leaf (14))))) (.branch 59 (.branch 52 (.leaf (15)) (.branch 55 (.leaf (16)) (.leaf (17)))) (.branch 62 (.leaf (18)) (.branch 65 (.leaf (19)) (.leaf (20))))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 17 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 26 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 43 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 27 (.branch 3 (.leaf (0)) (.branch 15 (.leaf (1)) (.leaf (2)))) (.branch 49 (.branch 37 (.leaf (3)) (.leaf (4))) (.branch 61 (.leaf (5)) (.leaf (6))))),
  (.branch 32 (.branch 10 (.leaf (0)) (.branch 20 (.leaf (1)) (.leaf (2)))) (.branch 54 (.branch 44 (.leaf (3)) (.leaf (4))) (.branch 66 (.leaf (5)) (.leaf (6))))),
  (.branch 29 (.branch 5 (.leaf (0)) (.branch 16 (.leaf (1)) (.leaf (2)))) (.branch 50 (.branch 39 (.leaf (3)) (.leaf (4))) (.branch 63 (.leaf (5)) (.leaf (6))))),
  (.branch 23 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 40 (.leaf (2)) (.branch 57 (.leaf (3)) (.leaf (4))))),
  (.branch 33 (.branch 12 (.leaf (0)) (.leaf (1))) (.branch 56 (.leaf (2)) (.leaf (3)))),
  (.branch 46 (.branch 22 (.leaf (0)) (.leaf (1))) (.branch 67 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-12))) (.branch 14 (.leaf (-14)) (.leaf (-15)))),
  (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-11)) (.leaf (-13)))),
  (.leaf (0)),
  (.branch 3 (.leaf (0)) (.branch 37 (.leaf (-17)) (.leaf (-18)))),
  (.branch 20 (.branch 10 (.leaf (0)) (.leaf (-3))) (.branch 54 (.leaf (-6)) (.leaf (-7)))),
  (.branch 16 (.branch 5 (.leaf (0)) (.leaf (-7))) (.branch 39 (.leaf (-8)) (.branch 50 (.leaf (-9)) (.leaf (-10))))),
  (.branch 6 (.leaf (0)) (.leaf (-11))),
  (.branch 12 (.leaf (0)) (.branch 33 (.leaf (-11)) (.leaf (-13)))),
  (.branch 22 (.leaf (0)) (.branch 67 (.leaf (-1)) (.leaf (-2))))]
  high := ![(.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 65 (.branch 59 (.leaf (-13)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.leaf (0)),
  (.branch 63 (.branch 50 (.branch 38 (.leaf (-18)) (.leaf (-17))) (.branch 62 (.leaf (-16)) (.leaf (-14)))) (.branch 65 (.branch 64 (.leaf (-12)) (.leaf (-10))) (.branch 66 (.leaf (-8)) (.branch 67 (.leaf (-6)) (.leaf (-4)))))),
  (.branch 55 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-4)))),
  (.branch 65 (.branch 51 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8)))) (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-13)) (.branch 58 (.leaf (-12)) (.leaf (-11)))) (.branch 60 (.leaf (-10)) (.branch 61 (.leaf (-9)) (.leaf (-8))))) (.branch 65 (.branch 63 (.leaf (-7)) (.branch 64 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.leaf (-4)) (.branch 67 (.leaf (-3)) (.leaf (-2)))))),
  (.leaf (-2))]
def witnessP9_287_4842 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (7)) (.leaf (5))) (.branch 7 (.leaf (2)) (.leaf (0))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (1)) (.leaf (4))) (.branch 11 (.leaf (0)) (.leaf (3)))) (.branch 14 (.branch 13 (.leaf (6)) (.leaf (0))) (.branch 15 (.leaf (2)) (.branch 16 (.leaf (1)) (.leaf (4))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (5))) (.branch 20 (.leaf (3)) (.leaf (0)))) (.branch 23 (.branch 22 (.leaf (8)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (6)) (.leaf (4))) (.branch 28 (.leaf (0)) (.leaf (3)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (2)) (.branch 33 (.leaf (5)) (.leaf (4)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (0)))) (.branch 40 (.branch 39 (.leaf (7)) (.leaf (6))) (.branch 41 (.leaf (2)) (.leaf (0))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (1)) (.leaf (4))) (.branch 45 (.leaf (0)) (.leaf (3)))) (.branch 48 (.branch 47 (.leaf (5)) (.leaf (0))) (.branch 49 (.leaf (2)) (.branch 50 (.leaf (1)) (.leaf (4))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (6))) (.branch 54 (.leaf (3)) (.leaf (0)))) (.branch 57 (.branch 56 (.leaf (8)) (.leaf (1))) (.branch 58 (.leaf (2)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (5)) (.leaf (4))) (.branch 62 (.leaf (0)) (.leaf (3)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (2)) (.branch 67 (.leaf (6)) (.leaf (4)))))))))
  code := certificateP9_4842
  counts := ![(.branch 31 (.branch 14 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 21 (.branch 18 (.leaf (5)) (.leaf (6))) (.branch 25 (.leaf (7)) (.branch 28 (.leaf (8)) (.leaf (9)))))) (.branch 48 (.branch 38 (.branch 35 (.leaf (10)) (.leaf (11))) (.branch 42 (.leaf (12)) (.branch 45 (.leaf (13)) (.leaf (14))))) (.branch 59 (.branch 52 (.leaf (15)) (.branch 55 (.leaf (16)) (.leaf (17)))) (.branch 62 (.leaf (18)) (.branch 65 (.leaf (19)) (.leaf (20))))))),
  (.branch 30 (.branch 9 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 16 (.leaf (2)) (.branch 23 (.leaf (3)) (.leaf (4))))) (.branch 50 (.branch 36 (.leaf (5)) (.branch 43 (.leaf (6)) (.leaf (7)))) (.branch 57 (.leaf (8)) (.branch 64 (.leaf (9)) (.leaf (10)))))),
  (.branch 32 (.branch 15 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 49 (.branch 41 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 66 (.leaf (7)) (.leaf (8)))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 17 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 27 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 44 (.leaf (4)) (.leaf (5))) (.branch 61 (.leaf (6)) (.branch 68 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 6 (.leaf (0)) (.branch 19 (.leaf (1)) (.leaf (2)))) (.branch 47 (.leaf (3)) (.branch 60 (.leaf (4)) (.leaf (5))))),
  (.branch 40 (.branch 13 (.leaf (0)) (.branch 26 (.leaf (1)) (.leaf (2)))) (.branch 53 (.leaf (3)) (.branch 67 (.leaf (4)) (.leaf (5))))),
  (.branch 5 (.leaf (0)) (.branch 39 (.leaf (1)) (.leaf (2)))),
  (.branch 22 (.leaf (0)) (.branch 56 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-12))) (.branch 14 (.leaf (-14)) (.leaf (-15)))),
  (.branch 2 (.leaf (0)) (.leaf (-24))),
  (.branch 7 (.leaf (0)) (.branch 15 (.leaf (-3)) (.leaf (-4)))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 34 (.branch 17 (.leaf (0)) (.leaf (-1))) (.branch 51 (.leaf (-2)) (.leaf (-3)))),
  (.branch 6 (.leaf (0)) (.branch 19 (.leaf (-38)) (.leaf (-41)))),
  (.branch 26 (.branch 13 (.leaf (0)) (.leaf (-3))) (.branch 53 (.leaf (-6)) (.leaf (-7)))),
  (.branch 5 (.leaf (0)) (.leaf (-29))),
  (.branch 22 (.leaf (0)) (.leaf (-12)))]
  high := ![(.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5)))),
  (.branch 58 (.branch 44 (.branch 37 (.leaf (-24)) (.leaf (-23))) (.branch 51 (.leaf (-22)) (.leaf (-21)))) (.branch 66 (.branch 65 (.leaf (-20)) (.leaf (-15))) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.branch 67 (.leaf (-4)) (.leaf (-2))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 62 (.branch 52 (.leaf (-3)) (.leaf (-2))) (.branch 63 (.leaf (-1)) (.leaf (0)))),
  (.branch 63 (.branch 61 (.branch 20 (.leaf (-41)) (.leaf (-40))) (.branch 62 (.leaf (-35)) (.leaf (-30)))) (.branch 65 (.branch 64 (.leaf (-25)) (.leaf (-20))) (.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5)))))),
  (.branch 54 (.leaf (-7)) (.leaf (-5))),
  (.branch 53 (.branch 46 (.branch 42 (.branch 40 (.leaf (-29)) (.branch 41 (.leaf (-28)) (.leaf (-27)))) (.branch 44 (.branch 43 (.leaf (-26)) (.leaf (-25))) (.branch 45 (.leaf (-24)) (.leaf (-23))))) (.branch 49 (.branch 47 (.leaf (-22)) (.branch 48 (.leaf (-21)) (.leaf (-20)))) (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))))) (.branch 60 (.branch 56 (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))) (.branch 58 (.branch 57 (.leaf (-12)) (.leaf (-11))) (.branch 59 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4843 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (2)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (4))) (.branch 7 (.leaf (1)) (.leaf (2))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (3))) (.branch 11 (.leaf (1)) (.leaf (6)))) (.branch 14 (.branch 13 (.leaf (4)) (.leaf (0))) (.branch 15 (.leaf (2)) (.branch 16 (.leaf (1)) (.leaf (3))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (4)) (.leaf (2)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (3))) (.branch 24 (.leaf (1)) (.leaf (2))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (4))) (.branch 28 (.leaf (1)) (.leaf (7)))) (.branch 31 (.branch 30 (.leaf (3)) (.leaf (0))) (.branch 32 (.leaf (2)) (.branch 33 (.leaf (1)) (.leaf (4)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (2)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (4))) (.branch 41 (.leaf (1)) (.leaf (2))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (3))) (.branch 45 (.leaf (1)) (.leaf (8)))) (.branch 48 (.branch 47 (.leaf (4)) (.leaf (0))) (.branch 49 (.leaf (2)) (.branch 50 (.leaf (1)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (4)) (.leaf (2)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (3))) (.branch 58 (.leaf (1)) (.leaf (2))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (4))) (.branch 62 (.leaf (1)) (.leaf (5)))) (.branch 65 (.branch 64 (.leaf (3)) (.leaf (0))) (.branch 66 (.leaf (2)) (.branch 67 (.leaf (1)) (.leaf (4)))))))))
  code := certificateP9_4843
  counts := ![(.branch 31 (.branch 14 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 26 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 43 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 60 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 33 (.branch 16 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 28 (.leaf (6)) (.leaf (7))))) (.branch 50 (.branch 41 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 45 (.leaf (10)) (.leaf (11)))) (.branch 58 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 62 (.leaf (14)) (.branch 67 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 15 (.branch 4 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 21 (.leaf (3)) (.branch 25 (.leaf (4)) (.leaf (5))))) (.branch 49 (.branch 38 (.leaf (6)) (.branch 42 (.leaf (7)) (.leaf (8)))) (.branch 59 (.branch 55 (.leaf (9)) (.leaf (10))) (.branch 66 (.leaf (11)) (.leaf (12)))))),
  (.branch 30 (.branch 10 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 17 (.leaf (2)) (.branch 23 (.leaf (3)) (.leaf (4))))) (.branch 51 (.branch 37 (.leaf (5)) (.branch 44 (.leaf (6)) (.leaf (7)))) (.branch 57 (.leaf (8)) (.branch 64 (.leaf (9)) (.leaf (10)))))),
  (.branch 34 (.branch 13 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.branch 27 (.leaf (3)) (.leaf (4))))) (.branch 54 (.branch 40 (.leaf (5)) (.branch 47 (.leaf (6)) (.leaf (7)))) (.branch 61 (.leaf (8)) (.branch 68 (.leaf (9)) (.leaf (10)))))),
  (.branch 63 (.leaf (0)) (.leaf (1))),
  (.branch 12 (.leaf (0)) (.leaf (1))),
  (.branch 29 (.leaf (0)) (.leaf (1))),
  (.branch 46 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 9 (.leaf (-14)) (.leaf (-15)))),
  (.branch 19 (.branch 2 (.leaf (0)) (.leaf (-7))) (.branch 36 (.leaf (-8)) (.branch 53 (.leaf (-9)) (.leaf (-10))))),
  (.branch 25 (.branch 4 (.leaf (0)) (.branch 8 (.leaf (-2)) (.leaf (-4)))) (.branch 42 (.leaf (-5)) (.branch 59 (.leaf (-6)) (.leaf (-7))))),
  (.branch 3 (.leaf (0)) (.branch 23 (.leaf (-19)) (.leaf (-21)))),
  (.branch 6 (.leaf (0)) (.leaf (-4))),
  (.branch 63 (.leaf (0)) (.leaf (-5))),
  (.branch 12 (.leaf (0)) (.leaf (-56))),
  (.branch 29 (.leaf (0)) (.leaf (-39))),
  (.branch 46 (.leaf (0)) (.leaf (-22)))]
  high := ![(.branch 66 (.branch 61 (.leaf (-15)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 54 (.leaf (-10)) (.branch 63 (.leaf (-9)) (.leaf (-7)))),
  (.branch 60 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))),
  (.branch 65 (.branch 58 (.leaf (-21)) (.leaf (-20))) (.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.branch 48 (.branch 41 (.leaf (-4)) (.leaf (-3))) (.branch 55 (.leaf (-2)) (.branch 62 (.leaf (-1)) (.leaf (0))))),
  (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))),
  (.branch 40 (.branch 26 (.branch 19 (.branch 15 (.branch 13 (.leaf (-56)) (.branch 14 (.leaf (-55)) (.leaf (-54)))) (.branch 17 (.branch 16 (.leaf (-53)) (.leaf (-52))) (.branch 18 (.leaf (-51)) (.leaf (-50))))) (.branch 22 (.branch 20 (.leaf (-49)) (.branch 21 (.leaf (-48)) (.leaf (-47)))) (.branch 24 (.branch 23 (.leaf (-46)) (.leaf (-45))) (.branch 25 (.leaf (-44)) (.leaf (-43)))))) (.branch 33 (.branch 29 (.branch 27 (.leaf (-42)) (.branch 28 (.leaf (-41)) (.leaf (-40)))) (.branch 31 (.branch 30 (.leaf (-39)) (.leaf (-38))) (.branch 32 (.leaf (-37)) (.leaf (-36))))) (.branch 36 (.branch 34 (.leaf (-35)) (.branch 35 (.leaf (-34)) (.leaf (-33)))) (.branch 38 (.branch 37 (.leaf (-32)) (.leaf (-31))) (.branch 39 (.leaf (-30)) (.leaf (-29))))))) (.branch 54 (.branch 47 (.branch 43 (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26)))) (.branch 45 (.branch 44 (.leaf (-25)) (.leaf (-24))) (.branch 46 (.leaf (-23)) (.leaf (-22))))) (.branch 50 (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19)))) (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))))) (.branch 61 (.branch 57 (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))) (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 48 (.branch 38 (.branch 33 (.branch 31 (.branch 30 (.leaf (-39)) (.leaf (-38))) (.branch 32 (.leaf (-37)) (.leaf (-36)))) (.branch 35 (.branch 34 (.leaf (-35)) (.leaf (-34))) (.branch 36 (.leaf (-33)) (.branch 37 (.leaf (-32)) (.leaf (-31)))))) (.branch 43 (.branch 40 (.branch 39 (.leaf (-30)) (.leaf (-29))) (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26))))) (.branch 45 (.branch 44 (.leaf (-25)) (.leaf (-24))) (.branch 46 (.leaf (-23)) (.branch 47 (.leaf (-22)) (.leaf (-21))))))) (.branch 58 (.branch 53 (.branch 50 (.branch 49 (.leaf (-20)) (.leaf (-19))) (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16))))) (.branch 55 (.branch 54 (.leaf (-15)) (.leaf (-14))) (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))))) (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 57 (.branch 51 (.branch 48 (.branch 47 (.leaf (-22)) (.leaf (-21))) (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18))))) (.branch 54 (.branch 52 (.leaf (-17)) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))]
def witnessP9_287_4844 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (2)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (4))) (.branch 7 (.leaf (1)) (.leaf (3))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (2))) (.branch 11 (.leaf (6)) (.leaf (5)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (2)) (.leaf (4))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (2)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (5))) (.branch 24 (.leaf (1)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (2))) (.branch 28 (.leaf (7)) (.leaf (4)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (3)) (.branch 33 (.leaf (2)) (.leaf (5)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (2)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (4))) (.branch 41 (.leaf (1)) (.leaf (3))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (2))) (.branch 45 (.leaf (6)) (.leaf (5)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (2)) (.leaf (4))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (2)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (5))) (.branch 58 (.leaf (1)) (.leaf (3))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (2))) (.branch 62 (.leaf (8)) (.leaf (4)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (3)) (.branch 67 (.leaf (2)) (.leaf (5)))))))))
  code := certificateP9_4844
  counts := ![(.branch 31 (.branch 14 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 26 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 43 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 60 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 33 (.branch 16 (.branch 4 (.leaf (0)) (.branch 10 (.leaf (1)) (.leaf (2)))) (.branch 21 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 50 (.branch 38 (.leaf (6)) (.branch 44 (.leaf (7)) (.leaf (8)))) (.branch 61 (.branch 55 (.leaf (9)) (.leaf (10))) (.branch 67 (.leaf (11)) (.leaf (12)))))),
  (.branch 32 (.branch 15 (.branch 3 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 25 (.leaf (4)) (.leaf (5))))) (.branch 49 (.branch 37 (.leaf (6)) (.branch 42 (.leaf (7)) (.leaf (8)))) (.branch 59 (.branch 54 (.leaf (9)) (.leaf (10))) (.branch 66 (.leaf (11)) (.leaf (12)))))),
  (.branch 29 (.branch 6 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 40 (.leaf (3)) (.leaf (4))) (.branch 63 (.leaf (5)) (.leaf (6))))),
  (.branch 34 (.branch 12 (.leaf (0)) (.branch 23 (.leaf (1)) (.leaf (2)))) (.branch 57 (.branch 46 (.leaf (3)) (.leaf (4))) (.branch 68 (.leaf (5)) (.leaf (6))))),
  (.branch 11 (.leaf (0)) (.branch 45 (.leaf (1)) (.leaf (2)))),
  (.branch 28 (.leaf (0)) (.leaf (1))),
  (.branch 62 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 9 (.leaf (-14)) (.leaf (-15)))),
  (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-11)) (.leaf (-13)))),
  (.branch 4 (.leaf (0)) (.leaf (-5))),
  (.branch 25 (.branch 3 (.leaf (0)) (.branch 8 (.leaf (-3)) (.leaf (-4)))) (.branch 42 (.leaf (-5)) (.branch 59 (.leaf (-6)) (.leaf (-7))))),
  (.branch 6 (.leaf (0)) (.branch 17 (.leaf (-16)) (.leaf (-17)))),
  (.leaf (0)),
  (.branch 11 (.leaf (0)) (.leaf (-23))),
  (.branch 28 (.leaf (0)) (.leaf (-40))),
  (.branch 62 (.leaf (0)) (.leaf (-6)))]
  high := ![(.branch 66 (.branch 61 (.leaf (-15)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 65 (.branch 59 (.leaf (-13)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.branch 56 (.leaf (-5)) (.branch 62 (.leaf (-4)) (.leaf (-3)))),
  (.branch 60 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))),
  (.branch 65 (.branch 52 (.leaf (-17)) (.branch 64 (.leaf (-15)) (.leaf (-12)))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.leaf (0)),
  (.branch 56 (.branch 50 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))) (.branch 53 (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16)))) (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 48 (.branch 38 (.branch 33 (.branch 30 (.branch 29 (.leaf (-40)) (.leaf (-39))) (.branch 31 (.leaf (-38)) (.branch 32 (.leaf (-37)) (.leaf (-36))))) (.branch 35 (.branch 34 (.leaf (-35)) (.leaf (-34))) (.branch 36 (.leaf (-33)) (.branch 37 (.leaf (-32)) (.leaf (-31)))))) (.branch 43 (.branch 40 (.branch 39 (.leaf (-30)) (.leaf (-29))) (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26))))) (.branch 45 (.branch 44 (.leaf (-25)) (.leaf (-24))) (.branch 46 (.leaf (-23)) (.branch 47 (.leaf (-22)) (.leaf (-21))))))) (.branch 58 (.branch 53 (.branch 50 (.branch 49 (.leaf (-20)) (.leaf (-19))) (.branch 51 (.leaf (-18)) (.branch 52 (.leaf (-17)) (.leaf (-16))))) (.branch 55 (.branch 54 (.leaf (-15)) (.leaf (-14))) (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))))) (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))]
def witnessP9_287_4845 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (2)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (6))) (.branch 7 (.leaf (4)) (.leaf (7))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (1)) (.leaf (0))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (5))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (8)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (4)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (6))) (.branch 24 (.leaf (2)) (.leaf (7))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (1)) (.leaf (0))) (.branch 28 (.leaf (5)) (.leaf (3)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (2))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (8)) (.leaf (4)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (2)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (6))) (.branch 41 (.leaf (5)) (.leaf (7))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (1)) (.leaf (0))) (.branch 45 (.leaf (2)) (.leaf (3)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (4))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (8)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (5)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (6))) (.branch 58 (.leaf (2)) (.leaf (7))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (1)) (.leaf (0))) (.branch 62 (.leaf (4)) (.leaf (3)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (2))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (8)) (.leaf (5)))))))))
  code := certificateP9_4845
  counts := ![(.branch 30 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 47 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 64 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 15 (.branch 2 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 49 (.branch 36 (.leaf (6)) (.branch 43 (.leaf (7)) (.leaf (8)))) (.branch 60 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 66 (.leaf (11)) (.leaf (12)))))),
  (.branch 31 (.branch 11 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 17 (.leaf (2)) (.branch 24 (.leaf (3)) (.leaf (4))))) (.branch 51 (.branch 38 (.leaf (5)) (.branch 45 (.leaf (6)) (.leaf (7)))) (.branch 58 (.leaf (8)) (.branch 65 (.leaf (9)) (.leaf (10)))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 7 (.leaf (0)) (.branch 21 (.leaf (1)) (.leaf (2)))) (.branch 48 (.leaf (3)) (.branch 62 (.leaf (4)) (.leaf (5))))),
  (.branch 41 (.branch 14 (.leaf (0)) (.branch 28 (.leaf (1)) (.leaf (2)))) (.branch 55 (.leaf (3)) (.branch 68 (.leaf (4)) (.leaf (5))))),
  (.branch 23 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 40 (.leaf (2)) (.branch 57 (.leaf (3)) (.leaf (4))))),
  (.branch 25 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 42 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 33 (.branch 16 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 67 (.leaf (3)) (.leaf (4)))))]
  low := ![(.branch 13 (.branch 1 (.leaf (0)) (.branch 5 (.leaf (-10)) (.leaf (-11)))) (.branch 47 (.branch 30 (.leaf (-13)) (.leaf (-14))) (.branch 64 (.leaf (-15)) (.leaf (-16))))),
  (.branch 19 (.branch 2 (.leaf (0)) (.leaf (-4))) (.branch 36 (.leaf (-5)) (.branch 53 (.leaf (-6)) (.leaf (-7))))),
  (.branch 4 (.leaf (0)) (.branch 17 (.leaf (-14)) (.leaf (-17)))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 7 (.leaf (0)) (.branch 34 (.leaf (-33)) (.leaf (-34)))),
  (.leaf (0)),
  (.branch 6 (.leaf (0)) (.leaf (-11))),
  (.branch 8 (.leaf (0)) (.leaf (-9))),
  (.branch 16 (.leaf (0)) (.leaf (-1)))]
  high := ![(.branch 66 (.branch 65 (.leaf (-16)) (.leaf (-13))) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.branch 54 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))),
  (.branch 59 (.branch 52 (.leaf (-17)) (.leaf (-16))) (.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.branch 64 (.branch 49 (.branch 35 (.leaf (-34)) (.leaf (-32))) (.branch 63 (.leaf (-30)) (.leaf (-25)))) (.branch 66 (.branch 65 (.leaf (-20)) (.leaf (-15))) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.leaf (0)),
  (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.leaf (-1))]
def witnessP9_287_4846 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (2)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (6))) (.branch 7 (.leaf (4)) (.leaf (8))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (1)) (.leaf (0))) (.branch 11 (.leaf (5)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (3)) (.leaf (0))) (.branch 15 (.leaf (7)) (.branch 16 (.leaf (1)) (.leaf (4))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (2)) (.leaf (6))) (.branch 20 (.leaf (0)) (.leaf (3)))) (.branch 23 (.branch 22 (.leaf (5)) (.leaf (1))) (.branch 24 (.leaf (8)) (.leaf (0))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (2)) (.leaf (4))) (.branch 28 (.leaf (6)) (.leaf (0)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (3))) (.branch 32 (.leaf (2)) (.branch 33 (.leaf (7)) (.leaf (5)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (4)) (.leaf (2)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (6))) (.branch 41 (.leaf (3)) (.leaf (8))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (1)) (.leaf (0))) (.branch 45 (.leaf (5)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (4)) (.leaf (0))) (.branch 49 (.leaf (7)) (.branch 50 (.leaf (1)) (.leaf (3))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (2)) (.leaf (6))) (.branch 54 (.leaf (0)) (.leaf (4)))) (.branch 57 (.branch 56 (.leaf (5)) (.leaf (1))) (.branch 58 (.leaf (8)) (.leaf (0))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (2)) (.leaf (3))) (.branch 62 (.leaf (6)) (.leaf (0)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (4))) (.branch 66 (.leaf (2)) (.branch 67 (.leaf (7)) (.leaf (5)))))))))
  code := certificateP9_4846
  counts := ![(.branch 29 (.branch 10 (.branch 1 (.leaf (0)) (.branch 5 (.leaf (1)) (.leaf (2)))) (.branch 20 (.branch 14 (.leaf (3)) (.leaf (4))) (.branch 25 (.leaf (5)) (.leaf (6))))) (.branch 48 (.branch 39 (.branch 35 (.leaf (7)) (.leaf (8))) (.branch 44 (.leaf (9)) (.leaf (10)))) (.branch 59 (.branch 54 (.leaf (11)) (.leaf (12))) (.branch 63 (.leaf (13)) (.leaf (14)))))),
  (.branch 30 (.branch 9 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 16 (.leaf (2)) (.branch 23 (.leaf (3)) (.leaf (4))))) (.branch 50 (.branch 36 (.leaf (5)) (.branch 43 (.leaf (6)) (.leaf (7)))) (.branch 57 (.leaf (8)) (.branch 64 (.leaf (9)) (.leaf (10)))))),
  (.branch 32 (.branch 12 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 18 (.leaf (2)) (.branch 26 (.leaf (3)) (.leaf (4))))) (.branch 52 (.branch 38 (.leaf (5)) (.branch 46 (.leaf (6)) (.leaf (7)))) (.branch 60 (.leaf (8)) (.branch 66 (.leaf (9)) (.leaf (10)))))),
  (.branch 31 (.branch 13 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 41 (.leaf (4)) (.leaf (5))) (.branch 61 (.leaf (6)) (.leaf (7))))),
  (.branch 37 (.branch 17 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 27 (.leaf (2)) (.leaf (3)))) (.branch 55 (.branch 47 (.leaf (4)) (.leaf (5))) (.branch 65 (.leaf (6)) (.leaf (7))))),
  (.branch 34 (.branch 11 (.leaf (0)) (.branch 22 (.leaf (1)) (.leaf (2)))) (.branch 56 (.branch 45 (.leaf (3)) (.leaf (4))) (.branch 68 (.leaf (5)) (.leaf (6))))),
  (.branch 28 (.branch 6 (.leaf (0)) (.branch 19 (.leaf (1)) (.leaf (2)))) (.branch 53 (.branch 40 (.leaf (3)) (.leaf (4))) (.branch 62 (.leaf (5)) (.leaf (6))))),
  (.branch 33 (.branch 15 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.branch 67 (.leaf (3)) (.leaf (4))))),
  (.branch 24 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 42 (.leaf (2)) (.branch 58 (.leaf (3)) (.leaf (4)))))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-4))) (.branch 14 (.leaf (-5)) (.branch 48 (.leaf (-6)) (.leaf (-7))))),
  (.branch 2 (.leaf (0)) (.leaf (-24))),
  (.branch 4 (.leaf (0)) (.branch 38 (.leaf (-3)) (.leaf (-4)))),
  (.branch 3 (.leaf (0)) (.branch 21 (.leaf (-41)) (.leaf (-51)))),
  (.branch 7 (.leaf (0)) (.branch 55 (.leaf (-17)) (.leaf (-24)))),
  (.branch 11 (.leaf (0)) (.branch 22 (.leaf (-1)) (.leaf (-2)))),
  (.branch 28 (.branch 6 (.leaf (0)) (.leaf (-6))) (.branch 62 (.leaf (-8)) (.leaf (-10)))),
  (.branch 15 (.leaf (0)) (.leaf (-2))),
  (.branch 8 (.leaf (0)) (.branch 24 (.leaf (-9)) (.leaf (-10))))]
  high := ![(.branch 65 (.branch 64 (.leaf (-7)) (.leaf (-6))) (.branch 66 (.leaf (-5)) (.branch 67 (.leaf (-4)) (.leaf (-3))))),
  (.branch 58 (.branch 44 (.branch 37 (.leaf (-24)) (.leaf (-23))) (.branch 51 (.leaf (-22)) (.leaf (-21)))) (.branch 66 (.branch 65 (.leaf (-20)) (.leaf (-15))) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.branch 67 (.leaf (-4)) (.leaf (-3))),
  (.branch 62 (.branch 32 (.branch 22 (.leaf (-51)) (.leaf (-50))) (.branch 42 (.leaf (-49)) (.branch 52 (.leaf (-48)) (.leaf (-47))))) (.branch 65 (.branch 63 (.leaf (-41)) (.branch 64 (.leaf (-35)) (.leaf (-29)))) (.branch 66 (.leaf (-23)) (.branch 67 (.leaf (-17)) (.leaf (-11)))))),
  (.branch 66 (.branch 56 (.leaf (-24)) (.leaf (-23))) (.branch 67 (.leaf (-17)) (.leaf (-11)))),
  (.branch 57 (.leaf (-2)) (.leaf (0))),
  (.branch 65 (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8)))) (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 50 (.leaf (-2)) (.leaf (-1))),
  (.branch 63 (.branch 60 (.branch 59 (.leaf (-10)) (.leaf (-9))) (.branch 61 (.leaf (-8)) (.branch 62 (.leaf (-7)) (.leaf (-6))))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))]
def witnessP9_287_4847 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (2)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (8))) (.branch 7 (.leaf (5)) (.leaf (4))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (1)) (.leaf (0))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (6))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (4)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (5)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (7))) (.branch 24 (.leaf (2)) (.leaf (4))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (1)) (.leaf (0))) (.branch 28 (.leaf (6)) (.leaf (3)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (2))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (4)) (.leaf (5)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (2)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (8))) (.branch 41 (.leaf (6)) (.leaf (4))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (1)) (.leaf (0))) (.branch 45 (.leaf (2)) (.leaf (3)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (5))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (4)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (6)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (7))) (.branch 58 (.leaf (2)) (.leaf (4))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (1)) (.leaf (0))) (.branch 62 (.leaf (5)) (.leaf (3)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (2))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (4)) (.leaf (6)))))))))
  code := certificateP9_4847
  counts := ![(.branch 30 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 47 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 64 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 15 (.branch 2 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 49 (.branch 36 (.leaf (6)) (.branch 43 (.leaf (7)) (.leaf (8)))) (.branch 60 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 66 (.leaf (11)) (.leaf (12)))))),
  (.branch 31 (.branch 11 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 17 (.leaf (2)) (.branch 24 (.leaf (3)) (.leaf (4))))) (.branch 51 (.branch 38 (.leaf (5)) (.branch 45 (.leaf (6)) (.leaf (7)))) (.branch 58 (.leaf (8)) (.branch 65 (.leaf (9)) (.leaf (10)))))),
  (.branch 29 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 46 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 63 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 16 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 50 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 59 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 7 (.leaf (0)) (.branch 21 (.leaf (1)) (.leaf (2)))) (.branch 48 (.leaf (3)) (.branch 62 (.leaf (4)) (.leaf (5))))),
  (.branch 41 (.branch 14 (.leaf (0)) (.branch 28 (.leaf (1)) (.leaf (2)))) (.branch 55 (.leaf (3)) (.branch 68 (.leaf (4)) (.leaf (5))))),
  (.branch 23 (.leaf (0)) (.branch 57 (.leaf (1)) (.leaf (2)))),
  (.branch 6 (.leaf (0)) (.branch 40 (.leaf (1)) (.leaf (2))))]
  low := ![(.branch 13 (.branch 1 (.leaf (0)) (.branch 5 (.leaf (-10)) (.leaf (-11)))) (.branch 47 (.branch 30 (.leaf (-13)) (.leaf (-14))) (.branch 64 (.leaf (-15)) (.leaf (-16))))),
  (.branch 19 (.branch 2 (.leaf (0)) (.leaf (-4))) (.branch 36 (.leaf (-5)) (.branch 53 (.leaf (-6)) (.leaf (-7))))),
  (.branch 4 (.leaf (0)) (.branch 17 (.leaf (-14)) (.leaf (-17)))),
  (.branch 3 (.leaf (0)) (.leaf (-11))),
  (.branch 8 (.leaf (0)) (.branch 16 (.leaf (-1)) (.leaf (-2)))),
  (.branch 7 (.leaf (0)) (.branch 34 (.leaf (-33)) (.leaf (-34)))),
  (.leaf (0)),
  (.branch 23 (.leaf (0)) (.leaf (-11))),
  (.branch 6 (.leaf (0)) (.leaf (-28)))]
  high := ![(.branch 66 (.branch 65 (.leaf (-16)) (.leaf (-13))) (.branch 67 (.leaf (-10)) (.leaf (-7)))),
  (.branch 54 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))),
  (.branch 59 (.branch 52 (.leaf (-17)) (.leaf (-16))) (.branch 66 (.leaf (-15)) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.branch 65 (.branch 55 (.leaf (-11)) (.branch 64 (.leaf (-10)) (.leaf (-8)))) (.branch 66 (.leaf (-6)) (.branch 67 (.leaf (-4)) (.leaf (-2))))),
  (.leaf (-2)),
  (.branch 64 (.branch 49 (.branch 35 (.leaf (-34)) (.leaf (-32))) (.branch 63 (.leaf (-30)) (.leaf (-25)))) (.branch 66 (.branch 65 (.leaf (-20)) (.leaf (-15))) (.branch 67 (.leaf (-10)) (.leaf (-5))))),
  (.leaf (0)),
  (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 54 (.branch 47 (.branch 43 (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26)))) (.branch 45 (.branch 44 (.leaf (-25)) (.leaf (-24))) (.branch 46 (.leaf (-23)) (.leaf (-22))))) (.branch 50 (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19)))) (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))))) (.branch 61 (.branch 57 (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))) (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))]
def witnessP9_287_4848 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (4)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (2))) (.branch 7 (.leaf (1)) (.leaf (3))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (5))) (.branch 11 (.leaf (2)) (.leaf (1)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (3))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (6)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (4)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (2))) (.branch 24 (.leaf (1)) (.leaf (3))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (5))) (.branch 28 (.leaf (2)) (.leaf (1)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (3))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (7)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (4)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (2))) (.branch 41 (.leaf (1)) (.leaf (3))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (5))) (.branch 45 (.leaf (2)) (.leaf (1)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (3))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (6)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (4)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (2))) (.branch 58 (.leaf (1)) (.leaf (3))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (5))) (.branch 62 (.leaf (2)) (.leaf (1)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (3))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (8)) (.leaf (2)))))))))
  code := certificateP9_4848
  counts := ![(.branch 30 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 26 (.leaf (6)) (.leaf (7))))) (.branch 47 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 43 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 60 (.leaf (14)) (.branch 64 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 15 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 12 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 29 (.leaf (6)) (.leaf (7))))) (.branch 49 (.branch 41 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 46 (.leaf (10)) (.leaf (11)))) (.branch 58 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 63 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 17 (.branch 6 (.leaf (0)) (.branch 11 (.leaf (1)) (.leaf (2)))) (.branch 23 (.leaf (3)) (.branch 28 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 40 (.leaf (6)) (.branch 45 (.leaf (7)) (.leaf (8)))) (.branch 62 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 31 (.branch 14 (.branch 3 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 25 (.leaf (4)) (.leaf (5))))) (.branch 48 (.branch 37 (.leaf (6)) (.branch 42 (.leaf (7)) (.leaf (8)))) (.branch 59 (.branch 54 (.leaf (9)) (.leaf (10))) (.branch 65 (.leaf (11)) (.leaf (12)))))),
  (.branch 21 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 38 (.leaf (2)) (.branch 55 (.leaf (3)) (.leaf (4))))),
  (.branch 27 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 44 (.leaf (2)) (.branch 61 (.leaf (3)) (.leaf (4))))),
  (.branch 16 (.leaf (0)) (.branch 50 (.leaf (1)) (.leaf (2)))),
  (.branch 33 (.leaf (0)) (.leaf (1))),
  (.branch 67 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 9 (.leaf (-14)) (.branch 13 (.leaf (-15)) (.leaf (-16))))),
  (.branch 32 (.branch 15 (.branch 2 (.leaf (0)) (.leaf (-5))) (.branch 19 (.leaf (-6)) (.leaf (-7)))) (.branch 49 (.branch 36 (.leaf (-8)) (.leaf (-9))) (.branch 53 (.leaf (-10)) (.branch 66 (.leaf (-11)) (.leaf (-12)))))),
  (.branch 11 (.leaf (0)) (.leaf (-1))),
  (.branch 3 (.leaf (0)) (.branch 8 (.leaf (-8)) (.leaf (-10)))),
  (.branch 4 (.leaf (0)) (.leaf (-13))),
  (.branch 10 (.leaf (0)) (.leaf (-7))),
  (.branch 16 (.leaf (0)) (.leaf (-18))),
  (.branch 33 (.leaf (0)) (.leaf (-35))),
  (.branch 67 (.leaf (0)) (.leaf (-1)))]
  high := ![(.branch 66 (.branch 65 (.leaf (-16)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 67 (.leaf (-12)) (.leaf (-10))),
  (.branch 63 (.leaf (-1)) (.leaf (0))),
  (.branch 66 (.branch 60 (.leaf (-10)) (.leaf (-9))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))),
  (.branch 59 (.branch 54 (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 56 (.branch 55 (.leaf (-14)) (.leaf (-13))) (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 50 (.branch 41 (.branch 37 (.branch 35 (.branch 34 (.leaf (-35)) (.leaf (-34))) (.branch 36 (.leaf (-33)) (.leaf (-32)))) (.branch 39 (.branch 38 (.leaf (-31)) (.leaf (-30))) (.branch 40 (.leaf (-29)) (.leaf (-28))))) (.branch 45 (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24)))) (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))))) (.branch 59 (.branch 54 (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 56 (.branch 55 (.leaf (-14)) (.leaf (-13))) (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.leaf (-1))]
def witnessP9_287_4849 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (4)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (2))) (.branch 7 (.leaf (1)) (.leaf (5))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (0)) (.leaf (3))) (.branch 11 (.leaf (1)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (0)) (.leaf (4))) (.branch 15 (.leaf (1)) (.branch 16 (.leaf (6)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (4)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (2))) (.branch 24 (.leaf (1)) (.leaf (5))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (0)) (.leaf (3))) (.branch 28 (.leaf (1)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (0)) (.leaf (4))) (.branch 32 (.leaf (1)) (.branch 33 (.leaf (7)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (4)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (2))) (.branch 41 (.leaf (1)) (.leaf (5))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (0)) (.leaf (3))) (.branch 45 (.leaf (1)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (0)) (.leaf (4))) (.branch 49 (.leaf (1)) (.branch 50 (.leaf (6)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (4)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (2))) (.branch 58 (.leaf (1)) (.leaf (5))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (0)) (.leaf (3))) (.branch 62 (.leaf (1)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (0)) (.leaf (4))) (.branch 66 (.leaf (1)) (.branch 67 (.leaf (8)) (.leaf (2)))))))))
  code := certificateP9_4849
  counts := ![(.branch 30 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 26 (.leaf (6)) (.leaf (7))))) (.branch 47 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 43 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 60 (.leaf (14)) (.branch 64 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 15 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 28 (.leaf (6)) (.leaf (7))))) (.branch 49 (.branch 41 (.branch 36 (.leaf (8)) (.leaf (9))) (.branch 45 (.leaf (10)) (.leaf (11)))) (.branch 58 (.branch 53 (.leaf (12)) (.leaf (13))) (.branch 62 (.leaf (14)) (.branch 66 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 17 (.branch 6 (.leaf (0)) (.branch 12 (.leaf (1)) (.leaf (2)))) (.branch 23 (.leaf (3)) (.branch 29 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 40 (.leaf (6)) (.branch 46 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 27 (.branch 10 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (2)) (.leaf (3)))) (.branch 44 (.branch 37 (.leaf (4)) (.leaf (5))) (.branch 54 (.leaf (6)) (.branch 61 (.leaf (7)) (.leaf (8)))))),
  (.branch 31 (.branch 14 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (3)))) (.branch 48 (.branch 38 (.leaf (4)) (.leaf (5))) (.branch 55 (.leaf (6)) (.branch 65 (.leaf (7)) (.leaf (8)))))),
  (.branch 25 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 42 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 16 (.leaf (0)) (.branch 50 (.leaf (1)) (.leaf (2)))),
  (.branch 33 (.leaf (0)) (.leaf (1))),
  (.branch 67 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 5 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 9 (.leaf (-14)) (.branch 13 (.leaf (-15)) (.leaf (-16))))),
  (.branch 2 (.leaf (0)) (.leaf (-9))),
  (.leaf (0)),
  (.branch 27 (.branch 3 (.leaf (0)) (.branch 10 (.leaf (-6)) (.leaf (-8)))) (.branch 44 (.leaf (-9)) (.branch 61 (.leaf (-10)) (.leaf (-11))))),
  (.branch 21 (.branch 4 (.leaf (0)) (.leaf (-5))) (.branch 38 (.leaf (-6)) (.branch 55 (.leaf (-7)) (.leaf (-8))))),
  (.branch 8 (.leaf (0)) (.leaf (-9))),
  (.branch 16 (.leaf (0)) (.leaf (-18))),
  (.branch 33 (.leaf (0)) (.leaf (-35))),
  (.branch 67 (.leaf (0)) (.leaf (-1)))]
  high := ![(.branch 66 (.branch 65 (.leaf (-16)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 54 (.leaf (-9)) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.leaf (0)),
  (.branch 64 (.branch 62 (.leaf (-11)) (.branch 63 (.leaf (-10)) (.leaf (-9)))) (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5))))),
  (.branch 66 (.branch 56 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5)))),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 59 (.branch 54 (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 56 (.branch 55 (.leaf (-14)) (.leaf (-13))) (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 50 (.branch 41 (.branch 37 (.branch 35 (.branch 34 (.leaf (-35)) (.leaf (-34))) (.branch 36 (.leaf (-33)) (.leaf (-32)))) (.branch 39 (.branch 38 (.leaf (-31)) (.leaf (-30))) (.branch 40 (.leaf (-29)) (.leaf (-28))))) (.branch 45 (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24)))) (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.branch 49 (.leaf (-20)) (.leaf (-19))))))) (.branch 59 (.branch 54 (.branch 52 (.branch 51 (.leaf (-18)) (.leaf (-17))) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 56 (.branch 55 (.leaf (-14)) (.leaf (-13))) (.branch 57 (.leaf (-12)) (.branch 58 (.leaf (-11)) (.leaf (-10)))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.leaf (-1))]
def witnessP9_287_4850 : CycleWitness 9 where
  length := 68
  word := (.branch 34 (.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (3)) (.leaf (4)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (2))) (.branch 7 (.leaf (1)) (.leaf (5))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (3)) (.leaf (0))) (.branch 11 (.leaf (4)) (.leaf (2)))) (.branch 14 (.branch 13 (.leaf (1)) (.leaf (0))) (.branch 15 (.leaf (3)) (.branch 16 (.leaf (4)) (.leaf (2))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 20 (.leaf (3)) (.leaf (4)))) (.branch 23 (.branch 22 (.leaf (0)) (.leaf (2))) (.branch 24 (.leaf (1)) (.leaf (8))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (3)) (.leaf (0))) (.branch 28 (.leaf (4)) (.leaf (2)))) (.branch 31 (.branch 30 (.leaf (1)) (.leaf (0))) (.branch 32 (.leaf (3)) (.branch 33 (.leaf (4)) (.leaf (2)))))))) (.branch 51 (.branch 42 (.branch 38 (.branch 36 (.branch 35 (.leaf (0)) (.leaf (1))) (.branch 37 (.leaf (3)) (.leaf (4)))) (.branch 40 (.branch 39 (.leaf (0)) (.leaf (2))) (.branch 41 (.leaf (1)) (.leaf (6))))) (.branch 46 (.branch 44 (.branch 43 (.leaf (3)) (.leaf (0))) (.branch 45 (.leaf (4)) (.leaf (2)))) (.branch 48 (.branch 47 (.leaf (1)) (.leaf (0))) (.branch 49 (.leaf (3)) (.branch 50 (.leaf (4)) (.leaf (2))))))) (.branch 59 (.branch 55 (.branch 53 (.branch 52 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (3)) (.leaf (4)))) (.branch 57 (.branch 56 (.leaf (0)) (.leaf (2))) (.branch 58 (.leaf (1)) (.leaf (7))))) (.branch 63 (.branch 61 (.branch 60 (.leaf (3)) (.leaf (0))) (.branch 62 (.leaf (4)) (.leaf (2)))) (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (3)) (.branch 67 (.leaf (4)) (.leaf (2)))))))))
  code := certificateP9_4850
  counts := ![(.branch 31 (.branch 14 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.leaf (7))))) (.branch 48 (.branch 39 (.branch 35 (.leaf (8)) (.leaf (9))) (.branch 44 (.leaf (10)) (.leaf (11)))) (.branch 56 (.branch 52 (.leaf (12)) (.leaf (13))) (.branch 61 (.leaf (14)) (.branch 65 (.leaf (15)) (.leaf (16))))))),
  (.branch 30 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 19 (.leaf (3)) (.branch 24 (.leaf (4)) (.leaf (5))))) (.branch 47 (.branch 36 (.leaf (6)) (.branch 41 (.leaf (7)) (.leaf (8)))) (.branch 58 (.branch 53 (.leaf (9)) (.leaf (10))) (.branch 64 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 17 (.branch 6 (.leaf (0)) (.branch 12 (.leaf (1)) (.leaf (2)))) (.branch 23 (.leaf (3)) (.branch 29 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 40 (.leaf (6)) (.branch 46 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 32 (.branch 15 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 49 (.branch 37 (.leaf (6)) (.branch 43 (.leaf (7)) (.leaf (8)))) (.branch 60 (.branch 54 (.leaf (9)) (.leaf (10))) (.branch 66 (.leaf (11)) (.leaf (12)))))),
  (.branch 33 (.branch 16 (.branch 4 (.leaf (0)) (.branch 11 (.leaf (1)) (.leaf (2)))) (.branch 21 (.leaf (3)) (.branch 28 (.leaf (4)) (.leaf (5))))) (.branch 50 (.branch 38 (.leaf (6)) (.branch 45 (.leaf (7)) (.leaf (8)))) (.branch 62 (.branch 55 (.leaf (9)) (.leaf (10))) (.branch 67 (.leaf (11)) (.leaf (12)))))),
  (.branch 8 (.leaf (0)) (.leaf (1))),
  (.branch 42 (.leaf (0)) (.leaf (1))),
  (.branch 59 (.leaf (0)) (.leaf (1))),
  (.branch 25 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 1 (.leaf (0)) (.branch 5 (.leaf (-13)) (.leaf (-14)))),
  (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-11)) (.leaf (-13)))),
  (.leaf (0)),
  (.branch 3 (.leaf (0)) (.leaf (-8))),
  (.branch 21 (.branch 4 (.leaf (0)) (.leaf (-2))) (.branch 38 (.leaf (-3)) (.branch 55 (.leaf (-4)) (.leaf (-5))))),
  (.branch 8 (.leaf (0)) (.leaf (-60))),
  (.branch 42 (.leaf (0)) (.leaf (-26))),
  (.branch 59 (.leaf (0)) (.leaf (-9))),
  (.branch 25 (.leaf (0)) (.leaf (-43)))]
  high := ![(.branch 66 (.branch 57 (.leaf (-14)) (.leaf (-12))) (.branch 67 (.leaf (-8)) (.leaf (-4)))),
  (.branch 65 (.branch 59 (.leaf (-13)) (.leaf (-12))) (.branch 66 (.leaf (-9)) (.branch 67 (.leaf (-6)) (.leaf (-3))))),
  (.leaf (0)),
  (.branch 61 (.branch 55 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-3)))),
  (.leaf (-5)),
  (.branch 38 (.branch 23 (.branch 15 (.branch 11 (.branch 9 (.leaf (-60)) (.branch 10 (.leaf (-59)) (.leaf (-58)))) (.branch 13 (.branch 12 (.leaf (-57)) (.leaf (-56))) (.branch 14 (.leaf (-55)) (.leaf (-54))))) (.branch 19 (.branch 17 (.branch 16 (.leaf (-53)) (.leaf (-52))) (.branch 18 (.leaf (-51)) (.leaf (-50)))) (.branch 21 (.branch 20 (.leaf (-49)) (.leaf (-48))) (.branch 22 (.leaf (-47)) (.leaf (-46)))))) (.branch 30 (.branch 26 (.branch 24 (.leaf (-45)) (.branch 25 (.leaf (-44)) (.leaf (-43)))) (.branch 28 (.branch 27 (.leaf (-42)) (.leaf (-41))) (.branch 29 (.leaf (-40)) (.leaf (-39))))) (.branch 34 (.branch 32 (.branch 31 (.leaf (-38)) (.leaf (-37))) (.branch 33 (.leaf (-36)) (.leaf (-35)))) (.branch 36 (.branch 35 (.leaf (-34)) (.leaf (-33))) (.branch 37 (.leaf (-32)) (.leaf (-31))))))) (.branch 53 (.branch 45 (.branch 41 (.branch 39 (.leaf (-30)) (.branch 40 (.leaf (-29)) (.leaf (-28)))) (.branch 43 (.branch 42 (.leaf (-27)) (.leaf (-26))) (.branch 44 (.leaf (-25)) (.leaf (-24))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (-23)) (.leaf (-22))) (.branch 48 (.leaf (-21)) (.leaf (-20)))) (.branch 51 (.branch 50 (.leaf (-19)) (.leaf (-18))) (.branch 52 (.leaf (-17)) (.leaf (-16)))))) (.branch 60 (.branch 56 (.branch 54 (.leaf (-15)) (.branch 55 (.leaf (-14)) (.leaf (-13)))) (.branch 58 (.branch 57 (.leaf (-12)) (.leaf (-11))) (.branch 59 (.leaf (-10)) (.leaf (-9))))) (.branch 64 (.branch 62 (.branch 61 (.leaf (-8)) (.leaf (-7))) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 55 (.branch 48 (.branch 45 (.branch 43 (.leaf (-26)) (.branch 44 (.leaf (-25)) (.leaf (-24)))) (.branch 46 (.leaf (-23)) (.branch 47 (.leaf (-22)) (.leaf (-21))))) (.branch 51 (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18)))) (.branch 53 (.branch 52 (.leaf (-17)) (.leaf (-16))) (.branch 54 (.leaf (-15)) (.leaf (-14)))))) (.branch 61 (.branch 58 (.branch 56 (.leaf (-13)) (.branch 57 (.leaf (-12)) (.leaf (-11)))) (.branch 59 (.leaf (-10)) (.branch 60 (.leaf (-9)) (.leaf (-8))))) (.branch 64 (.branch 62 (.leaf (-7)) (.branch 63 (.leaf (-6)) (.leaf (-5)))) (.branch 66 (.branch 65 (.leaf (-4)) (.leaf (-3))) (.branch 67 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 63 (.branch 61 (.branch 60 (.leaf (-9)) (.leaf (-8))) (.branch 62 (.leaf (-7)) (.leaf (-6)))) (.branch 65 (.branch 64 (.leaf (-5)) (.leaf (-4))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 46 (.branch 35 (.branch 30 (.branch 27 (.branch 26 (.leaf (-43)) (.leaf (-42))) (.branch 28 (.leaf (-41)) (.branch 29 (.leaf (-40)) (.leaf (-39))))) (.branch 32 (.branch 31 (.leaf (-38)) (.leaf (-37))) (.branch 33 (.leaf (-36)) (.branch 34 (.leaf (-35)) (.leaf (-34)))))) (.branch 40 (.branch 37 (.branch 36 (.leaf (-33)) (.leaf (-32))) (.branch 38 (.leaf (-31)) (.branch 39 (.leaf (-30)) (.leaf (-29))))) (.branch 43 (.branch 41 (.leaf (-28)) (.branch 42 (.leaf (-27)) (.leaf (-26)))) (.branch 44 (.leaf (-25)) (.branch 45 (.leaf (-24)) (.leaf (-23))))))) (.branch 57 (.branch 51 (.branch 48 (.branch 47 (.leaf (-22)) (.leaf (-21))) (.branch 49 (.leaf (-20)) (.branch 50 (.leaf (-19)) (.leaf (-18))))) (.branch 54 (.branch 52 (.leaf (-17)) (.branch 53 (.leaf (-16)) (.leaf (-15)))) (.branch 55 (.leaf (-14)) (.branch 56 (.leaf (-13)) (.leaf (-12)))))) (.branch 62 (.branch 59 (.branch 58 (.leaf (-11)) (.leaf (-10))) (.branch 60 (.leaf (-9)) (.branch 61 (.leaf (-8)) (.leaf (-7))))) (.branch 65 (.branch 63 (.leaf (-6)) (.branch 64 (.leaf (-5)) (.leaf (-4)))) (.branch 66 (.leaf (-3)) (.branch 67 (.leaf (-2)) (.leaf (-1))))))))]
def witnessP9_287 : Fin 44 → CycleWitness 9 := ![witnessP9_287_4807, witnessP9_287_4808, witnessP9_287_4809, witnessP9_287_4810, witnessP9_287_4811, witnessP9_287_4812, witnessP9_287_4813, witnessP9_287_4814, witnessP9_287_4815, witnessP9_287_4816, witnessP9_287_4817, witnessP9_287_4818, witnessP9_287_4819, witnessP9_287_4820, witnessP9_287_4821, witnessP9_287_4822, witnessP9_287_4823, witnessP9_287_4824, witnessP9_287_4825, witnessP9_287_4826, witnessP9_287_4827, witnessP9_287_4828, witnessP9_287_4829, witnessP9_287_4830, witnessP9_287_4831, witnessP9_287_4832, witnessP9_287_4833, witnessP9_287_4834, witnessP9_287_4835, witnessP9_287_4836, witnessP9_287_4837, witnessP9_287_4838, witnessP9_287_4839, witnessP9_287_4840, witnessP9_287_4841, witnessP9_287_4842, witnessP9_287_4843, witnessP9_287_4844, witnessP9_287_4845, witnessP9_287_4846, witnessP9_287_4847, witnessP9_287_4848, witnessP9_287_4849, witnessP9_287_4850]
end RealPinwheel.FiveSixths


