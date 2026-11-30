-- Prove2me | Definitions.hex_b8.hex_83.Def_RealPinwheel_FiveSixths_WitnessD8_130
-- name    : RealPinwheel_FiveSixths_WitnessD8_130
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-18T05:51:45.958775+00:00
-- url     : https://prove2.me/theorems/b8832ca5-16b1-4db0-99cc-0f9d8891070e
-- title:
--   Exact witness block D8_130
-- statement:
--   These exact witnesses represent words 1021 through 1033 of source certificate file D8. They store the task word, prefix counts, and prefix and suffix discrepancy minima as balanced step-function trees.
--
--   $$D_i(t)=p_i t-q_i C_i(t).$$
--
--   The tables carry no correctness assumption. A separate theorem checks their local recurrences and inequalities in the Lean kernel, and witness soundness transfers those checks to all-window validity.
-- source:
--   Fujiwara, Gutowski, Ouchi and Wolff, STOC 2027 submission #885, Section 3 equation (2) and its proof, printed p. 8 (PDF p. 9), Section 4 Table 1 and verification, printed pp. 9–11 (PDF pp. 10–12), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/885.pdf. Certificate D8, entries 1021–1033; https://github.com/grzegorz-gutowski/pinwheel_scheduling/blob/c133a7159fc26d41612111a412ee3e57c720414d/packing_plans/proof_5_6/D8.txt

import Definitions.hex_f4.hex_e0.Def_RealPinwheel_FiveSixths_Witness
import Definitions.hex_3c.hex_89.Def_RealPinwheel_FiveSixths_CertificateD8
namespace RealPinwheel.FiveSixths
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def witnessD8_130_1020 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (3)) (.leaf (4))) (.branch 7 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (5)) (.leaf (0))) (.branch 12 (.leaf (3)) (.leaf (0)))) (.branch 15 (.branch 14 (.leaf (1)) (.leaf (4))) (.branch 16 (.leaf (2)) (.branch 17 (.leaf (0)) (.leaf (3))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (3)) (.leaf (4))) (.branch 25 (.leaf (0)) (.branch 26 (.leaf (1)) (.leaf (2)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (6)) (.leaf (0))) (.branch 30 (.leaf (3)) (.leaf (0)))) (.branch 33 (.branch 32 (.leaf (1)) (.leaf (4))) (.branch 34 (.leaf (2)) (.branch 35 (.leaf (0)) (.leaf (3)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (3)) (.leaf (4))) (.branch 43 (.leaf (0)) (.branch 44 (.leaf (1)) (.leaf (2)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (5)) (.leaf (0))) (.branch 48 (.leaf (3)) (.leaf (0)))) (.branch 51 (.branch 50 (.leaf (1)) (.leaf (4))) (.branch 52 (.leaf (2)) (.branch 53 (.leaf (0)) (.leaf (3))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (2)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (3)) (.leaf (4))) (.branch 61 (.leaf (0)) (.branch 62 (.leaf (1)) (.leaf (2)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (7)) (.leaf (0))) (.branch 66 (.leaf (3)) (.leaf (0)))) (.branch 69 (.branch 68 (.leaf (1)) (.leaf (4))) (.branch 70 (.leaf (2)) (.branch 71 (.leaf (0)) (.leaf (3)))))))))
  code := certificateD8_1020
  counts := ![(.branch 35 (.branch 17 (.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 11 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 25 (.branch 19 (.leaf (6)) (.branch 22 (.leaf (7)) (.leaf (8)))) (.branch 29 (.leaf (9)) (.branch 31 (.leaf (10)) (.leaf (11)))))) (.branch 53 (.branch 43 (.branch 37 (.leaf (12)) (.branch 40 (.leaf (13)) (.leaf (14)))) (.branch 47 (.leaf (15)) (.branch 49 (.leaf (16)) (.leaf (17))))) (.branch 61 (.branch 55 (.leaf (18)) (.branch 58 (.leaf (19)) (.leaf (20)))) (.branch 67 (.branch 65 (.leaf (21)) (.leaf (22))) (.branch 71 (.leaf (23)) (.leaf (24))))))),
  (.branch 32 (.branch 14 (.branch 2 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 50 (.branch 38 (.leaf (6)) (.branch 44 (.leaf (7)) (.leaf (8)))) (.branch 62 (.branch 56 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 16 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 21 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 52 (.branch 39 (.leaf (6)) (.branch 45 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 70 (.leaf (11)) (.leaf (12)))))),
  (.branch 36 (.branch 18 (.branch 5 (.leaf (0)) (.branch 12 (.leaf (1)) (.leaf (2)))) (.branch 23 (.leaf (3)) (.branch 30 (.leaf (4)) (.leaf (5))))) (.branch 54 (.branch 41 (.leaf (6)) (.branch 48 (.leaf (7)) (.leaf (8)))) (.branch 66 (.branch 59 (.leaf (9)) (.leaf (10))) (.branch 72 (.leaf (11)) (.leaf (12)))))),
  (.branch 33 (.branch 15 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 69 (.leaf (7)) (.leaf (8)))))),
  (.branch 10 (.leaf (0)) (.branch 46 (.leaf (1)) (.leaf (2)))),
  (.branch 28 (.leaf (0)) (.leaf (1))),
  (.branch 64 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-2))),
  (.branch 2 (.leaf (0)) (.leaf (-4))),
  (.branch 3 (.leaf (0)) (.leaf (-3))),
  (.branch 5 (.leaf (0)) (.leaf (-1))),
  (.branch 6 (.leaf (0)) (.leaf (-3))),
  (.branch 10 (.leaf (0)) (.leaf (-26))),
  (.branch 28 (.leaf (0)) (.leaf (-44))),
  (.branch 64 (.leaf (0)) (.leaf (-8)))]
  high := ![(.branch 68 (.leaf (-2)) (.leaf (-1))),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 64 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 60 (.leaf (-1)) (.leaf (0))),
  (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 59 (.branch 52 (.branch 49 (.branch 47 (.leaf (-26)) (.branch 48 (.leaf (-25)) (.leaf (-24)))) (.branch 50 (.leaf (-23)) (.branch 51 (.leaf (-22)) (.leaf (-21))))) (.branch 55 (.branch 53 (.leaf (-20)) (.branch 54 (.leaf (-19)) (.leaf (-18)))) (.branch 57 (.branch 56 (.leaf (-17)) (.leaf (-16))) (.branch 58 (.leaf (-15)) (.leaf (-14)))))) (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 50 (.branch 39 (.branch 33 (.branch 30 (.branch 29 (.leaf (-44)) (.leaf (-43))) (.branch 31 (.leaf (-42)) (.branch 32 (.leaf (-41)) (.leaf (-40))))) (.branch 36 (.branch 34 (.leaf (-39)) (.branch 35 (.leaf (-38)) (.leaf (-37)))) (.branch 37 (.leaf (-36)) (.branch 38 (.leaf (-35)) (.leaf (-34)))))) (.branch 44 (.branch 41 (.branch 40 (.leaf (-33)) (.leaf (-32))) (.branch 42 (.leaf (-31)) (.branch 43 (.leaf (-30)) (.leaf (-29))))) (.branch 47 (.branch 45 (.leaf (-28)) (.branch 46 (.leaf (-27)) (.leaf (-26)))) (.branch 48 (.leaf (-25)) (.branch 49 (.leaf (-24)) (.leaf (-23))))))) (.branch 61 (.branch 55 (.branch 52 (.branch 51 (.leaf (-22)) (.leaf (-21))) (.branch 53 (.leaf (-20)) (.branch 54 (.leaf (-19)) (.leaf (-18))))) (.branch 58 (.branch 56 (.leaf (-17)) (.branch 57 (.leaf (-16)) (.leaf (-15)))) (.branch 59 (.leaf (-14)) (.branch 60 (.leaf (-13)) (.leaf (-12)))))) (.branch 66 (.branch 63 (.branch 62 (.leaf (-11)) (.leaf (-10))) (.branch 64 (.leaf (-9)) (.branch 65 (.leaf (-8)) (.leaf (-7))))) (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 68 (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))]
def witnessD8_130_1021 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (1))) (.branch 7 (.leaf (0)) (.branch 8 (.leaf (2)) (.leaf (3)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 12 (.leaf (2)) (.leaf (0)))) (.branch 15 (.branch 14 (.leaf (5)) (.leaf (1))) (.branch 16 (.leaf (0)) (.branch 17 (.leaf (2)) (.leaf (3))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (4)) (.leaf (1))) (.branch 25 (.leaf (0)) (.branch 26 (.leaf (2)) (.leaf (3)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (0)) (.leaf (1))) (.branch 30 (.leaf (2)) (.leaf (0)))) (.branch 33 (.branch 32 (.leaf (6)) (.leaf (1))) (.branch 34 (.leaf (0)) (.branch 35 (.leaf (2)) (.leaf (3)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (4)) (.leaf (1))) (.branch 43 (.leaf (0)) (.branch 44 (.leaf (2)) (.leaf (3)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (0)) (.leaf (1))) (.branch 48 (.leaf (2)) (.leaf (0)))) (.branch 51 (.branch 50 (.leaf (5)) (.leaf (1))) (.branch 52 (.leaf (0)) (.branch 53 (.leaf (2)) (.leaf (3))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (2)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (4)) (.leaf (1))) (.branch 61 (.leaf (0)) (.branch 62 (.leaf (2)) (.leaf (3)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (0)) (.leaf (1))) (.branch 66 (.leaf (2)) (.leaf (0)))) (.branch 69 (.branch 68 (.leaf (7)) (.leaf (1))) (.branch 70 (.leaf (0)) (.branch 71 (.leaf (2)) (.leaf (3)))))))))
  code := certificateD8_1021
  counts := ![(.branch 34 (.branch 16 (.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 10 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 25 (.branch 19 (.leaf (6)) (.branch 22 (.leaf (7)) (.leaf (8)))) (.branch 28 (.leaf (9)) (.branch 31 (.leaf (10)) (.leaf (11)))))) (.branch 52 (.branch 43 (.branch 37 (.leaf (12)) (.branch 40 (.leaf (13)) (.leaf (14)))) (.branch 46 (.leaf (15)) (.branch 49 (.leaf (16)) (.leaf (17))))) (.branch 61 (.branch 55 (.leaf (18)) (.branch 58 (.leaf (19)) (.leaf (20)))) (.branch 67 (.branch 64 (.leaf (21)) (.leaf (22))) (.branch 70 (.leaf (23)) (.leaf (24))))))),
  (.branch 33 (.branch 15 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 20 (.leaf (4)) (.leaf (5))) (.branch 29 (.leaf (6)) (.leaf (7))))) (.branch 51 (.branch 42 (.branch 38 (.leaf (8)) (.leaf (9))) (.branch 47 (.leaf (10)) (.leaf (11)))) (.branch 60 (.branch 56 (.leaf (12)) (.leaf (13))) (.branch 65 (.leaf (14)) (.branch 69 (.leaf (15)) (.leaf (16))))))),
  (.branch 35 (.branch 17 (.branch 8 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 12 (.leaf (2)) (.leaf (3)))) (.branch 26 (.branch 21 (.leaf (4)) (.leaf (5))) (.branch 30 (.leaf (6)) (.leaf (7))))) (.branch 53 (.branch 44 (.branch 39 (.leaf (8)) (.leaf (9))) (.branch 48 (.leaf (10)) (.leaf (11)))) (.branch 62 (.branch 57 (.leaf (12)) (.leaf (13))) (.branch 66 (.leaf (14)) (.branch 71 (.leaf (15)) (.leaf (16))))))),
  (.branch 36 (.branch 18 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 27 (.leaf (2)) (.leaf (3)))) (.branch 54 (.branch 45 (.leaf (4)) (.leaf (5))) (.branch 63 (.leaf (6)) (.branch 72 (.leaf (7)) (.leaf (8)))))),
  (.branch 23 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 14 (.leaf (0)) (.branch 50 (.leaf (1)) (.leaf (2)))),
  (.branch 32 (.leaf (0)) (.leaf (1))),
  (.branch 68 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-2))),
  (.branch 2 (.leaf (0)) (.branch 6 (.leaf (-5)) (.leaf (-6)))),
  (.branch 3 (.leaf (0)) (.leaf (-3))),
  (.leaf (0)),
  (.branch 5 (.leaf (0)) (.leaf (-13))),
  (.branch 14 (.leaf (0)) (.leaf (-22))),
  (.branch 32 (.leaf (0)) (.leaf (-40))),
  (.branch 68 (.leaf (0)) (.leaf (-4)))]
  high := ![(.branch 71 (.leaf (-2)) (.leaf (-1))),
  (.branch 70 (.leaf (-6)) (.branch 71 (.leaf (-4)) (.leaf (-2)))),
  (.branch 67 (.leaf (-3)) (.leaf (-2))),
  (.leaf (0)),
  (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 61 (.branch 55 (.branch 52 (.branch 51 (.leaf (-22)) (.leaf (-21))) (.branch 53 (.leaf (-20)) (.branch 54 (.leaf (-19)) (.leaf (-18))))) (.branch 58 (.branch 56 (.leaf (-17)) (.branch 57 (.leaf (-16)) (.leaf (-15)))) (.branch 59 (.leaf (-14)) (.branch 60 (.leaf (-13)) (.leaf (-12)))))) (.branch 66 (.branch 63 (.branch 62 (.leaf (-11)) (.leaf (-10))) (.branch 64 (.leaf (-9)) (.branch 65 (.leaf (-8)) (.leaf (-7))))) (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 52 (.branch 42 (.branch 37 (.branch 34 (.branch 33 (.leaf (-40)) (.leaf (-39))) (.branch 35 (.leaf (-38)) (.branch 36 (.leaf (-37)) (.leaf (-36))))) (.branch 39 (.branch 38 (.leaf (-35)) (.leaf (-34))) (.branch 40 (.leaf (-33)) (.branch 41 (.leaf (-32)) (.leaf (-31)))))) (.branch 47 (.branch 44 (.branch 43 (.leaf (-30)) (.leaf (-29))) (.branch 45 (.leaf (-28)) (.branch 46 (.leaf (-27)) (.leaf (-26))))) (.branch 49 (.branch 48 (.leaf (-25)) (.leaf (-24))) (.branch 50 (.leaf (-23)) (.branch 51 (.leaf (-22)) (.leaf (-21))))))) (.branch 62 (.branch 57 (.branch 54 (.branch 53 (.leaf (-20)) (.leaf (-19))) (.branch 55 (.leaf (-18)) (.branch 56 (.leaf (-17)) (.leaf (-16))))) (.branch 59 (.branch 58 (.leaf (-15)) (.leaf (-14))) (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))))) (.branch 67 (.branch 64 (.branch 63 (.leaf (-10)) (.leaf (-9))) (.branch 65 (.leaf (-8)) (.branch 66 (.leaf (-7)) (.leaf (-6))))) (.branch 69 (.branch 68 (.leaf (-5)) (.leaf (-4))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1))))]
def witnessD8_130_1022 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (1))) (.branch 7 (.leaf (3)) (.branch 8 (.leaf (0)) (.leaf (2)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 12 (.leaf (6)) (.leaf (0)))) (.branch 15 (.branch 14 (.leaf (5)) (.leaf (1))) (.branch 16 (.leaf (2)) (.branch 17 (.leaf (0)) (.leaf (3))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (4)) (.leaf (1))) (.branch 25 (.leaf (7)) (.branch 26 (.leaf (0)) (.leaf (2)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (0)) (.leaf (1))) (.branch 30 (.leaf (3)) (.leaf (0)))) (.branch 33 (.branch 32 (.leaf (5)) (.leaf (1))) (.branch 34 (.leaf (2)) (.branch 35 (.leaf (0)) (.leaf (6)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (4)) (.leaf (1))) (.branch 43 (.leaf (3)) (.branch 44 (.leaf (0)) (.leaf (2)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (0)) (.leaf (1))) (.branch 48 (.leaf (7)) (.leaf (0)))) (.branch 51 (.branch 50 (.leaf (5)) (.leaf (1))) (.branch 52 (.leaf (2)) (.branch 53 (.leaf (0)) (.leaf (3))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (2)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (4)) (.leaf (1))) (.branch 61 (.leaf (6)) (.branch 62 (.leaf (0)) (.leaf (2)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (0)) (.leaf (1))) (.branch 66 (.leaf (3)) (.leaf (0)))) (.branch 69 (.branch 68 (.leaf (5)) (.leaf (1))) (.branch 70 (.leaf (2)) (.branch 71 (.leaf (0)) (.leaf (7)))))))))
  code := certificateD8_1022
  counts := ![(.branch 35 (.branch 17 (.branch 8 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 10 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 26 (.branch 19 (.leaf (6)) (.branch 22 (.leaf (7)) (.leaf (8)))) (.branch 28 (.leaf (9)) (.branch 31 (.leaf (10)) (.leaf (11)))))) (.branch 53 (.branch 44 (.branch 37 (.leaf (12)) (.branch 40 (.leaf (13)) (.leaf (14)))) (.branch 46 (.leaf (15)) (.branch 49 (.leaf (16)) (.leaf (17))))) (.branch 62 (.branch 55 (.leaf (18)) (.branch 58 (.leaf (19)) (.leaf (20)))) (.branch 67 (.branch 64 (.leaf (21)) (.leaf (22))) (.branch 71 (.leaf (23)) (.leaf (24))))))),
  (.branch 33 (.branch 15 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 20 (.leaf (4)) (.leaf (5))) (.branch 29 (.leaf (6)) (.leaf (7))))) (.branch 51 (.branch 42 (.branch 38 (.leaf (8)) (.leaf (9))) (.branch 47 (.leaf (10)) (.leaf (11)))) (.branch 60 (.branch 56 (.leaf (12)) (.leaf (13))) (.branch 65 (.leaf (14)) (.branch 69 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 16 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 21 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 52 (.branch 39 (.leaf (6)) (.branch 45 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 70 (.leaf (11)) (.leaf (12)))))),
  (.branch 30 (.branch 7 (.leaf (0)) (.branch 18 (.leaf (1)) (.leaf (2)))) (.branch 54 (.branch 43 (.leaf (3)) (.leaf (4))) (.branch 66 (.leaf (5)) (.leaf (6))))),
  (.branch 23 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 32 (.branch 14 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 68 (.leaf (3)) (.leaf (4))))),
  (.branch 36 (.branch 12 (.leaf (0)) (.leaf (1))) (.branch 61 (.leaf (2)) (.leaf (3)))),
  (.branch 48 (.branch 25 (.leaf (0)) (.leaf (1))) (.branch 72 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-2))),
  (.branch 2 (.leaf (0)) (.branch 6 (.leaf (-5)) (.leaf (-6)))),
  (.branch 3 (.leaf (0)) (.leaf (-3))),
  (.branch 7 (.leaf (0)) (.branch 18 (.leaf (-5)) (.leaf (-6)))),
  (.branch 5 (.leaf (0)) (.leaf (-13))),
  (.branch 14 (.leaf (0)) (.leaf (-4))),
  (.branch 12 (.leaf (0)) (.leaf (-12))),
  (.leaf (0))]
  high := ![(.branch 68 (.leaf (-2)) (.leaf (-1))),
  (.branch 70 (.leaf (-6)) (.branch 71 (.leaf (-4)) (.leaf (-2)))),
  (.branch 64 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 66 (.branch 63 (.branch 37 (.leaf (-12)) (.branch 62 (.leaf (-11)) (.leaf (-10)))) (.branch 64 (.leaf (-9)) (.branch 65 (.leaf (-8)) (.leaf (-7))))) (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.leaf (0))]
def witnessD8_130_1023 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (1))) (.branch 7 (.leaf (3)) (.branch 8 (.leaf (0)) (.leaf (2)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (1)) (.leaf (6))) (.branch 12 (.leaf (0)) (.leaf (5)))) (.branch 15 (.branch 14 (.leaf (1)) (.leaf (2))) (.branch 16 (.leaf (3)) (.branch 17 (.leaf (0)) (.leaf (4))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (1)) (.leaf (0))) (.branch 21 (.leaf (2)) (.leaf (1)))) (.branch 24 (.branch 23 (.leaf (7)) (.leaf (0))) (.branch 25 (.leaf (3)) (.branch 26 (.leaf (1)) (.leaf (2)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (0)) (.leaf (4))) (.branch 30 (.leaf (1)) (.leaf (5)))) (.branch 33 (.branch 32 (.leaf (0)) (.leaf (2))) (.branch 34 (.leaf (3)) (.branch 35 (.leaf (1)) (.leaf (6)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (4)) (.leaf (1))) (.branch 43 (.leaf (3)) (.branch 44 (.leaf (0)) (.leaf (2)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (1)) (.leaf (7))) (.branch 48 (.leaf (0)) (.leaf (5)))) (.branch 51 (.branch 50 (.leaf (1)) (.leaf (2))) (.branch 52 (.leaf (3)) (.branch 53 (.leaf (0)) (.leaf (4))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (1)) (.leaf (0))) (.branch 57 (.leaf (2)) (.leaf (1)))) (.branch 60 (.branch 59 (.leaf (6)) (.leaf (0))) (.branch 61 (.leaf (3)) (.branch 62 (.leaf (1)) (.leaf (2)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (0)) (.leaf (4))) (.branch 66 (.leaf (1)) (.leaf (5)))) (.branch 69 (.branch 68 (.leaf (0)) (.leaf (2))) (.branch 70 (.leaf (3)) (.branch 71 (.leaf (1)) (.leaf (7)))))))))
  code := certificateD8_1023
  counts := ![(.branch 32 (.branch 12 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.leaf (3)))) (.branch 20 (.branch 17 (.leaf (4)) (.leaf (5))) (.branch 24 (.leaf (6)) (.branch 28 (.leaf (7)) (.leaf (8)))))) (.branch 53 (.branch 40 (.branch 37 (.leaf (9)) (.leaf (10))) (.branch 44 (.leaf (11)) (.branch 48 (.leaf (12)) (.leaf (13))))) (.branch 60 (.branch 56 (.leaf (14)) (.leaf (15))) (.branch 64 (.leaf (16)) (.branch 68 (.leaf (17)) (.leaf (18))))))),
  (.branch 35 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 26 (.leaf (6)) (.branch 30 (.leaf (7)) (.leaf (8)))))) (.branch 55 (.branch 42 (.branch 38 (.leaf (9)) (.leaf (10))) (.branch 46 (.leaf (11)) (.branch 50 (.leaf (12)) (.leaf (13))))) (.branch 62 (.branch 58 (.leaf (14)) (.leaf (15))) (.branch 66 (.leaf (16)) (.branch 71 (.leaf (17)) (.leaf (18))))))),
  (.branch 33 (.branch 15 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 21 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 39 (.leaf (6)) (.branch 45 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 69 (.leaf (11)) (.leaf (12)))))),
  (.branch 34 (.branch 16 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 52 (.branch 43 (.leaf (4)) (.leaf (5))) (.branch 61 (.leaf (6)) (.branch 70 (.leaf (7)) (.leaf (8)))))),
  (.branch 29 (.branch 5 (.leaf (0)) (.branch 18 (.leaf (1)) (.leaf (2)))) (.branch 54 (.branch 41 (.leaf (3)) (.leaf (4))) (.branch 65 (.leaf (5)) (.leaf (6))))),
  (.branch 31 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 49 (.leaf (2)) (.branch 67 (.leaf (3)) (.leaf (4))))),
  (.branch 36 (.branch 11 (.leaf (0)) (.leaf (1))) (.branch 59 (.leaf (2)) (.leaf (3)))),
  (.branch 47 (.branch 23 (.leaf (0)) (.leaf (1))) (.branch 72 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.branch 4 (.leaf (-3)) (.leaf (-4)))),
  (.branch 2 (.leaf (0)) (.leaf (-2))),
  (.branch 3 (.leaf (0)) (.leaf (-3))),
  (.branch 7 (.leaf (0)) (.leaf (-2))),
  (.branch 5 (.leaf (0)) (.leaf (-7))),
  (.branch 13 (.leaf (0)) (.leaf (-5))),
  (.branch 11 (.leaf (0)) (.leaf (-13))),
  (.branch 23 (.leaf (0)) (.leaf (-1)))]
  high := ![(.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 67 (.leaf (-2)) (.leaf (-1))),
  (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 71 (.leaf (-2)) (.leaf (-1))),
  (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 69 (.branch 68 (.leaf (-5)) (.leaf (-4))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 48 (.leaf (-1)) (.leaf (0)))]
def witnessD8_130_1024 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (3))) (.branch 7 (.leaf (1)) (.leaf (0))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (2)) (.leaf (0))) (.branch 12 (.leaf (1)) (.leaf (6)))) (.branch 15 (.branch 14 (.leaf (5)) (.leaf (0))) (.branch 16 (.leaf (2)) (.branch 17 (.leaf (1)) (.leaf (3))))))) (.branch 26 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (4)) (.leaf (7))) (.branch 25 (.leaf (1)) (.leaf (0))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (2)) (.leaf (0))) (.branch 30 (.leaf (1)) (.leaf (3)))) (.branch 33 (.branch 32 (.leaf (5)) (.leaf (0))) (.branch 34 (.leaf (2)) (.branch 35 (.leaf (1)) (.leaf (6)))))))) (.branch 54 (.branch 44 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (4)) (.leaf (3))) (.branch 43 (.leaf (1)) (.leaf (0))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (2)) (.leaf (0))) (.branch 48 (.leaf (1)) (.leaf (7)))) (.branch 51 (.branch 50 (.leaf (5)) (.leaf (0))) (.branch 52 (.leaf (2)) (.branch 53 (.leaf (1)) (.leaf (3))))))) (.branch 62 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (2)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (4)) (.leaf (6))) (.branch 61 (.leaf (1)) (.leaf (0))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (2)) (.leaf (0))) (.branch 66 (.leaf (1)) (.leaf (3)))) (.branch 69 (.branch 68 (.leaf (5)) (.leaf (0))) (.branch 70 (.leaf (2)) (.branch 71 (.leaf (1)) (.leaf (7)))))))))
  code := certificateD8_1024
  counts := ![(.branch 33 (.branch 15 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 22 (.branch 19 (.leaf (5)) (.leaf (6))) (.branch 26 (.leaf (7)) (.branch 29 (.leaf (8)) (.leaf (9)))))) (.branch 51 (.branch 40 (.branch 37 (.leaf (10)) (.leaf (11))) (.branch 44 (.leaf (12)) (.branch 47 (.leaf (13)) (.leaf (14))))) (.branch 62 (.branch 55 (.leaf (15)) (.branch 58 (.leaf (16)) (.leaf (17)))) (.branch 65 (.leaf (18)) (.branch 69 (.leaf (19)) (.leaf (20))))))),
  (.branch 35 (.branch 17 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 12 (.leaf (2)) (.leaf (3)))) (.branch 25 (.branch 20 (.leaf (4)) (.leaf (5))) (.branch 30 (.leaf (6)) (.leaf (7))))) (.branch 53 (.branch 43 (.branch 38 (.leaf (8)) (.leaf (9))) (.branch 48 (.leaf (10)) (.leaf (11)))) (.branch 61 (.branch 56 (.leaf (12)) (.leaf (13))) (.branch 66 (.leaf (14)) (.branch 71 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 16 (.branch 9 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 27 (.branch 21 (.leaf (4)) (.leaf (5))) (.branch 28 (.leaf (6)) (.leaf (7))))) (.branch 52 (.branch 45 (.branch 39 (.leaf (8)) (.leaf (9))) (.branch 46 (.leaf (10)) (.leaf (11)))) (.branch 63 (.branch 57 (.leaf (12)) (.leaf (13))) (.branch 64 (.leaf (14)) (.branch 70 (.leaf (15)) (.leaf (16))))))),
  (.branch 31 (.branch 6 (.leaf (0)) (.branch 18 (.leaf (1)) (.leaf (2)))) (.branch 54 (.branch 42 (.leaf (3)) (.leaf (4))) (.branch 67 (.leaf (5)) (.leaf (6))))),
  (.branch 23 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 32 (.branch 14 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 68 (.leaf (3)) (.leaf (4))))),
  (.branch 36 (.branch 13 (.leaf (0)) (.leaf (1))) (.branch 60 (.leaf (2)) (.leaf (3)))),
  (.branch 49 (.branch 24 (.leaf (0)) (.leaf (1))) (.branch 72 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 11 (.leaf (-16)) (.leaf (-17)))),
  (.branch 20 (.branch 2 (.leaf (0)) (.leaf (-8))) (.branch 38 (.leaf (-10)) (.branch 56 (.leaf (-12)) (.leaf (-14))))),
  (.branch 28 (.branch 3 (.leaf (0)) (.branch 10 (.leaf (-7)) (.leaf (-18)))) (.branch 46 (.leaf (-28)) (.branch 64 (.leaf (-38)) (.leaf (-48))))),
  (.branch 6 (.leaf (0)) (.leaf (-6))),
  (.branch 5 (.leaf (0)) (.leaf (-13))),
  (.branch 14 (.leaf (0)) (.leaf (-4))),
  (.branch 13 (.leaf (0)) (.branch 36 (.leaf (-11)) (.leaf (-12)))),
  (.leaf (0))]
  high := ![(.branch 70 (.branch 66 (.leaf (-17)) (.leaf (-15))) (.branch 71 (.leaf (-10)) (.leaf (-5)))),
  (.branch 62 (.branch 57 (.leaf (-14)) (.leaf (-13))) (.branch 67 (.leaf (-12)) (.leaf (-11)))),
  (.branch 65 (.leaf (-48)) (.branch 71 (.leaf (-46)) (.leaf (-43)))),
  (.branch 69 (.branch 55 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 66 (.branch 63 (.branch 61 (.leaf (-12)) (.branch 62 (.leaf (-11)) (.leaf (-10)))) (.branch 64 (.leaf (-9)) (.branch 65 (.leaf (-8)) (.leaf (-7))))) (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.leaf (0))]
def witnessD8_130_1025 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (4)) (.leaf (3))) (.branch 7 (.leaf (1)) (.branch 8 (.leaf (0)) (.leaf (6)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (5)) (.leaf (0))) (.branch 12 (.leaf (2)) (.leaf (1)))) (.branch 15 (.branch 14 (.leaf (4)) (.leaf (0))) (.branch 16 (.leaf (3)) (.branch 17 (.leaf (1)) (.leaf (7))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (5))) (.branch 21 (.leaf (2)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (1)) (.leaf (3))) (.branch 25 (.leaf (4)) (.branch 26 (.leaf (0)) (.leaf (6)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (1)) (.leaf (0))) (.branch 30 (.leaf (2)) (.leaf (5)))) (.branch 33 (.branch 32 (.leaf (1)) (.leaf (0))) (.branch 34 (.leaf (3)) (.branch 35 (.leaf (4)) (.leaf (7)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (5)) (.leaf (3))) (.branch 43 (.leaf (1)) (.branch 44 (.leaf (0)) (.leaf (6)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (4)) (.leaf (0))) (.branch 48 (.leaf (2)) (.leaf (1)))) (.branch 51 (.branch 50 (.leaf (5)) (.leaf (0))) (.branch 52 (.leaf (3)) (.branch 53 (.leaf (1)) (.leaf (7))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (4))) (.branch 57 (.leaf (2)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (1)) (.leaf (3))) (.branch 61 (.leaf (5)) (.branch 62 (.leaf (0)) (.leaf (6)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (1)) (.leaf (0))) (.branch 66 (.leaf (2)) (.leaf (4)))) (.branch 69 (.branch 68 (.leaf (1)) (.leaf (0))) (.branch 70 (.leaf (3)) (.branch 71 (.leaf (5)) (.leaf (7)))))))))
  code := certificateD8_1025
  counts := ![(.branch 33 (.branch 15 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 22 (.branch 19 (.leaf (5)) (.leaf (6))) (.branch 26 (.leaf (7)) (.branch 29 (.leaf (8)) (.leaf (9)))))) (.branch 51 (.branch 40 (.branch 37 (.leaf (10)) (.leaf (11))) (.branch 44 (.leaf (12)) (.branch 47 (.leaf (13)) (.leaf (14))))) (.branch 62 (.branch 55 (.leaf (15)) (.branch 58 (.leaf (16)) (.leaf (17)))) (.branch 65 (.leaf (18)) (.branch 69 (.leaf (19)) (.leaf (20))))))),
  (.branch 32 (.branch 13 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (1)) (.leaf (2)))) (.branch 23 (.branch 17 (.leaf (3)) (.leaf (4))) (.branch 28 (.leaf (5)) (.leaf (6))))) (.branch 53 (.branch 43 (.branch 38 (.leaf (7)) (.leaf (8))) (.branch 49 (.leaf (9)) (.leaf (10)))) (.branch 64 (.branch 59 (.leaf (11)) (.leaf (12))) (.branch 68 (.leaf (13)) (.leaf (14)))))),
  (.branch 30 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (3)))) (.branch 48 (.branch 39 (.leaf (4)) (.leaf (5))) (.branch 57 (.leaf (6)) (.branch 66 (.leaf (7)) (.leaf (8)))))),
  (.branch 34 (.branch 16 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 52 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 70 (.leaf (7)) (.leaf (8)))))),
  (.branch 35 (.branch 14 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.leaf (3)))) (.branch 56 (.branch 46 (.leaf (4)) (.leaf (5))) (.branch 67 (.leaf (6)) (.leaf (7))))),
  (.branch 41 (.branch 20 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 31 (.leaf (2)) (.leaf (3)))) (.branch 61 (.branch 50 (.leaf (4)) (.leaf (5))) (.branch 71 (.leaf (6)) (.leaf (7))))),
  (.branch 27 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 45 (.leaf (2)) (.branch 63 (.leaf (3)) (.leaf (4))))),
  (.branch 36 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.branch 72 (.leaf (3)) (.leaf (4)))))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 11 (.leaf (-16)) (.leaf (-17)))),
  (.branch 17 (.branch 2 (.leaf (0)) (.branch 7 (.leaf (-10)) (.leaf (-11)))) (.branch 53 (.branch 32 (.leaf (-13)) (.leaf (-16))) (.branch 68 (.leaf (-17)) (.leaf (-20))))),
  (.branch 3 (.leaf (0)) (.leaf (-6))),
  (.branch 6 (.leaf (0)) (.leaf (-3))),
  (.branch 5 (.leaf (0)) (.branch 14 (.leaf (-27)) (.leaf (-34)))),
  (.branch 20 (.branch 10 (.leaf (0)) (.leaf (-2))) (.branch 50 (.leaf (-4)) (.leaf (-10)))),
  (.branch 9 (.leaf (0)) (.leaf (-9))),
  (.leaf (0))]
  high := ![(.branch 70 (.branch 66 (.leaf (-17)) (.leaf (-15))) (.branch 71 (.leaf (-10)) (.leaf (-5)))),
  (.branch 70 (.branch 69 (.leaf (-20)) (.leaf (-17))) (.branch 71 (.leaf (-14)) (.leaf (-11)))),
  (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 61 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 68 (.branch 36 (.branch 15 (.leaf (-34)) (.leaf (-33))) (.branch 57 (.leaf (-32)) (.leaf (-29)))) (.branch 70 (.branch 69 (.leaf (-24)) (.leaf (-19))) (.branch 71 (.leaf (-14)) (.leaf (-9))))),
  (.branch 51 (.leaf (-10)) (.leaf (-9))),
  (.branch 67 (.branch 65 (.branch 64 (.leaf (-9)) (.leaf (-8))) (.branch 66 (.leaf (-7)) (.leaf (-6)))) (.branch 69 (.branch 68 (.leaf (-5)) (.leaf (-4))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.leaf (0))]
def witnessD8_130_1026 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (5)) (.leaf (3))) (.branch 7 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (4)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (0)) (.leaf (6))) (.branch 12 (.leaf (2)) (.leaf (0)))) (.branch 15 (.branch 14 (.leaf (1)) (.leaf (3))) (.branch 16 (.leaf (0)) (.branch 17 (.leaf (5)) (.leaf (4))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (7)) (.leaf (3))) (.branch 25 (.leaf (0)) (.branch 26 (.leaf (1)) (.leaf (4)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (0)) (.leaf (5))) (.branch 30 (.leaf (2)) (.leaf (0)))) (.branch 33 (.branch 32 (.leaf (1)) (.leaf (3))) (.branch 34 (.leaf (0)) (.branch 35 (.leaf (6)) (.leaf (4)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (5)) (.leaf (3))) (.branch 43 (.leaf (0)) (.branch 44 (.leaf (1)) (.leaf (4)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (0)) (.leaf (7))) (.branch 48 (.leaf (2)) (.leaf (0)))) (.branch 51 (.branch 50 (.leaf (1)) (.leaf (3))) (.branch 52 (.leaf (0)) (.branch 53 (.leaf (5)) (.leaf (4))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (2)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (6)) (.leaf (3))) (.branch 61 (.leaf (0)) (.branch 62 (.leaf (1)) (.leaf (4)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (0)) (.leaf (5))) (.branch 66 (.leaf (2)) (.leaf (0)))) (.branch 69 (.branch 68 (.leaf (1)) (.leaf (3))) (.branch 70 (.leaf (0)) (.branch 71 (.leaf (7)) (.leaf (4)))))))))
  code := certificateD8_1026
  counts := ![(.branch 34 (.branch 16 (.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 10 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 25 (.branch 19 (.leaf (6)) (.branch 22 (.leaf (7)) (.leaf (8)))) (.branch 28 (.leaf (9)) (.branch 31 (.leaf (10)) (.leaf (11)))))) (.branch 52 (.branch 43 (.branch 37 (.leaf (12)) (.branch 40 (.leaf (13)) (.leaf (14)))) (.branch 46 (.leaf (15)) (.branch 49 (.leaf (16)) (.leaf (17))))) (.branch 61 (.branch 55 (.leaf (18)) (.branch 58 (.leaf (19)) (.leaf (20)))) (.branch 67 (.branch 64 (.leaf (21)) (.leaf (22))) (.branch 70 (.leaf (23)) (.leaf (24))))))),
  (.branch 32 (.branch 14 (.branch 2 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 50 (.branch 38 (.leaf (6)) (.branch 44 (.leaf (7)) (.leaf (8)))) (.branch 62 (.branch 56 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 30 (.branch 12 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (3)))) (.branch 48 (.branch 39 (.leaf (4)) (.leaf (5))) (.branch 57 (.leaf (6)) (.branch 66 (.leaf (7)) (.leaf (8)))))),
  (.branch 33 (.branch 15 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 24 (.leaf (2)) (.leaf (3)))) (.branch 51 (.branch 42 (.leaf (4)) (.leaf (5))) (.branch 60 (.leaf (6)) (.branch 69 (.leaf (7)) (.leaf (8)))))),
  (.branch 36 (.branch 18 (.branch 9 (.leaf (0)) (.leaf (1))) (.branch 27 (.leaf (2)) (.leaf (3)))) (.branch 54 (.branch 45 (.leaf (4)) (.leaf (5))) (.branch 63 (.leaf (6)) (.branch 72 (.leaf (7)) (.leaf (8)))))),
  (.branch 29 (.branch 5 (.leaf (0)) (.branch 17 (.leaf (1)) (.leaf (2)))) (.branch 53 (.branch 41 (.leaf (3)) (.leaf (4))) (.branch 65 (.leaf (5)) (.leaf (6))))),
  (.branch 35 (.branch 11 (.leaf (0)) (.leaf (1))) (.branch 59 (.leaf (2)) (.leaf (3)))),
  (.branch 47 (.branch 23 (.leaf (0)) (.leaf (1))) (.branch 71 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-2))),
  (.branch 2 (.leaf (0)) (.leaf (-4))),
  (.branch 3 (.leaf (0)) (.leaf (-6))),
  (.branch 6 (.leaf (0)) (.leaf (-3))),
  (.leaf (0)),
  (.branch 5 (.leaf (0)) (.leaf (-7))),
  (.branch 11 (.leaf (0)) (.leaf (-13))),
  (.branch 23 (.leaf (0)) (.leaf (-1)))]
  high := ![(.branch 71 (.leaf (-2)) (.leaf (-1))),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.leaf (0)),
  (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.leaf (-1))]
def witnessD8_130_1027 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (5)) (.leaf (3))) (.branch 7 (.leaf (1)) (.branch 8 (.leaf (0)) (.leaf (2)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (0)) (.leaf (1))) (.branch 12 (.leaf (3)) (.leaf (0)))) (.branch 15 (.branch 14 (.leaf (4)) (.leaf (2))) (.branch 16 (.leaf (1)) (.branch 17 (.leaf (0)) (.leaf (3))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (2)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (6)) (.leaf (3))) (.branch 25 (.leaf (1)) (.branch 26 (.leaf (0)) (.leaf (2)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (0)) (.leaf (1))) (.branch 30 (.leaf (3)) (.leaf (0)))) (.branch 33 (.branch 32 (.leaf (4)) (.leaf (2))) (.branch 34 (.leaf (1)) (.branch 35 (.leaf (0)) (.leaf (3)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (5)) (.leaf (3))) (.branch 43 (.leaf (1)) (.branch 44 (.leaf (0)) (.leaf (2)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (0)) (.leaf (1))) (.branch 48 (.leaf (3)) (.leaf (0)))) (.branch 51 (.branch 50 (.leaf (4)) (.leaf (2))) (.branch 52 (.leaf (1)) (.branch 53 (.leaf (0)) (.leaf (3))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (2)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (7)) (.leaf (3))) (.branch 61 (.leaf (1)) (.branch 62 (.leaf (0)) (.leaf (2)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (0)) (.leaf (1))) (.branch 66 (.leaf (3)) (.leaf (0)))) (.branch 69 (.branch 68 (.leaf (4)) (.leaf (2))) (.branch 70 (.leaf (1)) (.branch 71 (.leaf (0)) (.leaf (3)))))))))
  code := certificateD8_1027
  counts := ![(.branch 35 (.branch 17 (.branch 8 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 10 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 26 (.branch 19 (.leaf (6)) (.branch 22 (.leaf (7)) (.leaf (8)))) (.branch 28 (.leaf (9)) (.branch 31 (.leaf (10)) (.leaf (11)))))) (.branch 53 (.branch 44 (.branch 37 (.leaf (12)) (.branch 40 (.leaf (13)) (.leaf (14)))) (.branch 46 (.leaf (15)) (.branch 49 (.leaf (16)) (.leaf (17))))) (.branch 62 (.branch 55 (.leaf (18)) (.branch 58 (.leaf (19)) (.leaf (20)))) (.branch 67 (.branch 64 (.leaf (21)) (.leaf (22))) (.branch 71 (.leaf (23)) (.leaf (24))))))),
  (.branch 34 (.branch 16 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 25 (.branch 20 (.leaf (4)) (.leaf (5))) (.branch 29 (.leaf (6)) (.leaf (7))))) (.branch 52 (.branch 43 (.branch 38 (.leaf (8)) (.leaf (9))) (.branch 47 (.leaf (10)) (.leaf (11)))) (.branch 61 (.branch 56 (.leaf (12)) (.leaf (13))) (.branch 65 (.leaf (14)) (.branch 70 (.leaf (15)) (.leaf (16))))))),
  (.branch 33 (.branch 15 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 21 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 39 (.leaf (6)) (.branch 45 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 57 (.leaf (9)) (.leaf (10))) (.branch 69 (.leaf (11)) (.leaf (12)))))),
  (.branch 36 (.branch 18 (.branch 6 (.leaf (0)) (.branch 12 (.leaf (1)) (.leaf (2)))) (.branch 24 (.leaf (3)) (.branch 30 (.leaf (4)) (.leaf (5))))) (.branch 54 (.branch 42 (.leaf (6)) (.branch 48 (.leaf (7)) (.leaf (8)))) (.branch 66 (.branch 60 (.leaf (9)) (.leaf (10))) (.branch 72 (.leaf (11)) (.leaf (12)))))),
  (.branch 32 (.branch 14 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 68 (.leaf (3)) (.leaf (4))))),
  (.branch 5 (.leaf (0)) (.branch 41 (.leaf (1)) (.leaf (2)))),
  (.branch 23 (.leaf (0)) (.leaf (1))),
  (.branch 59 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-2))),
  (.branch 2 (.leaf (0)) (.leaf (-5))),
  (.branch 3 (.leaf (0)) (.leaf (-3))),
  (.leaf (0)),
  (.branch 14 (.leaf (0)) (.leaf (-4))),
  (.branch 5 (.leaf (0)) (.leaf (-31))),
  (.branch 23 (.leaf (0)) (.leaf (-49))),
  (.branch 59 (.leaf (0)) (.leaf (-13)))]
  high := ![(.branch 68 (.leaf (-2)) (.leaf (-1))),
  (.branch 66 (.leaf (-5)) (.branch 71 (.leaf (-4)) (.leaf (-2)))),
  (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.leaf (0)),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 56 (.branch 48 (.branch 44 (.branch 42 (.leaf (-31)) (.branch 43 (.leaf (-30)) (.leaf (-29)))) (.branch 46 (.branch 45 (.leaf (-28)) (.leaf (-27))) (.branch 47 (.leaf (-26)) (.leaf (-25))))) (.branch 52 (.branch 50 (.branch 49 (.leaf (-24)) (.leaf (-23))) (.branch 51 (.leaf (-22)) (.leaf (-21)))) (.branch 54 (.branch 53 (.leaf (-20)) (.leaf (-19))) (.branch 55 (.leaf (-18)) (.leaf (-17)))))) (.branch 64 (.branch 60 (.branch 58 (.branch 57 (.leaf (-16)) (.leaf (-15))) (.branch 59 (.leaf (-14)) (.leaf (-13)))) (.branch 62 (.branch 61 (.leaf (-12)) (.leaf (-11))) (.branch 63 (.leaf (-10)) (.leaf (-9))))) (.branch 68 (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 47 (.branch 35 (.branch 29 (.branch 26 (.branch 24 (.leaf (-49)) (.branch 25 (.leaf (-48)) (.leaf (-47)))) (.branch 27 (.leaf (-46)) (.branch 28 (.leaf (-45)) (.leaf (-44))))) (.branch 32 (.branch 30 (.leaf (-43)) (.branch 31 (.leaf (-42)) (.leaf (-41)))) (.branch 33 (.leaf (-40)) (.branch 34 (.leaf (-39)) (.leaf (-38)))))) (.branch 41 (.branch 38 (.branch 36 (.leaf (-37)) (.branch 37 (.leaf (-36)) (.leaf (-35)))) (.branch 39 (.leaf (-34)) (.branch 40 (.leaf (-33)) (.leaf (-32))))) (.branch 44 (.branch 42 (.leaf (-31)) (.branch 43 (.leaf (-30)) (.leaf (-29)))) (.branch 45 (.leaf (-28)) (.branch 46 (.leaf (-27)) (.leaf (-26))))))) (.branch 59 (.branch 53 (.branch 50 (.branch 48 (.leaf (-25)) (.branch 49 (.leaf (-24)) (.leaf (-23)))) (.branch 51 (.leaf (-22)) (.branch 52 (.leaf (-21)) (.leaf (-20))))) (.branch 56 (.branch 54 (.leaf (-19)) (.branch 55 (.leaf (-18)) (.leaf (-17)))) (.branch 57 (.leaf (-16)) (.branch 58 (.leaf (-15)) (.leaf (-14)))))) (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))))),
  (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1))))))]
def witnessD8_130_1028 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (6)) (.leaf (3))) (.branch 7 (.leaf (1)) (.branch 8 (.leaf (0)) (.leaf (2)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (3)) (.leaf (0))) (.branch 12 (.leaf (1)) (.leaf (2)))) (.branch 15 (.branch 14 (.leaf (4)) (.leaf (0))) (.branch 16 (.leaf (3)) (.branch 17 (.leaf (1)) (.leaf (2))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (3)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (5)) (.leaf (2))) (.branch 25 (.leaf (1)) (.branch 26 (.leaf (0)) (.leaf (3)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (2)) (.leaf (0))) (.branch 30 (.leaf (1)) (.leaf (3)))) (.branch 33 (.branch 32 (.leaf (4)) (.leaf (0))) (.branch 34 (.leaf (2)) (.branch 35 (.leaf (1)) (.leaf (3)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (7)) (.leaf (3))) (.branch 43 (.leaf (1)) (.branch 44 (.leaf (0)) (.leaf (2)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (3)) (.leaf (0))) (.branch 48 (.leaf (1)) (.leaf (2)))) (.branch 51 (.branch 50 (.leaf (4)) (.leaf (0))) (.branch 52 (.leaf (3)) (.branch 53 (.leaf (1)) (.leaf (2))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (3)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (5)) (.leaf (2))) (.branch 61 (.leaf (1)) (.branch 62 (.leaf (0)) (.leaf (3)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (2)) (.leaf (0))) (.branch 66 (.leaf (1)) (.leaf (3)))) (.branch 69 (.branch 68 (.leaf (4)) (.leaf (0))) (.branch 70 (.leaf (2)) (.branch 71 (.leaf (1)) (.leaf (3)))))))))
  code := certificateD8_1028
  counts := ![(.branch 33 (.branch 15 (.branch 4 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 8 (.leaf (2)) (.branch 11 (.leaf (3)) (.leaf (4))))) (.branch 22 (.branch 19 (.leaf (5)) (.leaf (6))) (.branch 26 (.leaf (7)) (.branch 29 (.leaf (8)) (.leaf (9)))))) (.branch 51 (.branch 40 (.branch 37 (.leaf (10)) (.leaf (11))) (.branch 44 (.leaf (12)) (.branch 47 (.leaf (13)) (.leaf (14))))) (.branch 62 (.branch 55 (.leaf (15)) (.branch 58 (.leaf (16)) (.leaf (17)))) (.branch 65 (.leaf (18)) (.branch 69 (.leaf (19)) (.leaf (20))))))),
  (.branch 35 (.branch 17 (.branch 7 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 12 (.leaf (2)) (.leaf (3)))) (.branch 25 (.branch 20 (.leaf (4)) (.leaf (5))) (.branch 30 (.leaf (6)) (.leaf (7))))) (.branch 53 (.branch 43 (.branch 38 (.leaf (8)) (.leaf (9))) (.branch 48 (.leaf (10)) (.leaf (11)))) (.branch 61 (.branch 56 (.leaf (12)) (.leaf (13))) (.branch 66 (.leaf (14)) (.branch 71 (.leaf (15)) (.leaf (16))))))),
  (.branch 34 (.branch 13 (.branch 3 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 24 (.branch 18 (.leaf (3)) (.leaf (4))) (.branch 28 (.leaf (5)) (.leaf (6))))) (.branch 54 (.branch 45 (.branch 39 (.leaf (7)) (.leaf (8))) (.branch 49 (.leaf (9)) (.leaf (10)))) (.branch 64 (.branch 60 (.leaf (11)) (.leaf (12))) (.branch 70 (.leaf (13)) (.leaf (14)))))),
  (.branch 36 (.branch 16 (.branch 6 (.leaf (0)) (.branch 10 (.leaf (1)) (.leaf (2)))) (.branch 27 (.branch 21 (.leaf (3)) (.leaf (4))) (.branch 31 (.leaf (5)) (.leaf (6))))) (.branch 57 (.branch 46 (.branch 42 (.leaf (7)) (.leaf (8))) (.branch 52 (.leaf (9)) (.leaf (10)))) (.branch 67 (.branch 63 (.leaf (11)) (.leaf (12))) (.branch 72 (.leaf (13)) (.leaf (14)))))),
  (.branch 32 (.branch 14 (.leaf (0)) (.leaf (1))) (.branch 50 (.leaf (2)) (.branch 68 (.leaf (3)) (.leaf (4))))),
  (.branch 23 (.leaf (0)) (.branch 59 (.leaf (1)) (.leaf (2)))),
  (.branch 5 (.leaf (0)) (.leaf (1))),
  (.branch 41 (.leaf (0)) (.leaf (1)))]
  low := ![(.branch 4 (.branch 1 (.leaf (0)) (.leaf (-13))) (.branch 11 (.leaf (-16)) (.leaf (-17)))),
  (.branch 20 (.branch 2 (.leaf (0)) (.leaf (-8))) (.branch 38 (.leaf (-10)) (.branch 56 (.leaf (-12)) (.leaf (-14))))),
  (.branch 28 (.branch 13 (.branch 3 (.leaf (0)) (.leaf (-7))) (.branch 18 (.leaf (-9)) (.leaf (-10)))) (.branch 54 (.branch 49 (.leaf (-12)) (.leaf (-13))) (.branch 64 (.leaf (-14)) (.leaf (-16))))),
  (.branch 36 (.branch 10 (.leaf (0)) (.branch 31 (.leaf (-2)) (.leaf (-3)))) (.branch 46 (.leaf (-4)) (.branch 67 (.leaf (-6)) (.leaf (-7))))),
  (.branch 14 (.leaf (0)) (.leaf (-4))),
  (.branch 23 (.leaf (0)) (.leaf (-13))),
  (.branch 5 (.leaf (0)) (.leaf (-67))),
  (.branch 41 (.leaf (0)) (.leaf (-31)))]
  high := ![(.branch 70 (.branch 66 (.leaf (-17)) (.leaf (-15))) (.branch 71 (.leaf (-10)) (.leaf (-5)))),
  (.branch 62 (.branch 57 (.leaf (-14)) (.leaf (-13))) (.branch 67 (.leaf (-12)) (.leaf (-11)))),
  (.branch 65 (.leaf (-16)) (.branch 71 (.leaf (-14)) (.leaf (-11)))),
  (.branch 69 (.branch 68 (.leaf (-7)) (.leaf (-4))) (.branch 70 (.leaf (-1)) (.leaf (0)))),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 38 (.branch 21 (.branch 13 (.branch 9 (.branch 7 (.branch 6 (.leaf (-67)) (.leaf (-66))) (.branch 8 (.leaf (-65)) (.leaf (-64)))) (.branch 11 (.branch 10 (.leaf (-63)) (.leaf (-62))) (.branch 12 (.leaf (-61)) (.leaf (-60))))) (.branch 17 (.branch 15 (.branch 14 (.leaf (-59)) (.leaf (-58))) (.branch 16 (.leaf (-57)) (.leaf (-56)))) (.branch 19 (.branch 18 (.leaf (-55)) (.leaf (-54))) (.branch 20 (.leaf (-53)) (.leaf (-52)))))) (.branch 29 (.branch 25 (.branch 23 (.branch 22 (.leaf (-51)) (.leaf (-50))) (.branch 24 (.leaf (-49)) (.leaf (-48)))) (.branch 27 (.branch 26 (.leaf (-47)) (.leaf (-46))) (.branch 28 (.leaf (-45)) (.leaf (-44))))) (.branch 33 (.branch 31 (.branch 30 (.leaf (-43)) (.leaf (-42))) (.branch 32 (.leaf (-41)) (.leaf (-40)))) (.branch 35 (.branch 34 (.leaf (-39)) (.leaf (-38))) (.branch 36 (.leaf (-37)) (.branch 37 (.leaf (-36)) (.leaf (-35)))))))) (.branch 55 (.branch 46 (.branch 42 (.branch 40 (.branch 39 (.leaf (-34)) (.leaf (-33))) (.branch 41 (.leaf (-32)) (.leaf (-31)))) (.branch 44 (.branch 43 (.leaf (-30)) (.leaf (-29))) (.branch 45 (.leaf (-28)) (.leaf (-27))))) (.branch 50 (.branch 48 (.branch 47 (.leaf (-26)) (.leaf (-25))) (.branch 49 (.leaf (-24)) (.leaf (-23)))) (.branch 52 (.branch 51 (.leaf (-22)) (.leaf (-21))) (.branch 53 (.leaf (-20)) (.branch 54 (.leaf (-19)) (.leaf (-18))))))) (.branch 63 (.branch 59 (.branch 57 (.branch 56 (.leaf (-17)) (.leaf (-16))) (.branch 58 (.leaf (-15)) (.leaf (-14)))) (.branch 61 (.branch 60 (.leaf (-13)) (.leaf (-12))) (.branch 62 (.leaf (-11)) (.leaf (-10))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (-9)) (.leaf (-8))) (.branch 66 (.leaf (-7)) (.leaf (-6)))) (.branch 69 (.branch 68 (.leaf (-5)) (.leaf (-4))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))))))),
  (.branch 56 (.branch 48 (.branch 44 (.branch 42 (.leaf (-31)) (.branch 43 (.leaf (-30)) (.leaf (-29)))) (.branch 46 (.branch 45 (.leaf (-28)) (.leaf (-27))) (.branch 47 (.leaf (-26)) (.leaf (-25))))) (.branch 52 (.branch 50 (.branch 49 (.leaf (-24)) (.leaf (-23))) (.branch 51 (.leaf (-22)) (.leaf (-21)))) (.branch 54 (.branch 53 (.leaf (-20)) (.leaf (-19))) (.branch 55 (.leaf (-18)) (.leaf (-17)))))) (.branch 64 (.branch 60 (.branch 58 (.branch 57 (.leaf (-16)) (.leaf (-15))) (.branch 59 (.leaf (-14)) (.leaf (-13)))) (.branch 62 (.branch 61 (.leaf (-12)) (.leaf (-11))) (.branch 63 (.leaf (-10)) (.leaf (-9))))) (.branch 68 (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))))]
def witnessD8_130_1029 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (0)))) (.branch 6 (.branch 5 (.leaf (6)) (.leaf (4))) (.branch 7 (.leaf (0)) (.branch 8 (.leaf (3)) (.leaf (1)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (0)) (.leaf (2))) (.branch 12 (.leaf (7)) (.leaf (0)))) (.branch 15 (.branch 14 (.leaf (5)) (.leaf (1))) (.branch 16 (.leaf (0)) (.branch 17 (.leaf (3)) (.leaf (2))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (4)) (.leaf (0)))) (.branch 24 (.branch 23 (.leaf (6)) (.leaf (2))) (.branch 25 (.leaf (0)) (.branch 26 (.leaf (3)) (.leaf (1)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (0)) (.leaf (5))) (.branch 30 (.leaf (7)) (.leaf (0)))) (.branch 33 (.branch 32 (.leaf (2)) (.leaf (1))) (.branch 34 (.leaf (0)) (.branch 35 (.leaf (3)) (.leaf (4)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (0)))) (.branch 42 (.branch 41 (.leaf (6)) (.leaf (5))) (.branch 43 (.leaf (0)) (.branch 44 (.leaf (3)) (.leaf (1)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (0)) (.leaf (2))) (.branch 48 (.leaf (7)) (.leaf (0)))) (.branch 51 (.branch 50 (.leaf (4)) (.leaf (1))) (.branch 52 (.leaf (0)) (.branch 53 (.leaf (3)) (.leaf (2))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (5)) (.leaf (0)))) (.branch 60 (.branch 59 (.leaf (6)) (.leaf (2))) (.branch 61 (.leaf (0)) (.branch 62 (.leaf (3)) (.leaf (1)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (0)) (.leaf (4))) (.branch 66 (.leaf (7)) (.leaf (0)))) (.branch 69 (.branch 68 (.leaf (2)) (.leaf (1))) (.branch 70 (.leaf (0)) (.branch 71 (.leaf (3)) (.leaf (5)))))))))
  code := certificateD8_1029
  counts := ![(.branch 34 (.branch 16 (.branch 7 (.branch 1 (.leaf (0)) (.branch 4 (.leaf (1)) (.leaf (2)))) (.branch 10 (.leaf (3)) (.branch 13 (.leaf (4)) (.leaf (5))))) (.branch 25 (.branch 19 (.leaf (6)) (.branch 22 (.leaf (7)) (.leaf (8)))) (.branch 28 (.leaf (9)) (.branch 31 (.leaf (10)) (.leaf (11)))))) (.branch 52 (.branch 43 (.branch 37 (.leaf (12)) (.branch 40 (.leaf (13)) (.leaf (14)))) (.branch 46 (.leaf (15)) (.branch 49 (.leaf (16)) (.leaf (17))))) (.branch 61 (.branch 55 (.leaf (18)) (.branch 58 (.leaf (19)) (.leaf (20)))) (.branch 67 (.branch 64 (.leaf (21)) (.leaf (22))) (.branch 70 (.leaf (23)) (.leaf (24))))))),
  (.branch 33 (.branch 15 (.branch 2 (.leaf (0)) (.branch 9 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 27 (.leaf (4)) (.leaf (5))))) (.branch 51 (.branch 38 (.leaf (6)) (.branch 45 (.leaf (7)) (.leaf (8)))) (.branch 63 (.branch 56 (.leaf (9)) (.leaf (10))) (.branch 69 (.leaf (11)) (.leaf (12)))))),
  (.branch 32 (.branch 11 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 18 (.leaf (2)) (.branch 24 (.leaf (3)) (.leaf (4))))) (.branch 54 (.branch 39 (.leaf (5)) (.branch 47 (.leaf (6)) (.leaf (7)))) (.branch 60 (.leaf (8)) (.branch 68 (.leaf (9)) (.leaf (10)))))),
  (.branch 35 (.branch 17 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 26 (.leaf (2)) (.leaf (3)))) (.branch 53 (.branch 44 (.leaf (4)) (.leaf (5))) (.branch 62 (.leaf (6)) (.branch 71 (.leaf (7)) (.leaf (8)))))),
  (.branch 36 (.branch 6 (.leaf (0)) (.branch 21 (.leaf (1)) (.leaf (2)))) (.branch 50 (.leaf (3)) (.branch 65 (.leaf (4)) (.leaf (5))))),
  (.branch 42 (.branch 14 (.leaf (0)) (.branch 29 (.leaf (1)) (.leaf (2)))) (.branch 57 (.leaf (3)) (.branch 72 (.leaf (4)) (.leaf (5))))),
  (.branch 23 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 41 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 30 (.branch 12 (.leaf (0)) (.leaf (1))) (.branch 48 (.leaf (2)) (.branch 66 (.leaf (3)) (.leaf (4)))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-2))),
  (.branch 2 (.leaf (0)) (.leaf (-4))),
  (.branch 24 (.branch 3 (.leaf (0)) (.leaf (-13))) (.branch 60 (.leaf (-16)) (.leaf (-18)))),
  (.branch 8 (.leaf (0)) (.leaf (-1))),
  (.branch 6 (.leaf (0)) (.leaf (-17))),
  (.branch 14 (.leaf (0)) (.branch 42 (.leaf (-1)) (.leaf (-3)))),
  (.branch 5 (.leaf (0)) (.leaf (-13))),
  (.branch 12 (.leaf (0)) (.leaf (-6)))]
  high := ![(.branch 71 (.leaf (-2)) (.leaf (-1))),
  (.branch 70 (.branch 57 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 69 (.branch 61 (.leaf (-18)) (.leaf (-16))) (.branch 70 (.leaf (-13)) (.branch 71 (.leaf (-10)) (.leaf (-7))))),
  (.leaf (-1)),
  (.branch 67 (.branch 51 (.branch 7 (.leaf (-17)) (.leaf (-16))) (.branch 66 (.leaf (-15)) (.leaf (-13)))) (.branch 69 (.branch 68 (.leaf (-11)) (.leaf (-9))) (.branch 70 (.leaf (-7)) (.branch 71 (.leaf (-5)) (.leaf (-3)))))),
  (.branch 43 (.leaf (-3)) (.branch 58 (.leaf (-2)) (.leaf (0)))),
  (.branch 65 (.branch 62 (.branch 60 (.leaf (-13)) (.branch 61 (.leaf (-12)) (.leaf (-11)))) (.branch 63 (.leaf (-10)) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))))]
def witnessD8_130_1030 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (3)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (2)) (.branch 8 (.leaf (6)) (.leaf (0)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (1)) (.leaf (4))) (.branch 12 (.leaf (2)) (.leaf (0)))) (.branch 15 (.branch 14 (.leaf (1)) (.leaf (2))) (.branch 16 (.leaf (5)) (.branch 17 (.leaf (0)) (.leaf (1))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (2)) (.leaf (7))) (.branch 21 (.leaf (0)) (.leaf (1)))) (.branch 24 (.branch 23 (.leaf (3)) (.leaf (2))) (.branch 25 (.leaf (0)) (.branch 26 (.leaf (1)) (.leaf (2)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (4)) (.leaf (0))) (.branch 30 (.leaf (1)) (.leaf (2)))) (.branch 33 (.branch 32 (.leaf (6)) (.leaf (0))) (.branch 34 (.leaf (1)) (.branch 35 (.leaf (5)) (.leaf (2)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (3)))) (.branch 42 (.branch 41 (.leaf (0)) (.leaf (1))) (.branch 43 (.leaf (2)) (.branch 44 (.leaf (7)) (.leaf (0)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (1)) (.leaf (4))) (.branch 48 (.leaf (2)) (.leaf (0)))) (.branch 51 (.branch 50 (.leaf (1)) (.leaf (2))) (.branch 52 (.leaf (5)) (.branch 53 (.leaf (0)) (.leaf (1))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (2)) (.leaf (6))) (.branch 57 (.leaf (0)) (.leaf (1)))) (.branch 60 (.branch 59 (.leaf (3)) (.leaf (2))) (.branch 61 (.leaf (0)) (.branch 62 (.leaf (1)) (.leaf (2)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (4)) (.leaf (0))) (.branch 66 (.leaf (1)) (.leaf (2)))) (.branch 69 (.branch 68 (.leaf (7)) (.leaf (0))) (.branch 70 (.leaf (1)) (.branch 71 (.leaf (5)) (.leaf (2)))))))))
  code := certificateD8_1030
  counts := ![(.branch 33 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 21 (.branch 17 (.leaf (4)) (.leaf (5))) (.branch 25 (.leaf (6)) (.branch 29 (.leaf (7)) (.leaf (8)))))) (.branch 53 (.branch 41 (.branch 37 (.leaf (9)) (.leaf (10))) (.branch 45 (.leaf (11)) (.branch 49 (.leaf (12)) (.leaf (13))))) (.branch 61 (.branch 57 (.leaf (14)) (.leaf (15))) (.branch 65 (.leaf (16)) (.branch 69 (.leaf (17)) (.leaf (18))))))),
  (.branch 34 (.branch 14 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 10 (.leaf (2)) (.leaf (3)))) (.branch 22 (.branch 18 (.leaf (4)) (.leaf (5))) (.branch 26 (.leaf (6)) (.branch 30 (.leaf (7)) (.leaf (8)))))) (.branch 54 (.branch 42 (.branch 38 (.leaf (9)) (.leaf (10))) (.branch 46 (.leaf (11)) (.branch 50 (.leaf (12)) (.leaf (13))))) (.branch 62 (.branch 58 (.leaf (14)) (.leaf (15))) (.branch 66 (.leaf (16)) (.branch 70 (.leaf (17)) (.leaf (18))))))),
  (.branch 36 (.branch 15 (.branch 7 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 12 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 19 (.leaf (4)) (.leaf (5))) (.branch 27 (.leaf (6)) (.branch 31 (.leaf (7)) (.leaf (8)))))) (.branch 55 (.branch 43 (.branch 39 (.leaf (9)) (.leaf (10))) (.branch 48 (.leaf (11)) (.branch 51 (.leaf (12)) (.leaf (13))))) (.branch 63 (.branch 60 (.leaf (14)) (.leaf (15))) (.branch 67 (.leaf (16)) (.branch 72 (.leaf (17)) (.leaf (18))))))),
  (.branch 23 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 40 (.leaf (2)) (.branch 59 (.leaf (3)) (.leaf (4))))),
  (.branch 28 (.branch 11 (.leaf (0)) (.leaf (1))) (.branch 47 (.leaf (2)) (.branch 64 (.leaf (3)) (.leaf (4))))),
  (.branch 35 (.branch 16 (.leaf (0)) (.leaf (1))) (.branch 52 (.leaf (2)) (.branch 71 (.leaf (3)) (.leaf (4))))),
  (.branch 32 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 56 (.leaf (2)) (.leaf (3)))),
  (.branch 44 (.branch 20 (.leaf (0)) (.leaf (1))) (.branch 68 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-3))),
  (.branch 2 (.leaf (0)) (.leaf (-2))),
  (.branch 3 (.leaf (0)) (.leaf (-1))),
  (.branch 4 (.leaf (0)) (.leaf (-14))),
  (.branch 11 (.leaf (0)) (.branch 28 (.leaf (-7)) (.leaf (-8)))),
  (.branch 16 (.leaf (0)) (.leaf (-2))),
  (.branch 8 (.leaf (0)) (.leaf (-16))),
  (.branch 20 (.leaf (0)) (.leaf (-4)))]
  high := ![(.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 71 (.leaf (-2)) (.leaf (-1))),
  (.branch 68 (.leaf (-1)) (.leaf (0))),
  (.branch 65 (.branch 61 (.branch 41 (.leaf (-14)) (.branch 60 (.leaf (-13)) (.leaf (-12)))) (.branch 63 (.branch 62 (.leaf (-11)) (.leaf (-10))) (.branch 64 (.leaf (-9)) (.leaf (-8))))) (.branch 68 (.branch 66 (.leaf (-7)) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 68 (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 53 (.leaf (-2)) (.leaf (-1))),
  (.branch 64 (.branch 60 (.branch 58 (.branch 57 (.leaf (-16)) (.leaf (-15))) (.branch 59 (.leaf (-14)) (.leaf (-13)))) (.branch 62 (.branch 61 (.leaf (-12)) (.leaf (-11))) (.branch 63 (.leaf (-10)) (.leaf (-9))))) (.branch 68 (.branch 66 (.branch 65 (.leaf (-8)) (.leaf (-7))) (.branch 67 (.leaf (-6)) (.leaf (-5)))) (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1))))]
def witnessD8_130_1031 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (3)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (1))) (.branch 7 (.leaf (4)) (.branch 8 (.leaf (6)) (.leaf (0)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (2)) (.leaf (1))) (.branch 12 (.leaf (0)) (.leaf (3)))) (.branch 15 (.branch 14 (.leaf (5)) (.leaf (1))) (.branch 16 (.leaf (0)) (.branch 17 (.leaf (7)) (.leaf (2))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (0)) (.leaf (1))) (.branch 21 (.leaf (4)) (.leaf (3)))) (.branch 24 (.branch 23 (.leaf (0)) (.leaf (1))) (.branch 25 (.leaf (2)) (.branch 26 (.leaf (6)) (.leaf (0)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (1)) (.leaf (5))) (.branch 30 (.leaf (0)) (.leaf (3)))) (.branch 33 (.branch 32 (.leaf (2)) (.leaf (1))) (.branch 34 (.leaf (0)) (.branch 35 (.leaf (7)) (.leaf (4)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (3)))) (.branch 42 (.branch 41 (.leaf (0)) (.leaf (1))) (.branch 43 (.leaf (5)) (.branch 44 (.leaf (6)) (.leaf (0)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (2)) (.leaf (1))) (.branch 48 (.leaf (0)) (.leaf (3)))) (.branch 51 (.branch 50 (.leaf (4)) (.leaf (1))) (.branch 52 (.leaf (0)) (.branch 53 (.leaf (7)) (.leaf (2))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (0)) (.leaf (1))) (.branch 57 (.leaf (5)) (.leaf (3)))) (.branch 60 (.branch 59 (.leaf (0)) (.leaf (1))) (.branch 61 (.leaf (2)) (.branch 62 (.leaf (6)) (.leaf (0)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (1)) (.leaf (4))) (.branch 66 (.leaf (0)) (.leaf (3)))) (.branch 69 (.branch 68 (.leaf (2)) (.leaf (1))) (.branch 70 (.leaf (0)) (.branch 71 (.leaf (7)) (.leaf (5)))))))))
  code := certificateD8_1031
  counts := ![(.branch 34 (.branch 16 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.branch 12 (.leaf (3)) (.leaf (4))))) (.branch 23 (.branch 19 (.leaf (5)) (.leaf (6))) (.branch 27 (.leaf (7)) (.branch 30 (.leaf (8)) (.leaf (9)))))) (.branch 52 (.branch 41 (.branch 37 (.leaf (10)) (.leaf (11))) (.branch 45 (.leaf (12)) (.branch 48 (.leaf (13)) (.leaf (14))))) (.branch 63 (.branch 55 (.leaf (15)) (.branch 59 (.leaf (16)) (.leaf (17)))) (.branch 66 (.leaf (18)) (.branch 70 (.leaf (19)) (.leaf (20))))))),
  (.branch 33 (.branch 15 (.branch 6 (.branch 2 (.leaf (0)) (.leaf (1))) (.branch 11 (.leaf (2)) (.leaf (3)))) (.branch 24 (.branch 20 (.leaf (4)) (.leaf (5))) (.branch 28 (.leaf (6)) (.leaf (7))))) (.branch 51 (.branch 42 (.branch 38 (.leaf (8)) (.leaf (9))) (.branch 47 (.leaf (10)) (.leaf (11)))) (.branch 60 (.branch 56 (.leaf (12)) (.leaf (13))) (.branch 64 (.leaf (14)) (.branch 69 (.leaf (15)) (.leaf (16))))))),
  (.branch 32 (.branch 10 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 18 (.leaf (2)) (.branch 25 (.leaf (3)) (.leaf (4))))) (.branch 54 (.branch 39 (.leaf (5)) (.branch 46 (.leaf (6)) (.leaf (7)))) (.branch 61 (.leaf (8)) (.branch 68 (.leaf (9)) (.leaf (10)))))),
  (.branch 31 (.branch 13 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 22 (.leaf (2)) (.leaf (3)))) (.branch 49 (.branch 40 (.leaf (4)) (.leaf (5))) (.branch 58 (.leaf (6)) (.branch 67 (.leaf (7)) (.leaf (8)))))),
  (.branch 36 (.branch 7 (.leaf (0)) (.branch 21 (.leaf (1)) (.leaf (2)))) (.branch 50 (.leaf (3)) (.branch 65 (.leaf (4)) (.leaf (5))))),
  (.branch 43 (.branch 14 (.leaf (0)) (.branch 29 (.leaf (1)) (.leaf (2)))) (.branch 57 (.leaf (3)) (.branch 72 (.leaf (4)) (.leaf (5))))),
  (.branch 26 (.branch 8 (.leaf (0)) (.leaf (1))) (.branch 44 (.leaf (2)) (.branch 62 (.leaf (3)) (.leaf (4))))),
  (.branch 35 (.branch 17 (.leaf (0)) (.leaf (1))) (.branch 53 (.leaf (2)) (.branch 71 (.leaf (3)) (.leaf (4)))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-13))),
  (.branch 6 (.branch 2 (.leaf (0)) (.leaf (-5))) (.branch 28 (.leaf (-6)) (.leaf (-7)))),
  (.branch 3 (.leaf (0)) (.branch 10 (.leaf (-21)) (.leaf (-22)))),
  (.branch 4 (.leaf (0)) (.leaf (-5))),
  (.branch 7 (.leaf (0)) (.branch 21 (.leaf (-37)) (.leaf (-39)))),
  (.branch 14 (.leaf (0)) (.branch 57 (.leaf (-2)) (.leaf (-3)))),
  (.branch 8 (.leaf (0)) (.leaf (-10))),
  (.branch 17 (.leaf (0)) (.leaf (-1)))]
  high := ![(.branch 67 (.branch 56 (.leaf (-13)) (.leaf (-12))) (.branch 71 (.leaf (-10)) (.leaf (-5)))),
  (.branch 70 (.branch 65 (.leaf (-7)) (.leaf (-6))) (.branch 71 (.leaf (-4)) (.leaf (-2)))),
  (.branch 69 (.branch 47 (.leaf (-22)) (.leaf (-20))) (.branch 70 (.leaf (-15)) (.branch 71 (.leaf (-10)) (.leaf (-5))))),
  (.branch 69 (.branch 68 (.leaf (-5)) (.leaf (-4))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))),
  (.branch 67 (.branch 51 (.branch 22 (.leaf (-39)) (.leaf (-38))) (.branch 66 (.leaf (-35)) (.leaf (-30)))) (.branch 69 (.branch 68 (.leaf (-25)) (.leaf (-20))) (.branch 70 (.leaf (-15)) (.branch 71 (.leaf (-10)) (.leaf (-5)))))),
  (.branch 58 (.leaf (-3)) (.leaf (0))),
  (.branch 67 (.branch 64 (.branch 63 (.leaf (-10)) (.leaf (-9))) (.branch 65 (.leaf (-8)) (.branch 66 (.leaf (-7)) (.leaf (-6))))) (.branch 69 (.branch 68 (.leaf (-5)) (.leaf (-4))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))))),
  (.leaf (-1))]
def witnessD8_130_1032 : CycleWitness 8 where
  length := 72
  word := (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 3 (.leaf (2)) (.leaf (3)))) (.branch 6 (.branch 5 (.leaf (0)) (.leaf (6))) (.branch 7 (.leaf (4)) (.branch 8 (.leaf (1)) (.leaf (0)))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (2)) (.leaf (5))) (.branch 12 (.leaf (3)) (.leaf (0)))) (.branch 15 (.branch 14 (.leaf (1)) (.leaf (4))) (.branch 16 (.leaf (2)) (.branch 17 (.leaf (0)) (.leaf (7))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (3)) (.leaf (1))) (.branch 21 (.leaf (0)) (.leaf (4)))) (.branch 24 (.branch 23 (.leaf (5)) (.leaf (2))) (.branch 25 (.leaf (0)) (.branch 26 (.leaf (1)) (.leaf (3)))))) (.branch 31 (.branch 29 (.branch 28 (.leaf (4)) (.leaf (0))) (.branch 30 (.leaf (6)) (.leaf (2)))) (.branch 33 (.branch 32 (.leaf (1)) (.leaf (0))) (.branch 34 (.leaf (3)) (.branch 35 (.leaf (5)) (.leaf (4)))))))) (.branch 54 (.branch 45 (.branch 40 (.branch 38 (.branch 37 (.leaf (0)) (.leaf (1))) (.branch 39 (.leaf (2)) (.leaf (3)))) (.branch 42 (.branch 41 (.leaf (0)) (.leaf (7))) (.branch 43 (.leaf (4)) (.branch 44 (.leaf (1)) (.leaf (0)))))) (.branch 49 (.branch 47 (.branch 46 (.leaf (2)) (.leaf (5))) (.branch 48 (.leaf (3)) (.leaf (0)))) (.branch 51 (.branch 50 (.leaf (1)) (.leaf (4))) (.branch 52 (.leaf (2)) (.branch 53 (.leaf (0)) (.leaf (6))))))) (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (3)) (.leaf (1))) (.branch 57 (.leaf (0)) (.leaf (4)))) (.branch 60 (.branch 59 (.leaf (5)) (.leaf (2))) (.branch 61 (.leaf (0)) (.branch 62 (.leaf (1)) (.leaf (3)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (4)) (.leaf (0))) (.branch 66 (.leaf (7)) (.leaf (2)))) (.branch 69 (.branch 68 (.leaf (1)) (.leaf (0))) (.branch 70 (.leaf (3)) (.branch 71 (.leaf (5)) (.leaf (4)))))))))
  code := certificateD8_1032
  counts := ![(.branch 33 (.branch 13 (.branch 5 (.branch 1 (.leaf (0)) (.leaf (1))) (.branch 9 (.leaf (2)) (.leaf (3)))) (.branch 21 (.branch 17 (.leaf (4)) (.leaf (5))) (.branch 25 (.leaf (6)) (.branch 29 (.leaf (7)) (.leaf (8)))))) (.branch 53 (.branch 41 (.branch 37 (.leaf (9)) (.leaf (10))) (.branch 45 (.leaf (11)) (.branch 49 (.leaf (12)) (.leaf (13))))) (.branch 61 (.branch 57 (.leaf (14)) (.leaf (15))) (.branch 65 (.leaf (16)) (.branch 69 (.leaf (17)) (.leaf (18))))))),
  (.branch 32 (.branch 14 (.branch 2 (.leaf (0)) (.branch 8 (.leaf (1)) (.leaf (2)))) (.branch 20 (.leaf (3)) (.branch 26 (.leaf (4)) (.leaf (5))))) (.branch 50 (.branch 38 (.leaf (6)) (.branch 44 (.leaf (7)) (.leaf (8)))) (.branch 62 (.branch 56 (.leaf (9)) (.leaf (10))) (.branch 68 (.leaf (11)) (.leaf (12)))))),
  (.branch 31 (.branch 10 (.branch 3 (.leaf (0)) (.leaf (1))) (.branch 16 (.leaf (2)) (.branch 24 (.leaf (3)) (.leaf (4))))) (.branch 52 (.branch 39 (.leaf (5)) (.branch 46 (.leaf (6)) (.leaf (7)))) (.branch 60 (.leaf (8)) (.branch 67 (.leaf (9)) (.leaf (10)))))),
  (.branch 34 (.branch 12 (.branch 4 (.leaf (0)) (.leaf (1))) (.branch 19 (.leaf (2)) (.branch 27 (.leaf (3)) (.leaf (4))))) (.branch 55 (.branch 40 (.leaf (5)) (.branch 48 (.leaf (6)) (.leaf (7)))) (.branch 63 (.leaf (8)) (.branch 70 (.leaf (9)) (.leaf (10)))))),
  (.branch 36 (.branch 15 (.branch 7 (.leaf (0)) (.leaf (1))) (.branch 22 (.leaf (2)) (.branch 28 (.leaf (3)) (.leaf (4))))) (.branch 58 (.branch 43 (.leaf (5)) (.branch 51 (.leaf (6)) (.leaf (7)))) (.branch 64 (.leaf (8)) (.branch 72 (.leaf (9)) (.leaf (10)))))),
  (.branch 35 (.branch 11 (.leaf (0)) (.branch 23 (.leaf (1)) (.leaf (2)))) (.branch 59 (.branch 47 (.leaf (3)) (.leaf (4))) (.branch 71 (.leaf (5)) (.leaf (6))))),
  (.branch 30 (.branch 6 (.leaf (0)) (.leaf (1))) (.branch 54 (.leaf (2)) (.leaf (3)))),
  (.branch 42 (.branch 18 (.leaf (0)) (.leaf (1))) (.branch 66 (.leaf (2)) (.leaf (3))))]
  low := ![(.branch 1 (.leaf (0)) (.leaf (-3))),
  (.branch 2 (.leaf (0)) (.leaf (-4))),
  (.branch 10 (.branch 3 (.leaf (0)) (.leaf (-13))) (.branch 16 (.leaf (-14)) (.branch 52 (.leaf (-18)) (.leaf (-20))))),
  (.branch 4 (.leaf (0)) (.branch 40 (.leaf (-10)) (.leaf (-12)))),
  (.branch 28 (.branch 7 (.leaf (0)) (.leaf (-1))) (.branch 64 (.leaf (-4)) (.leaf (-6)))),
  (.branch 11 (.leaf (0)) (.leaf (-1))),
  (.branch 6 (.leaf (0)) (.leaf (-18))),
  (.branch 18 (.leaf (0)) (.leaf (-6)))]
  high := ![(.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 70 (.branch 69 (.leaf (-4)) (.leaf (-3))) (.branch 71 (.leaf (-2)) (.leaf (-1)))),
  (.branch 69 (.branch 53 (.leaf (-20)) (.branch 68 (.leaf (-19)) (.leaf (-16)))) (.branch 70 (.leaf (-13)) (.branch 71 (.leaf (-10)) (.leaf (-7))))),
  (.branch 56 (.branch 41 (.leaf (-12)) (.leaf (-11))) (.branch 71 (.leaf (-10)) (.leaf (-7)))),
  (.branch 65 (.leaf (-6)) (.branch 66 (.leaf (-3)) (.leaf (0)))),
  (.leaf (-1)),
  (.branch 63 (.branch 58 (.branch 56 (.branch 55 (.leaf (-18)) (.leaf (-17))) (.branch 57 (.leaf (-16)) (.leaf (-15)))) (.branch 60 (.branch 59 (.leaf (-14)) (.leaf (-13))) (.branch 61 (.leaf (-12)) (.branch 62 (.leaf (-11)) (.leaf (-10)))))) (.branch 67 (.branch 65 (.branch 64 (.leaf (-9)) (.leaf (-8))) (.branch 66 (.leaf (-7)) (.leaf (-6)))) (.branch 69 (.branch 68 (.leaf (-5)) (.leaf (-4))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1))))))),
  (.branch 69 (.branch 67 (.leaf (-6)) (.branch 68 (.leaf (-5)) (.leaf (-4)))) (.branch 70 (.leaf (-3)) (.branch 71 (.leaf (-2)) (.leaf (-1)))))]
def witnessD8_130 : Fin 13 → CycleWitness 8 := ![witnessD8_130_1020, witnessD8_130_1021, witnessD8_130_1022, witnessD8_130_1023, witnessD8_130_1024, witnessD8_130_1025, witnessD8_130_1026, witnessD8_130_1027, witnessD8_130_1028, witnessD8_130_1029, witnessD8_130_1030, witnessD8_130_1031, witnessD8_130_1032]
end RealPinwheel.FiveSixths


