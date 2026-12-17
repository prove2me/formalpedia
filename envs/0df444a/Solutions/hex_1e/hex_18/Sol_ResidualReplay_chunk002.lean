-- Prove2me | solution 1 for ResidualReplay.chunk002
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T16:44:48.313362+00:00
-- url     : https://prove2.me/submissions/36659003-8702-4641-9395-1d932bb091dd

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r27597 : OptReplay.Span certDb 27597 27598 :=
  OptReplay.advanceRup certDb 27597 [(11401,81), (11474,73), (11551,49), (11556,41), (7303,512)] (by decide +kernel)
private theorem r27598 : OptReplay.Span certDb 27598 27599 :=
  OptReplay.advanceRup certDb 27598 [(12037,81), (12130,49), (12137,41), (12067,73), (7303,512)] (by decide +kernel)
private theorem r27599 : OptReplay.Span certDb 27599 27600 :=
  OptReplay.advanceRup certDb 27599 [(26664,377), (4935,289), (7524,504), (7478,416), (23596,512)] (by decide +kernel)
private theorem r27600 : OptReplay.Span certDb 27600 27601 :=
  OptReplay.advanceRup certDb 27600 [(726,305), (21379,432), (62,465), (23596,417), (1695,457), (1701,425), (7478,288), (7508,328), (5192,297), (5045,337), (21414,512)] (by decide +kernel)
private theorem r27601 : OptReplay.Span certDb 27601 27602 :=
  OptReplay.advanceRup certDb 27601 [(25129,7), (3760,287), (3744,351), (24507,327), (447,359), (26669,383), (7459,262), (3749,343), (3758,311), (26668,279), (7336,102), (25744,111), (27465,127), (6903,23), (6901,47), (13946,378), (7309,62), (423,339), (6886,71), (16543,512)] (by decide +kernel)
private theorem r27602 : OptReplay.Span certDb 27602 27603 :=
  OptReplay.advanceRup certDb 27602 [(25129,7), (3749,343), (3758,311), (3760,287), (447,359), (27601,354), (4649,339), (418,379), (7328,86), (13946,126), (27491,71), (26613,512)] (by decide +kernel)
private theorem r27603 : OptReplay.Span certDb 27603 27604 :=
  OptReplay.advanceRup certDb 27603 [(3749,343), (3760,287), (447,359), (25129,7), (27602,314), (426,379), (5025,339), (4671,355), (13946,126), (7328,86), (7336,102), (6265,512)] (by decide +kernel)
private theorem r27604 : OptReplay.Span certDb 27604 27605 :=
  OptReplay.advanceRup certDb 27604 [(3760,287), (3744,351), (24507,327), (3749,343), (3758,311), (447,359), (26668,279), (27603,55), (7312,306), (571,355), (650,339), (3606,379), (7336,102), (7328,86), (25334,7), (13946,126), (6282,23), (6264,71), (16543,512)] (by decide +kernel)
private theorem r27605 : OptReplay.Span certDb 27605 27606 :=
  OptReplay.advanceRup certDb 27605 [(3760,287), (3744,351), (24507,327), (3749,343), (3758,311), (447,359), (27604,274), (25076,267), (724,307), (3612,379), (5321,291), (712,315), (5036,339), (24548,7), (7312,54), (7482,322), (7328,86), (13946,126), (27462,23), (24581,71), (26613,512)] (by decide +kernel)
private theorem r27606 : OptReplay.Span certDb 27606 27607 :=
  OptReplay.advanceRup certDb 27606 [(25076,267), (724,307), (7450,290), (7312,54), (4683,355), (6901,103), (7336,512)] (by decide +kernel)
private theorem r27607 : OptReplay.Span certDb 27607 27608 :=
  OptReplay.advanceRup certDb 27607 [(1216,39), (6901,103), (7246,23), (6569,119), (1172,87), (1200,63), (7336,354), (7328,338), (13961,314), (3995,371), (4673,291), (13971,512)] (by decide +kernel)
private theorem r27608 : OptReplay.Span certDb 27608 27609 :=
  OptReplay.advanceRup certDb 27608 [(7305,46), (1216,39), (27606,275), (27607,55), (7312,306), (571,355), (7336,102), (6280,127), (6515,119), (6891,71), (17282,7), (7319,322), (13946,378), (5237,291), (3495,371), (13971,512)] (by decide +kernel)
private theorem r27609 : OptReplay.Span certDb 27609 27610 :=
  OptReplay.advanceRup certDb 27609 [(3760,287), (3744,351), (24507,327), (510,303), (3749,343), (3758,311), (26668,279), (24879,271), (447,359), (27608,298), (27604,274), (27605,346), (25076,267), (724,307), (3612,379), (5036,339), (24548,7), (4872,323), (7312,54), (7328,86), (13946,126), (7319,70), (6265,103), (24585,512)] (by decide +kernel)
private theorem r27610 : OptReplay.Span certDb 27610 27611 :=
  OptReplay.advanceRup certDb 27610 [(1133,103), (7248,39), (7092,87), (6571,119), (7336,354), (7328,338), (4650,291), (3994,371), (13971,512)] (by decide +kernel)
private theorem r27611 : OptReplay.Span certDb 27611 27612 :=
  OptReplay.advanceRup certDb 27611 [(27610,55), (7312,306), (650,339), (3607,379), (5235,323), (7328,86), (7452,354), (7319,70), (24584,512)] (by decide +kernel)
private theorem r27612 : OptReplay.Span certDb 27612 27613 :=
  OptReplay.advanceRup certDb 27612 [(1224,23), (7328,86), (25334,7), (7083,71), (16543,512)] (by decide +kernel)
private theorem r27613 : OptReplay.Span certDb 27613 27614 :=
  OptReplay.advanceRup certDb 27613 [(27611,275), (27612,338), (22783,354), (3994,371), (4648,291), (650,307), (7312,54), (7248,39), (6571,119), (13971,512)] (by decide +kernel)
private theorem r27614 : OptReplay.Span certDb 27614 27615 :=
  OptReplay.advanceRup certDb 27614 [(22796,80), (18581,33), (26722,512)] (by decide +kernel)
private theorem r27615 : OptReplay.Span certDb 27615 27616 :=
  OptReplay.advanceRup certDb 27615 [(4296,277), (4288,333), (1232,16), (1247,72), (19040,120), (24345,512)] (by decide +kernel)
private theorem r27616 : OptReplay.Span certDb 27616 27617 :=
  OptReplay.advanceRup certDb 27616 [(27615,293), (1238,32), (18288,17), (25613,41), (1232,276), (4289,333), (3374,381), (1247,72), (8887,120), (9230,512)] (by decide +kernel)
private theorem r27617 : OptReplay.Span certDb 27617 27618 :=
  OptReplay.advanceRup certDb 27617 [(25375,49), (19091,17), (23976,73), (20224,25), (1232,276), (1247,332), (24999,285), (4313,309), (8884,512)] (by decide +kernel)
private theorem r27618 : OptReplay.Span certDb 27618 27619 :=
  OptReplay.advanceRup certDb 27618 [(27617,89), (1253,348), (27615,293), (27616,300), (1238,32), (27584,277), (18288,17), (1232,512)] (by decide +kernel)
private theorem r27619 : OptReplay.Span certDb 27619 27620 :=
  OptReplay.advanceRup certDb 27619 [(27618,57), (1244,316), (25167,277), (398,381), (1232,16), (18288,33), (1238,292), (25284,349), (3869,373), (7514,512)] (by decide +kernel)
private theorem r27620 : OptReplay.Span certDb 27620 27621 :=
  OptReplay.advanceRup certDb 27620 [(1250,80), (27619,512)] (by decide +kernel)
private theorem r27621 : OptReplay.Span certDb 27621 27622 :=
  OptReplay.advanceRup certDb 27621 [(20,509), (98,405), (87,493), (7563,428), (24508,512)] (by decide +kernel)
private theorem r27622 : OptReplay.Span certDb 27622 27623 :=
  OptReplay.advanceRup certDb 27622 [(89,485), (19952,512)] (by decide +kernel)
private theorem r27623 : OptReplay.Span certDb 27623 27624 :=
  OptReplay.advanceRup certDb 27623 [(25985,502), (76,512)] (by decide +kernel)
private theorem r27624 : OptReplay.Span certDb 27624 27625 :=
  OptReplay.advanceRup certDb 27624 [(26668,367), (460,271), (720,287), (698,319), (23625,383), (450,359), (17624,327), (19512,263), (25263,335), (7507,512)] (by decide +kernel)
private theorem r27625 : OptReplay.Span certDb 27625 27626 :=
  OptReplay.advanceRup certDb 27625 [(450,359), (3843,263), (3225,383), (7459,512)] (by decide +kernel)
private theorem r27626 : OptReplay.Span certDb 27626 27627 :=
  OptReplay.advanceRup certDb 27626 [(2712,407), (215,399), (2200,495), (7544,512)] (by decide +kernel)
private theorem r27627 : OptReplay.Span certDb 27627 27628 :=
  OptReplay.advanceRup certDb 27627 [(3762,367), (22135,326), (4951,512)] (by decide +kernel)
private theorem r27628 : OptReplay.Span certDb 27628 27629 :=
  OptReplay.advanceRup certDb 27628 [(24339,421), (24334,512)] (by decide +kernel)
private theorem r27629 : OptReplay.Span certDb 27629 27630 :=
  OptReplay.advanceRup certDb 27629 [(23643,436), (2285,453), (19002,512)] (by decide +kernel)
private theorem r27630 : OptReplay.Span certDb 27630 27631 :=
  OptReplay.advanceRup certDb 27630 [(24358,445), (20064,452), (139,461), (2296,469), (27563,512)] (by decide +kernel)
private theorem r27631 : OptReplay.Span certDb 27631 27632 :=
  OptReplay.advanceRup certDb 27631 [(302,391), (27433,447), (132,495), (7453,260), (7501,316), (7521,364), (4305,512)] (by decide +kernel)
private theorem r27632 : OptReplay.Span certDb 27632 27633 :=
  OptReplay.advanceRup certDb 27632 [(1473,485), (98,501), (225,421), (1482,437), (7554,512)] (by decide +kernel)
private theorem r27633 : OptReplay.Span certDb 27633 27634 :=
  OptReplay.advanceRup certDb 27633 [(26263,447), (7501,316), (4796,349), (7517,478), (211,423), (2199,431), (2201,399), (7535,512)] (by decide +kernel)
private theorem r27634 : OptReplay.Span certDb 27634 27635 :=
  OptReplay.advanceRup certDb 27634 [(7453,260), (406,381), (27633,495), (7521,364), (4266,357), (4305,317), (7519,486), (7501,446), (2508,431), (210,479), (1328,511), (7517,348), (14120,300), (4284,512)] (by decide +kernel)
private theorem r27635 : OptReplay.Span certDb 27635 27636 :=
  OptReplay.advanceRup certDb 27635 [(397,381), (4264,301), (4258,349), (7517,478), (1345,511), (2711,431), (14120,512)] (by decide +kernel)
private theorem r27636 : OptReplay.Span certDb 27636 27637 :=
  OptReplay.advanceRup certDb 27636 [(16942,507), (1236,410), (27421,467), (1251,82), (1157,67), (8897,58), (24803,19), (24390,99), (7019,43), (6792,107), (26183,512)] (by decide +kernel)
private theorem r27637 : OptReplay.Span certDb 27637 27638 :=
  OptReplay.advanceRup certDb 27637 [(1254,90), (27636,26), (27307,59), (21917,114), (1245,442), (24893,512)] (by decide +kernel)
private theorem r27638 : OptReplay.Span certDb 27638 27639 :=
  OptReplay.advanceRup certDb 27638 [(27307,59), (24893,443), (1245,512)] (by decide +kernel)
private theorem r27639 : OptReplay.Span certDb 27639 27640 :=
  OptReplay.advanceRup certDb 27639 [(7562,460), (27638,27), (1236,410), (27421,467), (24194,458), (1251,82), (26809,443), (21306,59), (1245,512)] (by decide +kernel)
private theorem r27640 : OptReplay.Span certDb 27640 27641 :=
  OptReplay.advanceRup certDb 27640 [(27639,115), (1263,498), (103,467), (24256,443), (1251,82), (1245,58), (21945,27), (7018,51), (22983,512)] (by decide +kernel)
private theorem r27641 : OptReplay.Span certDb 27641 27642 :=
  OptReplay.advanceRup certDb 27641 [(350,429), (7562,460), (19377,123), (27637,474), (27640,91), (26597,59), (1245,442), (7298,66), (24256,499), (26607,491), (1263,114), (1260,106), (6592,51), (19510,99), (21339,512)] (by decide +kernel)
private theorem r27642 : OptReplay.Span certDb 27642 27643 :=
  OptReplay.advanceRup certDb 27642 [(1102,51), (1096,99), (23464,58), (1257,482), (27426,83), (21720,443), (1251,466), (27416,512)] (by decide +kernel)
private theorem r27643 : OptReplay.Span certDb 27643 27644 :=
  OptReplay.advanceRup certDb 27643 [(7562,460), (27642,115), (1263,498), (7279,106), (103,467), (25186,426), (2015,459), (19428,58), (22407,512)] (by decide +kernel)
private theorem r27644 : OptReplay.Span certDb 27644 27645 :=
  OptReplay.advanceRup certDb 27644 [(27643,475), (1254,90), (16982,512)] (by decide +kernel)
private theorem r27645 : OptReplay.Span certDb 27645 27646 :=
  OptReplay.advanceRup certDb 27645 [(350,429), (7562,460), (27641,34), (24452,19), (19363,11), (27644,512)] (by decide +kernel)
private theorem r27646 : OptReplay.Span certDb 27646 27647 :=
  OptReplay.advanceRup certDb 27646 [(25633,115), (1163,59), (24447,43), (1263,498), (7279,106), (19428,427), (1242,512)] (by decide +kernel)
private theorem r27647 : OptReplay.Span certDb 27647 27648 :=
  OptReplay.advanceRup certDb 27647 [(7562,460), (24452,19), (19363,11), (27646,91), (1254,474), (234,443), (18475,459), (1245,58), (22407,466), (27415,427), (2590,483), (1242,42), (1257,98), (23571,512)] (by decide +kernel)
private theorem r27648 : OptReplay.Span certDb 27648 27649 :=
  OptReplay.advanceRup certDb 27648 [(7562,460), (26597,59), (1254,474), (1245,442), (234,512)] (by decide +kernel)
private theorem r27649 : OptReplay.Span certDb 27649 27650 :=
  OptReplay.advanceRup certDb 27649 [(1245,442), (234,475), (25311,499), (1263,114), (7571,466), (27638,27), (27415,427), (7287,50), (1242,42), (6638,512)] (by decide +kernel)
private theorem r27650 : OptReplay.Span certDb 27650 27651 :=
  OptReplay.advanceRup certDb 27650 [(24390,99), (1257,482), (102,499), (24394,106), (1263,114), (6581,512)] (by decide +kernel)
private theorem r27651 : OptReplay.Span certDb 27651 27652 :=
  OptReplay.advanceRup certDb 27651 [(27647,35), (27648,90), (27650,59), (1245,442), (27649,18), (25311,499), (1263,114), (6633,67), (24944,107), (22980,512)] (by decide +kernel)
private theorem r27652 : OptReplay.Span certDb 27652 27653 :=
  OptReplay.advanceRup certDb 27652 [(366,413), (23643,477), (19571,469), (26043,512)] (by decide +kernel)
private theorem r27653 : OptReplay.Span certDb 27653 27654 :=
  OptReplay.advanceRup certDb 27653 [(1099,11), (27222,75), (6643,3), (6641,27), (23565,98), (24944,107), (1248,458), (7268,42), (1236,410), (1095,51), (1260,490), (21498,443), (8885,402), (2382,512)] (by decide +kernel)
private theorem r27654 : OptReplay.Span certDb 27654 27655 :=
  OptReplay.advanceRup certDb 27654 [(27653,115), (1263,498), (102,483), (25311,443), (22829,459), (21382,410), (1248,74), (2057,403), (25623,27), (7037,51), (8885,512)] (by decide +kernel)
private theorem r27655 : OptReplay.Span certDb 27655 27656 :=
  OptReplay.advanceRup certDb 27655 [(102,483), (25311,443), (22829,459), (25255,395), (21382,410), (1248,74), (2057,403), (26540,43), (26425,490), (1242,426), (1992,512)] (by decide +kernel)
private theorem r27656 : OptReplay.Span certDb 27656 27657 :=
  OptReplay.advanceRup certDb 27656 [(1263,114), (27654,19), (27222,75), (1248,458), (18475,475), (22411,42), (7571,466), (6582,107), (6638,51), (24967,98), (23247,512)] (by decide +kernel)
private theorem r27657 : OptReplay.Span certDb 27657 27658 :=
  OptReplay.advanceRup certDb 27657 [(27655,499), (1263,114), (27656,58), (6606,99), (6635,51), (27307,27), (26064,512)] (by decide +kernel)
private theorem r27658 : OptReplay.Span certDb 27658 27659 :=
  OptReplay.advanceRup certDb 27658 [(23230,466), (2357,403), (2334,483), (2364,427), (25842,43), (1242,512)] (by decide +kernel)
private theorem r27659 : OptReplay.Span certDb 27659 27660 :=
  OptReplay.advanceRup certDb 27659 [(24950,59), (23658,512)] (by decide +kernel)
private theorem r27660 : OptReplay.Span certDb 27660 27661 :=
  OptReplay.advanceRup certDb 27660 [(27657,91), (1254,474), (234,443), (18475,459), (1248,74), (27658,491), (1260,106), (7561,426), (1121,11), (20412,99), (27659,115), (2808,411), (7297,50), (1236,26), (27405,512)] (by decide +kernel)
private theorem r27661 : OptReplay.Span certDb 27661 27662 :=
  OptReplay.advanceRup certDb 27661 [(234,443), (6590,115), (1120,43), (6821,51), (1263,498), (24226,122), (22983,26), (6375,512)] (by decide +kernel)
private theorem r27662 : OptReplay.Span certDb 27662 27663 :=
  OptReplay.advanceRup certDb 27662 [(18475,459), (1248,74), (27661,107), (1260,490), (24375,499), (23230,466), (2334,483), (1263,114), (8900,66), (6660,512)] (by decide +kernel)
private theorem r27663 : OptReplay.Span certDb 27663 27664 :=
  OptReplay.advanceRup certDb 27663 [(27662,475), (1254,90), (25633,115), (27655,499), (1263,512)] (by decide +kernel)
private theorem r27664 : OptReplay.Span certDb 27664 27665 :=
  OptReplay.advanceRup certDb 27664 [(27660,34), (27663,512)] (by decide +kernel)
private theorem r27665 : OptReplay.Span certDb 27665 27666 :=
  OptReplay.advanceRup certDb 27665 [(25633,115), (1163,59), (22411,42), (26583,99), (24435,512)] (by decide +kernel)
private theorem r27666 : OptReplay.Span certDb 27666 27667 :=
  OptReplay.advanceRup certDb 27666 [(27665,91), (1254,474), (2797,427), (26563,491), (2016,499), (1242,42), (1260,106), (1263,114), (6600,512)] (by decide +kernel)
private theorem r27667 : OptReplay.Span certDb 27667 27668 :=
  OptReplay.advanceRup certDb 27667 [(27666,35), (1254,474), (2797,427), (2593,483), (22409,59), (26563,491), (2809,411), (2016,499), (1242,42), (7298,66), (1260,106), (1236,26), (1263,114), (19905,98), (1118,512)] (by decide +kernel)
private theorem r27668 : OptReplay.Span certDb 27668 27669 :=
  OptReplay.advanceRup certDb 27668 [(22399,402), (22389,458), (21868,467), (6630,75), (6582,107), (6638,51), (22677,443), (1260,490), (8892,426), (25962,483), (27544,512)] (by decide +kernel)
private theorem r27669 : OptReplay.Span certDb 27669 27670 :=
  OptReplay.advanceRup certDb 27669 [(7534,484), (27664,506), (21868,467), (22389,458), (22399,402), (27667,90), (22411,42), (27668,115), (1263,498), (102,483), (2046,411), (1236,26), (16977,512)] (by decide +kernel)
private theorem r27670 : OptReplay.Span certDb 27670 27671 :=
  OptReplay.advanceRup certDb 27670 [(22389,458), (22399,402), (24184,395), (27665,91), (21380,426), (1254,474), (27450,512)] (by decide +kernel)
private theorem r27671 : OptReplay.Span certDb 27671 27672 :=
  OptReplay.advanceRup certDb 27671 [(1254,474), (1239,34), (27670,507), (22409,59), (26563,491), (26809,443), (25713,482), (1260,106), (25628,499), (188,451), (1263,114), (16479,66), (6593,512)] (by decide +kernel)
private theorem r27672 : OptReplay.Span certDb 27672 27673 :=
  OptReplay.advanceRup certDb 27672 [(1102,51), (6590,107), (6660,67), (6666,27), (1260,490), (8900,482), (18151,512)] (by decide +kernel)
private theorem r27673 : OptReplay.Span certDb 27673 27674 :=
  OptReplay.advanceRup certDb 27673 [(1239,34), (1254,474), (27671,459), (1248,74), (27672,115), (1263,498), (24375,106), (24256,443), (6819,59), (1120,43), (6821,51), (22983,26), (6375,123), (7174,67), (8888,490), (16479,450), (99,483), (25787,512)] (by decide +kernel)
private theorem r27674 : OptReplay.Span certDb 27674 27675 :=
  OptReplay.advanceRup certDb 27674 [(27669,419), (1239,34), (27673,90), (25633,115), (27665,459), (1263,498), (1248,74), (24375,106), (6797,512)] (by decide +kernel)
private theorem r27675 : OptReplay.Span certDb 27675 27676 :=
  OptReplay.advanceRup certDb 27675 [(373,389), (366,413), (7534,484), (2581,437), (2572,453), (27652,493), (2588,421), (2564,461), (98,501), (7572,468), (2925,429), (27674,512)] (by decide +kernel)
private theorem r27676 : OptReplay.Span certDb 27676 27677 :=
  OptReplay.advanceRup certDb 27676 [(1239,34), (16982,474), (25633,115), (26567,499), (1263,512)] (by decide +kernel)
private theorem r27677 : OptReplay.Span certDb 27677 27678 :=
  OptReplay.advanceRup certDb 27677 [(1158,67), (1163,59), (6797,107), (22980,512)] (by decide +kernel)
private theorem r27678 : OptReplay.Span certDb 27678 27679 :=
  OptReplay.advanceRup certDb 27678 [(1248,74), (1158,67), (22389,507), (27546,482), (22980,58), (24394,98), (24390,512)] (by decide +kernel)
private theorem r27679 : OptReplay.Span certDb 27679 27680 :=
  OptReplay.advanceRup certDb 27679 [(1248,74), (1158,67), (27678,106), (6579,115), (6796,59), (1263,498), (24935,512)] (by decide +kernel)
private theorem r27680 : OptReplay.Span certDb 27680 27681 :=
  OptReplay.advanceRup certDb 27680 [(20467,123), (21322,82), (1157,67), (6792,59), (1245,442), (24935,499), (19933,402), (2927,467), (23823,427), (1263,114), (16920,512)] (by decide +kernel)
private theorem r27681 : OptReplay.Span certDb 27681 27682 :=
  OptReplay.advanceRup certDb 27681 [(27676,418), (27679,458), (27680,107), (1260,490), (27546,482), (148,512)] (by decide +kernel)
private theorem r27682 : OptReplay.Span certDb 27682 27683 :=
  OptReplay.advanceRup certDb 27682 [(1260,490), (27546,482), (148,512)] (by decide +kernel)
private theorem r27683 : OptReplay.Span certDb 27683 27684 :=
  OptReplay.advanceRup certDb 27683 [(25628,499), (1263,114), (26333,123), (21322,82), (6585,67), (6586,59), (1245,442), (26809,475), (2607,419), (8897,512)] (by decide +kernel)
private theorem r27684 : OptReplay.Span certDb 27684 27685 :=
  OptReplay.advanceRup certDb 27684 [(19926,33), (11694,89), (22362,57), (11880,65), (7295,512)] (by decide +kernel)
private theorem r27685 : OptReplay.Span certDb 27685 27686 :=
  OptReplay.advanceRup certDb 27685 [(23933,57), (26661,512)] (by decide +kernel)
private theorem r27686 : OptReplay.Span certDb 27686 27687 :=
  OptReplay.advanceRup certDb 27686 [(1114,63), (26750,95), (6894,71), (6707,39), (7300,512)] (by decide +kernel)
private theorem r27687 : OptReplay.Span certDb 27687 27688 :=
  OptReplay.advanceRup certDb 27687 [(535,275), (7267,258), (3530,379), (4393,339), (4411,323), (7345,126), (6267,87), (6273,71), (16542,512)] (by decide +kernel)
private theorem r27688 : OptReplay.Span certDb 27688 27689 :=
  OptReplay.advanceRup certDb 27688 [(27687,6), (27225,39), (6884,79), (24108,127), (7324,330), (7345,378), (3516,307), (27313,512)] (by decide +kernel)
private theorem r27689 : OptReplay.Span certDb 27689 27690 :=
  OptReplay.advanceRup certDb 27689 [(3509,379), (4374,331), (7345,126), (7324,78), (6214,512)] (by decide +kernel)
private theorem r27690 : OptReplay.Span certDb 27690 27691 :=
  OptReplay.advanceRup certDb 27690 [(24371,32), (24022,512)] (by decide +kernel)
private theorem r27691 : OptReplay.Span certDb 27691 27692 :=
  OptReplay.advanceRup certDb 27691 [(25969,72), (10202,512)] (by decide +kernel)
private theorem r27692 : OptReplay.Span certDb 27692 27693 :=
  OptReplay.advanceRup certDb 27692 [(17641,25), (13223,1), (12788,97), (27691,121), (7266,512)] (by decide +kernel)
private theorem r27693 : OptReplay.Span certDb 27693 27694 :=
  OptReplay.advanceRup certDb 27693 [(543,297), (4078,369), (4466,329), (1241,40), (1262,112), (1247,72), (21848,512)] (by decide +kernel)
private theorem r27694 : OptReplay.Span certDb 27694 27695 :=
  OptReplay.advanceRup certDb 27694 [(23982,121), (19054,97), (1256,352), (4434,297), (1241,40), (12096,1), (12094,25), (7266,512)] (by decide +kernel)
private theorem r27695 : OptReplay.Span certDb 27695 27696 :=
  OptReplay.advanceRup certDb 27695 [(13495,81), (10556,121), (22529,512)] (by decide +kernel)
private theorem r27696 : OptReplay.Span certDb 27696 27697 :=
  OptReplay.advanceRup certDb 27696 [(66,505), (27381,512)] (by decide +kernel)
private theorem r27697 : OptReplay.Span certDb 27697 27698 :=
  OptReplay.advanceRup certDb 27697 [(11785,81), (26758,512)] (by decide +kernel)
private theorem r27698 : OptReplay.Span certDb 27698 27699 :=
  OptReplay.advanceRup certDb 27698 [(17282,118), (25742,111), (23486,78), (26555,95), (22137,71), (13987,322), (6214,127), (7333,346), (7345,378), (3560,512)] (by decide +kernel)
private theorem r27699 : OptReplay.Span certDb 27699 27700 :=
  OptReplay.advanceRup certDb 27699 [(26750,111), (7000,71), (13987,512)] (by decide +kernel)
private theorem r27700 : OptReplay.Span certDb 27700 27701 :=
  OptReplay.advanceRup certDb 27700 [(17704,267), (7463,370), (3991,355), (413,379), (7336,102), (7345,126), (6282,512)] (by decide +kernel)
private theorem r27701 : OptReplay.Span certDb 27701 27702 :=
  OptReplay.advanceRup certDb 27701 [(2434,385), (166,425), (169,393), (2966,417), (7526,512)] (by decide +kernel)
private theorem r27702 : OptReplay.Span certDb 27702 27703 :=
  OptReplay.advanceRup certDb 27702 [(169,393), (58,505), (166,425), (27701,465), (23529,481), (24211,433), (22898,409), (22862,385), (7528,512)] (by decide +kernel)
private theorem r27703 : OptReplay.Span certDb 27703 27704 :=
  OptReplay.advanceRup certDb 27703 [(9282,65), (9297,57), (23720,89), (9309,33), (7295,512)] (by decide +kernel)
private theorem r27704 : OptReplay.Span certDb 27704 27705 :=
  OptReplay.advanceRup certDb 27704 [(544,313), (4467,337), (4485,257), (7500,440), (7510,464), (21378,384), (2434,512)] (by decide +kernel)
private theorem r27705 : OptReplay.Span certDb 27705 27706 :=
  OptReplay.advanceRup certDb 27705 [(574,321), (575,305), (26699,337), (7471,280), (7448,256), (582,512)] (by decide +kernel)
private theorem r27706 : OptReplay.Span certDb 27706 27707 :=
  OptReplay.advanceRup certDb 27706 [(10934,33), (24212,113), (10921,49), (7294,512)] (by decide +kernel)
private theorem r27707 : OptReplay.Span certDb 27707 27708 :=
  OptReplay.advanceRup certDb 27707 [(26730,491), (23491,499), (1263,114), (21384,418), (23570,402), (2927,467), (23823,427), (16920,512)] (by decide +kernel)
private theorem r27708 : OptReplay.Span certDb 27708 27709 :=
  OptReplay.advanceRup certDb 27708 [(25183,19), (6819,107), (27672,115), (7183,11), (7279,512)] (by decide +kernel)
private theorem r27709 : OptReplay.Span certDb 27709 27710 :=
  OptReplay.advanceRup certDb 27709 [(1263,498), (23651,107), (102,483), (27546,512)] (by decide +kernel)
private theorem r27710 : OptReplay.Span certDb 27710 27711 :=
  OptReplay.advanceRup certDb 27710 [(6342,27), (25693,512)] (by decide +kernel)
private theorem r27711 : OptReplay.Span certDb 27711 27712 :=
  OptReplay.advanceRup certDb 27711 [(27426,83), (1251,466), (2337,483), (25695,50), (27546,106), (6595,512)] (by decide +kernel)
private theorem r27712 : OptReplay.Span certDb 27712 27713 :=
  OptReplay.advanceRup certDb 27712 [(1248,74), (22389,507), (25175,428), (1245,58), (27708,35), (1239,418), (27709,114), (20398,99), (27426,83), (1251,466), (27415,427), (7561,490), (27710,123), (27306,410), (27711,475), (8903,498), (102,483), (27546,106), (6820,27), (6818,51), (26064,512)] (by decide +kernel)
private theorem r27713 : OptReplay.Span certDb 27713 27714 :=
  OptReplay.advanceRup certDb 27713 [(234,475), (25311,499), (1263,114), (26022,83), (24864,58), (8903,122), (18523,482), (1065,107), (2342,491), (1260,512)] (by decide +kernel)
private theorem r27714 : OptReplay.Span certDb 27714 27715 :=
  OptReplay.advanceRup certDb 27714 [(22942,403), (26479,467), (21381,512)] (by decide +kernel)
private theorem r27715 : OptReplay.Span certDb 27715 27716 :=
  OptReplay.advanceRup certDb 27715 [(1245,58), (1263,498), (22518,82), (24647,491), (1260,106), (6792,91), (6813,51), (22526,403), (8885,26), (8881,10), (6839,512)] (by decide +kernel)
private theorem r27716 : OptReplay.Span certDb 27716 27717 :=
  OptReplay.advanceRup certDb 27716 [(1065,123), (6586,83), (21322,512)] (by decide +kernel)
private theorem r27717 : OptReplay.Span certDb 27717 27718 :=
  OptReplay.advanceRup certDb 27717 [(1263,498), (27714,512)] (by decide +kernel)
private theorem r27718 : OptReplay.Span certDb 27718 27719 :=
  OptReplay.advanceRup certDb 27718 [(3210,413), (1248,74), (23619,451), (27713,419), (27717,114), (27672,35), (24864,58), (26022,83), (1251,466), (27415,427), (27421,411), (1236,26), (22836,107), (6342,123), (6621,99), (1208,51), (6667,19), (17739,512)] (by decide +kernel)
private theorem r27719 : OptReplay.Span certDb 27719 27720 :=
  OptReplay.advanceRup certDb 27719 [(26809,475), (26730,491), (1254,90), (1260,106), (20467,123), (21281,83), (21322,512)] (by decide +kernel)
private theorem r27720 : OptReplay.Span certDb 27720 27721 :=
  OptReplay.advanceRup certDb 27720 [(27345,114), (1163,35), (7034,43), (22672,419), (1239,512)] (by decide +kernel)
private theorem r27721 : OptReplay.Span certDb 27721 27722 :=
  OptReplay.advanceRup certDb 27721 [(1254,474), (26022,83), (25661,403), (1251,466), (1233,18), (21383,410), (2591,483), (25150,11), (23023,35), (24607,99), (1257,512)] (by decide +kernel)
private theorem r27722 : OptReplay.Span certDb 27722 27723 :=
  OptReplay.advanceRup certDb 27722 [(1239,418), (25768,19), (2366,403), (1233,512)] (by decide +kernel)
private theorem r27723 : OptReplay.Span certDb 27723 27724 :=
  OptReplay.advanceRup certDb 27723 [(7542,500), (26569,107), (1260,490), (27720,91), (1254,474), (27721,115), (27722,34), (22931,19), (6938,99), (20399,512)] (by decide +kernel)
private theorem r27724 : OptReplay.Span certDb 27724 27725 :=
  OptReplay.advanceRup certDb 27724 [(1248,458), (1254,474), (26563,491), (1260,106), (23261,507), (26784,35), (18475,419), (1239,512)] (by decide +kernel)
private theorem r27725 : OptReplay.Span certDb 27725 27726 :=
  OptReplay.advanceRup certDb 27725 [(3106,407), (2983,463), (7473,276), (7509,332), (4974,512)] (by decide +kernel)
private theorem r27726 : OptReplay.Span certDb 27726 27727 :=
  OptReplay.advanceRup certDb 27726 [(23630,405), (27563,512)] (by decide +kernel)
private theorem r27727 : OptReplay.Span certDb 27727 27728 :=
  OptReplay.advanceRup certDb 27727 [(1486,477), (22430,512)] (by decide +kernel)
private theorem r27728 : OptReplay.Span certDb 27728 27729 :=
  OptReplay.advanceRup certDb 27728 [(302,407), (2985,439), (2988,431), (27548,495), (7565,512)] (by decide +kernel)
private theorem r27729 : OptReplay.Span certDb 27729 27730 :=
  OptReplay.advanceRup certDb 27729 [(1483,429), (24535,404), (7562,436), (1482,512)] (by decide +kernel)
private theorem r27730 : OptReplay.Span certDb 27730 27731 :=
  OptReplay.advanceRup certDb 27730 [(26263,390), (26074,512)] (by decide +kernel)
private theorem r27731 : OptReplay.Span certDb 27731 27732 :=
  OptReplay.advanceRup certDb 27731 [(653,339), (4866,331), (3569,379), (7328,86), (7324,78), (7345,126), (6299,512)] (by decide +kernel)
private theorem r27732 : OptReplay.Span certDb 27732 27733 :=
  OptReplay.advanceRup certDb 27732 [(7328,338), (7330,126), (4343,355), (6282,103), (7336,512)] (by decide +kernel)
private theorem r27733 : OptReplay.Span certDb 27733 27734 :=
  OptReplay.advanceRup certDb 27733 [(533,315), (690,323), (27731,347), (4427,291), (7482,512)] (by decide +kernel)
private theorem r27734 : OptReplay.Span certDb 27734 27735 :=
  OptReplay.advanceRup certDb 27734 [(27415,467), (22364,451), (21381,402), (19932,459), (27717,114), (24194,512)] (by decide +kernel)
private theorem r27735 : OptReplay.Span certDb 27735 27736 :=
  OptReplay.advanceRup certDb 27735 [(21385,458), (23653,490), (26730,512)] (by decide +kernel)
private theorem r27736 : OptReplay.Span certDb 27736 27737 :=
  OptReplay.advanceRup certDb 27736 [(23491,499), (2927,419), (23920,483), (21384,512)] (by decide +kernel)
private theorem r27737 : OptReplay.Span certDb 27737 27738 :=
  OptReplay.advanceRup certDb 27737 [(18505,99), (6598,51), (8893,512)] (by decide +kernel)
private theorem r27738 : OptReplay.Span certDb 27738 27739 :=
  OptReplay.advanceRup certDb 27738 [(24538,7), (1224,31), (1080,119), (27686,103), (23555,55), (7273,126), (7299,38), (6253,512)] (by decide +kernel)
private theorem r27739 : OptReplay.Span certDb 27739 27740 :=
  OptReplay.advanceRup certDb 27739 [(7234,63), (7099,87), (7315,314), (7328,338), (4390,512)] (by decide +kernel)
private theorem r27740 : OptReplay.Span certDb 27740 27741 :=
  OptReplay.advanceRup certDb 27740 [(27733,259), (7267,6), (17282,118), (26555,95), (27689,347), (7333,512)] (by decide +kernel)
private theorem r27741 : OptReplay.Span certDb 27741 27742 :=
  OptReplay.advanceRup certDb 27741 [(1242,42), (29,413), (1236,410), (20086,483), (1257,98), (25952,91), (27424,512)] (by decide +kernel)
private theorem r27742 : OptReplay.Span certDb 27742 27743 :=
  OptReplay.advanceRup certDb 27742 [(1228,19), (6603,107), (6682,51), (6624,99), (1221,11), (20267,512)] (by decide +kernel)
private theorem r27743 : OptReplay.Span certDb 27743 27744 :=
  OptReplay.advanceRup certDb 27743 [(3436,333), (3449,285), (20415,512)] (by decide +kernel)
private theorem r27744 : OptReplay.Span certDb 27744 27745 :=
  OptReplay.advanceRup certDb 27744 [(4611,285), (4592,333), (14102,512)] (by decide +kernel)
private theorem r27745 : OptReplay.Span certDb 27745 27746 :=
  OptReplay.advanceRup certDb 27745 [(27307,27), (1236,410), (6606,115), (6921,51), (6915,75), (1263,498), (26063,419), (27421,467), (1251,82), (7019,43), (1242,426), (21394,458), (26251,402), (2045,512)] (by decide +kernel)
private theorem r27746 : OptReplay.Span certDb 27746 27747 :=
  OptReplay.advanceRup certDb 27746 [(27307,27), (1070,123), (27745,99), (7270,2), (7021,83), (7053,43), (1251,466), (1242,426), (27415,512)] (by decide +kernel)
private theorem r27747 : OptReplay.Span certDb 27747 27748 :=
  OptReplay.advanceRup certDb 27747 [(1221,11), (6640,115), (24934,512)] (by decide +kernel)
private theorem r27748 : OptReplay.Span certDb 27748 27749 :=
  OptReplay.advanceRup certDb 27748 [(27747,43), (1242,426), (27415,467), (22364,451), (1251,82), (21381,402), (7029,35), (23612,27), (332,411), (1236,512)] (by decide +kernel)
private theorem r27749 : OptReplay.Span certDb 27749 27750 :=
  OptReplay.advanceRup certDb 27749 [(27415,467), (22364,451), (1251,82), (21381,402), (7026,27), (332,411), (1236,512)] (by decide +kernel)
private theorem r27750 : OptReplay.Span certDb 27750 27751 :=
  OptReplay.advanceRup certDb 27750 [(1181,51), (7026,27), (7027,11), (7287,18), (24934,114), (1101,512)] (by decide +kernel)
private theorem r27751 : OptReplay.Span certDb 27751 27752 :=
  OptReplay.advanceRup certDb 27751 [(3504,275), (3489,323), (13939,512)] (by decide +kernel)
private theorem r27752 : OptReplay.Span certDb 27752 27753 :=
  OptReplay.advanceRup certDb 27752 [(7463,274), (13990,346), (27731,512)] (by decide +kernel)
private theorem r27753 : OptReplay.Span certDb 27753 27754 :=
  OptReplay.advanceRup certDb 27753 [(23564,70), (6243,87), (6256,31), (1107,103), (1108,79), (7328,338), (23476,331), (7324,512)] (by decide +kernel)
private theorem r27754 : OptReplay.Span certDb 27754 27755 :=
  OptReplay.advanceRup certDb 27754 [(7339,110), (1080,119), (26750,95), (25742,7), (7267,258), (27752,370), (27753,127), (7345,378), (7330,86), (27751,70), (6729,512)] (by decide +kernel)
private theorem r27755 : OptReplay.Span certDb 27755 27756 :=
  OptReplay.advanceRup certDb 27755 [(416,315), (3521,323), (3526,291), (7315,62), (13939,70), (7296,38), (1193,512)] (by decide +kernel)
private theorem r27756 : OptReplay.Span certDb 27756 27757 :=
  OptReplay.advanceRup certDb 27756 [(4414,315), (4399,331), (7315,62), (7324,78), (6316,512)] (by decide +kernel)
private theorem r27757 : OptReplay.Span certDb 27757 27758 :=
  OptReplay.advanceRup certDb 27757 [(27733,275), (27755,379), (7345,126), (27756,291), (7296,38), (6324,63), (6308,87), (7315,314), (7328,338), (4390,512)] (by decide +kernel)
private theorem r27758 : OptReplay.Span certDb 27758 27759 :=
  OptReplay.advanceRup certDb 27758 [(17282,118), (25742,111), (25334,87), (23486,78), (7339,362), (7328,338), (6214,127), (3515,379), (7345,512)] (by decide +kernel)
private theorem r27759 : OptReplay.Span certDb 27759 27760 :=
  OptReplay.advanceRup certDb 27759 [(27221,127), (7345,378), (24904,87), (3515,339), (7328,512)] (by decide +kernel)
private theorem r27760 : OptReplay.Span certDb 27760 27761 :=
  OptReplay.advanceRup certDb 27760 [(535,275), (27759,39), (7296,290), (3525,379), (4408,323), (7345,126), (13939,70), (19080,512)] (by decide +kernel)
private theorem r27761 : OptReplay.Span certDb 27761 27762 :=
  OptReplay.advanceRup certDb 27761 [(733,299), (7345,126), (7492,314), (6246,79), (5155,331), (7324,512)] (by decide +kernel)
private theorem r27762 : OptReplay.Span certDb 27762 27763 :=
  OptReplay.advanceRup certDb 27762 [(27761,378), (3582,339), (3601,315), (7328,86), (7315,62), (6731,512)] (by decide +kernel)
private theorem r27763 : OptReplay.Span certDb 27763 27764 :=
  OptReplay.advanceRup certDb 27763 [(7339,110), (6766,39), (27762,291), (7296,512)] (by decide +kernel)
private theorem r27764 : OptReplay.Span certDb 27764 27765 :=
  OptReplay.advanceRup certDb 27764 [(7267,6), (1175,87), (24538,15), (7328,338), (7278,266), (27763,362), (477,371), (23039,347), (3515,379), (7345,126), (6295,95), (6233,119), (25950,512)] (by decide +kernel)
private theorem r27765 : OptReplay.Span certDb 27765 27766 :=
  OptReplay.advanceRup certDb 27765 [(3530,379), (4393,339), (4417,315), (7345,126), (7328,86), (7315,62), (6304,512)] (by decide +kernel)
private theorem r27766 : OptReplay.Span certDb 27766 27767 :=
  OptReplay.advanceRup certDb 27766 [(25125,291), (7296,38), (27765,363), (7339,110), (17704,347), (1079,119), (1114,63), (6722,95), (7315,314), (25950,370), (3605,379), (4041,339), (7345,126), (7328,86), (6242,512)] (by decide +kernel)
private theorem r27767 : OptReplay.Span certDb 27767 27768 :=
  OptReplay.advanceRup certDb 27767 [(27764,258), (27766,267), (7278,14), (27738,111), (7339,362), (27739,39), (7296,290), (3526,379), (27756,127), (7345,512)] (by decide +kernel)
private theorem r27768 : OptReplay.Span certDb 27768 27769 :=
  OptReplay.advanceRup certDb 27768 [(24540,267), (7278,14), (27754,362), (27757,512)] (by decide +kernel)
private theorem r27769 : OptReplay.Span certDb 27769 27770 :=
  OptReplay.advanceRup certDb 27769 [(7278,14), (27754,362), (25334,87), (17282,118), (23486,78), (7328,338), (6508,103), (4350,355), (7336,512)] (by decide +kernel)
private theorem r27770 : OptReplay.Span certDb 27770 27771 :=
  OptReplay.advanceRup certDb 27770 [(1254,474), (1245,442), (23043,10), (234,419), (24256,499), (1263,114), (21384,482), (20086,411), (1236,26), (24385,99), (22040,42), (7252,51), (21720,512)] (by decide +kernel)
private theorem r27771 : OptReplay.Span certDb 27771 27772 :=
  OptReplay.advanceRup certDb 27771 [(1206,51), (6675,115), (7237,27), (1263,498), (22983,512)] (by decide +kernel)
private theorem r27772 : OptReplay.Span certDb 27772 27773 :=
  OptReplay.advanceRup certDb 27772 [(1254,474), (1206,51), (1074,123), (27771,11), (23043,443), (23629,83), (7329,114), (1251,466), (6620,99), (27415,427), (103,499), (1257,482), (7561,490), (8893,418), (2336,512)] (by decide +kernel)
private theorem r27773 : OptReplay.Span certDb 27773 27774 :=
  OptReplay.advanceRup certDb 27773 [(25185,114), (27426,98), (6651,35), (6613,3), (7268,512)] (by decide +kernel)
private theorem r27774 : OptReplay.Span certDb 27774 27775 :=
  OptReplay.advanceRup certDb 27774 [(27415,467), (1251,82), (6673,51), (6678,27), (26022,75), (1236,410), (26251,402), (25716,458), (3061,512)] (by decide +kernel)
private theorem r27775 : OptReplay.Span certDb 27775 27776 :=
  OptReplay.advanceRup certDb 27775 [(1242,426), (27415,467), (1251,82), (22983,26), (21394,74), (7101,512)] (by decide +kernel)
private theorem r27776 : OptReplay.Span certDb 27776 27777 :=
  OptReplay.advanceRup certDb 27776 [(6496,31), (24062,103), (13940,512)] (by decide +kernel)
private theorem r27777 : OptReplay.Span certDb 27777 27778 :=
  OptReplay.advanceRup certDb 27777 [(417,299), (3509,347), (24119,291), (7450,512)] (by decide +kernel)
private theorem r27778 : OptReplay.Span certDb 27778 27779 :=
  OptReplay.advanceRup certDb 27778 [(1148,31), (24027,103), (13940,512)] (by decide +kernel)
private theorem r27779 : OptReplay.Span certDb 27779 27780 :=
  OptReplay.advanceRup certDb 27779 [(690,323), (7324,78), (7504,354), (1108,71), (24480,379), (4675,315), (13969,62), (7345,126), (1050,512)] (by decide +kernel)
private theorem r27780 : OptReplay.Span certDb 27780 27781 :=
  OptReplay.advanceRup certDb 27780 [(7339,110), (27738,15), (1079,119), (24540,267), (27779,330), (13954,370), (4866,347), (4070,291), (7333,94), (7296,38), (6722,512)] (by decide +kernel)
private theorem r27781 : OptReplay.Span certDb 27781 27782 :=
  OptReplay.advanceRup certDb 27781 [(7333,94), (6722,39), (6238,127), (7296,290), (7345,378), (5158,307), (3501,371), (5010,339), (24079,512)] (by decide +kernel)
private theorem r27782 : OptReplay.Span certDb 27782 27783 :=
  OptReplay.advanceRup certDb 27782 [(7339,110), (27738,15), (1079,119), (27781,346), (17704,267), (4865,291), (607,323), (4632,355), (3558,379), (13954,370), (7296,38), (7345,126), (27423,283), (6706,103), (6255,31), (13940,512)] (by decide +kernel)
private theorem r27783 : OptReplay.Span certDb 27783 27784 :=
  OptReplay.advanceRup certDb 27783 [(7339,110), (1079,119), (27738,15), (27780,275), (27782,331), (7324,78), (6716,95), (6739,31), (7333,346), (17704,267), (13954,370), (16581,282), (4025,512)] (by decide +kernel)
private theorem r27784 : OptReplay.Span certDb 27784 27785 :=
  OptReplay.advanceRup certDb 27784 [(475,355), (3986,283), (13940,512)] (by decide +kernel)
private theorem r27785 : OptReplay.Span certDb 27785 27786 :=
  OptReplay.advanceRup certDb 27785 [(1079,119), (27738,15), (1106,103), (6739,31), (27784,371), (13954,266), (751,283), (4367,355), (13940,512)] (by decide +kernel)
private theorem r27786 : OptReplay.Span certDb 27786 27787 :=
  OptReplay.advanceRup certDb 27786 [(6883,15), (27688,267), (6507,119), (13954,512)] (by decide +kernel)
private theorem r27787 : OptReplay.Span certDb 27787 27788 :=
  OptReplay.advanceRup certDb 27787 [(13954,118), (16581,94), (1047,512)] (by decide +kernel)
private theorem r27788 : OptReplay.Span certDb 27788 27789 :=
  OptReplay.advanceRup certDb 27788 [(7324,78), (27786,103), (13940,354), (4367,267), (24480,379), (526,323), (4351,339), (7345,126), (27787,14), (24538,7), (7074,87), (7146,71), (16542,512)] (by decide +kernel)
private theorem r27789 : OptReplay.Span certDb 27789 27790 :=
  OptReplay.advanceRup certDb 27789 [(7146,71), (7153,63), (13969,512)] (by decide +kernel)
private theorem r27790 : OptReplay.Span certDb 27790 27791 :=
  OptReplay.advanceRup certDb 27790 [(751,267), (4416,315), (4410,323), (27789,15), (13954,118), (6552,71), (6522,95), (13969,62), (7333,346), (6567,39), (4890,291), (7296,512)] (by decide +kernel)
private theorem r27791 : OptReplay.Span certDb 27791 27792 :=
  OptReplay.advanceRup certDb 27791 [(27783,362), (7324,78), (27785,111), (27790,283), (27788,30), (1225,7), (1224,15), (24439,126), (6322,71), (25631,87), (6213,119), (13954,266), (4393,339), (4411,323), (16542,512)] (by decide +kernel)
private theorem r27792 : OptReplay.Span certDb 27792 27793 :=
  OptReplay.advanceRup certDb 27792 [(13969,62), (6304,87), (6325,7), (16542,512)] (by decide +kernel)
private theorem r27793 : OptReplay.Span certDb 27793 27794 :=
  OptReplay.advanceRup certDb 27793 [(27783,362), (7324,78), (27791,370), (477,267), (3986,283), (3985,291), (3977,323), (3971,339), (7464,346), (7296,38), (3964,315), (413,379), (27789,15), (7345,126), (27792,70), (6287,95), (6314,31), (16581,512)] (by decide +kernel)
private theorem r27794 : OptReplay.Span certDb 27794 27795 :=
  OptReplay.advanceRup certDb 27794 [(6321,31), (1131,103), (13940,512)] (by decide +kernel)
private theorem r27795 : OptReplay.Span certDb 27795 27796 :=
  OptReplay.advanceRup certDb 27795 [(27783,362), (27793,330), (527,323), (4385,339), (525,355), (4401,283), (4399,291), (3518,379), (7296,38), (7345,126), (27794,71), (27792,314), (4372,347), (7333,94), (6979,87), (6295,7), (16542,512)] (by decide +kernel)
private theorem r27796 : OptReplay.Span certDb 27796 27797 :=
  OptReplay.advanceRup certDb 27796 [(27783,362), (27795,274), (24540,267), (653,339), (690,323), (533,315), (476,371), (4402,331), (3529,379), (4426,299), (7491,306), (7324,78), (7345,126), (724,283), (27789,15), (27787,30), (13954,118), (6213,512)] (by decide +kernel)
private theorem r27797 : OptReplay.Span certDb 27797 27798 :=
  OptReplay.advanceRup certDb 27797 [(7267,6), (24538,15), (1225,31), (24108,38), (6230,119), (6295,95), (27225,103), (7333,346), (23039,267), (13954,370), (475,355), (3966,283), (13940,512)] (by decide +kernel)
private theorem r27798 : OptReplay.Span certDb 27798 27799 :=
  OptReplay.advanceRup certDb 27798 [(7267,6), (1195,71), (27797,127), (7345,378), (21972,39), (416,315), (7296,290), (3508,347), (3519,323), (7333,94), (13969,62), (7006,512)] (by decide +kernel)
private theorem r27799 : OptReplay.Span certDb 27799 27800 :=
  OptReplay.advanceRup certDb 27799 [(3491,371), (3591,267), (13954,512)] (by decide +kernel)
private theorem r27800 : OptReplay.Span certDb 27800 27801 :=
  OptReplay.advanceRup certDb 27800 [(27796,259), (7267,6), (24538,15), (1195,71), (27798,363), (7339,110), (1079,119), (1114,63), (6741,79), (6766,39), (6257,127), (7324,330), (7296,290), (7345,378), (27799,315), (13969,322), (5146,267), (4043,371), (13954,512)] (by decide +kernel)
private theorem r27801 : OptReplay.Span certDb 27801 27802 :=
  OptReplay.advanceRup certDb 27801 [(261,453), (19571,493), (1260,490), (99,483), (24647,459), (8900,512)] (by decide +kernel)
private theorem r27802 : OptReplay.Span certDb 27802 27803 :=
  OptReplay.advanceRup certDb 27802 [(1263,498), (23491,443), (24647,491), (24244,419), (25255,395), (1260,492), (1239,420), (21380,426), (21563,512)] (by decide +kernel)
private theorem r27803 : OptReplay.Span certDb 27803 27804 :=
  OptReplay.advanceRup certDb 27803 [(7298,58), (1263,498), (27802,459), (1248,460), (23507,389), (260,429), (7532,420), (1242,426), (21561,418), (21549,512)] (by decide +kernel)
private theorem r27804 : OptReplay.Span certDb 27804 27805 :=
  OptReplay.advanceRup certDb 27804 [(1245,442), (7307,42), (23043,10), (1191,512)] (by decide +kernel)
private theorem r27805 : OptReplay.Span certDb 27805 27806 :=
  OptReplay.advanceRup certDb 27805 [(27631,407), (27634,390), (174,487), (7519,356), (27635,365), (7521,494), (27730,447), (1305,511), (2231,431), (2235,399), (2234,415), (27548,438), (7501,316), (27728,463), (7465,268), (27744,301), (27743,381), (14120,512)] (by decide +kernel)
private theorem r27806 : OptReplay.Span certDb 27806 27807 :=
  OptReplay.advanceRup certDb 27806 [(1446,413), (19571,512)] (by decide +kernel)
private theorem r27807 : OptReplay.Span certDb 27807 27808 :=
  OptReplay.advanceRup certDb 27807 [(7268,10), (23669,115), (6836,51), (6839,27), (26236,512)] (by decide +kernel)
private theorem r27808 : OptReplay.Span certDb 27808 27809 :=
  OptReplay.advanceRup certDb 27808 [(7268,10), (27807,59), (7298,66), (19510,99), (6833,27), (7270,512)] (by decide +kernel)
private theorem r27809 : OptReplay.Span certDb 27809 27810 :=
  OptReplay.advanceRup certDb 27809 [(26675,59), (26203,11), (24944,115), (1245,442), (24934,512)] (by decide +kernel)
private theorem r27810 : OptReplay.Span certDb 27810 27811 :=
  OptReplay.advanceRup certDb 27810 [(1099,115), (25150,59), (1263,498), (25313,512)] (by decide +kernel)
private theorem r27811 : OptReplay.Span certDb 27811 27812 :=
  OptReplay.advanceRup certDb 27811 [(1163,59), (25633,115), (1165,11), (1245,442), (24934,512)] (by decide +kernel)
private theorem r27812 : OptReplay.Span certDb 27812 27813 :=
  OptReplay.advanceRup certDb 27812 [(1254,474), (1263,498), (25185,427), (25186,512)] (by decide +kernel)
private theorem r27813 : OptReplay.Span certDb 27813 27814 :=
  OptReplay.advanceRup certDb 27813 [(27811,91), (23043,443), (1245,58), (27812,114), (6651,83), (23289,74), (7269,66), (6660,512)] (by decide +kernel)
private theorem r27814 : OptReplay.Span certDb 27814 27815 :=
  OptReplay.advanceRup certDb 27814 [(1096,99), (7270,26), (6656,83), (7225,67), (7269,512)] (by decide +kernel)
private theorem r27815 : OptReplay.Span certDb 27815 27816 :=
  OptReplay.advanceRup certDb 27815 [(1245,442), (24256,499), (26809,459), (23824,491), (232,451), (1263,114), (23374,410), (7567,482), (20086,512)] (by decide +kernel)
private theorem r27816 : OptReplay.Span certDb 27816 27817 :=
  OptReplay.advanceRup certDb 27816 [(1254,474), (27815,58), (6349,115), (6458,11), (27812,512)] (by decide +kernel)
private theorem r27817 : OptReplay.Span certDb 27817 27818 :=
  OptReplay.advanceRup certDb 27817 [(1070,59), (27222,75), (24091,512)] (by decide +kernel)
private theorem r27818 : OptReplay.Span certDb 27818 27819 :=
  OptReplay.advanceRup certDb 27818 [(2273,485), (2326,437), (8893,512)] (by decide +kernel)
private theorem r27819 : OptReplay.Span certDb 27819 27820 :=
  OptReplay.advanceRup certDb 27819 [(6629,91), (6680,43), (21536,11), (23392,512)] (by decide +kernel)
private theorem r27820 : OptReplay.Span certDb 27820 27821 :=
  OptReplay.advanceRup certDb 27820 [(27806,509), (2273,485), (342,437), (2330,429), (8888,442), (1242,426), (21821,512)] (by decide +kernel)
private theorem r27821 : OptReplay.Span certDb 27821 27822 :=
  OptReplay.advanceRup certDb 27821 [(6608,91), (6624,43), (23487,11), (23392,512)] (by decide +kernel)
private theorem r27822 : OptReplay.Span certDb 27822 27823 :=
  OptReplay.advanceRup certDb 27822 [(19397,427), (1254,474), (25186,512)] (by decide +kernel)
private theorem r27823 : OptReplay.Span certDb 27823 27824 :=
  OptReplay.advanceRup certDb 27823 [(21564,11), (7280,26), (27812,114), (23043,443), (6657,83), (6682,51), (1245,58), (7306,42), (7238,512)] (by decide +kernel)
private theorem r27824 : OptReplay.Span certDb 27824 27825 :=
  OptReplay.advanceRup certDb 27824 [(23437,59), (6640,43), (7307,512)] (by decide +kernel)
private theorem r27825 : OptReplay.Span certDb 27825 27826 :=
  OptReplay.advanceRup certDb 27825 [(21564,11), (27823,90), (27824,115), (24934,443), (7279,18), (1245,58), (7055,512)] (by decide +kernel)
private theorem r27826 : OptReplay.Span certDb 27826 27827 :=
  OptReplay.advanceRup certDb 27826 [(23696,492), (2923,429), (2586,485), (27818,418), (1242,426), (1257,482), (2347,512)] (by decide +kernel)
private theorem r27827 : OptReplay.Span certDb 27827 27828 :=
  OptReplay.advanceRup certDb 27827 [(261,453), (27826,421), (7555,512)] (by decide +kernel)
private theorem r27828 : OptReplay.Span certDb 27828 27829 :=
  OptReplay.advanceRup certDb 27828 [(99,483), (25789,450), (25787,512)] (by decide +kernel)
private theorem r27829 : OptReplay.Span certDb 27829 27830 :=
  OptReplay.advanceRup certDb 27829 [(27828,499), (26563,459), (22389,507), (26607,443), (21382,410), (2367,403), (2365,427), (17968,512)] (by decide +kernel)
private theorem r27830 : OptReplay.Span certDb 27830 27831 :=
  OptReplay.advanceRup certDb 27830 [(1254,474), (27829,482), (19423,427), (25190,512)] (by decide +kernel)
private theorem r27831 : OptReplay.Span certDb 27831 27832 :=
  OptReplay.advanceRup certDb 27831 [(6608,115), (6922,59), (24934,443), (1245,512)] (by decide +kernel)
private theorem r27832 : OptReplay.Span certDb 27832 27833 :=
  OptReplay.advanceRup certDb 27832 [(326,413), (20438,389), (1496,509), (7543,460), (24097,512)] (by decide +kernel)
private theorem r27833 : OptReplay.Span certDb 27833 27834 :=
  OptReplay.advanceRup certDb 27833 [(21,509), (23650,493), (7543,412), (25337,512)] (by decide +kernel)
private theorem r27834 : OptReplay.Span certDb 27834 27835 :=
  OptReplay.advanceRup certDb 27834 [(215,415), (2715,391), (2481,487), (7537,512)] (by decide +kernel)
private theorem r27835 : OptReplay.Span certDb 27835 27836 :=
  OptReplay.advanceRup certDb 27835 [(23190,35), (1184,3), (27220,11), (7268,512)] (by decide +kernel)
private theorem r27836 : OptReplay.Span certDb 27836 27837 :=
  OptReplay.advanceRup certDb 27836 [(1242,426), (27415,467), (1251,82), (6926,75), (19885,107), (1141,51), (1260,490), (21394,458), (23233,512)] (by decide +kernel)
private theorem r27837 : OptReplay.Span certDb 27837 27838 :=
  OptReplay.advanceRup certDb 27837 [(1251,82), (23230,491), (6773,107), (1260,512)] (by decide +kernel)
private theorem r27838 : OptReplay.Span certDb 27838 27839 :=
  OptReplay.advanceRup certDb 27838 [(1260,106), (7561,442), (18505,27), (25320,411), (1236,512)] (by decide +kernel)
private theorem r27839 : OptReplay.Span certDb 27839 27840 :=
  OptReplay.advanceRup certDb 27839 [(24540,259), (7267,6), (25076,283), (3585,339), (3555,355), (3603,315), (7328,86), (7315,62), (20463,103), (7089,31), (13940,512)] (by decide +kernel)
private theorem r27840 : OptReplay.Span certDb 27840 27841 :=
  OptReplay.advanceRup certDb 27840 [(24540,259), (25076,283), (7267,6), (27839,379), (7345,126), (7452,354), (27221,39), (4685,291), (7296,512)] (by decide +kernel)
private theorem r27841 : OptReplay.Span certDb 27841 27842 :=
  OptReplay.advanceRup certDb 27841 [(27221,39), (26813,87), (19080,71), (7296,290), (7328,338), (13939,322), (5022,512)] (by decide +kernel)
private theorem r27842 : OptReplay.Span certDb 27842 27843 :=
  OptReplay.advanceRup certDb 27842 [(25334,87), (22137,71), (25741,39), (26555,95), (7328,338), (7296,290), (25298,347), (3575,323), (3578,315), (16595,512)] (by decide +kernel)
private theorem r27843 : OptReplay.Span certDb 27843 27844 :=
  OptReplay.advanceRup certDb 27843 [(59,425), (58,441), (61,385), (60,409), (22997,401), (19106,433), (7546,512)] (by decide +kernel)
private theorem r27844 : OptReplay.Span certDb 27844 27845 :=
  OptReplay.advanceRup certDb 27844 [(4109,369), (716,273), (24301,512)] (by decide +kernel)
private theorem r27845 : OptReplay.Span certDb 27845 27846 :=
  OptReplay.advanceRup certDb 27845 [(9152,25), (23986,17), (17149,512)] (by decide +kernel)
private theorem r27846 : OptReplay.Span certDb 27846 27847 :=
  OptReplay.advanceRup certDb 27846 [(9081,73), (8990,89), (9140,9), (9138,25), (7277,512)] (by decide +kernel)
private theorem r27847 : OptReplay.Span certDb 27847 27848 :=
  OptReplay.advanceRup certDb 27847 [(9011,9), (25554,33), (25980,512)] (by decide +kernel)
private theorem r27848 : OptReplay.Span certDb 27848 27849 :=
  OptReplay.advanceRup certDb 27848 [(24479,80), (27847,512)] (by decide +kernel)
private theorem r27849 : OptReplay.Span certDb 27849 27850 :=
  OptReplay.advanceRup certDb 27849 [(23456,313), (23482,281), (24052,257), (23444,321), (21885,512)] (by decide +kernel)
private theorem r27850 : OptReplay.Span certDb 27850 27851 :=
  OptReplay.advanceRup certDb 27850 [(22749,451), (111,403), (21381,512)] (by decide +kernel)
private theorem r27851 : OptReplay.Span certDb 27851 27852 :=
  OptReplay.advanceRup certDb 27851 [(7120,35), (7119,43), (1101,115), (25768,90), (26507,512)] (by decide +kernel)
private theorem r27852 : OptReplay.Span certDb 27852 27853 :=
  OptReplay.advanceRup certDb 27852 [(1182,51), (1101,115), (1245,444), (27328,493), (1260,106), (6794,91), (6774,99), (6808,75), (25090,477), (7297,34), (1248,460), (24641,512)] (by decide +kernel)
private theorem r27853 : OptReplay.Span certDb 27853 27854 :=
  OptReplay.advanceRup certDb 27853 [(1120,43), (8888,122), (1065,59), (6375,27), (6374,51), (7287,512)] (by decide +kernel)
private theorem r27854 : OptReplay.Span certDb 27854 27855 :=
  OptReplay.advanceRup certDb 27854 [(6956,3), (6946,67), (7269,512)] (by decide +kernel)
private theorem r27855 : OptReplay.Span certDb 27855 27856 :=
  OptReplay.advanceRup certDb 27855 [(1052,31), (24109,79), (6282,15), (7282,512)] (by decide +kernel)
private theorem r27856 : OptReplay.Span certDb 27856 27857 :=
  OptReplay.advanceRup certDb 27856 [(3836,311), (3841,287), (7312,306), (7291,282), (3982,512)] (by decide +kernel)
private theorem r27857 : OptReplay.Span certDb 27857 27858 :=
  OptReplay.advanceRup certDb 27857 [(1163,91), (6458,123), (7183,75), (7329,114), (23289,512)] (by decide +kernel)
private theorem r27858 : OptReplay.Span certDb 27858 27859 :=
  OptReplay.advanceRup certDb 27858 [(3810,327), (3815,287), (7505,452), (7477,412), (2910,512)] (by decide +kernel)
private theorem r27859 : OptReplay.Span certDb 27859 27860 :=
  OptReplay.advanceRup certDb 27859 [(19571,405), (26429,477), (23334,437), (7548,512)] (by decide +kernel)
private theorem r27860 : OptReplay.Span certDb 27860 27861 :=
  OptReplay.advanceRup certDb 27860 [(27307,91), (1192,11), (8880,512)] (by decide +kernel)
private theorem r27861 : OptReplay.Span certDb 27861 27862 :=
  OptReplay.advanceRup certDb 27861 [(288,437), (26090,509), (17093,477), (7572,512)] (by decide +kernel)
private theorem r27862 : OptReplay.Span certDb 27862 27863 :=
  OptReplay.advanceRup certDb 27862 [(341,421), (18629,389), (21480,509), (23455,512)] (by decide +kernel)
private theorem r27863 : OptReplay.Span certDb 27863 27864 :=
  OptReplay.advanceRup certDb 27863 [(25714,461), (20274,421), (1248,74), (1239,34), (7100,512)] (by decide +kernel)
private theorem r27864 : OptReplay.Span certDb 27864 27865 :=
  OptReplay.advanceRup certDb 27864 [(1239,420), (22497,413), (1236,26), (21945,91), (27405,51), (18505,99), (7297,512)] (by decide +kernel)
private theorem r27865 : OptReplay.Span certDb 27865 27866 :=
  OptReplay.advanceRup certDb 27865 [(3909,373), (4602,357), (17347,512)] (by decide +kernel)
private theorem r27866 : OptReplay.Span certDb 27866 27867 :=
  OptReplay.advanceRup certDb 27866 [(1239,34), (16479,66), (8880,10), (6832,512)] (by decide +kernel)
private theorem r27867 : OptReplay.Span certDb 27867 27868 :=
  OptReplay.advanceRup certDb 27867 [(1260,106), (20467,123), (6797,75), (6803,43), (1248,460), (8888,508), (24350,421), (1494,437), (24957,396), (7554,484), (1461,512)] (by decide +kernel)
private theorem r27868 : OptReplay.Span certDb 27868 27869 :=
  OptReplay.advanceRup certDb 27868 [(1260,106), (17904,115), (27867,35), (1239,420), (22497,413), (24350,461), (1236,26), (1248,74), (25623,512)] (by decide +kernel)
private theorem r27869 : OptReplay.Span certDb 27869 27870 :=
  OptReplay.advanceRup certDb 27869 [(1239,420), (22497,413), (24350,461), (1236,26), (1248,74), (26564,99), (1190,51), (6591,115), (7297,512)] (by decide +kernel)
private theorem r27870 : OptReplay.Span certDb 27870 27871 :=
  OptReplay.advanceRup certDb 27870 [(1260,106), (1120,43), (22497,413), (25132,477), (1236,26), (7543,396), (6375,123), (1518,509), (8888,512)] (by decide +kernel)
private theorem r27871 : OptReplay.Span certDb 27871 27872 :=
  OptReplay.advanceRup certDb 27871 [(6819,59), (1120,43), (6375,123), (7174,67), (8888,508), (27,477), (1494,437), (16479,452), (7554,484), (1462,512)] (by decide +kernel)
private theorem r27872 : OptReplay.Span certDb 27872 27873 :=
  OptReplay.advanceRup certDb 27872 [(1260,106), (7553,474), (27869,34), (19885,99), (27868,91), (1248,74), (6819,59), (6823,3), (27870,421), (27871,27), (1236,412), (7270,122), (224,477), (2904,453), (6377,67), (16479,512)] (by decide +kernel)
private theorem r27873 : OptReplay.Span certDb 27873 27874 :=
  OptReplay.advanceRup certDb 27873 [(1065,59), (6378,67), (16479,512)] (by decide +kernel)
private theorem r27874 : OptReplay.Span certDb 27874 27875 :=
  OptReplay.advanceRup certDb 27874 [(7329,82), (20104,477), (6830,43), (6832,11), (6810,51), (24142,508), (1494,437), (17176,512)] (by decide +kernel)
private theorem r27875 : OptReplay.Span certDb 27875 27876 :=
  OptReplay.advanceRup certDb 27875 [(1260,106), (7553,474), (27868,91), (27869,34), (27872,460), (23507,389), (20104,477), (17708,453), (24350,421), (17905,115), (24112,413), (1236,26), (27871,75), (27873,123), (7329,82), (27874,67), (16479,58), (1124,43), (6813,51), (19603,508), (6839,11), (1494,437), (17176,512)] (by decide +kernel)
private theorem r27876 : OptReplay.Span certDb 27876 27877 :=
  OptReplay.advanceRup certDb 27876 [(20104,477), (17708,453), (7572,508), (19019,389), (24204,484), (7533,404), (1467,512)] (by decide +kernel)
private theorem r27877 : OptReplay.Span certDb 27877 27878 :=
  OptReplay.advanceRup certDb 27877 [(24358,509), (25396,429), (1121,11), (1120,43), (27853,18), (8888,122), (26675,59), (6824,27), (6798,91), (6822,51), (6808,83), (23967,115), (19510,99), (23128,512)] (by decide +kernel)
private theorem r27878 : OptReplay.Span certDb 27878 27879 :=
  OptReplay.advanceRup certDb 27878 [(24358,509), (25396,429), (142,453), (24339,421), (1239,34), (19603,59), (6666,115), (7174,67), (16479,90), (25623,512)] (by decide +kernel)
private theorem r27879 : OptReplay.Span certDb 27879 27880 :=
  OptReplay.advanceRup certDb 27879 [(3848,303), (3235,383), (14122,512)] (by decide +kernel)
private theorem r27880 : OptReplay.Span certDb 27880 27881 :=
  OptReplay.advanceRup certDb 27880 [(7328,338), (7272,70), (7308,54), (3969,315), (6886,63), (7315,512)] (by decide +kernel)
private theorem r27881 : OptReplay.Span certDb 27881 27882 :=
  OptReplay.advanceRup certDb 27881 [(1046,119), (476,275), (6282,23), (6270,79), (6280,47), (17282,7), (7267,258), (3977,323), (27880,86), (13939,70), (6264,512)] (by decide +kernel)
private theorem r27882 : OptReplay.Span certDb 27882 27883 :=
  OptReplay.advanceRup certDb 27882 [(19279,367), (377,383), (588,319), (7497,512)] (by decide +kernel)
private theorem r27883 : OptReplay.Span certDb 27883 27884 :=
  OptReplay.advanceRup certDb 27883 [(1178,43), (1177,51), (23543,99), (21515,107), (20403,512)] (by decide +kernel)
private theorem r27884 : OptReplay.Span certDb 27884 27885 :=
  OptReplay.advanceRup certDb 27884 [(489,369), (574,321), (575,305), (26820,272), (23664,313), (22784,345), (4446,289), (7480,512)] (by decide +kernel)
private theorem r27885 : OptReplay.Span certDb 27885 27886 :=
  OptReplay.advanceRup certDb 27885 [(27843,505), (162,425), (163,393), (27481,473), (23529,441), (25194,512)] (by decide +kernel)
private theorem r27886 : OptReplay.Span certDb 27886 27887 :=
  OptReplay.advanceRup certDb 27886 [(11317,113), (12986,49), (12996,33), (12566,97), (7294,512)] (by decide +kernel)
private theorem r27887 : OptReplay.Span certDb 27887 27888 :=
  OptReplay.advanceRup certDb 27887 [(3668,289), (17615,512)] (by decide +kernel)
private theorem r27888 : OptReplay.Span certDb 27888 27889 :=
  OptReplay.advanceRup certDb 27888 [(283,463), (23505,487), (7569,512)] (by decide +kernel)
private theorem r27889 : OptReplay.Span certDb 27889 27890 :=
  OptReplay.advanceRup certDb 27889 [(25957,59), (24511,429), (1245,444), (20469,509), (24434,388), (2573,512)] (by decide +kernel)
private theorem r27890 : OptReplay.Span certDb 27890 27891 :=
  OptReplay.advanceRup certDb 27890 [(339,423), (19955,391), (315,447), (7453,262), (7557,454), (5084,327), (4231,367), (20359,512)] (by decide +kernel)
private theorem r27891 : OptReplay.Span certDb 27891 27892 :=
  OptReplay.advanceRup certDb 27891 [(7453,262), (4944,343), (5102,295), (27365,271), (14089,512)] (by decide +kernel)
private theorem r27892 : OptReplay.Span certDb 27892 27893 :=
  OptReplay.advanceRup certDb 27892 [(174,487), (3097,447), (7501,318), (5073,327), (20477,262), (4246,367), (14126,512)] (by decide +kernel)
private theorem r27893 : OptReplay.Span certDb 27893 27894 :=
  OptReplay.advanceRup certDb 27893 [(664,311), (7499,438), (27890,431), (27891,390), (27892,455), (24913,487), (7569,494), (7505,326), (23628,399), (505,367), (5073,319), (24275,511), (14120,512)] (by decide +kernel)
private theorem r27894 : OptReplay.Span certDb 27894 27895 :=
  OptReplay.advanceRup certDb 27894 [(7501,446), (14120,510), (1384,512)] (by decide +kernel)
private theorem r27895 : OptReplay.Span certDb 27895 27896 :=
  OptReplay.advanceRup certDb 27895 [(372,407), (3153,447), (20205,512)] (by decide +kernel)
private theorem r27896 : OptReplay.Span certDb 27896 27897 :=
  OptReplay.advanceRup certDb 27896 [(507,367), (27894,318), (5074,327), (7505,454), (14126,486), (174,512)] (by decide +kernel)
private theorem r27897 : OptReplay.Span certDb 27897 27898 :=
  OptReplay.advanceRup certDb 27897 [(7495,364), (27896,271), (7465,398), (3153,447), (2526,487), (27895,310), (7501,318), (628,343), (4225,367), (3320,383), (663,303), (696,295), (21315,351), (7515,374), (14126,326), (7457,262), (3833,512)] (by decide +kernel)
private theorem r27898 : OptReplay.Span certDb 27898 27899 :=
  OptReplay.advanceRup certDb 27898 [(2511,407), (2507,447), (20205,512)] (by decide +kernel)
private theorem r27899 : OptReplay.Span certDb 27899 27900 :=
  OptReplay.advanceRup certDb 27899 [(7453,262), (27891,287), (14089,294), (5094,311), (681,327), (4229,367), (7505,454), (27898,487), (14126,462), (3003,407), (2982,447), (20205,512)] (by decide +kernel)
private theorem r27900 : OptReplay.Span certDb 27900 27901 :=
  OptReplay.advanceRup certDb 27900 [(7453,262), (7495,364), (27899,430), (2522,487), (315,447), (283,463), (3187,407), (2723,479), (7501,318), (27893,287), (20205,310), (4225,367), (5077,327), (14126,512)] (by decide +kernel)
private theorem r27901 : OptReplay.Span certDb 27901 27902 :=
  OptReplay.advanceRup certDb 27901 [(7453,262), (27900,335), (7509,462), (283,431), (2995,447), (14089,294), (7501,318), (5259,287), (699,303), (20210,367), (23212,512)] (by decide +kernel)
private theorem r27902 : OptReplay.Span certDb 27902 27903 :=
  OptReplay.advanceRup certDb 27902 [(7509,462), (171,487), (7453,262), (7495,364), (3856,349), (7501,318), (18506,287), (18228,415), (7537,510), (1340,479), (14100,398), (27901,270), (3003,407), (5253,311), (20205,512)] (by decide +kernel)
private theorem r27903 : OptReplay.Span certDb 27903 27904 :=
  OptReplay.advanceRup certDb 27903 [(7509,462), (171,487), (27902,446), (22457,406), (318,512)] (by decide +kernel)
private theorem r27904 : OptReplay.Span certDb 27904 27905 :=
  OptReplay.advanceRup certDb 27904 [(171,487), (22457,406), (318,512)] (by decide +kernel)
private theorem r27905 : OptReplay.Span certDb 27905 27906 :=
  OptReplay.advanceRup certDb 27905 [(7465,398), (27900,512)] (by decide +kernel)
private theorem r27906 : OptReplay.Span certDb 27906 27907 :=
  OptReplay.advanceRup certDb 27906 [(27492,277), (7495,364), (24,493), (32,445), (19,501), (25,413), (1463,453), (1468,437), (23510,476), (1471,397), (1470,421), (24511,404), (21449,461), (1486,389), (7453,262), (27903,334), (27905,270), (739,295), (5097,311), (507,367), (587,351), (5086,327), (4540,359), (7505,454), (7487,318), (23198,287), (27898,487), (14126,462), (27904,447), (2984,407), (14105,512)] (by decide +kernel)
private theorem r27907 : OptReplay.Span certDb 27907 27908 :=
  OptReplay.advanceRup certDb 27907 [(587,351), (5086,327), (4540,359), (7517,478), (7505,454), (7519,486), (2479,512)] (by decide +kernel)
private theorem r27908 : OptReplay.Span certDb 27908 27909 :=
  OptReplay.advanceRup certDb 27908 [(3856,349), (2479,479), (2507,447), (7517,350), (7501,318), (25994,374), (17626,287), (4759,311), (27898,512)] (by decide +kernel)
private theorem r27909 : OptReplay.Span certDb 27909 27910 :=
  OptReplay.advanceRup certDb 27909 [(3856,349), (27492,277), (7505,454), (27908,487), (7519,358), (555,287), (4512,351), (7517,478), (27461,311), (210,447), (2709,407), (14105,512)] (by decide +kernel)
private theorem r27910 : OptReplay.Span certDb 27910 27911 :=
  OptReplay.advanceRup certDb 27910 [(3856,349), (24,493), (32,445), (7568,460), (21480,420), (24839,501), (18629,389), (27862,437), (260,469), (26329,413), (1483,477), (7453,262), (27907,271), (7465,398), (27909,326), (547,359), (5084,287), (5077,311), (7519,486), (14091,510), (27898,455), (2484,479), (1338,423), (1331,447), (7557,512)] (by decide +kernel)
private theorem r27911 : OptReplay.Span certDb 27911 27912 :=
  OptReplay.advanceRup certDb 27911 [(547,359), (5086,271), (682,279), (7519,486), (7465,398), (7473,406), (2524,512)] (by decide +kernel)
private theorem r27912 : OptReplay.Span certDb 27912 27913 :=
  OptReplay.advanceRup certDb 27912 [(7465,398), (2484,479), (2522,431), (7517,350), (14089,294), (4766,512)] (by decide +kernel)
private theorem r27913 : OptReplay.Span certDb 27913 27914 :=
  OptReplay.advanceRup certDb 27913 [(27911,327), (171,463), (27912,270), (755,279), (507,367), (7473,406), (2181,495), (2511,455), (16828,358), (4540,512)] (by decide +kernel)
private theorem r27914 : OptReplay.Span certDb 27914 27915 :=
  OptReplay.advanceRup certDb 27914 [(27913,487), (7519,358), (4540,271), (554,295), (4539,279), (7465,398), (14089,430), (7473,406), (3187,512)] (by decide +kernel)
private theorem r27915 : OptReplay.Span certDb 27915 27916 :=
  OptReplay.advanceRup certDb 27915 [(7495,364), (3856,349), (27492,277), (24,493), (27910,452), (1514,405), (1504,461), (1513,421), (7542,500), (20,477), (1408,389), (7453,262), (27914,512)] (by decide +kernel)
private theorem r27916 : OptReplay.Span certDb 27916 27917 :=
  OptReplay.advanceRup certDb 27916 [(24,493), (32,445), (21480,461), (7568,452), (7509,462), (1514,405), (171,487), (27904,447), (7542,500), (7519,358), (7501,318), (20,477), (554,295), (4517,351), (4555,279), (14114,454), (7473,406), (2984,512)] (by decide +kernel)
private theorem r27917 : OptReplay.Span certDb 27917 27918 :=
  OptReplay.advanceRup certDb 27917 [(24431,327), (318,447), (2984,463), (7501,318), (14126,366), (4186,512)] (by decide +kernel)
private theorem r27918 : OptReplay.Span certDb 27918 27919 :=
  OptReplay.advanceRup certDb 27918 [(555,287), (24431,327), (14126,366), (4186,319), (4198,271), (7501,446), (7465,398), (317,415), (2716,479), (16779,512)] (by decide +kernel)
private theorem r27919 : OptReplay.Span certDb 27919 27920 :=
  OptReplay.advanceRup certDb 27919 [(3856,349), (7519,358), (24431,327), (555,287), (7505,454), (27917,407), (27918,462), (27904,447), (7501,318), (20205,310), (4550,512)] (by decide +kernel)
private theorem r27920 : OptReplay.Span certDb 27920 27921 :=
  OptReplay.advanceRup certDb 27920 [(176,415), (171,463), (3856,349), (24431,327), (555,287), (7505,454), (27898,310), (2479,479), (4560,271), (16779,512)] (by decide +kernel)
private theorem r27921 : OptReplay.Span certDb 27921 27922 :=
  OptReplay.advanceRup certDb 27921 [(176,415), (171,463), (7505,454), (7507,366), (2479,479), (2507,447), (7517,350), (7501,318), (4782,271), (4246,287), (16779,512)] (by decide +kernel)
private theorem r27922 : OptReplay.Span certDb 27922 27923 :=
  OptReplay.advanceRup certDb 27922 [(176,415), (171,463), (14091,510), (1331,447), (1317,479), (7501,318), (16779,270), (5202,512)] (by decide +kernel)
private theorem r27923 : OptReplay.Span certDb 27923 27924 :=
  OptReplay.advanceRup certDb 27923 [(27922,286), (5201,319), (4774,351), (7501,446), (7517,478), (2482,512)] (by decide +kernel)
private theorem r27924 : OptReplay.Span certDb 27924 27925 :=
  OptReplay.advanceRup certDb 27924 [(3856,349), (27492,277), (24,493), (32,445), (27916,420), (1528,413), (1483,477), (341,437), (1513,453), (27919,486), (27920,359), (27921,326), (27923,512)] (by decide +kernel)
private theorem r27925 : OptReplay.Span certDb 27925 27926 :=
  OptReplay.advanceRup certDb 27925 [(7495,364), (24,493), (32,445), (27915,335), (27924,263), (7453,388), (35,413), (18629,461), (7568,452), (7543,476), (27727,405), (3120,437), (22432,512)] (by decide +kernel)
private theorem r27926 : OptReplay.Span certDb 27926 27927 :=
  OptReplay.advanceRup certDb 27926 [(171,487), (27904,447), (7519,358), (7501,318), (554,295), (4517,351), (4555,279), (7517,478), (14114,454), (7473,406), (2709,512)] (by decide +kernel)
private theorem r27927 : OptReplay.Span certDb 27927 27928 :=
  OptReplay.advanceRup certDb 27927 [(554,295), (4539,279), (4512,351), (7473,406), (7517,478), (318,447), (2709,455), (14114,512)] (by decide +kernel)
private theorem r27928 : OptReplay.Span certDb 27928 27929 :=
  OptReplay.advanceRup certDb 27928 [(7519,486), (7509,334), (2479,455), (2484,399), (1317,511), (24311,406), (14091,286), (2181,495), (5084,327), (4231,367), (16828,512)] (by decide +kernel)
private theorem r27929 : OptReplay.Span certDb 27929 27930 :=
  OptReplay.advanceRup certDb 27929 [(7495,364), (3856,349), (27492,277), (24,493), (32,445), (27906,485), (27925,396), (350,421), (352,389), (1418,501), (21480,461), (7453,262), (7554,436), (7568,452), (27583,413), (1524,405), (2759,477), (27926,463), (7509,334), (27927,359), (7519,486), (176,415), (27928,479), (7545,398), (7517,350), (2524,407), (4767,279), (7473,512)] (by decide +kernel)
private theorem r27930 : OptReplay.Span certDb 27930 27931 :=
  OptReplay.advanceRup certDb 27930 [(32,445), (1524,405), (341,421), (27927,359), (7519,486), (2516,447), (174,455), (2525,407), (7501,318), (7473,278), (4781,351), (5261,295), (14114,512)] (by decide +kernel)
private theorem r27931 : OptReplay.Span certDb 27931 27932 :=
  OptReplay.advanceRup certDb 27931 [(27930,437), (32,445), (7548,412), (23614,397), (1528,421), (27927,359), (7519,486), (2526,399), (2525,407), (7465,270), (7473,278), (755,512)] (by decide +kernel)
private theorem r27932 : OptReplay.Span certDb 27932 27933 :=
  OptReplay.advanceRup certDb 27932 [(3856,349), (27492,277), (32,445), (27930,437), (27931,404), (1417,501), (1529,413), (1514,453), (7554,420), (27907,271), (27909,326), (350,397), (7465,398), (5084,287), (5077,311), (27895,512)] (by decide +kernel)
private theorem r27933 : OptReplay.Span certDb 27933 27934 :=
  OptReplay.advanceRup certDb 27933 [(24,493), (20,501), (1483,421), (24511,404), (7554,436), (22266,512)] (by decide +kernel)
private theorem r27934 : OptReplay.Span certDb 27934 27935 :=
  OptReplay.advanceRup certDb 27934 [(24,493), (32,445), (1524,405), (27862,461), (7509,462), (283,431), (171,487), (3004,407), (7519,358), (7473,278), (4555,319), (4197,367), (27894,512)] (by decide +kernel)
private theorem r27935 : OptReplay.Span certDb 27935 27936 :=
  OptReplay.advanceRup certDb 27935 [(32,445), (7548,412), (23614,397), (1528,421), (21480,461), (7509,462), (3005,399), (3004,407), (7465,270), (7473,278), (755,512)] (by decide +kernel)
private theorem r27936 : OptReplay.Span certDb 27936 27937 :=
  OptReplay.advanceRup certDb 27936 [(3097,455), (2516,487), (7505,326), (7519,358), (24431,512)] (by decide +kernel)
private theorem r27937 : OptReplay.Span certDb 27937 27938 :=
  OptReplay.advanceRup certDb 27937 [(4550,359), (5197,327), (7519,486), (27921,512)] (by decide +kernel)
private theorem r27938 : OptReplay.Span certDb 27938 27939 :=
  OptReplay.advanceRup certDb 27938 [(7495,364), (3856,349), (27492,277), (32,445), (27933,477), (27932,335), (27934,437), (27935,404), (1417,501), (1529,413), (1514,453), (7554,420), (350,397), (27936,447), (7501,318), (18506,287), (27937,311), (27895,399), (14105,406), (7465,270), (302,455), (5202,327), (7505,512)] (by decide +kernel)
private theorem r27939 : OptReplay.Span certDb 27939 27940 :=
  OptReplay.advanceRup certDb 27939 [(3104,431), (2985,463), (7509,334), (27892,287), (27897,512)] (by decide +kernel)
private theorem r27940 : OptReplay.Span certDb 27940 27941 :=
  OptReplay.advanceRup certDb 27940 [(5201,287), (5202,271), (5197,311), (7465,398), (27895,512)] (by decide +kernel)
private theorem r27941 : OptReplay.Span certDb 27941 27942 :=
  OptReplay.advanceRup certDb 27941 [(7495,364), (24,493), (32,445), (27938,484), (25,413), (1463,453), (1468,437), (23510,476), (1471,397), (1470,421), (21449,461), (27939,455), (7505,326), (27940,319), (7501,446), (1384,511), (3153,399), (315,431), (14120,366), (7465,270), (4241,512)] (by decide +kernel)
private theorem r27942 : OptReplay.Span certDb 27942 27943 :=
  OptReplay.advanceRup certDb 27942 [(7501,446), (1384,511), (3153,399), (315,431), (318,407), (14120,366), (7465,270), (14093,342), (4219,512)] (by decide +kernel)
private theorem r27943 : OptReplay.Span certDb 27943 27944 :=
  OptReplay.advanceRup certDb 27943 [(27941,263), (7495,364), (3856,349), (27492,277), (24,493), (32,445), (25,413), (1463,453), (1468,437), (23510,476), (1471,397), (1470,421), (7548,404), (27,469), (21449,461), (1486,389), (27939,455), (7505,326), (27942,318), (23667,335), (7509,462), (3005,399), (3004,407), (7465,270), (14093,342), (5200,287), (4947,311), (14100,478), (14105,446), (1804,503), (20439,512)] (by decide +kernel)
private theorem r27944 : OptReplay.Span certDb 27944 27945 :=
  OptReplay.advanceRup certDb 27944 [(294,395), (24205,419), (25645,402), (21380,426), (3061,512)] (by decide +kernel)
private theorem r27945 : OptReplay.Span certDb 27945 27946 :=
  OptReplay.advanceRup certDb 27945 [(21385,426), (1251,82), (2348,491), (6814,107), (1260,512)] (by decide +kernel)
private theorem r27946 : OptReplay.Span certDb 27946 27947 :=
  OptReplay.advanceRup certDb 27946 [(1257,482), (1236,410), (7270,2), (27944,459), (27945,466), (27421,418), (2590,475), (27650,91), (1254,512)] (by decide +kernel)
private theorem r27947 : OptReplay.Span certDb 27947 27948 :=
  OptReplay.advanceRup certDb 27947 [(102,499), (2590,467), (1263,114), (1251,82), (21306,512)] (by decide +kernel)
private theorem r27948 : OptReplay.Span certDb 27948 27949 :=
  OptReplay.advanceRup certDb 27948 [(27933,477), (24,493), (32,445), (16942,507), (7568,460), (7555,420), (24839,501), (27862,437), (260,469), (350,397), (1528,413), (24389,58), (24382,123), (24393,99), (1257,482), (27946,26), (1208,51), (27307,91), (1254,474), (27947,419), (8893,498), (27828,491), (27822,10), (1260,106), (6839,512)] (by decide +kernel)
private theorem r27949 : OptReplay.Span certDb 27949 27950 :=
  OptReplay.advanceRup certDb 27949 [(27570,442), (22438,459), (156,491), (1248,74), (22462,512)] (by decide +kernel)
private theorem r27950 : OptReplay.Span certDb 27950 27951 :=
  OptReplay.advanceRup certDb 27950 [(27948,452), (1513,421), (1504,461), (1514,405), (27933,477), (24,493), (32,445), (16942,507), (7548,436), (7543,396), (1413,501), (2908,469), (27949,403), (1233,18), (20068,482), (23190,35), (1239,418), (24205,459), (102,499), (27378,451), (1248,74), (1263,114), (21381,466), (6665,43), (22444,443), (27415,427), (2590,475), (26509,512)] (by decide +kernel)
private theorem r27951 : OptReplay.Span certDb 27951 27952 :=
  OptReplay.advanceRup certDb 27951 [(1245,58), (27723,512)] (by decide +kernel)
private theorem r27952 : OptReplay.Span certDb 27952 27953 :=
  OptReplay.advanceRup certDb 27952 [(302,407), (174,487), (3097,447), (2985,463), (7473,278), (7519,358), (7501,318), (7509,334), (4534,512)] (by decide +kernel)
private theorem r27953 : OptReplay.Span certDb 27953 27954 :=
  OptReplay.advanceRup certDb 27953 [(7473,278), (14093,342), (4959,295), (4745,351), (14114,512)] (by decide +kernel)
private theorem r27954 : OptReplay.Span certDb 27954 27955 :=
  OptReplay.advanceRup certDb 27954 [(27953,406), (2525,487), (3004,463), (7519,358), (7509,334), (4533,295), (4510,351), (14114,512)] (by decide +kernel)
private theorem r27955 : OptReplay.Span certDb 27955 27956 :=
  OptReplay.advanceRup certDb 27955 [(27954,446), (3153,399), (318,407), (7465,270), (7473,278), (5092,335), (4780,351), (7509,462), (7517,478), (2698,512)] (by decide +kernel)
private theorem r27956 : OptReplay.Span certDb 27956 27957 :=
  OptReplay.advanceRup certDb 27956 [(7495,364), (3856,349), (27492,277), (24,493), (32,445), (27929,390), (27941,263), (27943,485), (27933,477), (27948,452), (1514,405), (1504,461), (1513,421), (27950,412), (1523,437), (23614,397), (35,389), (26104,469), (27952,455), (27955,319), (7501,446), (1384,511), (315,431), (318,407), (2516,487), (14120,366), (7473,278), (14093,342), (7519,358), (4181,512)] (by decide +kernel)
private theorem r27957 : OptReplay.Span certDb 27957 27958 :=
  OptReplay.advanceRup certDb 27957 [(7473,278), (14093,342), (633,512)] (by decide +kernel)
private theorem r27958 : OptReplay.Span certDb 27958 27959 :=
  OptReplay.advanceRup certDb 27958 [(27305,471), (364,415), (2521,487), (1388,511), (2720,479), (25940,503), (7573,512)] (by decide +kernel)
private theorem r27959 : OptReplay.Span certDb 27959 27960 :=
  OptReplay.advanceRup certDb 27959 [(372,399), (27958,447), (7465,270), (7501,318), (4777,351), (696,295), (14114,512)] (by decide +kernel)
private theorem r27960 : OptReplay.Span certDb 27960 27961 :=
  OptReplay.advanceRup certDb 27960 [(27959,407), (7473,278), (27957,262), (755,271), (4559,359), (5096,335), (7465,398), (7519,486), (7509,462), (2506,512)] (by decide +kernel)
private theorem r27961 : OptReplay.Span certDb 27961 27962 :=
  OptReplay.advanceRup certDb 27961 [(26104,469), (35,389), (27960,454), (302,407), (253,471), (174,487), (27548,495), (7473,278), (7519,358), (26792,423), (698,319), (27571,431), (4559,263), (21481,367), (7556,502), (7564,462), (21494,510), (1265,512)] (by decide +kernel)
private theorem r27962 : OptReplay.Span certDb 27962 27963 :=
  OptReplay.advanceRup certDb 27962 [(698,319), (755,271), (5295,295), (7501,446), (7465,398), (14089,430), (3098,512)] (by decide +kernel)
private theorem r27963 : OptReplay.Span certDb 27963 27964 :=
  OptReplay.advanceRup certDb 27963 [(27962,279), (7473,406), (27433,447), (7501,318), (696,295), (5253,271), (14089,430), (7465,398), (3109,512)] (by decide +kernel)
private theorem r27964 : OptReplay.Span certDb 27964 27965 :=
  OptReplay.advanceRup certDb 27964 [(5197,327), (696,295), (4550,359), (5253,271), (20196,495), (7519,486), (7465,398), (2504,463), (7509,334), (16828,366), (4225,512)] (by decide +kernel)
private theorem r27965 : OptReplay.Span certDb 27965 27966 :=
  OptReplay.advanceRup certDb 27965 [(3000,463), (3156,431), (7509,334), (5094,295), (5097,271), (14089,512)] (by decide +kernel)
private theorem r27966 : OptReplay.Span certDb 27966 27967 :=
  OptReplay.advanceRup certDb 27966 [(27964,319), (7501,446), (27965,399), (7465,270), (5097,335), (4560,359), (7509,462), (7519,486), (2500,512)] (by decide +kernel)
private theorem r27967 : OptReplay.Span certDb 27967 27968 :=
  OptReplay.advanceRup certDb 27967 [(24,493), (32,445), (27933,477), (27948,452), (27950,412), (1514,405), (1504,461), (1513,421), (1523,437), (23614,397), (35,389), (7499,310), (27961,391), (7453,262), (27963,455), (27966,407), (7473,278), (698,319), (5096,335), (755,271), (4559,359), (5295,295), (7501,446), (7509,462), (7519,486), (14089,430), (2498,512)] (by decide +kernel)
private theorem r27968 : OptReplay.Span certDb 27968 27969 :=
  OptReplay.advanceRup certDb 27968 [(2982,455), (209,479), (22457,486), (7505,326), (20063,431), (681,295), (14089,512)] (by decide +kernel)
private theorem r27969 : OptReplay.Span certDb 27969 27970 :=
  OptReplay.advanceRup certDb 27969 [(7465,398), (27968,463), (7509,334), (5077,327), (5094,295), (7505,454), (14089,430), (3098,512)] (by decide +kernel)
private theorem r27970 : OptReplay.Span certDb 27970 27971 :=
  OptReplay.advanceRup certDb 27970 [(7501,446), (27969,270), (739,295), (5097,335), (3846,375), (7509,462), (14113,486), (22456,511), (26791,455), (2498,431), (14120,366), (7505,326), (4241,512)] (by decide +kernel)
private theorem r27971 : OptReplay.Span certDb 27971 27972 :=
  OptReplay.advanceRup certDb 27971 [(396,381), (7495,364), (469,309), (27970,318), (5197,327), (696,295), (5253,271), (7505,454), (14089,430), (7465,398), (347,423), (2512,487), (7556,502), (26764,374), (1837,463), (3758,367), (14126,512)] (by decide +kernel)
private theorem r27972 : OptReplay.Span certDb 27972 27973 :=
  OptReplay.advanceRup certDb 27972 [(5197,327), (5253,271), (7505,454), (7465,398), (253,471), (349,431), (2994,463), (7564,512)] (by decide +kernel)
private theorem r27973 : OptReplay.Span certDb 27973 27974 :=
  OptReplay.advanceRup certDb 27973 [(7499,310), (349,431), (3102,455), (7505,326), (631,343), (681,295), (5077,335), (5204,303), (3833,375), (7509,462), (16816,470), (14113,486), (23838,512)] (by decide +kernel)
private theorem r27974 : OptReplay.Span certDb 27974 27975 :=
  OptReplay.advanceRup certDb 27974 [(7499,310), (27972,319), (7501,446), (27973,399), (7465,270), (739,295), (5097,335), (4966,343), (3846,375), (27365,287), (14113,486), (14100,478), (2483,512)] (by decide +kernel)
private theorem r27975 : OptReplay.Span certDb 27975 27976 :=
  OptReplay.advanceRup certDb 27975 [(27433,455), (27965,399), (7505,326), (5207,287), (5077,335), (14100,478), (7509,462), (2700,512)] (by decide +kernel)
private theorem r27976 : OptReplay.Span certDb 27976 27977 :=
  OptReplay.advanceRup certDb 27976 [(469,309), (7499,310), (27974,391), (27971,406), (27975,447), (7501,318), (5197,327), (696,295), (5253,271), (7505,454), (14089,430), (7465,398), (3109,512)] (by decide +kernel)
private theorem r27977 : OptReplay.Span certDb 27977 27978 :=
  OptReplay.advanceRup certDb 27977 [(302,455), (372,399), (27958,447), (7505,326), (7465,270), (7501,318), (3831,375), (5074,335), (696,295), (14113,486), (7509,462), (2505,512)] (by decide +kernel)
private theorem r27978 : OptReplay.Span certDb 27978 27979 :=
  OptReplay.advanceRup certDb 27978 [(695,303), (696,295), (7457,270), (3836,375), (14113,486), (174,455), (7505,326), (14093,342), (4947,512)] (by decide +kernel)
private theorem r27979 : OptReplay.Span certDb 27979 27980 :=
  OptReplay.advanceRup certDb 27979 [(27978,319), (7505,326), (14093,342), (4950,295), (4951,287), (628,335), (17728,270), (7509,462), (26876,375), (24482,502), (14113,486), (1781,479), (1803,399), (14100,512)] (by decide +kernel)
private theorem r27980 : OptReplay.Span certDb 27980 27981 :=
  OptReplay.advanceRup certDb 27980 [(469,309), (396,381), (24,493), (32,445), (473,269), (3926,301), (3928,261), (3924,317), (3921,325), (26834,284), (26827,357), (3917,333), (7495,364), (27492,277), (3856,349), (27956,439), (27967,484), (19,501), (25,413), (1463,453), (1468,437), (23510,476), (1471,397), (1470,421), (22432,404), (7499,310), (27,469), (21449,461), (1486,389), (27976,263), (7453,390), (27977,407), (27978,319), (7501,446), (27979,454), (3099,431), (210,479), (1379,511), (3102,399), (14120,366), (7465,270), (18956,335), (4252,287), (14100,512)] (by decide +kernel)
private theorem r27981 : OptReplay.Span certDb 27981 27982 :=
  OptReplay.advanceRup certDb 27981 [(18956,335), (4252,287), (4251,295), (14100,478), (7483,422), (22498,512)] (by decide +kernel)
private theorem r27982 : OptReplay.Span certDb 27982 27983 :=
  OptReplay.advanceRup certDb 27982 [(27981,367), (7521,494), (2179,487), (2238,423), (7483,294), (7556,502), (5292,287), (5093,335), (1756,479), (14100,512)] (by decide +kernel)
private theorem r27983 : OptReplay.Span certDb 27983 27984 :=
  OptReplay.advanceRup certDb 27983 [(27982,398), (2241,495), (7521,366), (18956,335), (4251,295), (7509,462), (7483,422), (2999,512)] (by decide +kernel)
private theorem r27984 : OptReplay.Span certDb 27984 27985 :=
  OptReplay.advanceRup certDb 27984 [(7465,398), (2241,495), (7521,366), (14101,374), (457,295), (3762,287), (27625,303), (7457,512)] (by decide +kernel)
private theorem r27985 : OptReplay.Span certDb 27985 27986 :=
  OptReplay.advanceRup certDb 27985 [(18956,335), (4251,295), (7509,462), (7483,422), (3002,512)] (by decide +kernel)
private theorem r27986 : OptReplay.Span certDb 27986 27987 :=
  OptReplay.advanceRup certDb 27986 [(27984,270), (27983,438), (2516,487), (27985,367), (7521,494), (2218,463), (2238,423), (7509,334), (14126,326), (7483,294), (5075,512)] (by decide +kernel)
private theorem r27987 : OptReplay.Span certDb 27987 27988 :=
  OptReplay.advanceRup certDb 27987 [(2516,487), (7521,494), (2218,463), (2238,423), (7509,334), (14126,326), (7483,294), (5082,512)] (by decide +kernel)
private theorem r27988 : OptReplay.Span certDb 27988 27989 :=
  OptReplay.advanceRup certDb 27988 [(7501,446), (27986,311), (7499,438), (3153,399), (7465,270), (27987,366), (507,335), (512,303), (7509,462), (7496,342), (3002,423), (2698,479), (4219,327), (14112,512)] (by decide +kernel)
private theorem r27989 : OptReplay.Span certDb 27989 27990 :=
  OptReplay.advanceRup certDb 27989 [(4245,287), (20210,295), (507,335), (7483,422), (7509,462), (3002,512)] (by decide +kernel)
private theorem r27990 : OptReplay.Span certDb 27990 27991 :=
  OptReplay.advanceRup certDb 27990 [(27989,367), (27987,447), (14105,286), (23569,295), (20477,335), (7483,422), (7509,462), (3002,512)] (by decide +kernel)
private theorem r27991 : OptReplay.Span certDb 27991 27992 :=
  OptReplay.advanceRup certDb 27991 [(7499,438), (27990,271), (7465,398), (3153,447), (3005,463), (14105,286), (7509,334), (20477,512)] (by decide +kernel)
private theorem r27992 : OptReplay.Span certDb 27992 27993 :=
  OptReplay.advanceRup certDb 27992 [(27988,318), (27991,310), (695,303), (696,295), (7483,422), (7457,270), (25655,487), (5087,335), (3836,375), (7509,462), (14113,438), (3002,512)] (by decide +kernel)
private theorem r27993 : OptReplay.Span certDb 27993 27994 :=
  OptReplay.advanceRup certDb 27993 [(24,493), (32,445), (27948,484), (19,501), (25,413), (1468,437), (23510,476), (1471,397), (1470,421), (21449,461), (27992,512)] (by decide +kernel)
private theorem r27994 : OptReplay.Span certDb 27994 27995 :=
  OptReplay.advanceRup certDb 27994 [(3153,399), (2516,487), (7465,270), (7519,358), (4558,512)] (by decide +kernel)
private theorem r27995 : OptReplay.Span certDb 27995 27996 :=
  OptReplay.advanceRup certDb 27995 [(5294,295), (5095,335), (4558,359), (7483,422), (7509,462), (7519,486), (2499,512)] (by decide +kernel)
private theorem r27996 : OptReplay.Span certDb 27996 27997 :=
  OptReplay.advanceRup certDb 27996 [(698,319), (720,287), (7501,446), (27995,271), (7465,398), (2241,495), (2721,479), (7521,366), (7517,350), (4249,303), (22181,512)] (by decide +kernel)
private theorem r27997 : OptReplay.Span certDb 27997 27998 :=
  OptReplay.advanceRup certDb 27997 [(3153,447), (3005,463), (2526,487), (7501,318), (7509,334), (7519,358), (4534,512)] (by decide +kernel)
private theorem r27998 : OptReplay.Span certDb 27998 27999 :=
  OptReplay.advanceRup certDb 27998 [(5092,335), (5260,295), (7509,462), (7483,422), (3002,512)] (by decide +kernel)
private theorem r27999 : OptReplay.Span certDb 27999 28000 :=
  OptReplay.advanceRup certDb 27999 [(24,493), (32,445), (27993,452), (1463,485), (1514,405), (1504,461), (1513,421), (27933,477), (27950,412), (7473,278), (1523,437), (23614,397), (27996,311), (7499,438), (27997,399), (7465,270), (27998,319), (7501,446), (2516,487), (7519,358), (4565,295), (19460,367), (7483,422), (7521,494), (2238,512)] (by decide +kernel)
private theorem r28000 : OptReplay.Span certDb 28000 28001 :=
  OptReplay.advanceRup certDb 28000 [(32,445), (35,413), (352,397), (18629,461), (27727,405), (7543,476), (25139,512)] (by decide +kernel)
private theorem r28001 : OptReplay.Span certDb 28001 28002 :=
  OptReplay.advanceRup certDb 28001 [(2525,487), (318,447), (3004,463), (3192,423), (7519,358), (7501,318), (7509,334), (7483,294), (4533,512)] (by decide +kernel)
private theorem r28002 : OptReplay.Span certDb 28002 28003 :=
  OptReplay.advanceRup certDb 28002 [(5087,335), (4777,351), (25851,512)] (by decide +kernel)
private theorem r28003 : OptReplay.Span certDb 28003 28004 :=
  OptReplay.advanceRup certDb 28003 [(396,381), (27980,293), (26835,365), (7495,300), (23513,324), (640,261), (28000,389), (7453,390), (469,309), (25857,333), (3884,357), (3927,269), (27073,277), (23504,349), (27999,406), (372,399), (24,493), (32,445), (7465,270), (7542,500), (20,477), (19,485), (1413,437), (1416,421), (28001,439), (7499,310), (27996,279), (28002,319), (7501,446), (2521,487), (3161,423), (7519,358), (7483,294), (552,512)] (by decide +kernel)
private theorem r28004 : OptReplay.Span certDb 28004 28005 :=
  OptReplay.advanceRup certDb 28004 [(350,421), (1418,501), (1471,485), (7554,436), (27950,412), (27583,512)] (by decide +kernel)
private theorem r28005 : OptReplay.Span certDb 28005 28006 :=
  OptReplay.advanceRup certDb 28005 [(28004,397), (24,493), (7542,500), (28003,460), (24839,512)] (by decide +kernel)
private theorem r28006 : OptReplay.Span certDb 28006 28007 :=
  OptReplay.advanceRup certDb 28006 [(372,399), (318,439), (27982,512)] (by decide +kernel)
private theorem r28007 : OptReplay.Span certDb 28007 28008 :=
  OptReplay.advanceRup certDb 28007 [(28006,447), (7501,318), (5087,335), (4242,367), (7509,462), (7521,494), (2226,512)] (by decide +kernel)
private theorem r28008 : OptReplay.Span certDb 28008 28009 :=
  OptReplay.advanceRup certDb 28008 [(396,381), (27980,293), (26835,365), (7495,300), (23513,324), (640,261), (3884,357), (23504,349), (27073,277), (3927,269), (25857,333), (469,309), (28004,397), (28000,389), (24,493), (32,445), (7453,390), (27999,406), (27305,471), (372,399), (7465,270), (28005,404), (1524,437), (1529,413), (1514,453), (27950,484), (1470,421), (23827,461), (28007,311), (7499,438), (3188,431), (1394,511), (318,447), (82,503), (3004,463), (7565,494), (7501,318), (7573,478), (7509,334), (27989,367), (20307,326), (5074,512)] (by decide +kernel)
private theorem r28009 : OptReplay.Span certDb 28009 28010 :=
  OptReplay.advanceRup certDb 28009 [(739,295), (4247,367), (5202,327), (7483,422), (25655,487), (3002,463), (14126,512)] (by decide +kernel)
private theorem r28010 : OptReplay.Span certDb 28010 28011 :=
  OptReplay.advanceRup certDb 28010 [(28009,271), (7465,398), (372,407), (3153,447), (3005,463), (2526,487), (14105,286), (7509,334), (4231,367), (5201,327), (14126,512)] (by decide +kernel)
private theorem r28011 : OptReplay.Span certDb 28011 28012 :=
  OptReplay.advanceRup certDb 28011 [(7499,438), (28010,319), (7501,446), (3153,399), (7465,270), (739,295), (7483,422), (23582,502), (81,512)] (by decide +kernel)
private theorem r28012 : OptReplay.Span certDb 28012 28013 :=
  OptReplay.advanceRup certDb 28012 [(739,295), (4966,343), (3846,375), (7483,422), (27365,287), (18975,470), (25289,512)] (by decide +kernel)
private theorem r28013 : OptReplay.Span certDb 28013 28014 :=
  OptReplay.advanceRup certDb 28013 [(7501,446), (28012,271), (7465,398), (372,407), (2241,495), (2721,479), (7521,366), (14101,374), (3833,327), (3751,343), (14112,422), (25289,471), (18978,512)] (by decide +kernel)
private theorem r28014 : OptReplay.Span certDb 28014 28015 :=
  OptReplay.advanceRup certDb 28014 [(28013,318), (5253,271), (696,295), (7465,398), (7483,422), (372,407), (365,415), (83,503), (24341,479), (23582,447), (23628,495), (7549,438), (23587,512)] (by decide +kernel)
private theorem r28015 : OptReplay.Span certDb 28015 28016 :=
  OptReplay.advanceRup certDb 28015 [(28011,310), (28014,512)] (by decide +kernel)
private theorem r28016 : OptReplay.Span certDb 28016 28017 :=
  OptReplay.advanceRup certDb 28016 [(7521,366), (14101,374), (3758,512)] (by decide +kernel)
private theorem r28017 : OptReplay.Span certDb 28017 28018 :=
  OptReplay.advanceRup certDb 28017 [(696,295), (24,493), (1309,511), (2245,439), (26598,487), (23635,463), (25951,351), (14113,374), (14126,366), (26671,512)] (by decide +kernel)
private theorem r28018 : OptReplay.Span certDb 28018 28019 :=
  OptReplay.advanceRup certDb 28018 [(347,431), (696,295), (28004,397), (24,493), (28017,495), (7565,510), (7521,366), (28016,406), (1339,487), (3758,375), (3191,439), (14113,512)] (by decide +kernel)
private theorem r28019 : OptReplay.Span certDb 28019 28020 :=
  OptReplay.advanceRup certDb 28019 [(28004,397), (24,493), (5197,327), (5253,271), (696,295), (7465,398), (7483,422), (28018,446), (2237,495), (3160,407), (28016,512)] (by decide +kernel)
private theorem r28020 : OptReplay.Span certDb 28020 28021 :=
  OptReplay.advanceRup certDb 28020 [(7521,366), (14101,374), (457,295), (23498,335), (7483,422), (7509,462), (2999,512)] (by decide +kernel)
private theorem r28021 : OptReplay.Span certDb 28021 28022 :=
  OptReplay.advanceRup certDb 28021 [(20269,470), (2237,423), (2207,463), (7483,294), (7509,334), (5094,512)] (by decide +kernel)
private theorem r28022 : OptReplay.Span certDb 28022 28023 :=
  OptReplay.advanceRup certDb 28022 [(7465,398), (28021,495), (28020,406), (3160,423), (3000,463), (7483,294), (7509,334), (5094,512)] (by decide +kernel)
private theorem r28023 : OptReplay.Span certDb 28023 28024 :=
  OptReplay.advanceRup certDb 28023 [(28004,397), (24,493), (32,445), (28019,319), (7501,446), (28022,270), (739,295), (5097,335), (3846,375), (7483,422), (7509,462), (27904,439), (2499,487), (14113,512)] (by decide +kernel)
private theorem r28024 : OptReplay.Span certDb 28024 28025 :=
  OptReplay.advanceRup certDb 28024 [(729,303), (755,279), (22428,374), (19516,512)] (by decide +kernel)
private theorem r28025 : OptReplay.Span certDb 28025 28026 :=
  OptReplay.advanceRup certDb 28025 [(7501,446), (27904,463), (318,407), (7509,334), (28024,271), (7465,398), (2236,495), (7521,366), (14101,374), (23498,512)] (by decide +kernel)
private theorem r28026 : OptReplay.Span certDb 28026 28027 :=
  OptReplay.advanceRup certDb 28026 [(2236,495), (7521,366), (4246,287), (20210,295), (7483,422), (299,455), (23526,512)] (by decide +kernel)
private theorem r28027 : OptReplay.Span certDb 28027 28028 :=
  OptReplay.advanceRup certDb 28027 [(4246,287), (20210,295), (14105,406), (7483,422), (3191,512)] (by decide +kernel)
private theorem r28028 : OptReplay.Span certDb 28028 28029 :=
  OptReplay.advanceRup certDb 28028 [(28026,447), (28027,367), (7521,494), (136,407), (2245,423), (14105,286), (7483,294), (555,359), (5102,335), (7507,326), (5201,512)] (by decide +kernel)
private theorem r28029 : OptReplay.Span certDb 28029 28030 :=
  OptReplay.advanceRup certDb 28029 [(28004,397), (24,493), (32,445), (1417,501), (1524,437), (1529,413), (1514,453), (27950,484), (7543,476), (1470,421), (1458,469), (28015,391), (28023,311), (7499,438), (28025,318), (28028,399), (7465,270), (739,295), (4247,367), (5202,327), (7483,422), (7521,494), (2244,407), (2221,463), (24311,487), (14126,512)] (by decide +kernel)
private theorem r28030 : OptReplay.Span certDb 28030 28031 :=
  OptReplay.advanceRup certDb 28030 [(739,295), (755,279), (4247,367), (5253,311), (7483,422), (7473,406), (7521,494), (7499,438), (2244,512)] (by decide +kernel)
private theorem r28031 : OptReplay.Span certDb 28031 28032 :=
  OptReplay.advanceRup certDb 28031 [(136,407), (2182,487), (7473,278), (7519,358), (4555,512)] (by decide +kernel)
private theorem r28032 : OptReplay.Span certDb 28032 28033 :=
  OptReplay.advanceRup certDb 28032 [(7499,438), (28031,495), (7521,366), (4186,359), (22816,351), (7519,486), (7517,478), (2484,512)] (by decide +kernel)
private theorem r28033 : OptReplay.Span certDb 28033 28034 :=
  OptReplay.advanceRup certDb 28033 [(28030,271), (7465,398), (28032,310), (4550,359), (698,279), (696,295), (7519,486), (7473,406), (7483,422), (2531,512)] (by decide +kernel)
private theorem r28034 : OptReplay.Span certDb 28034 28035 :=
  OptReplay.advanceRup certDb 28034 [(134,495), (3160,423), (3000,463), (7521,366), (7483,294), (7509,334), (4229,512)] (by decide +kernel)
private theorem r28035 : OptReplay.Span certDb 28035 28036 :=
  OptReplay.advanceRup certDb 28035 [(5096,335), (5295,295), (7509,462), (7483,422), (2999,512)] (by decide +kernel)
private theorem r28036 : OptReplay.Span certDb 28036 28037 :=
  OptReplay.advanceRup certDb 28036 [(28034,407), (7473,278), (19512,375), (28035,311), (7499,438), (2995,463), (2236,495), (7509,334), (7521,366), (22527,382), (3249,512)] (by decide +kernel)
private theorem r28037 : OptReplay.Span certDb 28037 28038 :=
  OptReplay.advanceRup certDb 28037 [(28004,397), (24,493), (32,445), (28029,405), (7542,500), (20,477), (19,485), (1413,437), (1416,421), (28033,319), (7501,446), (28036,399), (7465,270), (739,295), (755,279), (7483,422), (7473,406), (318,439), (2520,487), (7499,310), (7519,358), (4560,512)] (by decide +kernel)
private theorem r28038 : OptReplay.Span certDb 28038 28039 :=
  OptReplay.advanceRup certDb 28038 [(1504,453), (21480,420), (27948,484), (1470,512)] (by decide +kernel)
private theorem r28039 : OptReplay.Span certDb 28039 28040 :=
  OptReplay.advanceRup certDb 28039 [(1528,413), (1470,485), (27950,512)] (by decide +kernel)
private theorem r28040 : OptReplay.Span certDb 28040 28041 :=
  OptReplay.advanceRup certDb 28040 [(27980,293), (26835,365), (469,309), (396,381), (28038,461), (25857,333), (7495,300), (3884,357), (23513,324), (3927,269), (27073,277), (23504,349), (28037,512)] (by decide +kernel)
private theorem r28041 : OptReplay.Span certDb 28041 28042 :=
  OptReplay.advanceRup certDb 28041 [(318,439), (320,415), (14106,512)] (by decide +kernel)
private theorem r28042 : OptReplay.Span certDb 28042 28043 :=
  OptReplay.advanceRup certDb 28042 [(28024,335), (755,279), (14106,414), (7499,310), (2991,455), (2224,495), (4560,359), (14125,512)] (by decide +kernel)
private theorem r28043 : OptReplay.Span certDb 28043 28044 :=
  OptReplay.advanceRup certDb 28043 [(28024,335), (755,279), (3920,325), (3925,285), (27303,349), (469,309), (7509,462), (24132,261), (24438,277), (7473,406), (28042,438), (2702,479), (2221,495), (27725,455), (7517,350), (14125,358), (4520,512)] (by decide +kernel)
private theorem r28044 : OptReplay.Span certDb 28044 28045 :=
  OptReplay.advanceRup certDb 28044 [(739,295), (7483,422), (28024,335), (755,279), (27725,455), (2244,495), (2725,479), (7521,366), (16804,326), (4241,512)] (by decide +kernel)
private theorem r28045 : OptReplay.Span certDb 28045 28046 :=
  OptReplay.advanceRup certDb 28045 [(3920,325), (3925,285), (27303,349), (26835,365), (469,309), (739,295), (755,279), (7483,422), (28043,332), (3882,357), (4974,277), (7473,406), (28041,447), (28044,439), (14106,414), (7499,310), (2529,487), (4560,359), (7519,512)] (by decide +kernel)
private theorem r28046 : OptReplay.Span certDb 28046 28047 :=
  OptReplay.advanceRup certDb 28046 [(364,391), (3110,455), (3209,431), (14089,294), (554,359), (5094,335), (14125,494), (7509,462), (2224,512)] (by decide +kernel)
private theorem r28047 : OptReplay.Span certDb 28047 28048 :=
  OptReplay.advanceRup certDb 28047 [(3920,325), (3925,285), (3923,301), (26835,365), (469,309), (14106,414), (7499,310), (364,391), (363,399), (7465,268), (3919,333), (17192,261), (28046,423), (7483,294), (7535,430), (5094,335), (3007,463), (7509,512)] (by decide +kernel)
private theorem r28048 : OptReplay.Span certDb 28048 28049 :=
  OptReplay.advanceRup certDb 28048 [(2702,479), (2984,455), (7557,512)] (by decide +kernel)
private theorem r28049 : OptReplay.Span certDb 28049 28050 :=
  OptReplay.advanceRup certDb 28049 [(7483,294), (554,359), (23568,375), (7468,366), (4229,335), (28048,463), (7509,332), (3882,357), (3919,269), (7519,486), (7465,398), (2524,512)] (by decide +kernel)
private theorem r28050 : OptReplay.Span certDb 28050 28051 :=
  OptReplay.advanceRup certDb 28050 [(3920,325), (3925,285), (3923,301), (26835,365), (469,309), (28041,447), (28047,438), (28049,422), (339,431), (3192,391), (3191,399), (2244,495), (3106,455), (7465,268), (7521,366), (3919,333), (17192,261), (14089,294), (554,359), (4229,335), (14125,512)] (by decide +kernel)
private theorem r28051 : OptReplay.Span certDb 28051 28052 :=
  OptReplay.advanceRup certDb 28051 [(318,447), (682,327), (2244,495), (2725,479), (3106,455), (7521,366), (16804,294), (4257,512)] (by decide +kernel)
private theorem r28052 : OptReplay.Span certDb 28052 28053 :=
  OptReplay.advanceRup certDb 28052 [(3920,325), (27303,349), (26835,365), (28051,423), (7483,294), (554,359), (4792,351), (4257,367), (7517,478), (7521,494), (1348,511), (2243,431), (18611,512)] (by decide +kernel)
private theorem r28053 : OptReplay.Span certDb 28053 28054 :=
  OptReplay.advanceRup certDb 28053 [(7483,422), (134,447), (2205,479), (132,455), (16804,512)] (by decide +kernel)
private theorem r28054 : OptReplay.Span certDb 28054 28055 :=
  OptReplay.advanceRup certDb 28054 [(28045,271), (3920,325), (27303,349), (3923,301), (26835,365), (469,309), (28050,278), (682,327), (635,343), (28052,439), (7499,310), (5096,335), (4559,359), (5295,295), (5291,303), (7483,422), (28053,495), (14125,454), (252,471), (3112,399), (3108,431), (7465,268), (16816,332), (3919,512)] (by decide +kernel)
private theorem r28055 : OptReplay.Span certDb 28055 28056 :=
  OptReplay.advanceRup certDb 28055 [(7521,366), (4197,359), (14125,454), (26792,391), (173,487), (7519,356), (3882,333), (3886,261), (7509,462), (14089,430), (2986,512)] (by decide +kernel)
private theorem r28056 : OptReplay.Span certDb 28056 28057 :=
  OptReplay.advanceRup certDb 28056 [(27217,463), (2232,399), (7509,332), (7465,268), (3919,512)] (by decide +kernel)
private theorem r28057 : OptReplay.Span certDb 28057 28058 :=
  OptReplay.advanceRup certDb 28057 [(24341,479), (2237,447), (16804,512)] (by decide +kernel)
private theorem r28058 : OptReplay.Span certDb 28058 28059 :=
  OptReplay.advanceRup certDb 28058 [(682,327), (26835,365), (7487,350), (4767,335), (28055,494), (28056,455), (28057,399), (7465,268), (3919,333), (7509,462), (2219,447), (2197,479), (16804,512)] (by decide +kernel)
private theorem r28059 : OptReplay.Span certDb 28059 28060 :=
  OptReplay.advanceRup certDb 28059 [(3920,325), (27303,349), (3923,301), (26835,365), (469,309), (28058,294), (554,359), (4792,351), (4257,367), (5295,311), (7517,478), (7521,494), (7499,438), (1292,511), (2203,431), (18611,512)] (by decide +kernel)
private theorem r28060 : OptReplay.Span certDb 28060 28061 :=
  OptReplay.advanceRup certDb 28060 [(1300,463), (1317,487), (1307,415), (14102,332), (7519,356), (3882,512)] (by decide +kernel)
private theorem r28061 : OptReplay.Span certDb 28061 28062 :=
  OptReplay.advanceRup certDb 28061 [(3925,285), (27303,349), (26835,365), (469,309), (28059,423), (7483,294), (554,359), (4792,351), (4257,367), (5295,311), (7517,478), (7521,494), (7499,438), (28060,511), (18611,430), (283,463), (26282,390), (2249,415), (2180,487), (14102,332), (7519,356), (3882,512)] (by decide +kernel)
private theorem r28062 : OptReplay.Span certDb 28062 28063 :=
  OptReplay.advanceRup certDb 28062 [(644,261), (24438,512)] (by decide +kernel)
private theorem r28063 : OptReplay.Span certDb 28063 28064 :=
  OptReplay.advanceRup certDb 28063 [(5259,287), (696,311), (590,351), (20210,367), (7499,438), (7521,494), (340,415), (2222,463), (14102,512)] (by decide +kernel)
private theorem r28064 : OptReplay.Span certDb 28064 28065 :=
  OptReplay.advanceRup certDb 28064 [(2251,391), (2247,431), (14089,512)] (by decide +kernel)
private theorem r28065 : OptReplay.Span certDb 28065 28066 :=
  OptReplay.advanceRup certDb 28065 [(3192,439), (18409,334), (7499,310), (4225,512)] (by decide +kernel)
private theorem r28066 : OptReplay.Span certDb 28066 28067 :=
  OptReplay.advanceRup certDb 28066 [(26835,365), (469,309), (396,381), (7456,356), (3882,333), (28063,295), (7483,422), (28064,495), (7521,366), (4186,359), (28065,391), (14089,430), (339,439), (3108,455), (7499,310), (14125,334), (4225,512)] (by decide +kernel)
private theorem r28067 : OptReplay.Span certDb 28067 28068 :=
  OptReplay.advanceRup certDb 28067 [(28062,277), (3920,325), (3925,285), (27303,349), (3923,301), (26835,365), (469,309), (28054,318), (28030,271), (28066,260), (3886,357), (3931,269), (28033,512)] (by decide +kernel)
private theorem r28068 : OptReplay.Span certDb 28068 28069 :=
  OptReplay.advanceRup certDb 28068 [(28039,421), (27950,412), (26104,469), (1523,437), (27948,452), (1514,405), (27933,477), (27980,293), (26835,365), (469,309), (28038,461), (28004,397), (24,493), (32,445), (28040,316), (27303,349), (3925,285), (28062,277), (28067,407), (7473,278), (755,271), (28061,318), (698,311), (511,367), (4781,351), (5261,295), (7499,438), (7521,494), (7517,478), (7483,422), (2245,399), (2221,463), (2724,415), (7465,268), (14102,332), (3919,512)] (by decide +kernel)
private theorem r28069 : OptReplay.Span certDb 28069 28070 :=
  OptReplay.advanceRup certDb 28069 [(7483,422), (7457,302), (2221,463), (5089,335), (7509,512)] (by decide +kernel)
private theorem r28070 : OptReplay.Span certDb 28070 28071 :=
  OptReplay.advanceRup certDb 28070 [(28069,294), (590,351), (4959,343), (20415,455), (14093,512)] (by decide +kernel)
private theorem r28071 : OptReplay.Span certDb 28071 28072 :=
  OptReplay.advanceRup certDb 28071 [(28070,332), (3882,357), (3919,269), (7465,398), (2245,423), (2236,447), (26598,487), (7483,294), (7519,358), (4554,512)] (by decide +kernel)
private theorem r28072 : OptReplay.Span certDb 28072 28073 :=
  OptReplay.advanceRup certDb 28072 [(26835,365), (469,309), (698,311), (511,367), (7499,438), (7521,494), (28071,270), (743,287), (5092,335), (5260,295), (4780,351), (7483,422), (7517,478), (2245,399), (2221,463), (2724,415), (7509,332), (16782,268), (3919,512)] (by decide +kernel)
private theorem r28073 : OptReplay.Span certDb 28073 28074 :=
  OptReplay.advanceRup certDb 28073 [(24321,455), (2223,463), (24322,431), (1310,511), (14093,342), (7509,334), (14120,366), (4215,512)] (by decide +kernel)
private theorem r28074 : OptReplay.Span certDb 28074 28075 :=
  OptReplay.advanceRup certDb 28074 [(28073,495), (23587,439), (26792,455), (7499,310), (27957,512)] (by decide +kernel)
private theorem r28075 : OptReplay.Span certDb 28075 28076 :=
  OptReplay.advanceRup certDb 28075 [(24,493), (28000,389), (28004,397), (28038,461), (28039,421), (27980,293), (27933,477), (27950,412), (1523,437), (26104,469), (28068,263), (28008,316), (27303,349), (3925,285), (3920,325), (28062,277), (28072,319), (3923,301), (27948,452), (1514,405), (26835,365), (469,309), (396,381), (32,445), (3919,333), (17192,261), (7453,390), (28074,423), (7483,294), (592,351), (23656,382), (4971,343), (7517,478), (3256,367), (14093,454), (7521,494), (2231,431), (1291,511), (21494,512)] (by decide +kernel)
private theorem r28076 : OptReplay.Span certDb 28076 28077 :=
  OptReplay.advanceRup certDb 28076 [(592,351), (5294,311), (4971,343), (4565,359), (7517,478), (7499,438), (14093,454), (7519,486), (2479,512)] (by decide +kernel)
private theorem r28077 : OptReplay.Span certDb 28077 28078 :=
  OptReplay.advanceRup certDb 28077 [(211,479), (173,487), (7517,350), (7519,358), (4787,311), (19460,367), (7499,438), (7521,494), (2228,512)] (by decide +kernel)
private theorem r28078 : OptReplay.Span certDb 28078 28079 :=
  OptReplay.advanceRup certDb 28078 [(24,493), (28000,389), (28004,397), (28038,461), (28039,421), (27980,293), (27933,477), (27950,412), (1523,437), (26104,469), (28068,263), (28008,316), (27303,349), (3925,285), (3920,325), (28062,277), (28072,319), (3923,301), (27948,452), (1514,405), (26835,365), (469,309), (460,375), (28075,269), (7454,260), (3886,357), (28076,295), (7483,422), (28077,455), (27957,311), (14093,342), (7486,358), (3315,383), (26875,303), (19460,367), (7497,512)] (by decide +kernel)
private theorem r28079 : OptReplay.Span certDb 28079 28080 :=
  OptReplay.advanceRup certDb 28079 [(27957,311), (14093,342), (7499,438), (4223,367), (23526,399), (339,431), (24126,511), (21494,512)] (by decide +kernel)
private theorem r28080 : OptReplay.Span certDb 28080 28081 :=
  OptReplay.advanceRup certDb 28080 [(26569,107), (27720,91), (1260,490), (1254,474), (26607,512)] (by decide +kernel)
private theorem r28081 : OptReplay.Span certDb 28081 28082 :=
  OptReplay.advanceRup certDb 28081 [(26607,491), (234,419), (7567,482), (1260,106), (1239,34), (23647,411), (1121,11), (6797,91), (8880,512)] (by decide +kernel)
private theorem r28082 : OptReplay.Span certDb 28082 28083 :=
  OptReplay.advanceRup certDb 28082 [(24895,115), (25623,27), (27883,83), (27415,427), (27344,451), (7567,482), (27290,411), (1260,106), (18067,418), (1120,43), (20467,123), (6798,19), (21535,512)] (by decide +kernel)
private theorem r28083 : OptReplay.Span certDb 28083 28084 :=
  OptReplay.advanceRup certDb 28083 [(6572,7), (6224,127), (1086,87), (7267,258), (7345,378), (7328,338), (424,512)] (by decide +kernel)
private theorem r28084 : OptReplay.Span certDb 28084 28085 :=
  OptReplay.advanceRup certDb 28084 [(653,275), (4041,267), (414,379), (3971,363), (480,347), (4038,291), (25684,323), (25847,512)] (by decide +kernel)
private theorem r28085 : OptReplay.Span certDb 28085 28086 :=
  OptReplay.advanceRup certDb 28085 [(28084,339), (7328,86), (27462,23), (6307,127), (7079,71), (7345,378), (27751,512)] (by decide +kernel)
private theorem r28086 : OptReplay.Span certDb 28086 28087 :=
  OptReplay.advanceRup certDb 28086 [(28083,119), (7342,370), (28085,259), (7267,6), (1059,127), (17282,15), (7249,39), (7345,378), (7278,266), (7296,290), (27839,275), (23445,512)] (by decide +kernel)
private theorem r28087 : OptReplay.Span certDb 28087 28088 :=
  OptReplay.advanceRup certDb 28087 [(7328,86), (7291,30), (7267,6), (7451,322), (7452,378), (1225,23), (7089,63), (6982,95), (26658,512)] (by decide +kernel)
private theorem r28088 : OptReplay.Span certDb 28088 28089 :=
  OptReplay.advanceRup certDb 28088 [(7312,306), (7291,30), (7342,370), (486,275), (478,355), (483,339), (28087,258), (4053,323), (3496,379), (7319,70), (7345,126), (18292,512)] (by decide +kernel)
private theorem r28089 : OptReplay.Span certDb 28089 28090 :=
  OptReplay.advanceRup certDb 28089 [(1048,87), (6232,15), (7328,338), (7278,266), (5034,512)] (by decide +kernel)
private theorem r28090 : OptReplay.Span certDb 28090 28091 :=
  OptReplay.advanceRup certDb 28090 [(28089,127), (7345,378), (424,339), (3600,315), (7328,86), (7315,62), (6543,512)] (by decide +kernel)
private theorem r28091 : OptReplay.Span certDb 28091 28092 :=
  OptReplay.advanceRup certDb 28091 [(7291,30), (28086,55), (7312,306), (28088,118), (28090,259), (7267,6), (1059,127), (6577,39), (6548,87), (7345,378), (7296,290), (7328,338), (3580,512)] (by decide +kernel)
private theorem r28092 : OptReplay.Span certDb 28092 28093 :=
  OptReplay.advanceRup certDb 28092 [(3608,291), (3581,339), (7296,38), (7328,86), (6546,512)] (by decide +kernel)
private theorem r28093 : OptReplay.Span certDb 28093 28094 :=
  OptReplay.advanceRup certDb 28093 [(28092,307), (7312,54), (25707,267), (25129,15), (7278,512)] (by decide +kernel)
private theorem r28094 : OptReplay.Span certDb 28094 28095 :=
  OptReplay.advanceRup certDb 28094 [(28093,379), (7345,126), (1048,87), (19080,71), (6225,55), (6230,39), (7328,338), (7319,322), (7312,306), (7296,290), (5018,512)] (by decide +kernel)
private theorem r28095 : OptReplay.Span certDb 28095 28096 :=
  OptReplay.advanceRup certDb 28095 [(28094,7), (7267,258), (751,267), (7278,14), (1090,39), (7296,290), (23561,338), (26828,379), (5277,315), (649,323), (7345,126), (7315,62), (7319,70), (6215,512)] (by decide +kernel)
private theorem r28096 : OptReplay.Span certDb 28096 28097 :=
  OptReplay.advanceRup certDb 28096 [(751,267), (4069,291), (4064,307), (4040,339), (7278,14), (7296,38), (7312,54), (7328,86), (7090,512)] (by decide +kernel)
private theorem r28097 : OptReplay.Span certDb 28097 28098 :=
  OptReplay.advanceRup certDb 28097 [(28091,282), (28095,119), (7342,370), (28096,259), (7267,6), (17282,15), (7278,266), (4039,339), (3503,379), (4063,307), (4060,315), (7328,86), (7345,126), (7312,54), (7315,62), (6265,103), (23600,512)] (by decide +kernel)
private theorem r28098 : OptReplay.Span certDb 28098 28099 :=
  OptReplay.advanceRup certDb 28098 [(24,493), (28004,397), (27948,452), (1514,405), (7542,500), (21284,499), (27344,451), (28039,421), (27950,412), (26104,469), (1523,437), (27933,477), (28038,461), (32,445), (16942,507), (1248,74), (27951,442), (24895,115), (28080,59), (28081,475), (7571,466), (1254,90), (1158,67), (25623,27), (27883,83), (28082,490), (156,403), (1233,18), (23190,35), (7037,51), (6798,107), (7041,3), (23041,98), (25778,11), (23777,123), (28097,512)] (by decide +kernel)
private theorem r28099 : OptReplay.Span certDb 28099 28100 :=
  OptReplay.advanceRup certDb 28099 [(7342,370), (28096,259), (7267,6), (17282,15), (7278,266), (4039,339), (24654,291), (488,275), (4009,355), (3503,379), (674,331), (4063,307), (4060,315), (7328,86), (7296,38), (7312,54), (26544,63), (26545,512)] (by decide +kernel)
private theorem r28100 : OptReplay.Span certDb 28100 28101 :=
  OptReplay.advanceRup certDb 28100 [(28099,118), (28094,7), (7267,258), (751,267), (7278,14), (1090,39), (7296,290), (26828,379), (5166,331), (7345,126), (7324,78), (6214,512)] (by decide +kernel)
private theorem r28101 : OptReplay.Span certDb 28101 28102 :=
  OptReplay.advanceRup certDb 28101 [(28089,127), (7345,378), (424,339), (3592,331), (7328,86), (7324,78), (6536,512)] (by decide +kernel)
private theorem r28102 : OptReplay.Span certDb 28102 28103 :=
  OptReplay.advanceRup certDb 28102 [(28083,55), (7312,306), (28101,259), (7267,6), (1059,127), (6577,39), (6548,87), (7345,378), (7296,290), (7328,338), (3580,512)] (by decide +kernel)
private theorem r28103 : OptReplay.Span certDb 28103 28104 :=
  OptReplay.advanceRup certDb 28103 [(17282,15), (1059,127), (7249,39), (7093,87), (7278,266), (7345,378), (7296,290), (7328,338), (3582,512)] (by decide +kernel)
private theorem r28104 : OptReplay.Span certDb 28104 28105 :=
  OptReplay.advanceRup certDb 28104 [(424,339), (3505,267), (7328,86), (7278,14), (7092,512)] (by decide +kernel)
private theorem r28105 : OptReplay.Span certDb 28105 28106 :=
  OptReplay.advanceRup certDb 28105 [(24,493), (28004,397), (27948,452), (1514,405), (7542,500), (27373,115), (28039,421), (27950,412), (26104,469), (27933,477), (32,445), (1251,466), (7329,90), (19967,403), (1233,18), (23190,35), (1239,418), (2927,443), (1245,58), (27951,75), (1161,67), (7055,3), (25150,11), (28100,283), (7291,30), (28102,119), (7342,370), (28088,54), (28103,7), (7267,258), (28104,379), (7345,126), (6307,87), (6331,39), (7328,338), (7296,290), (4038,512)] (by decide +kernel)
private theorem r28106 : OptReplay.Span certDb 28106 28107 :=
  OptReplay.advanceRup certDb 28106 [(27851,19), (23629,43), (7279,106), (24029,3), (26204,512)] (by decide +kernel)
private theorem r28107 : OptReplay.Span certDb 28107 28108 :=
  OptReplay.advanceRup certDb 28107 [(7542,500), (27373,115), (28106,59), (1245,442), (23041,98), (26730,491), (23043,90), (6767,107), (1260,512)] (by decide +kernel)
private theorem r28108 : OptReplay.Span certDb 28108 28109 :=
  OptReplay.advanceRup certDb 28108 [(23190,35), (24608,90), (7032,512)] (by decide +kernel)
private theorem r28109 : OptReplay.Span certDb 28109 28110 :=
  OptReplay.advanceRup certDb 28109 [(24,493), (28004,397), (27948,452), (1514,405), (7542,500), (27373,115), (21284,499), (28039,421), (27950,412), (26104,469), (1523,437), (27933,477), (28038,461), (32,445), (16942,507), (28105,82), (28107,10), (22115,3), (7270,98), (28108,19), (1233,402), (7287,58), (19967,467), (19932,443), (23233,491), (27951,75), (1260,106), (27724,90), (6795,512)] (by decide +kernel)
private theorem r28110 : OptReplay.Span certDb 28110 28111 :=
  OptReplay.advanceRup certDb 28110 [(1182,19), (1233,402), (19967,467), (19932,443), (23233,491), (1245,58), (1260,106), (6813,512)] (by decide +kernel)
private theorem r28111 : OptReplay.Span certDb 28111 28112 :=
  OptReplay.advanceRup certDb 28111 [(28039,421), (27950,412), (26104,469), (27948,452), (1514,405), (24,493), (32,445), (16942,507), (28110,83), (1251,466), (19967,403), (1233,18), (23190,35), (1209,59), (1239,418), (1245,442), (2927,512)] (by decide +kernel)
private theorem r28112 : OptReplay.Span certDb 28112 28113 :=
  OptReplay.advanceRup certDb 28112 [(1251,466), (7329,90), (19967,403), (27307,59), (1233,18), (1245,442), (19937,490), (26730,512)] (by decide +kernel)
private theorem r28113 : OptReplay.Span certDb 28113 28114 :=
  OptReplay.advanceRup certDb 28113 [(1245,442), (23542,99), (19932,403), (19933,419), (8893,512)] (by decide +kernel)
private theorem r28114 : OptReplay.Span certDb 28114 28115 :=
  OptReplay.advanceRup certDb 28114 [(28111,51), (24,493), (28004,397), (27948,452), (1514,405), (7542,500), (27373,115), (21284,499), (28039,421), (27950,412), (26104,469), (1523,437), (27933,477), (28038,461), (32,445), (16942,507), (28109,26), (28112,82), (28113,58), (27307,91), (7101,75), (27724,512)] (by decide +kernel)
private theorem r28115 : OptReplay.Span certDb 28115 28116 :=
  OptReplay.advanceRup certDb 28115 [(1075,59), (1067,99), (1245,442), (8893,418), (19932,403), (19933,512)] (by decide +kernel)
private theorem r28116 : OptReplay.Span certDb 28116 28117 :=
  OptReplay.advanceRup certDb 28116 [(1245,442), (23041,98), (7287,18), (26730,491), (6404,67), (24941,107), (1260,512)] (by decide +kernel)
private theorem r28117 : OptReplay.Span certDb 28117 28118 :=
  OptReplay.advanceRup certDb 28117 [(7457,302), (24,493), (28004,397), (27948,452), (1514,405), (7542,500), (21284,499), (27950,412), (1523,437), (27933,477), (32,445), (16942,507), (7499,438), (2228,495), (7521,366), (26668,375), (509,327), (18225,383), (4223,343), (27535,335), (4254,287), (28098,458), (28111,51), (28114,122), (28115,27), (28116,58), (1065,107), (1070,91), (1260,490), (1254,474), (26563,512)] (by decide +kernel)
private theorem r28118 : OptReplay.Span certDb 28118 28119 :=
  OptReplay.advanceRup certDb 28118 [(28078,271), (24,493), (28000,389), (28004,397), (28038,461), (28039,421), (27980,293), (27933,477), (27950,412), (1523,437), (26104,469), (28068,263), (28008,316), (27303,349), (3925,285), (3920,325), (28062,277), (28072,319), (3923,301), (27948,452), (1514,405), (26835,365), (469,309), (396,381), (7483,422), (7457,302), (28079,454), (211,479), (7517,350), (28117,310), (663,335), (4249,367), (28056,495), (7521,512)] (by decide +kernel)
private theorem r28119 : OptReplay.Span certDb 28119 28120 :=
  OptReplay.advanceRup certDb 28119 [(27957,454), (4786,351), (4250,367), (552,359), (27805,512)] (by decide +kernel)
private theorem r28120 : OptReplay.Span certDb 28120 28121 :=
  OptReplay.advanceRup certDb 28120 [(2227,431), (1291,511), (21494,512)] (by decide +kernel)
private theorem r28121 : OptReplay.Span certDb 28121 28122 :=
  OptReplay.advanceRup certDb 28121 [(28068,263), (28008,316), (27303,349), (27933,477), (7517,478), (469,309), (27950,412), (1523,437), (32,445), (24,493), (28000,389), (28004,397), (27948,452), (1514,405), (28039,421), (26104,469), (3920,325), (28062,277), (28038,461), (27980,293), (3925,285), (28072,319), (28078,271), (28118,294), (28119,311), (7499,438), (3923,301), (26835,365), (396,381), (7521,494), (28120,455), (14093,342), (4530,359), (28060,511), (18611,430), (283,463), (26282,390), (25339,399), (2249,415), (7465,268), (14102,332), (3919,512)] (by decide +kernel)
private theorem r28122 : OptReplay.Span certDb 28122 28123 :=
  OptReplay.advanceRup certDb 28122 [(3882,357), (3919,269), (7519,486), (7465,398), (2484,512)] (by decide +kernel)
private theorem r28123 : OptReplay.Span certDb 28123 28124 :=
  OptReplay.advanceRup certDb 28123 [(1065,107), (1070,91), (1260,490), (1254,474), (27724,74), (26607,443), (27951,512)] (by decide +kernel)
private theorem r28124 : OptReplay.Span certDb 28124 28125 :=
  OptReplay.advanceRup certDb 28124 [(32,445), (24,493), (28004,397), (28038,461), (28039,421), (27933,477), (27948,452), (1514,405), (27950,412), (1523,437), (26104,469), (7542,500), (21284,499), (28123,59), (23041,98), (7287,18), (28116,459), (23190,35), (24608,90), (1248,74), (23777,512)] (by decide +kernel)
private theorem r28125 : OptReplay.Span certDb 28125 28126 :=
  OptReplay.advanceRup certDb 28125 [(32,445), (24,493), (28004,397), (28038,461), (28039,421), (27933,477), (27948,452), (1514,405), (27950,412), (1523,437), (26104,469), (7542,500), (21284,499), (28123,59), (1245,442), (27344,451), (28111,459), (1248,74), (28081,475), (6414,91), (1254,512)] (by decide +kernel)
private theorem r28126 : OptReplay.Span certDb 28126 28127 :=
  OptReplay.advanceRup certDb 28126 [(24,493), (28004,397), (27948,452), (1514,405), (7542,500), (21284,499), (28039,421), (27950,412), (26104,469), (1523,437), (27933,477), (28038,461), (32,445), (16942,507), (28123,59), (1245,442), (28125,51), (28124,26), (1067,99), (28115,459), (1257,482), (21720,475), (8893,418), (1248,74), (7571,466), (1254,90), (28082,490), (2342,512)] (by decide +kernel)
private theorem r28127 : OptReplay.Span certDb 28127 28128 :=
  OptReplay.advanceRup certDb 28127 [(4038,291), (3996,355), (649,323), (4041,267), (480,347), (7319,70), (7278,14), (26694,95), (27794,39), (13973,512)] (by decide +kernel)
private theorem r28128 : OptReplay.Span certDb 28128 28129 :=
  OptReplay.advanceRup certDb 28128 [(6280,103), (6336,31), (13940,512)] (by decide +kernel)
private theorem r28129 : OptReplay.Span certDb 28129 28130 :=
  OptReplay.advanceRup certDb 28129 [(7278,14), (28128,47), (16540,298), (4023,347), (4062,307), (13973,94), (7312,54), (26694,71), (23670,512)] (by decide +kernel)
private theorem r28130 : OptReplay.Span certDb 28130 28131 :=
  OptReplay.advanceRup certDb 28130 [(28129,354), (569,323), (3991,347), (478,307), (4007,299), (7319,70), (13973,94), (7312,54), (16540,46), (6993,512)] (by decide +kernel)
private theorem r28131 : OptReplay.Span certDb 28131 28132 :=
  OptReplay.advanceRup certDb 28131 [(7278,14), (17282,7), (28130,512)] (by decide +kernel)
private theorem r28132 : OptReplay.Span certDb 28132 28133 :=
  OptReplay.advanceRup certDb 28132 [(28131,266), (477,363), (4011,355), (4065,307), (17704,347), (4055,323), (7312,54), (13973,94), (7319,70), (1055,31), (6290,23), (26694,15), (25398,512)] (by decide +kernel)
private theorem r28133 : OptReplay.Span certDb 28133 28134 :=
  OptReplay.advanceRup certDb 28133 [(4011,355), (4055,323), (27794,71), (7319,512)] (by decide +kernel)
private theorem r28134 : OptReplay.Span certDb 28134 28135 :=
  OptReplay.advanceRup certDb 28134 [(7345,126), (7342,370), (28133,267), (7278,14), (6338,31), (6281,103), (6308,87), (26681,95), (13940,354), (16626,346), (3991,512)] (by decide +kernel)
private theorem r28135 : OptReplay.Span certDb 28135 28136 :=
  OptReplay.advanceRup certDb 28135 [(7342,370), (7345,126), (28127,339), (28134,39), (28132,290), (25125,267), (572,355), (4070,275), (3985,363), (23562,314), (7278,14), (612,347), (708,307), (7464,330), (7312,54), (25203,323), (7319,70), (26694,95), (16626,86), (27462,23), (6243,111), (13950,512)] (by decide +kernel)
private theorem r28136 : OptReplay.Span certDb 28136 28137 :=
  OptReplay.advanceRup certDb 28136 [(7342,370), (28135,378), (3496,307), (24480,355), (3505,267), (3489,323), (413,347), (3501,291), (7312,54), (7278,14), (7319,70), (26694,95), (13973,38), (26475,63), (27794,127), (6743,111), (1212,47), (7309,512)] (by decide +kernel)
private theorem r28137 : OptReplay.Span certDb 28137 28138 :=
  OptReplay.advanceRup certDb 28137 [(27225,103), (7233,31), (13940,512)] (by decide +kernel)
private theorem r28138 : OptReplay.Span certDb 28138 28139 :=
  OptReplay.advanceRup certDb 28138 [(488,275), (412,355), (3493,315), (413,347), (23445,291), (7315,62), (28137,39), (13973,94), (6863,103), (25142,110), (13940,30), (6755,512)] (by decide +kernel)
private theorem r28139 : OptReplay.Span certDb 28139 28140 :=
  OptReplay.advanceRup certDb 28139 [(7342,370), (28136,259), (7267,6), (17282,15), (7278,266), (28138,379), (7345,126), (19080,71), (24163,323), (7319,512)] (by decide +kernel)
private theorem r28140 : OptReplay.Span certDb 28140 28141 :=
  OptReplay.advanceRup certDb 28140 [(7267,6), (7452,354), (19080,71), (6225,55), (7319,322), (7312,306), (24878,266), (25619,512)] (by decide +kernel)
private theorem r28141 : OptReplay.Span certDb 28141 28142 :=
  OptReplay.advanceRup certDb 28141 [(1059,31), (19080,71), (13940,354), (7319,322), (569,512)] (by decide +kernel)
private theorem r28142 : OptReplay.Span certDb 28142 28143 :=
  OptReplay.advanceRup certDb 28142 [(1046,103), (1045,111), (7319,322), (7321,78), (569,355), (6213,31), (13940,512)] (by decide +kernel)
private theorem r28143 : OptReplay.Span certDb 28143 28144 :=
  OptReplay.advanceRup certDb 28143 [(690,275), (24206,363), (13950,512)] (by decide +kernel)
private theorem r28144 : OptReplay.Span certDb 28144 28145 :=
  OptReplay.advanceRup certDb 28144 [(4414,291), (4355,355), (4417,267), (532,299), (13940,30), (7278,14), (16540,46), (6336,512)] (by decide +kernel)
private theorem r28145 : OptReplay.Span certDb 28145 28146 :=
  OptReplay.advanceRup certDb 28145 [(7345,126), (1045,111), (1046,103), (1047,95), (28140,258), (28141,7), (28142,70), (6217,23), (6216,39), (6215,63), (7315,314), (28144,363), (13950,274), (5279,291), (4880,347), (13973,512)] (by decide +kernel)
private theorem r28146 : OptReplay.Span certDb 28146 28147 :=
  OptReplay.advanceRup certDb 28146 [(427,299), (3605,267), (3602,291), (3600,307), (7278,14), (7312,54), (1090,39), (22137,7), (6569,47), (16540,512)] (by decide +kernel)
private theorem r28147 : OptReplay.Span certDb 28147 28148 :=
  OptReplay.advanceRup certDb 28147 [(28146,315), (7315,62), (6560,15), (26696,95), (1193,39), (7278,266), (3570,347), (25125,291), (13973,512)] (by decide +kernel)
private theorem r28148 : OptReplay.Span certDb 28148 28149 :=
  OptReplay.advanceRup certDb 28148 [(6528,23), (23559,78), (27778,512)] (by decide +kernel)
private theorem r28149 : OptReplay.Span certDb 28149 28150 :=
  OptReplay.advanceRup certDb 28149 [(24480,355), (28147,71), (7319,322), (690,275), (3561,347), (3595,315), (25399,266), (7315,62), (25125,291), (28148,95), (13973,38), (6542,87), (6567,23), (28137,7), (7272,512)] (by decide +kernel)
private theorem r28150 : OptReplay.Span certDb 28150 28151 :=
  OptReplay.advanceRup certDb 28150 [(1090,15), (1088,55), (6567,23), (6490,111), (28137,354), (7278,266), (7312,306), (3555,275), (4358,363), (13950,512)] (by decide +kernel)
private theorem r28151 : OptReplay.Span certDb 28151 28152 :=
  OptReplay.advanceRup certDb 28151 [(3555,275), (3535,347), (3554,291), (7472,306), (13973,94), (4358,363), (6475,111), (13950,512)] (by decide +kernel)
private theorem r28152 : OptReplay.Span certDb 28152 28153 :=
  OptReplay.advanceRup certDb 28152 [(7278,14), (24548,275), (22137,71), (25399,323), (7319,512)] (by decide +kernel)
private theorem r28153 : OptReplay.Span certDb 28153 28154 :=
  OptReplay.advanceRup certDb 28153 [(3555,275), (3535,347), (3554,291), (13973,94), (6528,23), (6475,111), (28151,314), (13950,362), (416,512)] (by decide +kernel)
private theorem r28154 : OptReplay.Span certDb 28154 28155 :=
  OptReplay.advanceRup certDb 28154 [(3601,291), (24282,347), (13973,512)] (by decide +kernel)
private theorem r28155 : OptReplay.Span certDb 28155 28156 :=
  OptReplay.advanceRup certDb 28155 [(25742,15), (6755,31), (23547,103), (13940,512)] (by decide +kernel)
private theorem r28156 : OptReplay.Span certDb 28156 28157 :=
  OptReplay.advanceRup certDb 28156 [(7472,306), (13950,362), (27312,322), (23039,347), (3519,291), (13973,512)] (by decide +kernel)
private theorem r28157 : OptReplay.Span certDb 28157 28158 :=
  OptReplay.advanceRup certDb 28157 [(3568,347), (13973,290), (5310,307), (5244,323), (7312,54), (7319,70), (6561,512)] (by decide +kernel)
private theorem r28158 : OptReplay.Span certDb 28158 28159 :=
  OptReplay.advanceRup certDb 28158 [(7267,6), (28152,266), (28150,39), (28153,355), (28148,95), (28154,315), (28155,111), (28157,275), (28156,22), (6519,103), (1225,31), (13940,512)] (by decide +kernel)
private theorem r28159 : OptReplay.Span certDb 28159 28160 :=
  OptReplay.advanceRup certDb 28159 [(28154,94), (6501,103), (6533,31), (13940,512)] (by decide +kernel)
private theorem r28160 : OptReplay.Span certDb 28160 28161 :=
  OptReplay.advanceRup certDb 28160 [(3601,291), (28159,354), (3535,347), (3544,323), (3547,307), (13973,94), (7319,70), (7312,54), (6523,512)] (by decide +kernel)
private theorem r28161 : OptReplay.Span certDb 28161 28162 :=
  OptReplay.advanceRup certDb 28161 [(28145,378), (28149,259), (7267,6), (28152,266), (28158,63), (7315,314), (28160,38), (6230,127), (1088,55), (6546,87), (21972,23), (26806,31), (7288,512)] (by decide +kernel)
private theorem r28162 : OptReplay.Span certDb 28162 28163 :=
  OptReplay.advanceRup certDb 28162 [(28139,118), (28161,512)] (by decide +kernel)
private theorem r28163 : OptReplay.Span certDb 28163 28164 :=
  OptReplay.advanceRup certDb 28163 [(1090,15), (6567,23), (6490,111), (7278,266), (25076,275), (3528,363), (13950,512)] (by decide +kernel)
private theorem r28164 : OptReplay.Span certDb 28164 28165 :=
  OptReplay.advanceRup certDb 28164 [(426,315), (7315,62), (28163,39), (418,355), (674,331), (25076,275), (3615,291), (3528,363), (25707,306), (7504,322), (4868,347), (13973,94), (6528,23), (6475,111), (13950,512)] (by decide +kernel)
private theorem r28165 : OptReplay.Span certDb 28165 28166 :=
  OptReplay.advanceRup certDb 28165 [(426,315), (7315,62), (28164,267), (7278,14), (6563,55), (7312,306), (3606,299), (3523,363), (25043,512)] (by decide +kernel)
private theorem r28166 : OptReplay.Span certDb 28166 28167 :=
  OptReplay.advanceRup certDb 28166 [(6219,55), (6222,15), (7312,306), (7278,266), (25079,512)] (by decide +kernel)
private theorem r28167 : OptReplay.Span certDb 28167 28168 :=
  OptReplay.advanceRup certDb 28167 [(28165,379), (7345,126), (1045,111), (28166,63), (7315,314), (712,275), (709,307), (7312,54), (1089,23), (6225,7), (13950,362), (7267,258), (4416,512)] (by decide +kernel)
private theorem r28168 : OptReplay.Span certDb 28168 28169 :=
  OptReplay.advanceRup certDb 28168 [(6250,39), (6236,95), (13973,512)] (by decide +kernel)
private theorem r28169 : OptReplay.Span certDb 28169 28170 :=
  OptReplay.advanceRup certDb 28169 [(7345,126), (28167,119), (7342,370), (712,275), (709,307), (613,347), (3980,363), (4059,291), (4035,339), (4060,267), (7312,54), (7278,14), (25129,7), (7267,258), (5233,323), (7319,70), (28168,111), (13950,22), (27462,87), (6294,95), (16626,512)] (by decide +kernel)
private theorem r28170 : OptReplay.Span certDb 28170 28171 :=
  OptReplay.advanceRup certDb 28170 [(28167,119), (7342,370), (7345,126), (28169,315), (7315,62), (23623,7), (7267,258), (751,267), (4064,307), (4025,347), (4069,291), (7278,14), (7312,54), (23793,95), (27464,512)] (by decide +kernel)
private theorem r28171 : OptReplay.Span certDb 28171 28172 :=
  OptReplay.advanceRup certDb 28171 [(28162,282), (28167,119), (7342,370), (28170,378), (426,315), (3500,291), (413,347), (3503,267), (3495,307), (7315,62), (7278,14), (7312,54), (7002,95), (27464,512)] (by decide +kernel)
private theorem r28172 : OptReplay.Span certDb 28172 28173 :=
  OptReplay.advanceRup certDb 28172 [(25623,27), (27883,83), (1158,67), (23041,98), (7287,18), (6943,3), (6916,35), (25778,11), (28171,512)] (by decide +kernel)
private theorem r28173 : OptReplay.Span certDb 28173 28174 :=
  OptReplay.advanceRup certDb 28173 [(28126,123), (24,493), (28004,397), (27948,452), (1514,405), (7542,500), (21284,499), (28039,421), (27950,412), (26104,469), (1523,437), (27933,477), (32,445), (27951,442), (27720,59), (24895,115), (25623,27), (27883,83), (1251,466), (25710,475), (28172,50), (28111,459), (7037,19), (28082,490), (1233,402), (156,512)] (by decide +kernel)
private theorem r28174 : OptReplay.Span certDb 28174 28175 :=
  OptReplay.advanceRup certDb 28174 [(1248,458), (22677,403), (25321,419), (26730,491), (1233,18), (19938,512)] (by decide +kernel)
private theorem r28175 : OptReplay.Span certDb 28175 28176 :=
  OptReplay.advanceRup certDb 28175 [(418,355), (7312,54), (25707,267), (7278,14), (25129,7), (7267,258), (427,299), (424,339), (26828,291), (7491,330), (7481,370), (3484,512)] (by decide +kernel)
private theorem r28176 : OptReplay.Span certDb 28176 28177 :=
  OptReplay.advanceRup certDb 28176 [(28175,306), (3606,299), (3523,363), (724,275), (672,331), (3495,371), (3581,339), (25648,259), (7324,78), (7342,118), (7267,6), (24064,111), (24549,23), (13950,512)] (by decide +kernel)
private theorem r28177 : OptReplay.Span certDb 28177 28178 :=
  OptReplay.advanceRup certDb 28177 [(672,331), (25079,267), (7324,78), (7278,14), (6214,119), (7342,370), (17282,7), (4064,259), (7267,512)] (by decide +kernel)
private theorem r28178 : OptReplay.Span certDb 28178 28179 :=
  OptReplay.advanceRup certDb 28178 [(7324,78), (7491,298), (7156,23), (6244,111), (4067,275), (13950,512)] (by decide +kernel)
private theorem r28179 : OptReplay.Span certDb 28179 28180 :=
  OptReplay.advanceRup certDb 28179 [(7312,54), (7267,258), (751,267), (573,355), (3986,363), (4040,339), (7278,14), (28178,330), (5148,323), (4050,275), (5164,299), (23408,79), (24040,111), (16620,102), (13950,22), (6282,512)] (by decide +kernel)
private theorem r28180 : OptReplay.Span certDb 28180 28181 :=
  OptReplay.advanceRup certDb 28180 [(25129,15), (6317,79), (7278,266), (7324,330), (674,512)] (by decide +kernel)
private theorem r28181 : OptReplay.Span certDb 28181 28182 :=
  OptReplay.advanceRup certDb 28181 [(28176,379), (7345,126), (28177,307), (7312,54), (28180,7), (7267,258), (28179,371), (573,355), (7342,118), (7481,290), (6211,79), (5166,331), (7324,512)] (by decide +kernel)
private theorem r28182 : OptReplay.Span certDb 28182 28183 :=
  OptReplay.advanceRup certDb 28182 [(7345,126), (7342,118), (6224,31), (1081,103), (6211,79), (28140,258), (13940,354), (7324,330), (24101,346), (4632,512)] (by decide +kernel)
private theorem r28183 : OptReplay.Span certDb 28183 28184 :=
  OptReplay.advanceRup certDb 28183 [(7345,126), (4011,267), (4010,275), (3991,347), (4007,299), (475,363), (3996,339), (7278,14), (25129,7), (24040,111), (13950,22), (1089,119), (27462,87), (6294,95), (16626,512)] (by decide +kernel)
private theorem r28184 : OptReplay.Span certDb 28184 28185 :=
  OptReplay.advanceRup certDb 28184 [(7278,14), (24040,111), (13981,86), (16540,290), (27462,23), (4070,275), (3985,363), (13950,512)] (by decide +kernel)
private theorem r28185 : OptReplay.Span certDb 28185 28186 :=
  OptReplay.advanceRup certDb 28185 [(7345,126), (28182,370), (28183,355), (7278,14), (28128,47), (28134,39), (28184,298), (3984,363), (4067,275), (5144,323), (7319,70), (26694,95), (16626,86), (27462,23), (6243,111), (13950,512)] (by decide +kernel)
private theorem r28186 : OptReplay.Span certDb 28186 28187 :=
  OptReplay.advanceRup certDb 28186 [(28182,370), (28183,355), (7345,126), (7278,14), (28128,47), (28185,338), (4038,291), (22783,299), (649,323), (16540,38), (7319,70), (27794,512)] (by decide +kernel)
private theorem r28187 : OptReplay.Span certDb 28187 28188 :=
  OptReplay.advanceRup certDb 28187 [(28128,47), (24040,111), (13981,86), (13950,22), (27462,512)] (by decide +kernel)
private theorem r28188 : OptReplay.Span certDb 28188 28189 :=
  OptReplay.advanceRup certDb 28188 [(28182,370), (28183,355), (7345,126), (28186,266), (477,363), (488,275), (23660,299), (23618,339), (28133,39), (28187,15), (24039,22), (7271,46), (27470,103), (23654,512)] (by decide +kernel)
private theorem r28189 : OptReplay.Span certDb 28189 28190 :=
  OptReplay.advanceRup certDb 28189 [(28141,102), (25129,15), (27470,512)] (by decide +kernel)
private theorem r28190 : OptReplay.Span certDb 28190 28191 :=
  OptReplay.advanceRup certDb 28190 [(7312,54), (480,339), (4026,275), (23636,267), (4023,299), (3962,363), (28187,15), (7278,512)] (by decide +kernel)
private theorem r28191 : OptReplay.Span certDb 28191 28192 :=
  OptReplay.advanceRup certDb 28191 [(7312,54), (28182,370), (7345,126), (28183,355), (28189,7), (28190,347), (28188,118), (6224,31), (1081,103), (13940,512)] (by decide +kernel)
private theorem r28192 : OptReplay.Span certDb 28192 28193 :=
  OptReplay.advanceRup certDb 28192 [(7312,54), (28182,370), (28191,259), (7267,6), (7452,354), (25129,15), (3999,267), (7278,512)] (by decide +kernel)
private theorem r28193 : OptReplay.Span certDb 28193 28194 :=
  OptReplay.advanceRup certDb 28193 [(7345,126), (7312,54), (28182,370), (28192,331), (7324,78), (1129,103), (6317,7), (7267,258), (28183,355), (13940,30), (6314,71), (26633,512)] (by decide +kernel)
private theorem r28194 : OptReplay.Span certDb 28194 28195 :=
  OptReplay.advanceRup certDb 28194 [(7345,126), (28182,370), (483,339), (486,275), (478,355), (7452,258), (4062,299), (4065,267), (28189,7), (23408,79), (7278,14), (7324,330), (28187,362), (3972,512)] (by decide +kernel)
private theorem r28195 : OptReplay.Span certDb 28195 28196 :=
  OptReplay.advanceRup certDb 28195 [(7278,14), (28128,47), (27794,39), (16540,512)] (by decide +kernel)
private theorem r28196 : OptReplay.Span certDb 28196 28197 :=
  OptReplay.advanceRup certDb 28196 [(5161,267), (5141,323), (5158,291), (671,299), (7319,70), (28195,354), (4670,315), (4632,347), (7482,512)] (by decide +kernel)
private theorem r28197 : OptReplay.Span certDb 28197 28198 :=
  OptReplay.advanceRup certDb 28197 [(4680,267), (478,371), (7278,14), (7342,118), (6214,512)] (by decide +kernel)
private theorem r28198 : OptReplay.Span certDb 28198 28199 :=
  OptReplay.advanceRup certDb 28198 [(6270,103), (6214,119), (13940,30), (7299,38), (6338,512)] (by decide +kernel)
private theorem r28199 : OptReplay.Span certDb 28199 28200 :=
  OptReplay.advanceRup certDb 28199 [(7345,126), (28197,355), (28198,15), (7278,266), (4065,371), (25619,323), (7342,118), (7319,70), (6210,512)] (by decide +kernel)
private theorem r28200 : OptReplay.Span certDb 28200 28201 :=
  OptReplay.advanceRup certDb 28200 [(7345,126), (28199,79), (7324,330), (5141,323), (28196,6), (7319,70), (19080,512)] (by decide +kernel)
private theorem r28201 : OptReplay.Span certDb 28201 28202 :=
  OptReplay.advanceRup certDb 28201 [(7345,126), (28193,306), (28194,55), (28200,259), (7452,354), (28140,119), (478,371), (7342,512)] (by decide +kernel)
private theorem r28202 : OptReplay.Span certDb 28202 28203 :=
  OptReplay.advanceRup certDb 28202 [(412,371), (3543,331), (3550,299), (3538,339), (7342,118), (7324,78), (13981,46), (6212,512)] (by decide +kernel)
private theorem r28203 : OptReplay.Span certDb 28203 28204 :=
  OptReplay.advanceRup certDb 28203 [(1059,31), (19080,71), (26813,87), (28202,355), (13940,102), (1046,119), (27225,39), (23623,63), (24108,23), (7300,94), (7288,54), (6260,512)] (by decide +kernel)
private theorem r28204 : OptReplay.Span certDb 28204 28205 :=
  OptReplay.advanceRup certDb 28204 [(7342,370), (414,339), (3482,331), (23660,299), (7324,78), (24172,95), (7330,86), (1175,23), (6726,111), (20045,512)] (by decide +kernel)
private theorem r28205 : OptReplay.Span certDb 28205 28206 :=
  OptReplay.advanceRup certDb 28205 [(6548,31), (20463,103), (13940,512)] (by decide +kernel)
private theorem r28206 : OptReplay.Span certDb 28206 28207 :=
  OptReplay.advanceRup certDb 28206 [(3513,363), (651,275), (13950,512)] (by decide +kernel)
private theorem r28207 : OptReplay.Span certDb 28207 28208 :=
  OptReplay.advanceRup certDb 28207 [(27312,322), (26894,363), (3597,275), (13950,512)] (by decide +kernel)
private theorem r28208 : OptReplay.Span certDb 28208 28209 :=
  OptReplay.advanceRup certDb 28208 [(6496,111), (28206,339), (28207,299), (13981,46), (23810,79), (7324,330), (5159,275), (3516,363), (13950,512)] (by decide +kernel)
private theorem r28209 : OptReplay.Span certDb 28209 28210 :=
  OptReplay.advanceRup certDb 28209 [(28203,127), (28204,118), (24549,23), (28205,87), (28208,31), (13940,102), (6516,47), (1081,55), (7308,78), (1106,111), (28206,339), (28207,299), (13981,512)] (by decide +kernel)
private theorem r28210 : OptReplay.Span certDb 28210 28211 :=
  OptReplay.advanceRup certDb 28210 [(28152,266), (28203,127), (28204,118), (24549,23), (28209,354), (3543,331), (3550,299), (3538,339), (3551,275), (4358,363), (7324,78), (24064,111), (13950,512)] (by decide +kernel)
private theorem r28211 : OptReplay.Span certDb 28211 28212 :=
  OptReplay.advanceRup certDb 28211 [(28210,7), (7267,258), (24480,355), (3496,371), (3592,331), (3610,275), (7342,118), (7324,78), (23546,103), (13940,30), (6558,23), (6536,87), (6485,111), (7272,70), (13950,362), (6553,15), (3530,267), (7278,512)] (by decide +kernel)
private theorem r28212 : OptReplay.Span certDb 28212 28213 :=
  OptReplay.advanceRup certDb 28212 [(7312,54), (1086,87), (427,299), (424,339), (7491,330), (13981,46), (3594,267), (6569,15), (7278,512)] (by decide +kernel)
private theorem r28213 : OptReplay.Span certDb 28213 28214 :=
  OptReplay.advanceRup certDb 28213 [(7312,54), (1081,103), (28212,259), (7267,6), (28152,266), (6572,31), (6561,71), (13940,354), (7319,322), (412,371), (3555,275), (3535,347), (3537,339), (24079,512)] (by decide +kernel)
private theorem r28214 : OptReplay.Span certDb 28214 28215 :=
  OptReplay.advanceRup certDb 28214 [(488,275), (3493,315), (7472,512)] (by decide +kernel)
private theorem r28215 : OptReplay.Span certDb 28215 28216 :=
  OptReplay.advanceRup certDb 28215 [(28211,307), (7312,54), (28213,119), (7342,370), (414,339), (413,347), (412,355), (28214,267), (7278,14), (28152,7), (7464,330), (7267,258), (3589,323), (3518,363), (3483,299), (3504,275), (7319,70), (28187,127), (24040,111), (26694,95), (13950,22), (7330,86), (27462,512)] (by decide +kernel)
private theorem r28216 : OptReplay.Span certDb 28216 28217 :=
  OptReplay.advanceRup certDb 28216 [(28201,378), (28215,512)] (by decide +kernel)
private theorem r28217 : OptReplay.Span certDb 28217 28218 :=
  OptReplay.advanceRup certDb 28217 [(28126,123), (24,493), (28004,397), (27948,452), (1514,405), (7542,500), (28039,421), (27950,412), (26104,469), (1523,437), (28038,461), (32,445), (28173,75), (1248,458), (27373,115), (28111,51), (28174,443), (1245,58), (1163,35), (1161,67), (7297,98), (6922,3), (6768,107), (26201,42), (7019,83), (7052,11), (28181,283), (28216,512)] (by decide +kernel)
private theorem r28218 : OptReplay.Span certDb 28218 28219 :=
  OptReplay.advanceRup certDb 28218 [(1245,58), (27951,75), (27724,512)] (by decide +kernel)
private theorem r28219 : OptReplay.Span certDb 28219 28220 :=
  OptReplay.advanceRup certDb 28219 [(27344,451), (1254,474), (28218,442), (26809,459), (1248,74), (28081,512)] (by decide +kernel)
private theorem r28220 : OptReplay.Span certDb 28220 28221 :=
  OptReplay.advanceRup certDb 28220 [(32,445), (24,493), (28004,397), (28038,461), (28039,421), (27933,477), (27948,452), (1514,405), (27950,412), (1523,437), (26104,469), (7542,500), (21284,499), (28219,90), (18400,351), (28173,512)] (by decide +kernel)
private theorem r28221 : OptReplay.Span certDb 28221 28222 :=
  OptReplay.advanceRup certDb 28221 [(7515,350), (7312,54), (28083,119), (7342,370), (28214,267), (28085,259), (28152,7), (7267,512)] (by decide +kernel)
private theorem r28222 : OptReplay.Span certDb 28222 28223 :=
  OptReplay.advanceRup certDb 28222 [(7342,370), (414,339), (3496,259), (486,275), (478,355), (28087,512)] (by decide +kernel)
private theorem r28223 : OptReplay.Span certDb 28223 28224 :=
  OptReplay.advanceRup certDb 28223 [(7291,30), (28221,306), (28222,118), (28090,259), (7267,6), (28158,63), (28152,266), (1225,23), (6496,111), (26659,363), (27839,275), (13950,512)] (by decide +kernel)
private theorem r28224 : OptReplay.Span certDb 28224 28225 :=
  OptReplay.advanceRup certDb 28224 [(7291,30), (7515,350), (7342,370), (28088,54), (28085,512)] (by decide +kernel)
private theorem r28225 : OptReplay.Span certDb 28225 28226 :=
  OptReplay.advanceRup certDb 28225 [(7291,30), (28223,379), (7345,126), (1059,7), (7267,258), (28224,118), (28083,55), (28090,307), (7312,512)] (by decide +kernel)
private theorem r28226 : OptReplay.Span certDb 28226 28227 :=
  OptReplay.advanceRup certDb 28226 [(3986,363), (4040,339), (7339,110), (7328,86), (6241,512)] (by decide +kernel)
private theorem r28227 : OptReplay.Span certDb 28227 28228 :=
  OptReplay.advanceRup certDb 28227 [(7312,54), (28175,379), (7345,126), (28226,259), (7267,6), (24163,323), (19080,71), (7319,512)] (by decide +kernel)
private theorem r28228 : OptReplay.Span certDb 28228 28229 :=
  OptReplay.advanceRup certDb 28228 [(28227,306), (3495,379), (27417,322), (4064,259), (7345,126), (24163,7), (7267,512)] (by decide +kernel)
private theorem r28229 : OptReplay.Span certDb 28229 28230 :=
  OptReplay.advanceRup certDb 28229 [(25623,27), (27883,83), (1158,67), (23190,35), (7037,51), (25778,11), (6798,107), (7041,3), (28225,282), (28167,119), (7342,370), (28228,512)] (by decide +kernel)
private theorem r28230 : OptReplay.Span certDb 28230 28231 :=
  OptReplay.advanceRup certDb 28230 [(25623,27), (27883,83), (1251,466), (1233,402), (23244,106), (2939,419), (18066,512)] (by decide +kernel)
private theorem r28231 : OptReplay.Span certDb 28231 28232 :=
  OptReplay.advanceRup certDb 28231 [(27948,452), (1514,405), (28039,421), (27950,412), (26104,469), (24,493), (28004,397), (7542,500), (21284,499), (28126,123), (32,445), (28038,461), (27933,477), (1523,437), (28219,90), (27951,442), (27720,59), (24895,115), (25623,27), (27883,83), (25710,475), (28230,18), (28000,389), (28068,263), (28008,316), (3920,325), (28062,277), (27980,293), (27303,349), (3925,285), (28072,319), (28078,271), (28118,294), (28119,311), (28121,350), (7497,302), (4790,287), (3847,375), (28229,512)] (by decide +kernel)
private theorem r28232 : OptReplay.Span certDb 28232 28233 :=
  OptReplay.advanceRup certDb 28232 [(26668,375), (4253,303), (28220,512)] (by decide +kernel)
private theorem r28233 : OptReplay.Span certDb 28233 28234 :=
  OptReplay.advanceRup certDb 28233 [(32,445), (24,493), (28000,389), (28004,397), (27933,477), (27948,452), (1514,405), (28039,421), (27950,412), (26104,469), (28068,263), (28008,316), (3920,325), (28062,277), (28038,461), (27980,293), (1523,437), (27303,349), (3925,285), (28072,319), (28078,271), (28118,294), (28119,311), (28232,367), (28121,350), (28231,342), (4753,512)] (by decide +kernel)
private theorem r28234 : OptReplay.Span certDb 28234 28235 :=
  OptReplay.advanceRup certDb 28234 [(384,351), (3245,367), (28121,512)] (by decide +kernel)
private theorem r28235 : OptReplay.Span certDb 28235 28236 :=
  OptReplay.advanceRup certDb 28235 [(28234,343), (32,445), (24,493), (28000,389), (28004,397), (27933,477), (27948,452), (1514,405), (28039,421), (27950,412), (26104,469), (28068,263), (28008,316), (3920,325), (28062,277), (28038,461), (27980,293), (1523,437), (27303,349), (3925,285), (28072,319), (28078,271), (28118,294), (28119,311), (28121,350), (3295,303), (3265,359), (4790,287), (26318,512)] (by decide +kernel)
private theorem r28236 : OptReplay.Span certDb 28236 28237 :=
  OptReplay.advanceRup certDb 28236 [(469,309), (27950,412), (1523,437), (32,445), (24,493), (28000,389), (28004,397), (27933,477), (27948,452), (1514,405), (28039,421), (26104,469), (28068,263), (28008,316), (3920,325), (28062,277), (28038,461), (27980,293), (27303,349), (3925,285), (28072,319), (28078,271), (28118,294), (28119,311), (7499,438), (28234,343), (14093,454), (28235,366), (4193,359), (18225,351), (7517,478), (2708,415), (28122,333), (20415,495), (14102,462), (24409,512)] (by decide +kernel)
private theorem r28237 : OptReplay.Span certDb 28237 28238 :=
  OptReplay.advanceRup certDb 28237 [(24430,359), (5210,287), (7459,512)] (by decide +kernel)
private theorem r28238 : OptReplay.Span certDb 28238 28239 :=
  OptReplay.advanceRup certDb 28238 [(28237,327), (32,445), (24,493), (28004,397), (28038,461), (28039,421), (27933,477), (27948,452), (1514,405), (27950,412), (1523,437), (26104,469), (7542,500), (21284,499), (28219,90), (7459,286), (23540,375), (5319,303), (4790,351), (7497,366), (28217,334), (7515,342), (4215,512)] (by decide +kernel)
private theorem r28239 : OptReplay.Span certDb 28239 28240 :=
  OptReplay.advanceRup certDb 28239 [(28176,379), (7345,126), (28177,307), (7312,54), (28180,7), (7267,258), (751,267), (573,355), (28226,371), (7278,14), (7342,118), (7481,290), (6554,79), (5166,331), (7324,512)] (by decide +kernel)
private theorem r28240 : OptReplay.Span certDb 28240 28241 :=
  OptReplay.advanceRup certDb 28240 [(28083,55), (28101,307), (7312,512)] (by decide +kernel)
private theorem r28241 : OptReplay.Span certDb 28241 28242 :=
  OptReplay.advanceRup certDb 28241 [(32,445), (24,493), (28004,397), (28038,461), (28039,421), (27933,477), (27948,452), (1514,405), (27950,412), (1523,437), (26104,469), (7542,500), (21284,499), (28219,90), (28126,123), (28068,263), (28008,316), (28062,277), (3920,325), (3925,285), (27303,349), (27980,293), (28000,389), (28072,319), (28078,271), (28118,294), (28119,311), (28236,383), (28237,327), (28233,75), (1248,458), (27373,115), (28111,51), (28174,443), (1245,58), (27307,27), (1163,35), (1161,67), (7297,98), (6922,3), (6768,107), (26201,42), (7019,83), (7052,11), (28238,358), (4530,343), (4193,367), (4563,287), (451,375), (21488,335), (28239,283), (7291,30), (28215,379), (7345,126), (1059,7), (7267,258), (28240,119), (7342,370), (28088,54), (6307,87), (6251,111), (7328,338), (7339,362), (3971,512)] (by decide +kernel)
private theorem r28242 : OptReplay.Span certDb 28242 28243 :=
  OptReplay.advanceRup certDb 28242 [(552,311), (4554,319), (4193,367), (7499,438), (7521,494), (1308,511), (2243,431), (14120,512)] (by decide +kernel)
private theorem r28243 : OptReplay.Span certDb 28243 28244 :=
  OptReplay.advanceRup certDb 28243 [(27950,412), (1523,437), (24,493), (32,445), (23656,271), (28242,359), (7459,286), (23540,375), (720,311), (4790,351), (28238,318), (7515,342), (4959,512)] (by decide +kernel)
private theorem r28244 : OptReplay.Span certDb 28244 28245 :=
  OptReplay.advanceRup certDb 28244 [(7459,286), (23540,375), (720,311), (7486,512)] (by decide +kernel)
private theorem r28245 : OptReplay.Span certDb 28245 28246 :=
  OptReplay.advanceRup certDb 28245 [(7483,422), (318,447), (2244,495), (2725,479), (3106,455), (7521,366), (16804,318), (511,512)] (by decide +kernel)
private theorem r28246 : OptReplay.Span certDb 28246 28247 :=
  OptReplay.advanceRup certDb 28246 [(27950,412), (1523,437), (27933,477), (28039,421), (24,493), (32,445), (28243,295), (28244,358), (28245,439), (7499,310), (698,319), (21481,367), (28053,495), (7521,512)] (by decide +kernel)
private theorem r28247 : OptReplay.Span certDb 28247 28248 :=
  OptReplay.advanceRup certDb 28247 [(28245,439), (7499,310), (698,319), (3294,351), (7487,512)] (by decide +kernel)
private theorem r28248 : OptReplay.Span certDb 28248 28249 :=
  OptReplay.advanceRup certDb 28248 [(5294,271), (4786,351), (4250,367), (7517,478), (7521,494), (2198,463), (2206,415), (136,399), (14102,332), (7465,268), (3919,512)] (by decide +kernel)
private theorem r28249 : OptReplay.Span certDb 28249 28250 :=
  OptReplay.advanceRup certDb 28249 [(28068,263), (28008,316), (27303,349), (27933,477), (7517,478), (1348,511), (2702,463), (340,415), (3925,285), (3923,301), (27950,412), (27948,452), (27980,293), (26835,365), (396,381), (28004,397), (24,493), (7521,494), (2181,487), (2243,431), (7519,356), (21494,318), (3882,333), (5091,271), (14102,512)] (by decide +kernel)
private theorem r28250 : OptReplay.Span certDb 28250 28251 :=
  OptReplay.advanceRup certDb 28250 [(28241,406), (469,309), (27950,412), (1523,437), (24,493), (28004,397), (27980,293), (26835,365), (27933,477), (28068,263), (28008,316), (27303,349), (3925,285), (32,445), (28039,421), (3920,325), (396,381), (3923,301), (28246,382), (28247,294), (28248,311), (7499,438), (340,415), (28242,359), (7517,478), (23292,334), (2702,463), (28249,366), (507,271), (28122,333), (14102,512)] (by decide +kernel)
private theorem r28251 : OptReplay.Span certDb 28251 28252 :=
  OptReplay.advanceRup certDb 28251 [(28241,406), (28068,263), (28008,316), (3920,325), (3925,285), (27303,349), (3923,301), (28039,421), (27950,412), (26104,469), (1523,437), (27933,477), (27980,293), (26835,365), (469,309), (396,381), (28004,397), (28000,389), (24,493), (32,445), (28246,382), (28247,294), (28242,359), (28248,311), (7499,438), (318,447), (28250,350), (592,271), (590,319), (4753,343), (4212,367), (26286,454), (27631,512)] (by decide +kernel)
private theorem r28252 : OptReplay.Span certDb 28252 28253 :=
  OptReplay.advanceRup certDb 28252 [(28251,326), (509,367), (28241,406), (28068,263), (28008,316), (3925,285), (27303,349), (3923,301), (27950,412), (1523,437), (27933,477), (27980,293), (26835,365), (469,309), (396,381), (28004,397), (24,493), (32,445), (28242,359), (28248,311), (589,351), (28237,382), (7499,438), (23292,334), (28249,512)] (by decide +kernel)
private theorem r28253 : OptReplay.Span certDb 28253 28254 :=
  OptReplay.advanceRup certDb 28253 [(28068,263), (28008,316), (27303,349), (27950,412), (1523,437), (27933,477), (27980,293), (26835,365), (469,309), (28039,421), (24,493), (28241,406), (28251,326), (509,367), (7521,494), (28252,295), (7483,422), (2205,479), (2244,439), (7517,350), (7499,310), (4770,512)] (by decide +kernel)
private theorem r28254 : OptReplay.Span certDb 28254 28255 :=
  OptReplay.advanceRup certDb 28254 [(588,319), (4768,303), (584,343), (4513,359), (4769,287), (22181,367), (7521,494), (27631,455), (72,503), (2186,487), (26767,260), (7519,356), (3886,512)] (by decide +kernel)
private theorem r28255 : OptReplay.Span certDb 28255 28256 :=
  OptReplay.advanceRup certDb 28255 [(469,309), (28254,351), (7517,478), (211,455), (2729,415), (2725,439), (2205,495), (14106,318), (4541,359), (23667,335), (14125,512)] (by decide +kernel)
private theorem r28256 : OptReplay.Span certDb 28256 28257 :=
  OptReplay.advanceRup certDb 28256 [(28255,327), (7458,342), (632,303), (7457,270), (4222,367), (4749,351), (7521,494), (7517,478), (2205,512)] (by decide +kernel)
private theorem r28257 : OptReplay.Span certDb 28257 28258 :=
  OptReplay.advanceRup certDb 28257 [(26835,365), (469,309), (7483,422), (28256,311), (7499,438), (318,447), (2244,495), (2725,479), (3106,455), (7521,366), (7517,350), (16956,335), (22816,319), (14125,358), (16804,326), (504,512)] (by decide +kernel)
private theorem r28258 : OptReplay.Span certDb 28258 28259 :=
  OptReplay.advanceRup certDb 28258 [(7521,366), (14125,334), (505,512)] (by decide +kernel)
private theorem r28259 : OptReplay.Span certDb 28259 28260 :=
  OptReplay.advanceRup certDb 28259 [(340,415), (24430,359), (589,351), (7517,478), (2709,455), (2702,463), (28258,494), (2181,487), (7519,356), (3882,333), (7509,334), (18402,303), (23667,319), (27375,342), (505,367), (27371,512)] (by decide +kernel)
private theorem r28260 : OptReplay.Span certDb 28260 28261 :=
  OptReplay.advanceRup certDb 28260 [(469,309), (27950,412), (1523,437), (7499,438), (27948,452), (1514,405), (28068,263), (28008,316), (28062,277), (28253,279), (7473,406), (2243,431), (2222,463), (1308,511), (136,399), (24,493), (28004,397), (28038,461), (27980,293), (26835,365), (27933,477), (27303,349), (3925,285), (3920,325), (32,445), (28000,389), (28039,421), (26104,469), (28257,294), (28259,327), (7458,342), (340,415), (3923,301), (396,381), (21494,318), (27371,335), (590,351), (23569,287), (7509,332), (16782,268), (3919,512)] (by decide +kernel)
private theorem r28261 : OptReplay.Span certDb 28261 28262 :=
  OptReplay.advanceRup certDb 28261 [(3882,357), (3919,269), (7519,358), (7465,270), (4194,512)] (by decide +kernel)
private theorem r28262 : OptReplay.Span certDb 28262 28263 :=
  OptReplay.advanceRup certDb 28262 [(28253,279), (28068,263), (24,493), (28004,397), (28038,461), (27980,293), (26835,365), (27933,477), (28008,316), (27303,349), (3925,285), (3920,325), (27948,452), (1514,405), (28062,277), (7473,406), (32,445), (28000,389), (28039,421), (27950,412), (1523,437), (26104,469), (28257,294), (469,309), (7499,438), (28259,327), (7458,342), (340,415), (136,399), (2222,463), (2181,487), (28260,366), (28261,333), (7509,334), (583,351), (507,271), (14102,512)] (by decide +kernel)
private theorem r28263 : OptReplay.Span certDb 28263 28264 :=
  OptReplay.advanceRup certDb 28263 [(340,415), (583,351), (4521,359), (507,271), (7517,478), (28122,333), (2702,463), (14102,512)] (by decide +kernel)
private theorem r28264 : OptReplay.Span certDb 28264 28265 :=
  OptReplay.advanceRup certDb 28264 [(24132,261), (7509,462), (7453,390), (3004,512)] (by decide +kernel)
private theorem r28265 : OptReplay.Span certDb 28265 28266 :=
  OptReplay.advanceRup certDb 28265 [(3919,269), (7465,270), (28261,486), (4194,359), (2511,455), (14125,512)] (by decide +kernel)
private theorem r28266 : OptReplay.Span certDb 28266 28267 :=
  OptReplay.advanceRup certDb 28266 [(32,445), (24,493), (28000,389), (28038,461), (28039,421), (27980,293), (27933,477), (27948,452), (1514,405), (27950,412), (1523,437), (26104,469), (28068,263), (28008,316), (27303,349), (3925,285), (3920,325), (28253,279), (28062,277), (7473,406), (28257,294), (26835,365), (469,309), (28004,397), (7499,438), (28259,327), (7458,342), (28262,495), (7521,366), (28263,335), (28264,332), (3882,357), (28265,398), (2524,487), (2726,479), (7519,358), (7517,350), (26600,512)] (by decide +kernel)
private theorem r28267 : OptReplay.Span certDb 28267 28268 :=
  OptReplay.advanceRup certDb 28267 [(469,309), (3919,269), (28122,439), (7465,398), (14106,414), (363,512)] (by decide +kernel)
private theorem r28268 : OptReplay.Span certDb 28268 28269 :=
  OptReplay.advanceRup certDb 28268 [(552,359), (696,319), (28062,277), (7473,406), (3925,285), (27303,349), (4251,271), (4234,327), (4227,335), (7458,342), (4747,351), (7517,478), (28267,333), (24132,261), (7509,462), (7453,390), (2706,512)] (by decide +kernel)
private theorem r28269 : OptReplay.Span certDb 28269 28270 :=
  OptReplay.advanceRup certDb 28269 [(27980,293), (26835,365), (469,309), (396,381), (28039,421), (28038,461), (28004,397), (28000,389), (24,493), (32,445), (27933,477), (27948,452), (27950,412), (1514,405), (1523,437), (26104,469), (28068,263), (28008,316), (3923,301), (27303,349), (3925,285), (3920,325), (28062,277), (28253,279), (7473,406), (28257,294), (28266,310), (696,319), (719,303), (28268,367), (7521,494), (7497,382), (3293,351), (7517,478), (2206,415), (1293,511), (14106,438), (21494,430), (2243,512)] (by decide +kernel)
private theorem r28270 : OptReplay.Span certDb 28270 28271 :=
  OptReplay.advanceRup certDb 28270 [(1311,511), (2248,431), (14120,512)] (by decide +kernel)
private theorem r28271 : OptReplay.Span certDb 28271 28272 :=
  OptReplay.advanceRup certDb 28271 [(27980,293), (26835,365), (24,493), (7521,494), (28269,484), (23510,476), (27,469), (25,413), (19,501), (396,381), (28038,461), (28004,397), (28000,389), (32,445), (696,319), (457,375), (719,303), (7497,382), (3339,263), (3310,343), (3338,287), (28008,316), (3923,301), (27303,349), (3925,285), (3920,325), (28062,277), (7477,414), (28270,407), (14093,454), (26763,391), (2200,479), (2233,399), (7453,260), (3931,269), (7465,270), (14100,334), (5093,512)] (by decide +kernel)
private theorem r28272 : OptReplay.Span certDb 28272 28273 :=
  OptReplay.advanceRup certDb 28272 [(2242,431), (1307,511), (14120,512)] (by decide +kernel)
private theorem r28273 : OptReplay.Span certDb 28273 28274 :=
  OptReplay.advanceRup certDb 28273 [(7499,438), (1306,423), (1300,463), (7477,286), (7545,398), (14112,326), (2236,447), (5210,279), (26602,512)] (by decide +kernel)
private theorem r28274 : OptReplay.Span certDb 28274 28275 :=
  OptReplay.advanceRup certDb 28274 [(7477,286), (28273,478), (1291,455), (9,471), (7505,326), (25286,447), (5210,279), (16790,512)] (by decide +kernel)
private theorem r28275 : OptReplay.Span certDb 28275 28276 :=
  OptReplay.advanceRup certDb 28275 [(7499,438), (28272,415), (7477,286), (28274,511), (14120,430), (315,447), (2227,455), (16790,278), (7505,326), (5210,512)] (by decide +kernel)
private theorem r28276 : OptReplay.Span certDb 28276 28277 :=
  OptReplay.advanceRup certDb 28276 [(469,309), (7499,438), (26835,365), (7521,494), (396,381), (3923,301), (27303,349), (3920,325), (28062,277), (28275,318), (23569,287), (7477,414), (2229,455), (7505,326), (681,263), (24430,359), (20197,383), (7459,512)] (by decide +kernel)
private theorem r28277 : OptReplay.Span certDb 28277 28278 :=
  OptReplay.advanceRup certDb 28277 [(28008,262), (28040,512)] (by decide +kernel)
private theorem r28278 : OptReplay.Span certDb 28278 28279 :=
  OptReplay.advanceRup certDb 28278 [(469,309), (7499,438), (26835,365), (7521,494), (3923,301), (396,381), (28276,406), (340,415), (1308,511), (2243,431), (7477,286), (14120,318), (23569,512)] (by decide +kernel)
private theorem r28279 : OptReplay.Span certDb 28279 28280 :=
  OptReplay.advanceRup certDb 28279 [(28277,316), (3925,285), (28269,484), (1468,437), (1463,453), (25,413), (27980,293), (24,493), (32,445), (28271,311), (28278,512)] (by decide +kernel)
private theorem r28280 : OptReplay.Span certDb 28280 28281 :=
  OptReplay.advanceRup certDb 28280 [(24312,471), (2201,399), (2479,487), (18943,390), (7465,268), (2985,463), (3919,333), (7509,512)] (by decide +kernel)
private theorem r28281 : OptReplay.Span certDb 28281 28282 :=
  OptReplay.advanceRup certDb 28281 [(2228,423), (2227,431), (28280,479), (23521,463), (23583,391), (7509,332), (16756,268), (3919,512)] (by decide +kernel)
private theorem r28282 : OptReplay.Span certDb 28282 28283 :=
  OptReplay.advanceRup certDb 28282 [(3925,285), (28062,277), (3920,325), (3923,301), (26835,365), (699,303), (20210,286), (4243,271), (4244,263), (4226,335), (3759,375), (7496,342), (4949,327), (7505,454), (28281,495), (14101,406), (28264,332), (302,391), (3103,431), (3106,423), (3919,269), (16756,512)] (by decide +kernel)
private theorem r28283 : OptReplay.Span certDb 28283 28284 :=
  OptReplay.advanceRup certDb 28283 [(7505,454), (3191,407), (2983,463), (173,487), (14101,374), (16829,358), (447,512)] (by decide +kernel)
private theorem r28284 : OptReplay.Span certDb 28284 28285 :=
  OptReplay.advanceRup certDb 28284 [(24409,479), (2983,423), (14112,512)] (by decide +kernel)
private theorem r28285 : OptReplay.Span certDb 28285 28286 :=
  OptReplay.advanceRup certDb 28285 [(7499,438), (2708,415), (2709,407), (210,447), (14101,374), (16790,278), (26668,512)] (by decide +kernel)
private theorem r28286 : OptReplay.Span certDb 28286 28287 :=
  OptReplay.advanceRup certDb 28286 [(7499,438), (28285,479), (14112,422), (3106,407), (3105,415), (299,447), (14101,374), (16790,278), (26668,512)] (by decide +kernel)
private theorem r28287 : OptReplay.Span certDb 28287 28288 :=
  OptReplay.advanceRup certDb 28287 [(469,309), (7499,438), (26835,365), (7505,454), (28284,463), (28286,270), (507,335), (3256,383), (4194,359), (7509,332), (23656,279), (3882,357), (16829,486), (176,415), (2511,407), (2507,447), (16790,512)] (by decide +kernel)
private theorem r28288 : OptReplay.Span certDb 28288 28289 :=
  OptReplay.advanceRup certDb 28288 [(469,309), (7499,438), (28282,319), (3925,285), (28062,277), (3920,325), (27303,349), (3923,301), (26835,365), (28287,326), (681,263), (4238,271), (3756,375), (505,335), (4236,303), (14101,406), (28264,332), (3919,269), (7465,398), (372,391), (3191,423), (3187,431), (16756,512)] (by decide +kernel)
private theorem r28289 : OptReplay.Span certDb 28289 28290 :=
  OptReplay.advanceRup certDb 28289 [(3925,285), (136,399), (28264,332), (7465,268), (3919,512)] (by decide +kernel)
private theorem r28290 : OptReplay.Span certDb 28290 28291 :=
  OptReplay.advanceRup certDb 28290 [(7499,438), (2236,447), (26602,512)] (by decide +kernel)
private theorem r28291 : OptReplay.Span certDb 28291 28292 :=
  OptReplay.advanceRup certDb 28291 [(469,309), (7499,438), (3925,285), (28062,277), (681,263), (509,279), (4238,271), (505,335), (28289,407), (28290,399), (7465,268), (3919,333), (7509,462), (23521,478), (2196,447), (208,415), (16790,512)] (by decide +kernel)
private theorem r28292 : OptReplay.Span certDb 28292 28293 :=
  OptReplay.advanceRup certDb 28292 [(3925,285), (28062,277), (3920,325), (27303,349), (469,309), (7499,438), (28282,319), (28288,494), (28291,327), (7505,454), (132,407), (27730,447), (2229,415), (2228,423), (7477,286), (16790,278), (14112,478), (22132,342), (743,271), (4943,335), (28280,512)] (by decide +kernel)
private theorem r28293 : OptReplay.Span certDb 28293 28294 :=
  OptReplay.advanceRup certDb 28293 [(132,407), (27730,447), (28056,423), (14112,478), (2200,415), (28280,439), (7549,512)] (by decide +kernel)
private theorem r28294 : OptReplay.Span certDb 28294 28295 :=
  OptReplay.advanceRup certDb 28294 [(3112,423), (2714,479), (14112,512)] (by decide +kernel)
private theorem r28295 : OptReplay.Span certDb 28295 28296 :=
  OptReplay.advanceRup certDb 28295 [(28277,316), (3925,285), (28062,277), (3920,325), (27303,349), (28269,484), (1468,437), (1463,453), (25,413), (19,501), (27980,293), (26835,365), (28039,421), (28038,461), (28004,397), (28000,389), (24,493), (32,445), (28279,366), (28292,310), (696,319), (457,375), (4251,271), (4234,327), (4227,335), (7505,454), (28293,495), (14101,406), (302,391), (28294,399), (7465,268), (3919,333), (17192,261), (7509,462), (7453,262), (2991,415), (5293,287), (7477,512)] (by decide +kernel)
private theorem r28296 : OptReplay.Span certDb 28296 28297 :=
  OptReplay.advanceRup certDb 28296 [(3920,325), (7505,454), (7483,422), (27303,349), (3923,301), (28294,399), (3108,431), (7465,268), (14089,260), (3919,333), (17192,512)] (by decide +kernel)
private theorem r28297 : OptReplay.Span certDb 28297 28298 :=
  OptReplay.advanceRup certDb 28297 [(7483,422), (3920,325), (7505,454), (26792,391), (173,487), (3925,285), (28062,277), (26835,365), (7487,350), (28296,407), (14101,374), (450,359), (23498,335), (3746,287), (7477,414), (2989,463), (7509,332), (16829,356), (3882,512)] (by decide +kernel)
private theorem r28298 : OptReplay.Span certDb 28298 28299 :=
  OptReplay.advanceRup certDb 28298 [(3920,325), (7505,454), (7483,422), (3925,285), (28062,277), (26835,365), (28297,318), (695,303), (28016,406), (7457,262), (3110,415), (4246,287), (7477,512)] (by decide +kernel)
private theorem r28299 : OptReplay.Span certDb 28299 28300 :=
  OptReplay.advanceRup certDb 28299 [(7483,422), (3925,285), (3920,325), (469,309), (7505,454), (173,487), (28298,270), (25330,287), (507,335), (4242,319), (7477,414), (7487,350), (21739,439), (2989,463), (454,375), (14113,356), (7509,332), (3882,512)] (by decide +kernel)
private theorem r28300 : OptReplay.Span certDb 28300 28301 :=
  OptReplay.advanceRup certDb 28300 [(469,309), (173,487), (2989,463), (14113,356), (7509,332), (3882,512)] (by decide +kernel)
private theorem r28301 : OptReplay.Span certDb 28301 28302 :=
  OptReplay.advanceRup certDb 28301 [(469,309), (363,399), (2729,479), (3209,431), (14100,268), (16816,332), (3919,512)] (by decide +kernel)
private theorem r28302 : OptReplay.Span certDb 28302 28303 :=
  OptReplay.advanceRup certDb 28302 [(7483,422), (3925,285), (28062,277), (3920,325), (27303,349), (3923,301), (26835,365), (28299,326), (505,335), (3755,375), (4235,287), (4217,343), (4233,303), (7477,414), (21739,439), (28300,455), (23897,471), (28301,407), (14101,270), (14093,262), (4241,512)] (by decide +kernel)
private theorem r28303 : OptReplay.Span certDb 28303 28304 :=
  OptReplay.advanceRup certDb 28303 [(7536,390), (20317,463), (2249,431), (7564,512)] (by decide +kernel)
private theorem r28304 : OptReplay.Span certDb 28304 28305 :=
  OptReplay.advanceRup certDb 28304 [(469,309), (3882,357), (3919,269), (14113,486), (7465,398), (23718,512)] (by decide +kernel)
private theorem r28305 : OptReplay.Span certDb 28305 28306 :=
  OptReplay.advanceRup certDb 28305 [(505,335), (3925,285), (28062,277), (3920,325), (3923,301), (14093,262), (4241,271), (28303,470), (28304,333), (24132,261), (7509,462), (26336,391), (3006,431), (14089,512)] (by decide +kernel)
private theorem r28306 : OptReplay.Span certDb 28306 28307 :=
  OptReplay.advanceRup certDb 28306 [(136,399), (2206,479), (2224,463), (14100,268), (7509,332), (3919,512)] (by decide +kernel)
private theorem r28307 : OptReplay.Span certDb 28307 28308 :=
  OptReplay.advanceRup certDb 28307 [(505,335), (28062,277), (3920,325), (14093,262), (28305,438), (4241,271), (2245,399), (2221,463), (7465,268), (7509,332), (3919,512)] (by decide +kernel)
private theorem r28308 : OptReplay.Span certDb 28308 28309 :=
  OptReplay.advanceRup certDb 28308 [(3925,285), (27303,349), (505,335), (3755,375), (4235,287), (4217,343), (7477,414), (28306,407), (28307,454), (28300,438), (2228,512)] (by decide +kernel)
private theorem r28309 : OptReplay.Span certDb 28309 28310 :=
  OptReplay.advanceRup certDb 28309 [(7509,332), (14100,268), (3919,512)] (by decide +kernel)
private theorem r28310 : OptReplay.Span certDb 28310 28311 :=
  OptReplay.advanceRup certDb 28310 [(3923,301), (4225,319), (25333,271), (23498,375), (7465,268), (14089,260), (28304,333), (17192,512)] (by decide +kernel)
private theorem r28311 : OptReplay.Span certDb 28311 28312 :=
  OptReplay.advanceRup certDb 28311 [(7483,422), (3920,325), (27303,349), (28302,494), (28308,327), (7505,454), (211,479), (2230,431), (24321,391), (27217,463), (2228,439), (2232,399), (22817,414), (7564,470), (28310,335), (28056,270), (28309,286), (25330,512)] (by decide +kernel)
private theorem r28312 : OptReplay.Span certDb 28312 28313 :=
  OptReplay.advanceRup certDb 28312 [(2228,455), (2245,399), (2221,463), (7505,326), (509,279), (504,359), (505,335), (7486,374), (7509,332), (24879,271), (3919,269), (7465,512)] (by decide +kernel)
private theorem r28313 : OptReplay.Span certDb 28313 28314 :=
  OptReplay.advanceRup certDb 28313 [(3925,285), (3920,325), (7505,326), (23526,399), (7536,406), (505,335), (4240,263), (4239,271), (28264,332), (7465,268), (3919,512)] (by decide +kernel)
private theorem r28314 : OptReplay.Span certDb 28314 28315 :=
  OptReplay.advanceRup certDb 28314 [(7477,286), (509,279), (18937,302), (16790,318), (510,512)] (by decide +kernel)
private theorem r28315 : OptReplay.Span certDb 28315 28316 :=
  OptReplay.advanceRup certDb 28315 [(81,503), (23905,398), (7509,332), (3882,357), (16829,358), (28283,270), (4196,512)] (by decide +kernel)
private theorem r28316 : OptReplay.Span certDb 28316 28317 :=
  OptReplay.advanceRup certDb 28316 [(7483,422), (3925,285), (28062,277), (3920,325), (26835,365), (469,309), (28311,311), (7499,438), (28312,495), (23587,391), (21736,471), (21739,415), (7477,286), (28313,454), (299,447), (173,487), (3106,407), (2983,463), (28314,327), (28315,334), (16956,351), (4231,263), (20477,319), (7487,512)] (by decide +kernel)
private theorem r28317 : OptReplay.Span certDb 28317 28318 :=
  OptReplay.advanceRup certDb 28317 [(22135,287), (28309,334), (25333,271), (7465,268), (16786,332), (3919,512)] (by decide +kernel)
private theorem r28318 : OptReplay.Span certDb 28318 28319 :=
  OptReplay.advanceRup certDb 28318 [(469,309), (396,381), (211,479), (2230,431), (27217,463), (2228,439), (2232,399), (1303,511), (22817,414), (7499,310), (14120,318), (21315,351), (28317,326), (5197,263), (23667,335), (3831,375), (28300,512)] (by decide +kernel)
private theorem r28319 : OptReplay.Span certDb 28319 28320 :=
  OptReplay.advanceRup certDb 28319 [(5197,263), (4947,343), (3831,375), (14093,406), (14113,486), (2186,512)] (by decide +kernel)
private theorem r28320 : OptReplay.Span certDb 28320 28321 :=
  OptReplay.advanceRup certDb 28320 [(4,511), (2183,431), (14120,512)] (by decide +kernel)
private theorem r28321 : OptReplay.Span certDb 28321 28322 :=
  OptReplay.advanceRup certDb 28321 [(7509,332), (3919,269), (24408,479), (1309,399), (28309,286), (7465,270), (3844,512)] (by decide +kernel)
private theorem r28322 : OptReplay.Span certDb 28322 28323 :=
  OptReplay.advanceRup certDb 28322 [(469,309), (396,381), (7509,332), (3882,357), (3919,269), (28319,319), (28320,487), (14113,374), (28321,511), (14120,430), (347,399), (2247,407), (2203,479), (7465,270), (14100,286), (4964,343), (3833,263), (14093,512)] (by decide +kernel)
private theorem r28323 : OptReplay.Span certDb 28323 28324 :=
  OptReplay.advanceRup certDb 28323 [(2219,447), (2247,407), (3006,415), (7549,512)] (by decide +kernel)
private theorem r28324 : OptReplay.Span certDb 28324 28325 :=
  OptReplay.advanceRup certDb 28324 [(3833,263), (7453,260), (3931,269), (7465,270), (14100,286), (3844,512)] (by decide +kernel)
private theorem r28325 : OptReplay.Span certDb 28325 28326 :=
  OptReplay.advanceRup certDb 28325 [(28323,431), (2223,391), (18683,479), (469,309), (396,381), (28320,487), (14120,510), (1309,399), (28324,375), (14113,356), (3882,333), (3886,261), (7453,262), (14089,270), (5207,287), (631,343), (729,303), (7477,414), (16816,470), (28270,407), (18201,512)] (by decide +kernel)
private theorem r28326 : OptReplay.Span certDb 28326 28327 :=
  OptReplay.advanceRup certDb 28326 [(28318,455), (469,309), (28322,462), (2223,391), (28325,318), (5197,263), (28319,356), (7453,260), (3886,512)] (by decide +kernel)
private theorem r28327 : OptReplay.Span certDb 28327 28328 :=
  OptReplay.advanceRup certDb 28327 [(5077,263), (23667,319), (664,287), (628,343), (7477,414), (14093,406), (28270,512)] (by decide +kernel)
private theorem r28328 : OptReplay.Span certDb 28328 28329 :=
  OptReplay.advanceRup certDb 28328 [(28318,455), (396,381), (28327,335), (28326,438), (339,431), (2244,407), (1306,511), (14120,318), (5197,263), (4947,343), (14093,512)] (by decide +kernel)
private theorem r28329 : OptReplay.Span certDb 28329 28330 :=
  OptReplay.advanceRup certDb 28329 [(7509,332), (3919,269), (7465,270), (5200,287), (7477,414), (28309,478), (2724,512)] (by decide +kernel)
private theorem r28330 : OptReplay.Span certDb 28330 28331 :=
  OptReplay.advanceRup certDb 28330 [(28039,421), (28038,461), (28004,397), (28000,389), (24,493), (32,445), (396,381), (469,309), (27980,293), (26835,365), (28269,484), (19,501), (25,413), (1463,453), (1468,437), (23510,476), (27,469), (28277,316), (3923,301), (27303,349), (3920,325), (28062,277), (3925,285), (28295,295), (7483,422), (28316,367), (7521,494), (28318,455), (7505,326), (28328,311), (7499,438), (339,431), (2245,399), (1306,511), (2221,463), (14120,318), (588,351), (28329,334), (23667,262), (5086,271), (5073,287), (7465,268), (7477,414), (3919,333), (27494,479), (16786,512)] (by decide +kernel)
private theorem r28331 : OptReplay.Span certDb 28331 28332 :=
  OptReplay.advanceRup certDb 28331 [(1248,458), (18475,475), (22829,499), (7571,466), (1263,114), (2927,443), (23437,59), (1245,512)] (by decide +kernel)
private theorem r28332 : OptReplay.Span certDb 28332 28333 :=
  OptReplay.advanceRup certDb 28332 [(1158,67), (24935,499), (27222,115), (1263,512)] (by decide +kernel)
private theorem r28333 : OptReplay.Span certDb 28333 28334 :=
  OptReplay.advanceRup certDb 28333 [(27676,418), (28331,74), (28332,58), (27345,114), (27568,512)] (by decide +kernel)
private theorem r28334 : OptReplay.Span certDb 28334 28335 :=
  OptReplay.advanceRup certDb 28334 [(4360,363), (4649,339), (7339,110), (7328,86), (6243,512)] (by decide +kernel)
private theorem r28335 : OptReplay.Span certDb 28335 28336 :=
  OptReplay.advanceRup certDb 28335 [(4365,363), (4682,299), (7339,110), (7305,46), (1051,512)] (by decide +kernel)
private theorem r28336 : OptReplay.Span certDb 28336 28337 :=
  OptReplay.advanceRup certDb 28336 [(28004,397), (28038,461), (7543,476), (27,469), (26022,83), (1251,466), (16942,507), (32,445), (24,493), (28039,421), (27950,484), (19,501), (1463,453), (28333,91), (28000,389), (25138,404), (1208,27), (6340,123), (6595,107), (6673,11), (25461,475), (25521,512)] (by decide +kernel)
private theorem r28337 : OptReplay.Span certDb 28337 28338 :=
  OptReplay.advanceRup certDb 28337 [(26064,98), (6616,11), (27838,490), (20412,107), (18151,483), (8900,512)] (by decide +kernel)
private theorem r28338 : OptReplay.Span certDb 28338 28339 :=
  OptReplay.advanceRup certDb 28338 [(1263,498), (27715,442), (23491,512)] (by decide +kernel)
private theorem r28339 : OptReplay.Span certDb 28339 28340 :=
  OptReplay.advanceRup certDb 28339 [(23491,443), (22829,419), (1245,58), (1239,34), (23289,512)] (by decide +kernel)
private theorem r28340 : OptReplay.Span certDb 28340 28341 :=
  OptReplay.advanceRup certDb 28340 [(7280,10), (8885,50), (6673,512)] (by decide +kernel)
private theorem r28341 : OptReplay.Span certDb 28341 28342 :=
  OptReplay.advanceRup certDb 28341 [(28339,499), (1245,58), (27564,483), (23289,35), (23669,107), (21382,410), (1260,490), (2382,403), (28340,26), (1208,51), (6621,99), (18415,512)] (by decide +kernel)
private theorem r28342 : OptReplay.Span certDb 28342 28343 :=
  OptReplay.advanceRup certDb 28342 [(16942,507), (32,445), (24,493), (28038,461), (28039,421), (27950,484), (19,501), (1463,453), (28004,397), (7543,476), (27,469), (28333,91), (1468,437), (1248,458), (28338,114), (28341,442), (27736,467), (19932,403), (19934,512)] (by decide +kernel)
private theorem r28343 : OptReplay.Span certDb 28343 28344 :=
  OptReplay.advanceRup certDb 28343 [(28004,397), (28038,461), (7543,476), (27,469), (28342,74), (26022,83), (1251,466), (27415,427), (16942,507), (32,445), (24,493), (28039,421), (27950,484), (19,501), (1463,453), (28333,91), (28000,389), (25138,404), (1468,437), (24864,58), (27736,459), (27708,35), (1239,418), (25311,499), (2939,403), (27541,67), (28336,51), (28337,26), (6342,123), (6667,19), (6621,99), (6597,107), (17738,512)] (by decide +kernel)
private theorem r28344 : OptReplay.Span certDb 28344 28345 :=
  OptReplay.advanceRup certDb 28344 [(1079,119), (7328,86), (7451,322), (6725,79), (6712,95), (6696,103), (26644,307), (25707,283), (28214,371), (23461,512)] (by decide +kernel)
private theorem r28345 : OptReplay.Span certDb 28345 28346 :=
  OptReplay.advanceRup certDb 28345 [(4370,339), (4381,291), (7328,86), (7296,38), (6308,512)] (by decide +kernel)
private theorem r28346 : OptReplay.Span certDb 28346 28347 :=
  OptReplay.advanceRup certDb 28346 [(1260,490), (7279,10), (23165,58), (99,483), (7167,67), (8900,512)] (by decide +kernel)
private theorem r28347 : OptReplay.Span certDb 28347 28348 :=
  OptReplay.advanceRup certDb 28347 [(1121,11), (23651,59), (24934,443), (1245,512)] (by decide +kernel)
private theorem r28348 : OptReplay.Span certDb 28348 28349 :=
  OptReplay.advanceRup certDb 28348 [(28342,74), (16942,507), (32,445), (24,493), (28038,461), (28039,421), (27950,484), (19,501), (1463,453), (28004,397), (7543,476), (27,469), (28333,91), (1468,437), (1263,498), (28338,459), (28347,107), (1260,490), (28346,18), (23165,58), (23190,35), (25768,512)] (by decide +kernel)
private theorem r28349 : OptReplay.Span certDb 28349 28350 :=
  OptReplay.advanceRup certDb 28349 [(23190,35), (1211,27), (1209,51), (24608,99), (26064,512)] (by decide +kernel)
private theorem r28350 : OptReplay.Span certDb 28350 28351 :=
  OptReplay.advanceRup certDb 28350 [(475,363), (478,307), (7339,110), (7312,54), (6252,512)] (by decide +kernel)
private theorem r28351 : OptReplay.Span certDb 28351 28352 :=
  OptReplay.advanceRup certDb 28351 [(28350,355), (7336,102), (6278,55), (6267,87), (7312,306), (7328,338), (483,512)] (by decide +kernel)
private theorem r28352 : OptReplay.Span certDb 28352 28353 :=
  OptReplay.advanceRup certDb 28352 [(1089,55), (1087,87), (1079,111), (7312,306), (7328,338), (7339,362), (3513,512)] (by decide +kernel)
private theorem r28353 : OptReplay.Span certDb 28353 28354 :=
  OptReplay.advanceRup certDb 28353 [(6621,27), (1095,51), (6616,11), (20412,107), (6617,67), (25833,402), (18151,483), (19967,459), (8900,512)] (by decide +kernel)
private theorem r28354 : OptReplay.Span certDb 28354 28355 :=
  OptReplay.advanceRup certDb 28354 [(27672,458), (7182,27), (23652,51), (19967,403), (8885,512)] (by decide +kernel)
private theorem r28355 : OptReplay.Span certDb 28355 28356 :=
  OptReplay.advanceRup certDb 28355 [(642,277), (636,325), (668,285), (557,357), (21496,365), (18805,269), (7466,512)] (by decide +kernel)
private theorem r28356 : OptReplay.Span certDb 28356 28357 :=
  OptReplay.advanceRup certDb 28356 [(3831,319), (4951,287), (26876,271), (18390,512)] (by decide +kernel)
private theorem r28357 : OptReplay.Span certDb 28357 28358 :=
  OptReplay.advanceRup certDb 28357 [(28345,363), (7339,110), (1051,47), (25742,7), (6243,87), (6253,39), (13942,298), (7328,338), (7296,290), (4849,512)] (by decide +kernel)
private theorem r28358 : OptReplay.Span certDb 28358 28359 :=
  OptReplay.advanceRup certDb 28358 [(6712,87), (6722,39), (7328,338), (7296,290), (3582,512)] (by decide +kernel)
private theorem r28359 : OptReplay.Span certDb 28359 28360 :=
  OptReplay.advanceRup certDb 28359 [(27738,15), (1079,119), (13954,512)] (by decide +kernel)
private theorem r28360 : OptReplay.Span certDb 28360 28361 :=
  OptReplay.advanceRup certDb 28360 [(6479,71), (6480,63), (13969,512)] (by decide +kernel)
private theorem r28361 : OptReplay.Span certDb 28361 28362 :=
  OptReplay.advanceRup certDb 28361 [(526,355), (690,259), (7452,512)] (by decide +kernel)
private theorem r28362 : OptReplay.Span certDb 28362 28363 :=
  OptReplay.advanceRup certDb 28362 [(1132,55), (6866,79), (13977,512)] (by decide +kernel)
private theorem r28363 : OptReplay.Span certDb 28363 28364 :=
  OptReplay.advanceRup certDb 28363 [(7296,38), (1169,47), (7071,7), (7070,15), (16556,512)] (by decide +kernel)
private theorem r28364 : OptReplay.Span certDb 28364 28365 :=
  OptReplay.advanceRup certDb 28364 [(6512,63), (6510,71), (13969,512)] (by decide +kernel)
private theorem r28365 : OptReplay.Span certDb 28365 28366 :=
  OptReplay.advanceRup certDb 28365 [(1200,55), (6879,79), (13977,512)] (by decide +kernel)
private theorem r28366 : OptReplay.Span certDb 28366 28367 :=
  OptReplay.advanceRup certDb 28366 [(24611,71), (6710,63), (13969,512)] (by decide +kernel)
private theorem r28367 : OptReplay.Span certDb 28367 28368 :=
  OptReplay.advanceRup certDb 28367 [(6591,27), (6595,51), (26064,512)] (by decide +kernel)
private theorem r28368 : OptReplay.Span certDb 28368 28369 :=
  OptReplay.advanceRup certDb 28368 [(24404,47), (6875,23), (7305,298), (7286,274), (3597,512)] (by decide +kernel)
private theorem r28369 : OptReplay.Span certDb 28369 28370 :=
  OptReplay.advanceRup certDb 28369 [(418,283), (3555,275), (3553,299), (7291,30), (7286,22), (7305,46), (7096,512)] (by decide +kernel)
private theorem r28370 : OptReplay.Span certDb 28370 28371 :=
  OptReplay.advanceRup certDb 28370 [(1131,71), (6875,23), (6873,47), (7319,322), (7286,274), (7305,298), (5230,315), (28368,362), (535,512)] (by decide +kernel)
private theorem r28371 : OptReplay.Span certDb 28371 28372 :=
  OptReplay.advanceRup certDb 28371 [(28369,355), (7336,102), (28370,39), (7296,290), (3615,283), (733,299), (7291,30), (7305,46), (6874,512)] (by decide +kernel)
private theorem r28372 : OptReplay.Span certDb 28372 28373 :=
  OptReplay.advanceRup certDb 28372 [(1056,47), (6308,39), (6311,23), (6310,31), (7305,298), (7296,290), (7286,274), (7291,282), (5321,512)] (by decide +kernel)
private theorem r28373 : OptReplay.Span certDb 28373 28374 :=
  OptReplay.advanceRup certDb 28373 [(423,299), (7278,14), (25297,290), (24258,355), (3575,323), (7336,102), (7319,70), (6891,512)] (by decide +kernel)
private theorem r28374 : OptReplay.Span certDb 28374 28375 :=
  OptReplay.advanceRup certDb 28374 [(6319,71), (6334,31), (7319,322), (7291,282), (5023,512)] (by decide +kernel)
private theorem r28375 : OptReplay.Span certDb 28375 28376 :=
  OptReplay.advanceRup certDb 28375 [(5035,275), (4648,355), (7286,22), (7336,102), (6282,512)] (by decide +kernel)
private theorem r28376 : OptReplay.Span certDb 28376 28377 :=
  OptReplay.advanceRup certDb 28376 [(412,355), (3498,275), (3497,291), (7336,102), (7286,22), (7296,38), (6875,512)] (by decide +kernel)
private theorem r28377 : OptReplay.Span certDb 28377 28378 :=
  OptReplay.advanceRup certDb 28377 [(1206,51), (7180,27), (26064,512)] (by decide +kernel)
private theorem r28378 : OptReplay.Span certDb 28378 28379 :=
  OptReplay.advanceRup certDb 28378 [(6862,63), (6859,71), (13969,512)] (by decide +kernel)
private theorem r28379 : OptReplay.Span certDb 28379 28380 :=
  OptReplay.advanceRup certDb 28379 [(417,299), (23631,259), (3522,291), (7450,512)] (by decide +kernel)
private theorem r28380 : OptReplay.Span certDb 28380 28381 :=
  OptReplay.advanceRup certDb 28380 [(119,497), (2850,433), (2844,441), (2837,449), (7522,368), (21379,304), (7500,312), (7502,320), (4155,512)] (by decide +kernel)
private theorem r28381 : OptReplay.Span certDb 28381 28382 :=
  OptReplay.advanceRup certDb 28381 [(738,257), (200,481), (278,465), (7518,352), (23872,409), (3682,377), (21388,512)] (by decide +kernel)
private theorem r28382 : OptReplay.Span certDb 28382 28383 :=
  OptReplay.advanceRup certDb 28382 [(25670,327), (739,263), (7458,512)] (by decide +kernel)
private theorem r28383 : OptReplay.Span certDb 28383 28384 :=
  OptReplay.advanceRup certDb 28383 [(413,347), (414,339), (476,275), (23631,259), (7451,512)] (by decide +kernel)
private theorem r28384 : OptReplay.Span certDb 28384 28385 :=
  OptReplay.advanceRup certDb 28384 [(699,319), (719,311), (7475,278), (739,271), (5101,335), (4792,351), (7469,512)] (by decide +kernel)
private theorem r28385 : OptReplay.Span certDb 28385 28386 :=
  OptReplay.advanceRup certDb 28385 [(4971,271), (4215,367), (18390,327), (13985,512)] (by decide +kernel)
private theorem r28386 : OptReplay.Span certDb 28386 28387 :=
  OptReplay.advanceRup certDb 28386 [(24,493), (28038,461), (26564,512)] (by decide +kernel)
private theorem r28387 : OptReplay.Span certDb 28387 28388 :=
  OptReplay.advanceRup certDb 28387 [(24256,443), (27828,491), (8888,512)] (by decide +kernel)
private theorem r28388 : OptReplay.Span certDb 28388 28389 :=
  OptReplay.advanceRup certDb 28388 [(1242,426), (27415,467), (28387,499), (27344,451), (1263,500), (21381,402), (22094,411), (27450,507), (22121,459), (1248,460), (21382,482), (18248,443), (1950,421), (24226,419), (1239,512)] (by decide +kernel)
private theorem r28389 : OptReplay.Span certDb 28389 28390 :=
  OptReplay.advanceRup certDb 28389 [(28388,475), (1254,476), (22105,493), (224,445), (7563,512)] (by decide +kernel)
private theorem r28390 : OptReplay.Span certDb 28390 28391 :=
  OptReplay.advanceRup certDb 28390 [(1924,389), (26533,461), (8876,482), (1248,458), (148,512)] (by decide +kernel)
private theorem r28391 : OptReplay.Span certDb 28391 28392 :=
  OptReplay.advanceRup certDb 28391 [(224,445), (1260,490), (22107,411), (28390,501), (1263,498), (26089,453), (27802,459), (99,483), (8900,512)] (by decide +kernel)
private theorem r28392 : OptReplay.Span certDb 28392 28393 :=
  OptReplay.advanceRup certDb 28392 [(27802,459), (24142,461), (1248,512)] (by decide +kernel)
private theorem r28393 : OptReplay.Span certDb 28393 28394 :=
  OptReplay.advanceRup certDb 28393 [(1254,474), (1260,490), (26564,460), (23666,421), (260,469), (27722,404), (26202,512)] (by decide +kernel)
private theorem r28394 : OptReplay.Span certDb 28394 28395 :=
  OptReplay.advanceRup certDb 28394 [(26202,468), (19571,512)] (by decide +kernel)
private theorem r28395 : OptReplay.Span certDb 28395 28396 :=
  OptReplay.advanceRup certDb 28395 [(1075,123), (28393,492), (25396,445), (28394,405), (1233,402), (7548,436), (28392,500), (1883,512)] (by decide +kernel)
private theorem r28396 : OptReplay.Span certDb 28396 28397 :=
  OptReplay.advanceRup certDb 28396 [(25396,445), (24503,501), (24511,404), (27802,459), (27298,461), (1248,512)] (by decide +kernel)
private theorem r28397 : OptReplay.Span certDb 28397 28398 :=
  OptReplay.advanceRup certDb 28397 [(1260,490), (24647,459), (99,483), (1248,460), (8900,452), (218,512)] (by decide +kernel)
private theorem r28398 : OptReplay.Span certDb 28398 28399 :=
  OptReplay.advanceRup certDb 28398 [(1958,445), (26324,403), (24241,426), (22399,507), (25963,512)] (by decide +kernel)
private theorem r28399 : OptReplay.Span certDb 28399 28400 :=
  OptReplay.advanceRup certDb 28399 [(7320,98), (1075,123), (1208,51), (28395,476), (28396,493), (1260,490), (28397,499), (1263,500), (24221,421), (27224,469), (23576,437), (22136,397), (1924,389), (26533,461), (28390,410), (1239,418), (7534,484), (1248,458), (25321,443), (28398,405), (25138,452), (25859,512)] (by decide +kernel)
private theorem r28400 : OptReplay.Span certDb 28400 28401 :=
  OptReplay.advanceRup certDb 28400 [(1242,426), (27415,467), (7563,444), (28397,499), (17183,459), (1263,500), (22582,512)] (by decide +kernel)
private theorem r28401 : OptReplay.Span certDb 28401 28402 :=
  OptReplay.advanceRup certDb 28401 [(1242,426), (28400,492), (22112,461), (1248,458), (17183,445), (27802,500), (24221,421), (86,405), (1239,418), (1233,402), (25445,490), (2392,512)] (by decide +kernel)
private theorem r28402 : OptReplay.Span certDb 28402 28403 :=
  OptReplay.advanceRup certDb 28402 [(1075,123), (1208,51), (28399,429), (1242,426), (27415,467), (28401,477), (1254,474), (28387,499), (27344,451), (1263,500), (21381,402), (18155,411), (27450,507), (21382,482), (24604,459), (1248,460), (18248,443), (24226,419), (1239,420), (25714,493), (24164,388), (7563,444), (24350,469), (23503,437), (18158,512)] (by decide +kernel)
private theorem r28403 : OptReplay.Span certDb 28403 28404 :=
  OptReplay.advanceRup certDb 28403 [(1242,426), (27415,467), (1260,490), (26564,460), (26563,459), (27828,499), (1263,500), (21,469), (1401,437), (21394,512)] (by decide +kernel)
private theorem r28404 : OptReplay.Span certDb 28404 28405 :=
  OptReplay.advanceRup certDb 28404 [(24358,445), (27560,460), (23079,512)] (by decide +kernel)
private theorem r28405 : OptReplay.Span certDb 28405 28406 :=
  OptReplay.advanceRup certDb 28405 [(28348,429), (1242,426), (24358,445), (28404,501), (1263,498), (27802,459), (21549,419), (1248,460), (1239,420), (21561,512)] (by decide +kernel)
private theorem r28406 : OptReplay.Span certDb 28406 28407 :=
  OptReplay.advanceRup certDb 28406 [(7320,98), (1075,123), (1208,51), (28402,508), (16942,507), (28348,429), (1242,426), (27415,467), (28405,493), (1260,490), (28403,475), (23233,459), (23230,419), (7571,498), (1248,460), (1239,420), (21561,512)] (by decide +kernel)
private theorem r28407 : OptReplay.Span certDb 28407 28408 :=
  OptReplay.advanceRup certDb 28407 [(7320,98), (27583,437), (33,445), (29,477), (35,389), (23614,397), (1254,474), (28386,429), (28403,492), (7532,420), (26090,468), (1419,501), (27803,512)] (by decide +kernel)
private theorem r28408 : OptReplay.Span certDb 28408 28409 :=
  OptReplay.advanceRup certDb 28408 [(1166,91), (1227,19), (6839,107), (7237,43), (7214,67), (7240,35), (1075,123), (6678,115), (28406,412), (1208,51), (28407,509), (28389,428), (25396,445), (2330,405), (2324,437), (28396,477), (1233,402), (1254,474), (28392,500), (1885,421), (23079,461), (1239,418), (27722,491), (1248,458), (26255,427), (2593,483), (2809,411), (2790,467), (19523,512)] (by decide +kernel)
private theorem r28409 : OptReplay.Span certDb 28409 28410 :=
  OptReplay.advanceRup certDb 28409 [(1227,19), (1166,91), (6839,107), (7237,43), (7214,67), (1208,51), (7240,35), (1075,123), (6678,115), (7320,98), (28406,412), (28407,509), (28389,428), (28408,493), (1260,490), (28391,477), (1254,474), (26564,460), (27828,499), (23666,421), (1263,500), (27722,404), (1949,512)] (by decide +kernel)
private theorem r28410 : OptReplay.Span certDb 28410 28411 :=
  OptReplay.advanceRup certDb 28410 [(26563,459), (27828,499), (1248,460), (1263,500), (21384,418), (21541,512)] (by decide +kernel)
private theorem r28411 : OptReplay.Span certDb 28411 28412 :=
  OptReplay.advanceRup certDb 28411 [(1260,490), (20127,483), (28410,475), (1254,476), (28391,413), (28397,499), (1236,410), (1263,500), (21384,418), (27224,469), (1924,389), (26533,461), (21537,443), (26505,445), (1248,458), (24241,426), (3060,512)] (by decide +kernel)
private theorem r28412 : OptReplay.Span certDb 28412 28413 :=
  OptReplay.advanceRup certDb 28412 [(28396,477), (1254,474), (25396,445), (1885,421), (1883,437), (86,405), (1239,418), (1233,402), (7548,412), (21538,483), (26198,410), (24402,512)] (by decide +kernel)
private theorem r28413 : OptReplay.Span certDb 28413 28414 :=
  OptReplay.advanceRup certDb 28413 [(28411,492), (25396,445), (28396,477), (28412,501), (7572,468), (27802,459), (260,461), (1248,512)] (by decide +kernel)
private theorem r28414 : OptReplay.Span certDb 28414 28415 :=
  OptReplay.advanceRup certDb 28414 [(28413,429), (1242,426), (28389,413), (27415,467), (1236,410), (18155,403), (1233,404), (21381,450), (27344,498), (27378,419), (28387,475), (1239,420), (1254,476), (25673,493), (28397,512)] (by decide +kernel)
private theorem r28415 : OptReplay.Span certDb 28415 28416 :=
  OptReplay.advanceRup certDb 28415 [(16942,507), (32,445), (24,493), (28038,461), (28342,412), (1529,405), (1248,458), (28110,512)] (by decide +kernel)
private theorem r28416 : OptReplay.Span certDb 28416 28417 :=
  OptReplay.advanceRup certDb 28416 [(253,455), (21776,398), (20194,486), (2526,512)] (by decide +kernel)
private theorem r28417 : OptReplay.Span certDb 28417 28418 :=
  OptReplay.advanceRup certDb 28417 [(1242,426), (27415,467), (1236,410), (26251,402), (21394,458), (3061,512)] (by decide +kernel)
private theorem r28418 : OptReplay.Span certDb 28418 28419 :=
  OptReplay.advanceRup certDb 28418 [(7534,508), (27950,429), (28417,436), (1441,493), (24320,477), (1260,490), (1254,474), (27828,512)] (by decide +kernel)
private theorem r28419 : OptReplay.Span certDb 28419 28420 :=
  OptReplay.advanceRup certDb 28419 [(1263,498), (184,437), (18268,445), (28417,428), (27802,459), (28039,509), (23666,461), (1248,512)] (by decide +kernel)
private theorem r28420 : OptReplay.Span certDb 28420 28421 :=
  OptReplay.advanceRup certDb 28420 [(28000,509), (325,445), (23666,461), (27802,459), (1248,512)] (by decide +kernel)
private theorem r28421 : OptReplay.Span certDb 28421 28422 :=
  OptReplay.advanceRup certDb 28421 [(1263,498), (1236,410), (28419,485), (28418,388), (28420,429), (28417,436), (1526,509), (3200,405), (18155,403), (1233,512)] (by decide +kernel)
private theorem r28422 : OptReplay.Span certDb 28422 28423 :=
  OptReplay.advanceRup certDb 28422 [(26329,429), (7572,476), (17797,461), (2773,437), (7562,512)] (by decide +kernel)
private theorem r28423 : OptReplay.Span certDb 28423 28424 :=
  OptReplay.advanceRup certDb 28423 [(28421,412), (26329,429), (1242,426), (27415,467), (28422,508), (27583,437), (33,445), (21394,458), (27802,512)] (by decide +kernel)
private theorem r28424 : OptReplay.Span certDb 28424 28425 :=
  OptReplay.advanceRup certDb 28424 [(26327,420), (28423,512)] (by decide +kernel)
private theorem r28425 : OptReplay.Span certDb 28425 28426 :=
  OptReplay.advanceRup certDb 28425 [(20274,493), (24221,477), (1260,490), (1254,474), (20127,483), (22097,410), (28410,429), (2365,427), (1242,512)] (by decide +kernel)
private theorem r28426 : OptReplay.Span certDb 28426 28427 :=
  OptReplay.advanceRup certDb 28426 [(27415,467), (2384,451), (2392,403), (21381,512)] (by decide +kernel)
private theorem r28427 : OptReplay.Span certDb 28427 28428 :=
  OptReplay.advanceRup certDb 28427 [(20,509), (24232,493), (26533,461), (28390,410), (1248,458), (22107,413), (22108,512)] (by decide +kernel)
private theorem r28428 : OptReplay.Span certDb 28428 28429 :=
  OptReplay.advanceRup certDb 28428 [(25186,499), (234,443), (7561,506), (16942,509), (21868,467), (22399,402), (1567,483), (19526,410), (24402,512)] (by decide +kernel)
private theorem r28429 : OptReplay.Span certDb 28429 28430 :=
  OptReplay.advanceRup certDb 28429 [(7564,462), (7549,446), (24482,512)] (by decide +kernel)
private theorem r28430 : OptReplay.Span certDb 28430 28431 :=
  OptReplay.advanceRup certDb 28430 [(1302,463), (17,415), (14102,512)] (by decide +kernel)
private theorem r28431 : OptReplay.Span certDb 28431 28432 :=
  OptReplay.advanceRup certDb 28431 [(132,407), (27730,447), (24312,439), (27623,479), (7501,316), (7549,414), (7517,348), (21930,512)] (by decide +kernel)
private theorem r28432 : OptReplay.Span certDb 28432 28433 :=
  OptReplay.advanceRup certDb 28432 [(404,285), (3371,333), (14102,512)] (by decide +kernel)
private theorem r28433 : OptReplay.Span certDb 28433 28434 :=
  OptReplay.advanceRup certDb 28433 [(341,437), (350,397), (325,445), (24221,501), (24511,404), (26329,413), (28338,492), (2329,512)] (by decide +kernel)
private theorem r28434 : OptReplay.Span certDb 28434 28435 :=
  OptReplay.advanceRup certDb 28434 [(20058,283), (417,299), (416,315), (17732,347), (475,371), (526,323), (525,331), (24264,307), (7482,290), (7464,266), (24119,275), (23461,512)] (by decide +kernel)
private theorem r28435 : OptReplay.Span certDb 28435 28436 :=
  OptReplay.advanceRup certDb 28435 [(7132,35), (27220,512)] (by decide +kernel)
private theorem r28436 : OptReplay.Span certDb 28436 28437 :=
  OptReplay.advanceRup certDb 28436 [(27624,311), (24881,343), (3794,335), (7496,512)] (by decide +kernel)
private theorem r28437 : OptReplay.Span certDb 28437 28438 :=
  OptReplay.advanceRup certDb 28437 [(743,271), (4790,295), (25388,263), (7457,512)] (by decide +kernel)
private theorem r28438 : OptReplay.Span certDb 28438 28439 :=
  OptReplay.advanceRup certDb 28438 [(7115,35), (1157,91), (6812,107), (7114,43), (6649,115), (7116,27), (28435,19), (1177,75), (7108,59), (6929,99), (18249,443), (1245,444), (18253,483), (1257,484), (20159,490), (18254,421), (18258,419), (1239,512)] (by decide +kernel)
private theorem r28439 : OptReplay.Span certDb 28439 28440 :=
  OptReplay.advanceRup certDb 28439 [(28435,19), (7116,27), (6649,115), (7114,43), (6812,107), (1157,91), (7115,35), (22115,3), (28438,51), (7287,58), (7167,75), (6432,123), (26236,469), (28424,500), (28425,421), (1239,418), (21538,483), (20159,490), (28426,427), (1242,428), (28410,475), (28427,477), (1254,512)] (by decide +kernel)
private theorem r28440 : OptReplay.Span certDb 28440 28441 :=
  OptReplay.advanceRup certDb 28440 [(28439,83), (7167,75), (7212,43), (7306,512)] (by decide +kernel)
private theorem r28441 : OptReplay.Span certDb 28441 28442 :=
  OptReplay.advanceRup certDb 28441 [(22634,474), (22673,403), (234,443), (1233,404), (1245,444), (25438,460), (94,469), (1411,509), (21330,512)] (by decide +kernel)
private theorem r28442 : OptReplay.Span certDb 28442 28443 :=
  OptReplay.advanceRup certDb 28442 [(21308,461), (1248,512)] (by decide +kernel)
private theorem r28443 : OptReplay.Span certDb 28443 28444 :=
  OptReplay.advanceRup certDb 28443 [(27415,427), (21868,507), (234,443), (2590,483), (18475,459), (1245,444), (7561,490), (28442,512)] (by decide +kernel)
private theorem r28444 : OptReplay.Span certDb 28444 28445 :=
  OptReplay.advanceRup certDb 28444 [(7297,114), (28441,501), (24972,389), (1251,466), (28443,475), (1254,476), (222,453), (25132,445), (24320,437), (7533,404), (1245,442), (25673,493), (24976,460), (1260,490), (23690,485), (2342,483), (1257,512)] (by decide +kernel)
private theorem r28445 : OptReplay.Span certDb 28445 28446 :=
  OptReplay.advanceRup certDb 28445 [(7297,114), (7287,26), (1192,75), (7306,42), (6357,123), (21564,3), (1166,91), (28441,501), (22347,420), (28444,468), (21338,509), (20281,461), (21321,437), (24976,443), (1248,458), (1245,444), (21323,467), (25132,477), (8892,426), (1254,474), (2797,512)] (by decide +kernel)
private theorem r28446 : OptReplay.Span certDb 28446 28447 :=
  OptReplay.advanceRup certDb 28446 [(1239,420), (21338,509), (20281,461), (21321,437), (24976,443), (1248,458), (1245,444), (21521,402), (23602,491), (23509,499), (1260,492), (8893,484), (2262,512)] (by decide +kernel)
private theorem r28447 : OptReplay.Span certDb 28447 28448 :=
  OptReplay.advanceRup certDb 28447 [(27415,427), (21380,394), (25132,477), (1254,474), (27333,493), (2358,491), (1260,512)] (by decide +kernel)
private theorem r28448 : OptReplay.Span certDb 28448 28449 :=
  OptReplay.advanceRup certDb 28448 [(20274,501), (19540,459), (24972,389), (1248,460), (25424,477), (139,453), (1254,474), (23334,437), (7533,404), (21720,484), (2271,512)] (by decide +kernel)
private theorem r28449 : OptReplay.Span certDb 28449 28450 :=
  OptReplay.advanceRup certDb 28449 [(28439,83), (20455,19), (28440,59), (7287,26), (1166,91), (1192,75), (6952,99), (7225,35), (6833,107), (21564,3), (7306,42), (7297,114), (6357,123), (28445,419), (1239,420), (28446,469), (1251,466), (21868,507), (27415,427), (27421,411), (21382,482), (27416,442), (28448,493), (1260,490), (24895,501), (27306,508), (99,499), (25190,475), (24972,389), (28039,429), (1254,476), (19786,485), (24320,437), (8893,512)] (by decide +kernel)
private theorem r28450 : OptReplay.Span certDb 28450 28451 :=
  OptReplay.advanceRup certDb 28450 [(21868,507), (1239,420), (27421,411), (28447,445), (21382,482), (1245,442), (23355,500), (18272,512)] (by decide +kernel)
private theorem r28451 : OptReplay.Span certDb 28451 28452 :=
  OptReplay.advanceRup certDb 28451 [(1251,466), (27415,427), (1242,428), (28450,418), (21537,443), (28443,475), (1245,444), (1254,476), (18275,483), (23544,461), (1257,484), (20408,512)] (by decide +kernel)
private theorem r28452 : OptReplay.Span certDb 28452 28453 :=
  OptReplay.advanceRup certDb 28452 [(27415,427), (2790,475), (2604,483), (1242,428), (1254,476), (1257,484), (23828,512)] (by decide +kernel)
private theorem r28453 : OptReplay.Span certDb 28453 28454 :=
  OptReplay.advanceRup certDb 28453 [(1166,91), (28449,50), (7252,43), (6952,99), (28439,83), (25387,19), (21536,3), (28409,59), (6846,107), (7256,35), (6681,115), (28451,468), (21537,443), (1245,444), (21521,402), (28452,467), (1257,484), (20159,490), (18255,459), (23230,506), (22389,512)] (by decide +kernel)
private theorem r28454 : OptReplay.Span certDb 28454 28455 :=
  OptReplay.advanceRup certDb 28454 [(28439,83), (28449,50), (25387,19), (1166,91), (21536,3), (28409,59), (6846,107), (7256,35), (7252,43), (6952,99), (6681,115), (28451,468), (21537,443), (1245,444), (21521,402), (28453,482), (102,499), (2350,491), (1263,500), (1260,492), (27224,477), (1873,389), (93,437), (21,509), (23650,460), (142,453), (23424,512)] (by decide +kernel)
private theorem r28455 : OptReplay.Span certDb 28455 28456 :=
  OptReplay.advanceRup certDb 28455 [(1239,420), (27328,501), (23693,461), (1263,498), (1248,458), (21325,512)] (by decide +kernel)
private theorem r28456 : OptReplay.Span certDb 28456 28457 :=
  OptReplay.advanceRup certDb 28456 [(1239,420), (325,429), (25132,477), (18254,485), (1242,426), (1254,474), (21337,509), (24642,453), (28455,493), (24350,461), (7568,512)] (by decide +kernel)
private theorem r28457 : OptReplay.Span certDb 28457 28458 :=
  OptReplay.advanceRup certDb 28457 [(1245,442), (25391,402), (20086,411), (23355,500), (2608,459), (24901,492), (25714,461), (1248,512)] (by decide +kernel)
private theorem r28458 : OptReplay.Span certDb 28458 28459 :=
  OptReplay.advanceRup certDb 28458 [(28449,50), (21536,3), (25387,19), (28439,83), (1166,91), (28409,59), (6846,107), (7256,35), (7252,43), (6952,99), (6681,115), (28451,468), (28454,419), (1239,420), (28456,445), (1245,442), (28457,483), (1257,484), (21384,498), (18269,427), (20426,512)] (by decide +kernel)
private theorem r28459 : OptReplay.Span certDb 28459 28460 :=
  OptReplay.advanceRup certDb 28459 [(28449,50), (21536,3), (25387,19), (28458,27), (25395,35), (1245,442), (21532,483), (20159,490), (21384,498), (26683,411), (25127,395), (25258,512)] (by decide +kernel)
private theorem r28460 : OptReplay.Span certDb 28460 28461 :=
  OptReplay.advanceRup certDb 28460 [(651,275), (5237,323), (13939,512)] (by decide +kernel)
private theorem r28461 : OptReplay.Span certDb 28461 28462 :=
  OptReplay.advanceRup certDb 28461 [(59,489), (358,393), (26029,457), (19060,449), (7566,512)] (by decide +kernel)
private theorem r28462 : OptReplay.Span certDb 28462 28463 :=
  OptReplay.advanceRup certDb 28462 [(693,289), (578,353), (538,329), (7489,304), (27449,512)] (by decide +kernel)
private theorem r28463 : OptReplay.Span certDb 28463 28464 :=
  OptReplay.advanceRup certDb 28463 [(26751,59), (7307,122), (6413,11), (1067,27), (25274,512)] (by decide +kernel)
private theorem r28464 : OptReplay.Span certDb 28464 28465 :=
  OptReplay.advanceRup certDb 28464 [(25335,508), (21,512)] (by decide +kernel)
private theorem r28465 : OptReplay.Span certDb 28465 28466 :=
  OptReplay.advanceRup certDb 28465 [(28404,412), (26090,512)] (by decide +kernel)
private theorem r28466 : OptReplay.Span certDb 28466 28467 :=
  OptReplay.advanceRup certDb 28466 [(26583,91), (23571,512)] (by decide +kernel)
private theorem r28467 : OptReplay.Span certDb 28467 28468 :=
  OptReplay.advanceRup certDb 28467 [(2837,425), (248,409), (243,441), (2842,385), (19326,512)] (by decide +kernel)
private theorem r28468 : OptReplay.Span certDb 28468 28469 :=
  OptReplay.advanceRup certDb 28468 [(658,337), (27489,377), (4920,297), (621,313), (28462,361), (7490,512)] (by decide +kernel)
private theorem r28469 : OptReplay.Span certDb 28469 28470 :=
  OptReplay.advanceRup certDb 28469 [(4887,347), (5162,331), (711,315), (4681,355), (723,307), (7516,472), (21379,432), (1674,481), (242,457), (2843,441), (7508,458), (7518,482), (2608,443), (7500,512)] (by decide +kernel)
private theorem r28470 : OptReplay.Span certDb 28470 28471 :=
  OptReplay.advanceRup certDb 28470 [(4850,339), (27423,371), (22781,512)] (by decide +kernel)
private theorem r28471 : OptReplay.Span certDb 28471 28472 :=
  OptReplay.advanceRup certDb 28471 [(7516,472), (7482,314), (1649,489), (532,363), (7520,512)] (by decide +kernel)
private theorem r28472 : OptReplay.Span certDb 28472 28473 :=
  OptReplay.advanceRup certDb 28472 [(27489,377), (693,289), (658,337), (578,353), (28468,345), (7511,368), (4158,265), (4157,305), (7460,392), (27428,329), (7489,296), (7462,280), (4091,361), (5245,313), (28469,291), (28471,346), (4850,339), (4380,363), (27423,371), (28470,354), (7520,488), (567,331), (25749,497), (163,457), (1654,465), (1664,417), (7508,458), (7510,466), (20028,512)] (by decide +kernel)
private theorem r28473 : OptReplay.Span certDb 28473 28474 :=
  OptReplay.advanceRup certDb 28473 [(61,481), (28461,425), (66,465), (1732,457), (1669,489), (1644,497), (7558,432), (7520,360), (7522,368), (538,329), (4077,337), (429,377), (25081,458), (7510,466), (19967,512)] (by decide +kernel)
private theorem r28474 : OptReplay.Span certDb 28474 28475 :=
  OptReplay.advanceRup certDb 28474 [(66,465), (24065,329), (4136,337), (491,361), (7510,466), (7520,488), (19967,459), (1657,457), (7508,512)] (by decide +kernel)
private theorem r28475 : OptReplay.Span certDb 28475 28476 :=
  OptReplay.advanceRup certDb 28475 [(7540,402), (4360,363), (4649,339), (418,379), (21516,346), (571,307), (3990,371), (573,259), (567,331), (21378,384), (66,465), (28473,393), (7460,264), (28474,369), (7522,496), (25749,489), (1640,417), (1635,433), (7520,360), (21379,304), (4471,337), (25758,467), (7510,512)] (by decide +kernel)
private theorem r28476 : OptReplay.Span certDb 28476 28477 :=
  OptReplay.advanceRup certDb 28476 [(28475,355), (28470,347), (7482,314), (532,363), (5152,331), (7504,512)] (by decide +kernel)
private theorem r28477 : OptReplay.Span certDb 28477 28478 :=
  OptReplay.advanceRup certDb 28477 [(61,481), (7522,496), (25749,489), (1628,449), (1635,433), (7566,456), (21379,304), (1697,473), (27488,353), (7516,344), (4916,297), (625,289), (621,313), (618,329), (626,281), (4932,273), (4898,337), (27523,512)] (by decide +kernel)
private theorem r28478 : OptReplay.Span certDb 28478 28479 :=
  OptReplay.advanceRup certDb 28478 [(28477,368), (24065,329), (496,345), (4136,337), (7516,472), (1700,449), (1708,401), (1697,457), (21387,466), (7508,458), (19967,512)] (by decide +kernel)
private theorem r28479 : OptReplay.Span certDb 28479 28480 :=
  OptReplay.advanceRup certDb 28479 [(7540,402), (28472,257), (28476,290), (4887,347), (5321,275), (5162,331), (711,315), (4681,355), (23668,379), (723,307), (7504,362), (3983,371), (25781,259), (21378,384), (61,481), (66,465), (28461,425), (28478,265), (7460,392), (1709,473), (1732,457), (1743,441), (1644,497), (7516,344), (7558,432), (7522,368), (621,313), (618,329), (431,377), (25081,458), (4095,353), (7500,442), (7518,482), (2608,512)] (by decide +kernel)
private theorem r28480 : OptReplay.Span certDb 28480 28481 :=
  OptReplay.advanceRup certDb 28480 [(27416,467), (7478,288), (26796,512)] (by decide +kernel)
private theorem r28481 : OptReplay.Span certDb 28481 28482 :=
  OptReplay.advanceRup certDb 28481 [(417,379), (7512,346), (22781,283), (25250,323), (4379,291), (7452,258), (7481,306), (4426,275), (26894,267), (7460,264), (28480,418), (2622,411), (2604,467), (7476,280), (7510,336), (5055,512)] (by decide +kernel)
private theorem r28482 : OptReplay.Span certDb 28482 28483 :=
  OptReplay.advanceRup certDb 28482 [(22389,507), (2622,411), (2604,467), (7510,336), (27445,280), (27446,512)] (by decide +kernel)
private theorem r28483 : OptReplay.Span certDb 28483 28484 :=
  OptReplay.advanceRup certDb 28483 [(417,379), (532,315), (528,331), (28481,370), (477,267), (3965,347), (3981,307), (3983,291), (3984,259), (7460,264), (21379,304), (25752,257), (28482,419), (27416,467), (7478,288), (7510,336), (5062,512)] (by decide +kernel)
private theorem r28484 : OptReplay.Span certDb 28484 28485 :=
  OptReplay.advanceRup certDb 28484 [(1729,393), (23528,449), (1710,465), (1728,433), (68,409), (58,489), (27344,451), (532,315), (528,331), (19348,384), (1631,401), (1630,417), (28483,338), (4369,347), (4392,275), (650,307), (22783,282), (3970,371), (4387,323), (21379,304), (5037,267), (7460,264), (25752,257), (28478,474), (18296,426), (27415,467), (21387,336), (657,273), (27446,281), (4136,369), (4471,361), (27441,410), (16772,490), (2393,512)] (by decide +kernel)
private theorem r28485 : OptReplay.Span certDb 28485 28486 :=
  OptReplay.advanceRup certDb 28485 [(67,425), (58,489), (24071,385), (7538,400), (21378,256), (24211,433), (25752,305), (21379,512)] (by decide +kernel)
private theorem r28486 : OptReplay.Span certDb 28486 28487 :=
  OptReplay.advanceRup certDb 28486 [(27344,498), (26743,512)] (by decide +kernel)
private theorem r28487 : OptReplay.Span certDb 28487 28488 :=
  OptReplay.advanceRup certDb 28487 [(7460,264), (28486,451), (5246,257), (5170,329), (4156,369), (21378,384), (7522,498), (25628,459), (26495,474), (2025,411), (7508,456), (1730,433), (1697,473), (21379,304), (14098,280), (715,512)] (by decide +kernel)
private theorem r28488 : OptReplay.Span certDb 28488 28489 :=
  OptReplay.advanceRup certDb 28488 [(19060,385), (22414,433), (21378,256), (21379,304), (25752,512)] (by decide +kernel)
private theorem r28489 : OptReplay.Span certDb 28489 28490 :=
  OptReplay.advanceRup certDb 28489 [(28486,451), (7460,264), (28485,441), (7500,312), (28488,449), (7502,320), (4156,369), (28487,403), (7522,498), (21383,410), (21381,466), (2001,512)] (by decide +kernel)
private theorem r28490 : OptReplay.Span certDb 28490 28491 :=
  OptReplay.advanceRup certDb 28490 [(647,331), (5025,283), (4844,347), (7464,512)] (by decide +kernel)
private theorem r28491 : OptReplay.Span certDb 28491 28492 :=
  OptReplay.advanceRup certDb 28491 [(25231,489), (27318,497), (24071,385), (1729,457), (21378,256), (7566,480), (25752,305), (1686,433), (21379,512)] (by decide +kernel)
private theorem r28492 : OptReplay.Span certDb 28492 28493 :=
  OptReplay.advanceRup certDb 28492 [(24653,273), (25752,305), (754,281), (5246,313), (7471,512)] (by decide +kernel)
private theorem r28493 : OptReplay.Span certDb 28493 28494 :=
  OptReplay.advanceRup certDb 28493 [(25231,489), (61,481), (1732,457), (7566,512)] (by decide +kernel)
private theorem r28494 : OptReplay.Span certDb 28494 28495 :=
  OptReplay.advanceRup certDb 28494 [(25231,489), (28493,385), (21378,256), (28492,265), (27315,305), (21379,432), (24844,465), (19407,481), (25784,400), (7566,456), (3089,512)] (by decide +kernel)
private theorem r28495 : OptReplay.Span certDb 28495 28496 :=
  OptReplay.advanceRup certDb 28495 [(24844,465), (7527,400), (123,497), (22865,489), (1703,473), (7520,490), (7516,474), (26563,459), (22389,507), (14124,482), (14127,466), (2334,512)] (by decide +kernel)
private theorem r28496 : OptReplay.Span certDb 28496 28497 :=
  OptReplay.advanceRup certDb 28496 [(652,259), (650,307), (28494,393), (423,379), (647,331), (27489,377), (693,289), (658,337), (578,353), (28468,345), (28492,265), (7511,368), (7460,266), (27315,305), (733,291), (5037,283), (4037,371), (4851,347), (27428,329), (21379,432), (22783,354), (7489,296), (4349,363), (4091,361), (28495,384), (24397,409), (1635,497), (25081,458), (1730,457), (1747,417), (14096,474), (7478,418), (21390,482), (2593,512)] (by decide +kernel)
private theorem r28497 : OptReplay.Span certDb 28497 28498 :=
  OptReplay.advanceRup certDb 28497 [(25628,499), (25645,402), (7522,368), (19967,467), (2608,443), (21387,336), (23258,410), (2622,419), (27944,506), (26825,512)] (by decide +kernel)
private theorem r28498 : OptReplay.Span certDb 28498 28499 :=
  OptReplay.advanceRup certDb 28498 [(28497,459), (7508,328), (538,361), (22091,313), (618,345), (24170,466), (27415,427), (21380,418), (2604,403), (2590,475), (7470,272), (26484,512)] (by decide +kernel)
private theorem r28499 : OptReplay.Span certDb 28499 28500 :=
  OptReplay.advanceRup certDb 28499 [(19967,403), (19984,499), (7470,272), (7522,368), (4107,512)] (by decide +kernel)
private theorem r28500 : OptReplay.Span certDb 28500 28501 :=
  OptReplay.advanceRup certDb 28500 [(650,307), (647,331), (733,291), (5037,283), (4037,371), (5038,275), (28498,483), (21390,352), (574,329), (7508,458), (28499,467), (21381,402), (21387,336), (4100,369), (4706,281), (7522,498), (7476,410), (2016,475), (26496,512)] (by decide +kernel)
private theorem r28501 : OptReplay.Span certDb 28501 28502 :=
  OptReplay.advanceRup certDb 28501 [(21381,402), (61,481), (21379,432), (1730,457), (7566,488), (1748,401), (1635,497), (23257,369), (21387,336), (7522,498), (5055,281), (2016,475), (26496,411), (23325,512)] (by decide +kernel)
private theorem r28502 : OptReplay.Span certDb 28502 28503 :=
  OptReplay.advanceRup certDb 28502 [(652,259), (650,307), (28494,393), (28496,257), (21378,384), (24397,409), (21379,432), (1635,497), (1738,441), (1730,457), (1747,417), (1748,401), (28500,267), (7460,264), (28490,315), (21381,402), (28501,274), (5035,291), (21390,352), (4108,369), (4725,297), (7522,498), (21386,426), (2045,512)] (by decide +kernel)
private theorem r28503 : OptReplay.Span certDb 28503 28504 :=
  OptReplay.advanceRup certDb 28503 [(652,259), (650,307), (28494,393), (28496,257), (21378,384), (24397,409), (21379,432), (1635,497), (1738,441), (1730,457), (1747,417), (1748,401), (28500,267), (7460,264), (28490,315), (28502,466), (27415,427), (19967,403), (19984,499), (21380,418), (19933,443), (7522,368), (7500,312), (4156,512)] (by decide +kernel)
private theorem r28504 : OptReplay.Span certDb 28504 28505 :=
  OptReplay.advanceRup certDb 28504 [(480,347), (4036,291), (7482,512)] (by decide +kernel)
private theorem r28505 : OptReplay.Span certDb 28505 28506 :=
  OptReplay.advanceRup certDb 28505 [(574,353), (24065,369), (5177,289), (7479,512)] (by decide +kernel)
private theorem r28506 : OptReplay.Span certDb 28506 28507 :=
  OptReplay.advanceRup certDb 28506 [(652,259), (28496,257), (21378,384), (24397,409), (650,307), (28494,393), (647,331), (21379,432), (1635,497), (1738,441), (1730,457), (1747,417), (1748,401), (28500,267), (28490,315), (7460,264), (28504,371), (28505,329), (7508,458), (28503,482), (25628,499), (25645,402), (7522,368), (2608,443), (4156,313), (7500,512)] (by decide +kernel)
private theorem r28507 : OptReplay.Span certDb 28507 28508 :=
  OptReplay.advanceRup certDb 28507 [(26730,491), (23491,499), (26809,475), (7540,402), (28479,283), (332,411), (7476,512)] (by decide +kernel)
private theorem r28508 : OptReplay.Span certDb 28508 28509 :=
  OptReplay.advanceRup certDb 28508 [(19967,467), (21387,274), (4392,363), (5035,291), (7520,490), (25756,512)] (by decide +kernel)
private theorem r28509 : OptReplay.Span certDb 28509 28510 :=
  OptReplay.advanceRup certDb 28509 [(652,259), (650,307), (28494,393), (7460,264), (28490,315), (28496,257), (21378,384), (24397,409), (497,337), (4084,361), (4166,281), (499,289), (4155,313), (502,273), (4164,297), (28507,443), (7500,440), (58,489), (1738,433), (1740,417), (1742,401), (28508,403), (14103,282), (7470,274), (5036,512)] (by decide +kernel)
private theorem r28510 : OptReplay.Span certDb 28510 28511 :=
  OptReplay.advanceRup certDb 28510 [(28506,304), (28509,369), (28490,315), (28504,371), (652,259), (650,307), (28494,393), (7460,264), (28496,257), (21378,384), (24397,409), (22399,507), (21381,466), (25645,483), (25713,475), (21382,410), (27415,427), (19984,499), (27421,418), (7522,496), (28477,346), (2927,443), (1635,433), (1640,417), (4850,283), (4849,291), (27383,337), (21386,296), (25755,376), (5250,273), (443,313), (14103,512)] (by decide +kernel)
private theorem r28511 : OptReplay.Span certDb 28511 28512 :=
  OptReplay.advanceRup certDb 28511 [(19967,467), (652,259), (650,307), (28494,393), (7460,264), (28490,315), (28496,257), (21378,384), (24397,409), (545,361), (4725,353), (5312,281), (659,337), (25701,313), (28507,443), (21387,274), (7500,440), (4392,363), (5036,283), (58,489), (7520,490), (7476,410), (2382,512)] (by decide +kernel)
private theorem r28512 : OptReplay.Span certDb 28512 28513 :=
  OptReplay.advanceRup certDb 28512 [(652,259), (21378,384), (61,481), (27379,401), (19967,467), (28490,315), (28504,371), (24397,409), (650,307), (28494,393), (21387,274), (5036,283), (5035,291), (21386,426), (3061,411), (2045,499), (7476,280), (7522,496), (23274,361), (5252,289), (25749,489), (28508,512)] (by decide +kernel)
private theorem r28513 : OptReplay.Span certDb 28513 28514 :=
  OptReplay.advanceRup certDb 28513 [(647,331), (7464,346), (7476,410), (4369,363), (2382,491), (7520,512)] (by decide +kernel)
private theorem r28514 : OptReplay.Span certDb 28514 28515 :=
  OptReplay.advanceRup certDb 28514 [(28510,402), (28506,304), (28509,369), (652,259), (650,307), (28494,393), (7460,264), (28490,315), (28496,257), (21378,384), (24397,409), (61,481), (27379,401), (28511,297), (28512,336), (4704,353), (5049,313), (5064,281), (4474,361), (5051,289), (4898,345), (28507,443), (7500,440), (58,489), (7566,456), (1697,473), (28513,282), (4649,355), (4850,347), (7518,482), (7516,474), (16799,418), (2593,512)] (by decide +kernel)
private theorem r28515 : OptReplay.Span certDb 28515 28516 :=
  OptReplay.advanceRup certDb 28515 [(28506,304), (652,259), (28496,257), (21378,384), (24397,409), (28490,315), (28504,371), (28509,369), (28510,402), (28514,416), (1706,473), (1640,497), (1740,441), (7522,498), (23491,443), (2016,475), (2047,411), (7500,312), (621,345), (715,281), (7516,346), (7476,282), (4850,512)] (by decide +kernel)
private theorem r28516 : OptReplay.Span certDb 28516 28517 :=
  OptReplay.advanceRup certDb 28516 [(1665,489), (1706,473), (1640,497), (7520,360), (7516,344), (7522,368), (4072,512)] (by decide +kernel)
private theorem r28517 : OptReplay.Span certDb 28517 28518 :=
  OptReplay.advanceRup certDb 28517 [(19967,467), (24397,409), (61,481), (7476,410), (2382,491), (3061,427), (2047,499), (21380,418), (2809,475), (2622,483), (28516,417), (27379,401), (21387,336), (4704,353), (4469,361), (26887,329), (16827,456), (7520,488), (1657,512)] (by decide +kernel)
private theorem r28518 : OptReplay.Span certDb 28518 28519 :=
  OptReplay.advanceRup certDb 28518 [(19967,467), (28517,280), (5052,337), (4917,345), (4488,361), (21387,400), (1668,489), (1708,473), (7520,490), (7516,474), (26563,512)] (by decide +kernel)
private theorem r28519 : OptReplay.Span certDb 28519 28520 :=
  OptReplay.advanceRup certDb 28519 [(24397,409), (1730,433), (1697,473), (22415,345), (7516,512)] (by decide +kernel)
private theorem r28520 : OptReplay.Span certDb 28520 28521 :=
  OptReplay.advanceRup certDb 28520 [(28506,304), (652,259), (28496,257), (21378,384), (61,481), (650,307), (647,331), (28515,266), (733,291), (5037,283), (4037,371), (4851,347), (5038,275), (7481,354), (4349,363), (28518,403), (22399,507), (21381,466), (25645,483), (25713,475), (19984,499), (21384,418), (2927,443), (28519,457), (7566,488), (25749,497), (1668,401), (7522,368), (7470,272), (502,265), (22416,512)] (by decide +kernel)
private theorem r28521 : OptReplay.Span certDb 28521 28522 :=
  OptReplay.advanceRup certDb 28521 [(24397,409), (1657,457), (1668,401), (7508,328), (7470,272), (618,345), (26484,512)] (by decide +kernel)
private theorem r28522 : OptReplay.Span certDb 28522 28523 :=
  OptReplay.advanceRup certDb 28522 [(61,481), (7541,410), (28521,489), (7566,456), (1697,473), (28519,442), (7516,344), (2616,483), (618,329), (4693,353), (14124,512)] (by decide +kernel)
private theorem r28523 : OptReplay.Span certDb 28523 28524 :=
  OptReplay.advanceRup certDb 28523 [(4720,313), (4724,273), (14103,512)] (by decide +kernel)
private theorem r28524 : OptReplay.Span certDb 28524 28525 :=
  OptReplay.advanceRup certDb 28524 [(24055,297), (538,361), (22091,313), (27490,377), (7490,512)] (by decide +kernel)
private theorem r28525 : OptReplay.Span certDb 28525 28526 :=
  OptReplay.advanceRup certDb 28525 [(7508,456), (1730,433), (1657,489), (24397,409), (21381,466), (27415,427), (21380,418), (28522,474), (2590,483), (234,443), (14124,352), (28523,512)] (by decide +kernel)
private theorem r28526 : OptReplay.Span certDb 28526 28527 :=
  OptReplay.advanceRup certDb 28526 [(22389,507), (21382,410), (7567,490), (14124,352), (2367,475), (4693,345), (7516,512)] (by decide +kernel)
private theorem r28527 : OptReplay.Span certDb 28527 28528 :=
  OptReplay.advanceRup certDb 28527 [(4720,313), (4693,345), (4723,297), (19541,361), (7516,474), (7490,376), (7520,490), (2367,411), (25626,281), (7476,512)] (by decide +kernel)
private theorem r28528 : OptReplay.Span certDb 28528 28529 :=
  OptReplay.advanceRup certDb 28528 [(5052,337), (4488,361), (7520,490), (2340,467), (100,499), (21387,400), (1643,497), (7522,368), (14127,376), (3629,512)] (by decide +kernel)
private theorem r28529 : OptReplay.Span certDb 28529 28530 :=
  OptReplay.advanceRup certDb 28529 [(4490,313), (4474,337), (4499,289), (27523,512)] (by decide +kernel)
private theorem r28530 : OptReplay.Span certDb 28530 28531 :=
  OptReplay.advanceRup certDb 28530 [(542,273), (4084,369), (4486,297), (28529,265), (25759,512)] (by decide +kernel)
private theorem r28531 : OptReplay.Span certDb 28531 28532 :=
  OptReplay.advanceRup certDb 28531 [(652,259), (28496,257), (21378,384), (28520,459), (647,331), (28506,304), (28524,329), (7508,456), (1697,473), (1657,489), (22389,507), (24397,409), (650,307), (733,291), (5037,283), (4037,371), (4851,347), (5038,275), (7481,354), (4349,363), (28525,402), (28526,482), (28527,353), (28528,281), (7476,410), (7449,376), (28530,361), (2352,491), (7520,512)] (by decide +kernel)
private theorem r28532 : OptReplay.Span certDb 28532 28533 :=
  OptReplay.advanceRup certDb 28532 [(28524,329), (4489,281), (26478,376), (4442,353), (28530,512)] (by decide +kernel)
private theorem r28533 : OptReplay.Span certDb 28533 28534 :=
  OptReplay.advanceRup certDb 28533 [(5250,273), (25701,313), (14103,512)] (by decide +kernel)
private theorem r28534 : OptReplay.Span certDb 28534 28535 :=
  OptReplay.advanceRup certDb 28534 [(7460,264), (28532,361), (7520,490), (28524,329), (24397,409), (14124,482), (25785,443), (2352,403), (99,499), (2348,427), (28533,297), (21386,416), (1640,497), (1740,441), (7522,368), (7500,312), (4155,512)] (by decide +kernel)
private theorem r28535 : OptReplay.Span certDb 28535 28536 :=
  OptReplay.advanceRup certDb 28535 [(4723,297), (24397,409), (21381,466), (28523,442), (27415,427), (26683,499), (21386,416), (7522,496), (1640,512)] (by decide +kernel)
private theorem r28536 : OptReplay.Span certDb 28536 28537 :=
  OptReplay.advanceRup certDb 28536 [(7460,264), (28532,361), (7520,490), (28534,352), (4720,313), (19864,337), (4723,297), (4108,369), (25755,376), (3683,289), (28535,402), (100,499), (25756,416), (7522,496), (1640,512)] (by decide +kernel)
private theorem r28537 : OptReplay.Span certDb 28537 28538 :=
  OptReplay.advanceRup certDb 28537 [(28496,257), (28506,304), (652,259), (650,307), (28494,393), (28531,267), (7460,264), (28532,361), (28490,315), (28504,371), (21378,384), (28520,459), (647,331), (28524,329), (7508,456), (1730,433), (1657,489), (22389,507), (24397,409), (7504,354), (7463,274), (4650,291), (4649,283), (7520,490), (28536,411), (7541,474), (7476,280), (21382,482), (2336,419), (27828,499), (4166,369), (5252,289), (7478,416), (7522,496), (1640,512)] (by decide +kernel)
private theorem r28538 : OptReplay.Span certDb 28538 28539 :=
  OptReplay.advanceRup certDb 28538 [(7460,264), (22389,507), (7541,474), (14098,280), (21382,482), (2336,419), (27828,499), (4166,369), (5252,289), (14107,512)] (by decide +kernel)
private theorem r28539 : OptReplay.Span certDb 28539 28540 :=
  OptReplay.advanceRup certDb 28539 [(4720,313), (27488,474), (4724,273), (2367,403), (26607,443), (7470,400), (7500,440), (1742,512)] (by decide +kernel)
private theorem r28540 : OptReplay.Span certDb 28540 28541 :=
  OptReplay.advanceRup certDb 28540 [(7460,264), (1697,473), (1730,433), (61,481), (28538,410), (28539,353), (7518,482), (99,499), (2337,475), (28477,368), (7516,344), (496,512)] (by decide +kernel)
private theorem r28541 : OptReplay.Span certDb 28541 28542 :=
  OptReplay.advanceRup certDb 28541 [(26495,499), (28479,512)] (by decide +kernel)
private theorem r28542 : OptReplay.Span certDb 28542 28543 :=
  OptReplay.advanceRup certDb 28542 [(1730,433), (61,481), (28461,425), (2591,467), (1998,499), (21381,402), (332,443), (28489,496), (28484,441), (19137,512)] (by decide +kernel)
private theorem r28543 : OptReplay.Span certDb 28543 28544 :=
  OptReplay.advanceRup certDb 28543 [(16772,400), (7522,496), (1643,512)] (by decide +kernel)
private theorem r28544 : OptReplay.Span certDb 28544 28545 :=
  OptReplay.advanceRup certDb 28544 [(647,331), (652,259), (650,307), (28494,393), (28496,257), (21378,384), (28506,304), (28520,459), (28524,329), (7508,456), (1657,489), (1697,473), (28531,267), (28490,315), (7460,264), (28504,371), (28532,361), (28537,362), (4369,347), (4349,355), (4392,275), (7464,282), (28540,491), (7567,482), (28541,474), (28542,411), (14098,280), (715,313), (5052,337), (726,273), (4166,369), (28543,498), (103,467), (24256,443), (21387,400), (7500,440), (1742,512)] (by decide +kernel)
private theorem r28545 : OptReplay.Span certDb 28545 28546 :=
  OptReplay.advanceRup certDb 28545 [(417,379), (532,315), (7512,370), (7482,290), (3983,512)] (by decide +kernel)
private theorem r28546 : OptReplay.Span certDb 28546 28547 :=
  OptReplay.advanceRup certDb 28546 [(28545,346), (3965,371), (4379,291), (7481,512)] (by decide +kernel)
private theorem r28547 : OptReplay.Span certDb 28547 28548 :=
  OptReplay.advanceRup certDb 28547 [(26495,474), (1998,512)] (by decide +kernel)
private theorem r28548 : OptReplay.Span certDb 28548 28549 :=
  OptReplay.advanceRup certDb 28548 [(736,289), (4725,353), (3633,369), (7479,512)] (by decide +kernel)
private theorem r28549 : OptReplay.Span certDb 28549 28550 :=
  OptReplay.advanceRup certDb 28549 [(28492,257), (28505,329), (27420,337), (28548,297), (7489,512)] (by decide +kernel)
private theorem r28550 : OptReplay.Span certDb 28550 28551 :=
  OptReplay.advanceRup certDb 28550 [(22389,507), (27415,427), (21380,418), (2604,403), (26425,512)] (by decide +kernel)
private theorem r28551 : OptReplay.Span certDb 28551 28552 :=
  OptReplay.advanceRup certDb 28551 [(19967,403), (19984,499), (7540,512)] (by decide +kernel)
private theorem r28552 : OptReplay.Span certDb 28552 28553 :=
  OptReplay.advanceRup certDb 28552 [(28551,459), (7567,482), (28550,512)] (by decide +kernel)
private theorem r28553 : OptReplay.Span certDb 28553 28554 :=
  OptReplay.advanceRup certDb 28553 [(7342,374), (7296,38), (1131,103), (13985,366), (447,359), (3752,311), (16597,512)] (by decide +kernel)
private theorem r28554 : OptReplay.Span certDb 28554 28555 :=
  OptReplay.advanceRup certDb 28554 [(652,339), (17704,347), (7512,512)] (by decide +kernel)
private theorem r28555 : OptReplay.Span certDb 28555 28556 :=
  OptReplay.advanceRup certDb 28555 [(427,379), (751,283), (28554,370), (23660,512)] (by decide +kernel)
private theorem r28556 : OptReplay.Span certDb 28556 28557 :=
  OptReplay.advanceRup certDb 28556 [(1076,123), (1183,83), (7329,114), (6680,51), (6601,107), (6685,19), (22634,501), (19685,99), (1254,476), (8903,468), (1220,35), (7298,66), (20281,461), (7287,26), (7173,75), (1248,458), (21323,467), (26047,402), (23602,491), (21326,427), (1260,492), (8892,436), (17845,445), (1245,442), (2608,483), (1257,484), (184,421), (23506,397), (2535,389), (24325,512)] (by decide +kernel)
private theorem r28557 : OptReplay.Span certDb 28557 28558 :=
  OptReplay.advanceRup certDb 28557 [(2535,389), (2253,445), (23506,397), (24325,420), (24593,436), (184,512)] (by decide +kernel)
private theorem r28558 : OptReplay.Span certDb 28558 28559 :=
  OptReplay.advanceRup certDb 28558 [(261,453), (27266,413), (7568,492), (19571,512)] (by decide +kernel)
private theorem r28559 : OptReplay.Span certDb 28559 28560 :=
  OptReplay.advanceRup certDb 28559 [(332,443), (2622,419), (7553,512)] (by decide +kernel)
private theorem r28560 : OptReplay.Span certDb 28560 28561 :=
  OptReplay.advanceRup certDb 28560 [(2773,421), (27576,397), (2920,389), (24325,512)] (by decide +kernel)
private theorem r28561 : OptReplay.Span certDb 28561 28562 :=
  OptReplay.advanceRup certDb 28561 [(547,327), (3778,279), (3772,343), (7458,512)] (by decide +kernel)
private theorem r28562 : OptReplay.Span certDb 28562 28563 :=
  OptReplay.advanceRup certDb 28562 [(7459,382), (13946,126), (1052,31), (6265,55), (24111,23), (1053,95), (26616,111), (7286,278), (13950,270), (26223,319), (5212,327), (13973,512)] (by decide +kernel)
private theorem r28563 : OptReplay.Span certDb 28563 28564 :=
  OptReplay.advanceRup certDb 28563 [(7238,59), (7063,91), (28556,512)] (by decide +kernel)
private theorem r28564 : OptReplay.Span certDb 28564 28565 :=
  OptReplay.advanceRup certDb 28564 [(7315,58), (13961,50), (1206,512)] (by decide +kernel)
private theorem r28565 : OptReplay.Span certDb 28565 28566 :=
  OptReplay.advanceRup certDb 28565 [(1199,67), (7193,75), (6850,107), (7320,512)] (by decide +kernel)
private theorem r28566 : OptReplay.Span certDb 28566 28567 :=
  OptReplay.advanceRup certDb 28566 [(3305,383), (28237,512)] (by decide +kernel)
private theorem r28567 : OptReplay.Span certDb 28567 28568 :=
  OptReplay.advanceRup certDb 28567 [(633,311), (584,351), (28566,295), (23500,383), (18295,303), (23641,271), (7457,512)] (by decide +kernel)
private theorem r28568 : OptReplay.Span certDb 28568 28569 :=
  OptReplay.advanceRup certDb 28568 [(20341,415), (7477,284), (4325,512)] (by decide +kernel)
private theorem r28569 : OptReplay.Span certDb 28569 28570 :=
  OptReplay.advanceRup certDb 28569 [(73,503), (136,407), (20309,455), (14105,446), (2241,391), (2236,439), (2237,423), (7536,470), (7556,486), (25721,512)] (by decide +kernel)
private theorem r28570 : OptReplay.Span certDb 28570 28571 :=
  OptReplay.advanceRup certDb 28570 [(20309,276), (747,285), (7477,414), (2229,439), (20339,365), (7499,308), (26313,512)] (by decide +kernel)
private theorem r28571 : OptReplay.Span certDb 28571 28572 :=
  OptReplay.advanceRup certDb 28571 [(7477,414), (23615,301), (21935,431), (7493,512)] (by decide +kernel)
private theorem r28572 : OptReplay.Span certDb 28572 28573 :=
  OptReplay.advanceRup certDb 28572 [(521,317), (4295,349), (4339,277), (7517,478), (14105,446), (210,512)] (by decide +kernel)
private theorem r28573 : OptReplay.Span certDb 28573 28574 :=
  OptReplay.advanceRup certDb 28573 [(66,385), (62,473), (21378,256), (7516,344), (28468,512)] (by decide +kernel)
private theorem r28574 : OptReplay.Span certDb 28574 28575 :=
  OptReplay.advanceRup certDb 28574 [(28468,257), (622,289), (621,313), (657,273), (24306,297), (438,377), (23531,353), (7447,264), (25378,512)] (by decide +kernel)
private theorem r28575 : OptReplay.Span certDb 28575 28576 :=
  OptReplay.advanceRup certDb 28575 [(621,313), (28468,257), (7500,440), (21378,384), (28574,337), (7510,464), (2434,489), (2963,433), (7520,360), (21379,304), (4460,265), (26478,376), (25759,512)] (by decide +kernel)
private theorem r28576 : OptReplay.Span certDb 28576 28577 :=
  OptReplay.advanceRup certDb 28576 [(7453,390), (21846,415), (7477,284), (4607,277), (4608,269), (4574,349), (4603,317), (18445,300), (22493,293), (28569,399), (21434,423), (14092,512)] (by decide +kernel)
private theorem r28577 : OptReplay.Span certDb 28577 28578 :=
  OptReplay.advanceRup certDb 28577 [(7505,324), (21863,447), (2251,407), (25655,487), (2223,463), (20372,512)] (by decide +kernel)
private theorem r28578 : OptReplay.Span certDb 28578 28579 :=
  OptReplay.advanceRup certDb 28578 [(686,277), (28568,365), (7477,414), (7474,308), (20340,463), (5109,333), (3943,373), (14126,486), (7466,268), (25718,471), (20319,512)] (by decide +kernel)
private theorem r28579 : OptReplay.Span certDb 28579 28580 :=
  OptReplay.advanceRup certDb 28579 [(62,505), (7520,488), (2395,481), (2421,393), (2419,425), (14123,456), (23592,417), (2430,385), (7526,512)] (by decide +kernel)
private theorem r28580 : OptReplay.Span certDb 28580 28581 :=
  OptReplay.advanceRup certDb 28580 [(489,369), (433,377), (7511,512)] (by decide +kernel)
private theorem r28581 : OptReplay.Span certDb 28581 28582 :=
  OptReplay.advanceRup certDb 28581 [(277,401), (1676,505), (2644,409), (22420,433), (7546,512)] (by decide +kernel)
private theorem r28582 : OptReplay.Span certDb 28582 28583 :=
  OptReplay.advanceRup certDb 28582 [(7505,324), (28576,357), (7453,390), (7454,300), (14092,422), (28577,512)] (by decide +kernel)
private theorem r28583 : OptReplay.Span certDb 28583 28584 :=
  OptReplay.advanceRup certDb 28583 [(7505,324), (520,277), (26076,317), (4324,269), (4320,309), (28582,292), (7499,438), (4321,301), (20306,431), (7493,512)] (by decide +kernel)
private theorem r28584 : OptReplay.Span certDb 28584 28585 :=
  OptReplay.advanceRup certDb 28584 [(7453,390), (7505,324), (520,277), (28571,284), (26076,317), (28583,398), (28569,512)] (by decide +kernel)
private theorem r28585 : OptReplay.Span certDb 28585 28586 :=
  OptReplay.advanceRup certDb 28585 [(136,407), (2241,447), (23628,478), (2191,487), (349,431), (209,463), (7493,300), (20372,512)] (by decide +kernel)
private theorem r28586 : OptReplay.Span certDb 28586 28587 :=
  OptReplay.advanceRup certDb 28586 [(7336,102), (13946,126), (6266,512)] (by decide +kernel)
private theorem r28587 : OptReplay.Span certDb 28587 28588 :=
  OptReplay.advanceRup certDb 28587 [(720,279), (553,359), (7286,22), (7336,102), (6875,512)] (by decide +kernel)
private theorem r28588 : OptReplay.Span certDb 28588 28589 :=
  OptReplay.advanceRup certDb 28588 [(28565,19), (1220,35), (1183,83), (6640,115), (7053,59), (7039,75), (7063,27), (1263,500), (25442,403), (25439,405), (1233,512)] (by decide +kernel)
private theorem r28589 : OptReplay.Span certDb 28589 28590 :=
  OptReplay.advanceRup certDb 28589 [(29,413), (27,469), (1233,404), (1482,437), (8885,442), (26064,420), (17739,429), (20265,444), (25132,512)] (by decide +kernel)
private theorem r28590 : OptReplay.Span certDb 28590 28591 :=
  OptReplay.advanceRup certDb 28590 [(1257,484), (20469,428), (24511,404), (20169,512)] (by decide +kernel)
private theorem r28591 : OptReplay.Span certDb 28591 28592 :=
  OptReplay.advanceRup certDb 28591 [(1132,103), (1088,119), (7330,94), (7273,30), (7010,512)] (by decide +kernel)
private theorem r28592 : OptReplay.Span certDb 28592 28593 :=
  OptReplay.advanceRup certDb 28592 [(1081,119), (1132,39), (23555,23), (6702,15), (24039,512)] (by decide +kernel)
private theorem r28593 : OptReplay.Span certDb 28593 28594 :=
  OptReplay.advanceRup certDb 28593 [(7458,278), (22132,512)] (by decide +kernel)
private theorem r28594 : OptReplay.Span certDb 28594 28595 :=
  OptReplay.advanceRup certDb 28594 [(23696,405), (7542,512)] (by decide +kernel)
private theorem r28595 : OptReplay.Span certDb 28595 28596 :=
  OptReplay.advanceRup certDb 28595 [(28486,451), (21381,402), (28559,411), (21824,512)] (by decide +kernel)
private theorem r28596 : OptReplay.Span certDb 28596 28597 :=
  OptReplay.advanceRup certDb 28596 [(504,327), (382,287), (383,263), (20122,319), (18225,351), (24545,295), (7487,512)] (by decide +kernel)
private theorem r28597 : OptReplay.Span certDb 28597 28598 :=
  OptReplay.advanceRup certDb 28597 [(22389,458), (22399,402), (24184,395), (23509,499), (21380,426), (21384,482), (25962,442), (2608,512)] (by decide +kernel)
private theorem r28598 : OptReplay.Span certDb 28598 28599 :=
  OptReplay.advanceRup certDb 28598 [(24725,81), (23948,121), (24032,57), (27060,105), (7304,512)] (by decide +kernel)
private theorem r28599 : OptReplay.Span certDb 28599 28600 :=
  OptReplay.advanceRup certDb 28599 [(3887,373), (557,309), (4592,317), (17628,285), (7474,512)] (by decide +kernel)
private theorem r28600 : OptReplay.Span certDb 28600 28601 :=
  OptReplay.advanceRup certDb 28600 [(1128,71), (6881,7), (24963,23), (7272,512)] (by decide +kernel)
private theorem r28601 : OptReplay.Span certDb 28601 28602 :=
  OptReplay.advanceRup certDb 28601 [(472,309), (3898,357), (8891,512)] (by decide +kernel)
private theorem r28602 : OptReplay.Span certDb 28602 28603 :=
  OptReplay.advanceRup certDb 28602 [(1245,58), (27851,19), (24029,3), (22474,42), (7563,492), (1206,51), (1124,107), (7118,27), (16997,35), (7109,67), (85,485), (23079,461), (25423,512)] (by decide +kernel)
private theorem r28603 : OptReplay.Span certDb 28603 28604 :=
  OptReplay.advanceRup certDb 28603 [(1245,58), (1263,500), (27224,469), (1251,82), (22519,123), (28602,428), (24503,493), (26533,461), (1260,106), (23576,437), (6813,51), (8892,512)] (by decide +kernel)
private theorem r28604 : OptReplay.Span certDb 28604 28605 :=
  OptReplay.advanceRup certDb 28604 [(24511,404), (2325,437), (27298,461), (8892,50), (24621,512)] (by decide +kernel)
private theorem r28605 : OptReplay.Span certDb 28605 28606 :=
  OptReplay.advanceRup certDb 28605 [(1245,58), (23653,506), (16942,509), (1254,476), (28603,114), (23669,107), (22634,501), (1260,492), (28604,429), (1242,42), (17844,512)] (by decide +kernel)
private theorem r28606 : OptReplay.Span certDb 28606 28607 :=
  OptReplay.advanceRup certDb 28606 [(23437,115), (1242,42), (7563,492), (1206,51), (7019,83), (85,485), (19522,413), (1251,468), (25271,389), (7534,512)] (by decide +kernel)
private theorem r28607 : OptReplay.Span certDb 28607 28608 :=
  OptReplay.advanceRup certDb 28607 [(1245,58), (23653,506), (16942,509), (28605,90), (1070,123), (23437,115), (1263,500), (28606,428), (17852,469), (1251,82), (7019,43), (6792,107), (26201,404), (1260,492), (86,512)] (by decide +kernel)
private theorem r28608 : OptReplay.Span certDb 28608 28609 :=
  OptReplay.advanceRup certDb 28608 [(27345,114), (6915,99), (6796,107), (18522,468), (21510,428), (1257,484), (1260,492), (23508,420), (2268,512)] (by decide +kernel)
private theorem r28609 : OptReplay.Span certDb 28609 28610 :=
  OptReplay.advanceRup certDb 28609 [(22634,501), (26022,83), (1254,476), (24511,404), (2923,413), (19571,493), (1260,106), (1121,11), (26675,19), (27269,512)] (by decide +kernel)
private theorem r28610 : OptReplay.Span certDb 28610 28611 :=
  OptReplay.advanceRup certDb 28610 [(23653,506), (16942,509), (1245,58), (28608,91), (1254,476), (26022,83), (1251,468), (28609,429), (1242,42), (17844,512)] (by decide +kernel)
private theorem r28611 : OptReplay.Span certDb 28611 28612 :=
  OptReplay.advanceRup certDb 28611 [(23653,506), (16942,509), (1245,58), (28607,74), (28608,91), (1254,476), (28610,115), (1263,500), (23651,107), (27224,469), (1260,492), (1251,82), (86,405), (1178,43), (25107,512)] (by decide +kernel)
private theorem r28612 : OptReplay.Span certDb 28612 28613 :=
  OptReplay.advanceRup certDb 28612 [(1263,500), (23651,107), (27224,469), (1260,492), (18531,512)] (by decide +kernel)
private theorem r28613 : OptReplay.Span certDb 28613 28614 :=
  OptReplay.advanceRup certDb 28613 [(1254,476), (23653,506), (16942,509), (28612,114), (26022,83), (1251,468), (28609,429), (18544,43), (1242,512)] (by decide +kernel)
private theorem r28614 : OptReplay.Span certDb 28614 28615 :=
  OptReplay.advanceRup certDb 28614 [(26022,83), (23658,107), (1251,468), (1260,492), (24597,512)] (by decide +kernel)
private theorem r28615 : OptReplay.Span certDb 28615 28616 :=
  OptReplay.advanceRup certDb 28615 [(23653,506), (16942,509), (1254,476), (28613,59), (28614,115), (1263,500), (24218,34), (27224,469), (25828,83), (1251,512)] (by decide +kernel)
private theorem r28616 : OptReplay.Span certDb 28616 28617 :=
  OptReplay.advanceRup certDb 28616 [(28611,444), (23653,506), (16942,509), (27344,451), (7567,458), (28615,90), (28608,59), (27222,115), (1263,500), (25623,27), (27883,83), (1251,468), (25316,106), (17852,429), (6798,19), (27853,512)] (by decide +kernel)
private theorem r28617 : OptReplay.Span certDb 28617 28618 :=
  OptReplay.advanceRup certDb 28617 [(23667,262), (681,512)] (by decide +kernel)
private theorem r28618 : OptReplay.Span certDb 28618 28619 :=
  OptReplay.advanceRup certDb 28618 [(2480,479), (2513,407), (7517,348), (7473,276), (3429,512)] (by decide +kernel)
private theorem r28619 : OptReplay.Span certDb 28619 28620 :=
  OptReplay.advanceRup certDb 28619 [(1045,111), (6231,23), (13950,512)] (by decide +kernel)
private theorem r28620 : OptReplay.Span certDb 28620 28621 :=
  OptReplay.advanceRup certDb 28620 [(651,275), (4348,363), (3538,379), (4647,259), (28619,127), (13946,6), (1225,23), (6496,111), (13950,512)] (by decide +kernel)
private theorem r28621 : OptReplay.Span certDb 28621 28622 :=
  OptReplay.advanceRup certDb 28621 [(27685,97), (26667,56), (24217,512)] (by decide +kernel)
private theorem r28622 : OptReplay.Span certDb 28622 28623 :=
  OptReplay.advanceRup certDb 28622 [(624,313), (26664,377), (7490,512)] (by decide +kernel)
private theorem r28623 : OptReplay.Span certDb 28623 28624 :=
  OptReplay.advanceRup certDb 28623 [(395,381), (20433,317), (7495,512)] (by decide +kernel)
private theorem r28624 : OptReplay.Span certDb 28624 28625 :=
  OptReplay.advanceRup certDb 28624 [(562,309), (3885,341), (7494,512)] (by decide +kernel)
private theorem r28625 : OptReplay.Span certDb 28625 28626 :=
  OptReplay.advanceRup certDb 28625 [(1138,99), (1190,51), (7190,35), (7297,512)] (by decide +kernel)
private theorem r28626 : OptReplay.Span certDb 28626 28627 :=
  OptReplay.advanceRup certDb 28626 [(1263,500), (28625,75), (234,419), (26809,459), (21384,482), (1248,460), (25714,493), (1260,106), (6804,91), (1126,11), (1124,59), (1066,123), (18505,99), (6842,51), (7329,82), (22567,477), (23043,396), (21285,411), (290,413), (1901,485), (16860,509), (17827,402), (7534,388), (24614,436), (1967,512)] (by decide +kernel)
private theorem r28627 : OptReplay.Span certDb 28627 28628 :=
  OptReplay.advanceRup certDb 28627 [(1245,444), (27344,451), (21669,421), (8893,484), (16479,452), (1902,512)] (by decide +kernel)
private theorem r28628 : OptReplay.Span certDb 28628 28629 :=
  OptReplay.advanceRup certDb 28628 [(1245,442), (24411,477), (24256,475), (1254,512)] (by decide +kernel)
private theorem r28629 : OptReplay.Span certDb 28629 28630 :=
  OptReplay.advanceRup certDb 28629 [(1065,59), (7298,34), (28627,50), (6380,512)] (by decide +kernel)
private theorem r28630 : OptReplay.Span certDb 28630 28631 :=
  OptReplay.advanceRup certDb 28630 [(20048,10), (20467,107), (1070,59), (24091,115), (1166,27), (6424,43), (6426,19), (7320,66), (20403,83), (28459,418), (25394,483), (21534,512)] (by decide +kernel)
private theorem r28631 : OptReplay.Span certDb 28631 28632 :=
  OptReplay.advanceRup certDb 28631 [(8,391), (1335,407), (1331,447), (7536,470), (25168,512)] (by decide +kernel)
private theorem r28632 : OptReplay.Span certDb 28632 28633 :=
  OptReplay.advanceRup certDb 28632 [(6,495), (1346,479), (27888,512)] (by decide +kernel)
private theorem r28633 : OptReplay.Span certDb 28633 28634 :=
  OptReplay.advanceRup certDb 28633 [(28632,431), (14119,470), (9,479), (255,407), (25191,447), (18201,463), (19280,399), (24275,512)] (by decide +kernel)
private theorem r28634 : OptReplay.Span certDb 28634 28635 :=
  OptReplay.advanceRup certDb 28634 [(5134,333), (5301,309), (7494,512)] (by decide +kernel)
private theorem r28635 : OptReplay.Span certDb 28635 28636 :=
  OptReplay.advanceRup certDb 28635 [(21,509), (325,445), (1885,493), (26175,512)] (by decide +kernel)
private theorem r28636 : OptReplay.Span certDb 28636 28637 :=
  OptReplay.advanceRup certDb 28636 [(1254,474), (26563,459), (26607,443), (1248,74), (1245,58), (27829,482), (27830,10), (2336,419), (7183,35), (1239,512)] (by decide +kernel)
private theorem r28637 : OptReplay.Span certDb 28637 28638 :=
  OptReplay.advanceRup certDb 28637 [(28635,421), (23508,493), (27224,477), (260,461), (93,437), (94,405), (7548,412), (7555,452), (2910,397), (28636,491), (1260,106), (19885,99), (22665,115), (1121,11), (23651,59), (6821,51), (22977,443), (1245,512)] (by decide +kernel)
private theorem r28638 : OptReplay.Span certDb 28638 28639 :=
  OptReplay.advanceRup certDb 28638 [(28635,421), (23508,493), (27224,477), (260,461), (93,437), (94,405), (7548,412), (7555,452), (2910,397), (28636,491), (1260,106), (22665,115), (1254,474), (21,509), (1239,34), (19885,99), (28637,75), (1248,458), (231,395), (22506,499), (21682,50), (22805,512)] (by decide +kernel)
private theorem r28639 : OptReplay.Span certDb 28639 28640 :=
  OptReplay.advanceRup certDb 28639 [(93,437), (94,405), (7548,412), (27224,477), (28635,421), (7555,452), (2910,397), (23508,493), (260,461), (1254,474), (28636,491), (1260,106), (22665,115), (28638,418), (234,443), (1245,58), (23651,75), (1124,43), (1065,123), (26590,3), (26675,19), (27724,498), (1248,458), (27808,34), (26760,426), (2015,512)] (by decide +kernel)
private theorem r28640 : OptReplay.Span certDb 28640 28641 :=
  OptReplay.advanceRup certDb 28640 [(94,405), (19885,99), (6805,19), (1163,59), (1233,402), (21832,512)] (by decide +kernel)
private theorem r28641 : OptReplay.Span certDb 28641 28642 :=
  OptReplay.advanceRup certDb 28641 [(28639,90), (260,461), (1248,458), (28640,35), (20467,123), (26203,11), (22665,115), (93,437), (94,405), (7548,412), (27224,477), (28635,421), (7555,452), (2910,397), (23508,493), (21,509), (1245,442), (25336,491), (23491,499), (19933,402), (3059,395), (25321,50), (21832,98), (16462,18), (6781,512)] (by decide +kernel)
private theorem r28642 : OptReplay.Span certDb 28642 28643 :=
  OptReplay.advanceRup certDb 28642 [(28639,90), (20467,123), (26203,11), (260,461), (93,437), (94,405), (7548,412), (25094,485), (21281,83), (22665,115), (1248,458), (28640,35), (28641,58), (24853,27), (6768,99), (26675,19), (25448,51), (21515,512)] (by decide +kernel)
private theorem r28643 : OptReplay.Span certDb 28643 28644 :=
  OptReplay.advanceRup certDb 28643 [(22665,115), (28639,90), (93,437), (94,405), (7548,412), (25094,485), (28642,74), (1120,43), (6798,19), (23651,59), (23543,99), (1233,402), (1245,442), (1257,482), (2617,512)] (by decide +kernel)
private theorem r28644 : OptReplay.Span certDb 28644 28645 :=
  OptReplay.advanceRup certDb 28644 [(28639,90), (28635,421), (260,461), (28643,419), (1239,34), (6797,75), (28640,459), (1248,512)] (by decide +kernel)
private theorem r28645 : OptReplay.Span certDb 28645 28646 :=
  OptReplay.advanceRup certDb 28645 [(24093,371), (24629,323), (651,307), (653,259), (7342,118), (7319,70), (7312,54), (7267,6), (6561,512)] (by decide +kernel)
private theorem r28646 : OptReplay.Span certDb 28646 28647 :=
  OptReplay.advanceRup certDb 28646 [(552,311), (451,375), (7342,118), (7512,378), (1086,55), (7312,306), (3524,363), (3610,259), (7339,110), (25705,512)] (by decide +kernel)
private theorem r28647 : OptReplay.Span certDb 28647 28648 :=
  OptReplay.advanceRup certDb 28647 [(554,263), (552,311), (451,375), (28645,339), (7328,86), (28646,370), (486,307), (488,267), (476,363), (7312,54), (7278,14), (7339,110), (6732,512)] (by decide +kernel)
private theorem r28648 : OptReplay.Span certDb 28648 28649 :=
  OptReplay.advanceRup certDb 28648 [(27462,23), (6732,15), (6727,71), (6730,63), (7278,266), (7319,322), (13961,314), (5138,512)] (by decide +kernel)
private theorem r28649 : OptReplay.Span certDb 28649 28650 :=
  OptReplay.advanceRup certDb 28649 [(27462,23), (1086,119), (1172,47), (28648,111), (7281,14), (13950,362), (17143,7), (20045,267), (7090,39), (3973,291), (16540,512)] (by decide +kernel)
private theorem r28650 : OptReplay.Span certDb 28650 28651 :=
  OptReplay.advanceRup certDb 28650 [(1168,79), (27462,23), (28649,331), (7491,306), (478,355), (13985,102), (1133,31), (6694,111), (7291,282), (13950,362), (3982,512)] (by decide +kernel)
private theorem r28651 : OptReplay.Span certDb 28651 28652 :=
  OptReplay.advanceRup certDb 28651 [(3982,283), (24267,322), (3975,512)] (by decide +kernel)
private theorem r28652 : OptReplay.Span certDb 28652 28653 :=
  OptReplay.advanceRup certDb 28652 [(478,355), (4053,259), (4042,331), (7267,6), (1135,103), (6740,79), (13985,512)] (by decide +kernel)
private theorem r28653 : OptReplay.Span certDb 28653 28654 :=
  OptReplay.advanceRup certDb 28653 [(28652,323), (7451,258), (7319,70), (4065,267), (6748,15), (7278,512)] (by decide +kernel)
private theorem r28654 : OptReplay.Span certDb 28654 28655 :=
  OptReplay.advanceRup certDb 28654 [(28650,55), (7312,306), (28651,363), (7339,110), (28653,31), (7291,282), (4063,267), (25043,512)] (by decide +kernel)
private theorem r28655 : OptReplay.Span certDb 28655 28656 :=
  OptReplay.advanceRup certDb 28655 [(28654,338), (483,307), (23137,323), (7312,54), (7319,70), (27462,23), (27491,314), (6727,111), (3969,363), (13950,512)] (by decide +kernel)
private theorem r28656 : OptReplay.Span certDb 28656 28657 :=
  OptReplay.advanceRup certDb 28656 [(552,311), (451,375), (7342,118), (1086,55), (7312,306), (1087,23), (7339,110), (7463,266), (25705,258), (6480,63), (5271,315), (13961,512)] (by decide +kernel)
private theorem r28657 : OptReplay.Span certDb 28657 28658 :=
  OptReplay.advanceRup certDb 28657 [(26815,266), (22674,512)] (by decide +kernel)
private theorem r28658 : OptReplay.Span certDb 28658 28659 :=
  OptReplay.advanceRup certDb 28658 [(554,263), (552,311), (451,375), (28655,371), (7342,118), (1086,55), (7312,306), (28656,362), (28657,259), (7267,6), (1171,71), (6548,31), (7319,322), (7291,282), (4405,512)] (by decide +kernel)
private theorem r28659 : OptReplay.Span certDb 28659 28660 :=
  OptReplay.advanceRup certDb 28659 [(4391,267), (4386,323), (7278,14), (7319,70), (23486,78), (6553,512)] (by decide +kernel)
private theorem r28660 : OptReplay.Span certDb 28660 28661 :=
  OptReplay.advanceRup certDb 28660 [(483,371), (26803,259), (7342,118), (7267,6), (28659,363), (7339,110), (7463,266), (6496,31), (5032,283), (7291,512)] (by decide +kernel)
private theorem r28661 : OptReplay.Span certDb 28661 28662 :=
  OptReplay.advanceRup certDb 28661 [(1089,23), (6492,31), (6489,63), (6486,71), (7291,282), (13961,314), (7319,322), (5017,512)] (by decide +kernel)
private theorem r28662 : OptReplay.Span certDb 28662 28663 :=
  OptReplay.advanceRup certDb 28662 [(7339,110), (28661,119), (7342,370), (23137,323), (414,379), (7319,70), (7492,314), (6744,31), (4035,283), (7291,512)] (by decide +kernel)
private theorem r28663 : OptReplay.Span certDb 28663 28664 :=
  OptReplay.advanceRup certDb 28663 [(23137,323), (477,267), (3971,259), (7319,70), (7278,14), (7267,6), (22137,512)] (by decide +kernel)
private theorem r28664 : OptReplay.Span certDb 28664 28665 :=
  OptReplay.advanceRup certDb 28664 [(1089,23), (6559,63), (6561,7), (13961,314), (7267,258), (4390,512)] (by decide +kernel)
private theorem r28665 : OptReplay.Span certDb 28665 28666 :=
  OptReplay.advanceRup certDb 28665 [(554,263), (552,311), (451,375), (28647,275), (28658,87), (7328,338), (28660,307), (7312,54), (28662,362), (28663,371), (7342,118), (1081,103), (1089,23), (28661,111), (28664,71), (7319,322), (7272,6), (7321,78), (4388,267), (24178,15), (7278,512)] (by decide +kernel)
private theorem r28666 : OptReplay.Span certDb 28666 28667 :=
  OptReplay.advanceRup certDb 28666 [(606,323), (4370,275), (4371,267), (4368,315), (7319,70), (7278,14), (6560,63), (22137,7), (13961,22), (1224,31), (25097,512)] (by decide +kernel)
private theorem r28667 : OptReplay.Span certDb 28667 28668 :=
  OptReplay.advanceRup certDb 28667 [(1087,23), (1048,127), (7319,70), (1171,7), (6540,15), (6538,63), (6503,103), (7273,30), (7278,266), (13961,314), (24584,355), (23549,512)] (by decide +kernel)
private theorem r28668 : OptReplay.Span certDb 28668 28669 :=
  OptReplay.advanceRup certDb 28668 [(1086,55), (7312,306), (1087,23), (28666,339), (28667,322), (24206,315), (4405,283), (4377,267), (28564,62), (7291,30), (7278,14), (6568,512)] (by decide +kernel)
private theorem r28669 : OptReplay.Span certDb 28669 28670 :=
  OptReplay.advanceRup certDb 28669 [(28666,339), (7328,86), (1086,55), (7312,306), (28668,274), (4869,323), (535,267), (7319,70), (7278,14), (6540,512)] (by decide +kernel)
private theorem r28670 : OptReplay.Span certDb 28670 28671 :=
  OptReplay.advanceRup certDb 28670 [(28669,119), (7342,370), (480,339), (3966,283), (3963,323), (477,267), (7328,86), (7291,30), (7319,70), (7278,14), (7083,512)] (by decide +kernel)
private theorem r28671 : OptReplay.Span certDb 28671 28672 :=
  OptReplay.advanceRup certDb 28671 [(480,339), (413,379), (7328,86), (7492,314), (4018,307), (4020,275), (7312,54), (28650,512)] (by decide +kernel)
private theorem r28672 : OptReplay.Span certDb 28672 28673 :=
  OptReplay.advanceRup certDb 28672 [(554,263), (552,311), (451,375), (28665,346), (28670,363), (7339,110), (28671,371), (7342,118), (1080,15), (7278,266), (17704,259), (7267,6), (25705,87), (6488,71), (7328,338), (7319,322), (606,512)] (by decide +kernel)
private theorem r28673 : OptReplay.Span certDb 28673 28674 :=
  OptReplay.advanceRup certDb 28673 [(7342,118), (1080,15), (7278,266), (28555,259), (23106,283), (7267,6), (7291,30), (6496,512)] (by decide +kernel)
private theorem r28674 : OptReplay.Span certDb 28674 28675 :=
  OptReplay.advanceRup certDb 28674 [(4061,307), (23660,282), (673,331), (28555,259), (4006,355), (4037,339), (7312,54), (7267,6), (7504,322), (7328,86), (27462,23), (24609,512)] (by decide +kernel)
private theorem r28675 : OptReplay.Span certDb 28675 28676 :=
  OptReplay.advanceRup certDb 28675 [(28674,267), (7278,14), (25742,7), (7267,258), (652,339), (4062,307), (7328,86), (7312,54), (6732,512)] (by decide +kernel)
private theorem r28676 : OptReplay.Span certDb 28676 28677 :=
  OptReplay.advanceRup certDb 28676 [(7339,110), (28673,370), (28675,512)] (by decide +kernel)
private theorem r28677 : OptReplay.Span certDb 28677 28678 :=
  OptReplay.advanceRup certDb 28677 [(3981,307), (3984,259), (477,267), (7312,54), (7267,6), (7278,14), (25129,512)] (by decide +kernel)
private theorem r28678 : OptReplay.Span certDb 28678 28679 :=
  OptReplay.advanceRup certDb 28678 [(547,327), (4535,303), (451,375), (4537,271), (21488,382), (552,311), (554,263), (4533,319), (382,287), (28596,367), (28672,298), (28676,362), (28670,347), (417,379), (28647,275), (28677,371), (25250,323), (7342,118), (7512,338), (7319,70), (650,307), (28664,55), (7312,512)] (by decide +kernel)
private theorem r28679 : OptReplay.Span certDb 28679 28680 :=
  OptReplay.advanceRup certDb 28679 [(7312,54), (417,379), (7345,126), (25250,323), (7319,70), (532,315), (528,331), (4349,355), (4369,347), (4392,275), (7481,290), (26623,23), (26609,119), (733,267), (13961,62), (13990,94), (7278,14), (23793,512)] (by decide +kernel)
private theorem r28680 : OptReplay.Span certDb 28680 28681 :=
  OptReplay.advanceRup certDb 28680 [(7328,86), (7512,346), (6302,31), (24615,512)] (by decide +kernel)
private theorem r28681 : OptReplay.Span certDb 28681 28682 :=
  OptReplay.advanceRup certDb 28681 [(1089,23), (1088,39), (6223,47), (6219,63), (6225,7), (6224,31), (7296,290), (13942,258), (26610,275), (5028,315), (13961,512)] (by decide +kernel)
private theorem r28682 : OptReplay.Span certDb 28682 28683 :=
  OptReplay.advanceRup certDb 28682 [(6290,23), (1055,31), (17721,47), (6289,39), (6283,79), (26610,275), (26617,70), (25398,14), (23486,7), (26696,63), (13942,258), (13961,314), (4390,512)] (by decide +kernel)
private theorem r28683 : OptReplay.Span certDb 28683 28684 :=
  OptReplay.advanceRup certDb 28683 [(7312,54), (28681,119), (28682,95), (13990,346), (606,323), (4370,275), (4343,355), (4371,267), (4368,315), (7319,70), (7472,282), (7481,290), (7278,14), (19080,7), (4855,259), (4373,331), (27465,103), (13942,46), (13985,78), (24346,512)] (by decide +kernel)
private theorem r28684 : OptReplay.Span certDb 28684 28685 :=
  OptReplay.advanceRup certDb 28684 [(7328,86), (7491,330), (527,323), (25700,283), (7319,70), (7291,30), (7079,512)] (by decide +kernel)
private theorem r28685 : OptReplay.Span certDb 28685 28686 :=
  OptReplay.advanceRup certDb 28685 [(547,327), (3262,351), (3272,319), (7487,512)] (by decide +kernel)
private theorem r28686 : OptReplay.Span certDb 28686 28687 :=
  OptReplay.advanceRup certDb 28686 [(7319,322), (26617,30), (526,355), (26642,103), (26632,512)] (by decide +kernel)
private theorem r28687 : OptReplay.Span certDb 28687 28688 :=
  OptReplay.advanceRup certDb 28687 [(26657,31), (7291,282), (26640,103), (26641,512)] (by decide +kernel)
private theorem r28688 : OptReplay.Span certDb 28688 28689 :=
  OptReplay.advanceRup certDb 28688 [(28686,70), (28687,512)] (by decide +kernel)
private theorem r28689 : OptReplay.Span certDb 28689 28690 :=
  OptReplay.advanceRup certDb 28689 [(28685,383), (547,327), (26752,303), (447,375), (7457,262), (7515,350), (4512,512)] (by decide +kernel)
private theorem r28690 : OptReplay.Span certDb 28690 28691 :=
  OptReplay.advanceRup certDb 28690 [(555,263), (25279,319), (25280,512)] (by decide +kernel)
private theorem r28691 : OptReplay.Span certDb 28691 28692 :=
  OptReplay.advanceRup certDb 28691 [(547,327), (4538,279), (4540,263), (7458,512)] (by decide +kernel)
private theorem r28692 : OptReplay.Span certDb 28692 28693 :=
  OptReplay.advanceRup certDb 28692 [(6727,71), (26614,283), (26617,30), (26650,512)] (by decide +kernel)
private theorem r28693 : OptReplay.Span certDb 28693 28694 :=
  OptReplay.advanceRup certDb 28693 [(4037,267), (4036,291), (423,379), (7278,14), (7296,38), (7345,126), (6253,512)] (by decide +kernel)
private theorem r28694 : OptReplay.Span certDb 28694 28695 :=
  OptReplay.advanceRup certDb 28694 [(28693,339), (7328,86), (28692,55), (7312,306), (723,291), (4061,267), (3494,379), (7296,38), (7278,14), (7345,126), (6308,512)] (by decide +kernel)
private theorem r28695 : OptReplay.Span certDb 28695 28696 :=
  OptReplay.advanceRup certDb 28695 [(26813,7), (1051,47), (6243,15), (13942,258), (7278,266), (4065,512)] (by decide +kernel)
private theorem r28696 : OptReplay.Span certDb 28696 28697 :=
  OptReplay.advanceRup certDb 28696 [(28694,299), (28692,55), (7312,306), (478,355), (28695,127), (7345,378), (3482,331), (3495,283), (3496,259), (26663,322), (7291,30), (26650,70), (26632,102), (6871,512)] (by decide +kernel)
private theorem r28697 : OptReplay.Span certDb 28697 28698 :=
  OptReplay.advanceRup certDb 28697 [(7339,110), (28694,299), (28696,87), (7328,338), (483,307), (23137,323), (19548,291), (7312,54), (7319,70), (7296,38), (6743,512)] (by decide +kernel)
private theorem r28698 : OptReplay.Span certDb 28698 28699 :=
  OptReplay.advanceRup certDb 28698 [(663,303), (23553,263), (7457,512)] (by decide +kernel)
private theorem r28699 : OptReplay.Span certDb 28699 28700 :=
  OptReplay.advanceRup certDb 28699 [(424,259), (3584,283), (7267,6), (7291,30), (6496,512)] (by decide +kernel)
private theorem r28700 : OptReplay.Span certDb 28700 28701 :=
  OptReplay.advanceRup certDb 28700 [(7328,86), (26649,70), (6479,119), (1108,79), (1107,103), (24611,95), (26654,323), (24584,355), (13985,330), (26626,512)] (by decide +kernel)
private theorem r28701 : OptReplay.Span certDb 28701 28702 :=
  OptReplay.advanceRup certDb 28701 [(7291,282), (26617,70), (26612,275), (26618,258), (26624,512)] (by decide +kernel)
private theorem r28702 : OptReplay.Span certDb 28702 28703 :=
  OptReplay.advanceRup certDb 28702 [(7328,86), (28692,55), (7312,306), (28701,30), (28700,379), (7345,126), (28680,71), (1050,63), (6242,23), (26650,282), (20457,512)] (by decide +kernel)
private theorem r28703 : OptReplay.Span certDb 28703 28704 :=
  OptReplay.advanceRup certDb 28703 [(6251,55), (6248,71), (1052,103), (6245,79), (7312,306), (26650,282), (20442,512)] (by decide +kernel)
private theorem r28704 : OptReplay.Span certDb 28704 28705 :=
  OptReplay.advanceRup certDb 28704 [(7339,110), (28697,371), (28702,338), (1051,47), (28703,31), (26610,275), (7291,282), (26617,70), (7463,266), (751,259), (19080,7), (23106,299), (13942,512)] (by decide +kernel)
private theorem r28705 : OptReplay.Span certDb 28705 28706 :=
  OptReplay.advanceRup certDb 28705 [(26649,70), (6744,55), (26654,323), (6748,15), (7312,306), (27312,267), (7278,512)] (by decide +kernel)
private theorem r28706 : OptReplay.Span certDb 28706 28707 :=
  OptReplay.advanceRup certDb 28706 [(1108,79), (1107,103), (6748,15), (6718,95), (7278,266), (27312,322), (26648,339), (26644,118), (7328,86), (6479,512)] (by decide +kernel)
private theorem r28707 : OptReplay.Span certDb 28707 28708 :=
  OptReplay.advanceRup certDb 28707 [(7328,86), (7319,322), (6725,23), (6536,119), (1145,95), (7073,7), (26637,275), (16543,258), (4065,371), (23811,347), (26024,512)] (by decide +kernel)
private theorem r28708 : OptReplay.Span certDb 28708 28709 :=
  OptReplay.advanceRup certDb 28708 [(25707,283), (28214,371), (23548,275), (23461,338), (7472,314), (3574,512)] (by decide +kernel)
private theorem r28709 : OptReplay.Span certDb 28709 28710 :=
  OptReplay.advanceRup certDb 28709 [(7328,86), (27314,274), (6479,119), (3568,347), (13990,512)] (by decide +kernel)
private theorem r28710 : OptReplay.Span certDb 28710 28711 :=
  OptReplay.advanceRup certDb 28710 [(3560,347), (3488,371), (13990,512)] (by decide +kernel)
private theorem r28711 : OptReplay.Span certDb 28711 28712 :=
  OptReplay.advanceRup certDb 28711 [(26658,323), (26626,331), (26659,363), (20431,355), (7504,512)] (by decide +kernel)
private theorem r28712 : OptReplay.Span certDb 28712 28713 :=
  OptReplay.advanceRup certDb 28712 [(1080,119), (26750,95), (27738,23), (6761,55), (6754,63), (7312,306), (28711,512)] (by decide +kernel)
private theorem r28713 : OptReplay.Span certDb 28713 28714 :=
  OptReplay.advanceRup certDb 28713 [(3494,299), (3496,259), (13942,512)] (by decide +kernel)
private theorem r28714 : OptReplay.Span certDb 28714 28715 :=
  OptReplay.advanceRup certDb 28714 [(1225,7), (6255,127), (6763,47), (23555,55), (7330,86), (6876,103), (28713,371), (16597,290), (13990,346), (3563,512)] (by decide +kernel)
private theorem r28715 : OptReplay.Span certDb 28715 28716 :=
  OptReplay.advanceRup certDb 28715 [(7342,374), (3808,343), (25299,94), (7328,86), (28690,359), (6692,103), (6974,55), (16597,512)] (by decide +kernel)
private theorem r28716 : OptReplay.Span certDb 28716 28717 :=
  OptReplay.advanceRup certDb 28716 [(18229,479), (15,511), (1851,503), (7573,512)] (by decide +kernel)
private theorem r28717 : OptReplay.Span certDb 28717 28718 :=
  OptReplay.advanceRup certDb 28717 [(340,439), (3209,431), (7564,512)] (by decide +kernel)
private theorem r28718 : OptReplay.Span certDb 28718 28719 :=
  OptReplay.advanceRup certDb 28718 [(18229,479), (81,503), (1392,511), (7573,512)] (by decide +kernel)
private theorem r28719 : OptReplay.Span certDb 28719 28720 :=
  OptReplay.advanceRup certDb 28719 [(511,367), (698,311), (743,271), (25261,263), (23569,295), (20477,335), (7457,302), (18451,375), (4551,359), (7486,512)] (by decide +kernel)
private theorem r28720 : OptReplay.Span certDb 28720 28721 :=
  OptReplay.advanceRup certDb 28720 [(600,349), (4986,341), (3461,381), (7514,512)] (by decide +kernel)
private theorem r28721 : OptReplay.Span certDb 28721 28722 :=
  OptReplay.advanceRup certDb 28721 [(701,317), (399,365), (25656,285), (3472,277), (27496,512)] (by decide +kernel)
private theorem r28722 : OptReplay.Span certDb 28722 28723 :=
  OptReplay.advanceRup certDb 28722 [(701,317), (668,285), (557,357), (25269,365), (19927,261), (7466,276), (7456,380), (3472,512)] (by decide +kernel)
private theorem r28723 : OptReplay.Span certDb 28723 28724 :=
  OptReplay.advanceRup certDb 28723 [(669,269), (28722,512)] (by decide +kernel)
private theorem r28724 : OptReplay.Span certDb 28724 28725 :=
  OptReplay.advanceRup certDb 28724 [(1379,391), (299,423), (1270,503), (1328,487), (14090,470), (7556,438), (2868,512)] (by decide +kernel)
private theorem r28725 : OptReplay.Span certDb 28725 28726 :=
  OptReplay.advanceRup certDb 28725 [(9,471), (2,503), (25286,406), (20439,463), (17193,422), (23001,512)] (by decide +kernel)
private theorem r28726 : OptReplay.Span certDb 28726 28727 :=
  OptReplay.advanceRup certDb 28726 [(28725,511), (24341,399), (23582,391), (26684,407), (25082,495), (7544,512)] (by decide +kernel)
private theorem r28727 : OptReplay.Span certDb 28727 28728 :=
  OptReplay.advanceRup certDb 28727 [(19933,402), (23427,512)] (by decide +kernel)
private theorem r28728 : OptReplay.Span certDb 28728 28729 :=
  OptReplay.advanceRup certDb 28728 [(4053,371), (649,339), (5229,315), (7342,118), (7328,86), (7315,62), (6480,512)] (by decide +kernel)
private theorem r28729 : OptReplay.Span certDb 28729 28730 :=
  OptReplay.advanceRup certDb 28729 [(28728,259), (7267,6), (6496,119), (6755,63), (7342,370), (7315,314), (4051,512)] (by decide +kernel)
private theorem r28730 : OptReplay.Span certDb 28730 28731 :=
  OptReplay.advanceRup certDb 28730 [(486,275), (483,339), (7451,512)] (by decide +kernel)
private theorem r28731 : OptReplay.Span certDb 28731 28732 :=
  OptReplay.advanceRup certDb 28731 [(6480,63), (6482,7), (6481,47), (7315,314), (7267,2), (707,299), (7039,43), (7305,512)] (by decide +kernel)
private theorem r28732 : OptReplay.Span certDb 28732 28733 :=
  OptReplay.advanceRup certDb 28732 [(1079,23), (1045,127), (6917,99), (7039,43), (7041,19), (7305,46), (7286,278), (6494,7), (743,287), (13946,512)] (by decide +kernel)
private theorem r28733 : OptReplay.Span certDb 28733 28734 :=
  OptReplay.advanceRup certDb 28733 [(27222,115), (25623,27), (27883,83), (28730,371), (7342,118), (1079,23), (28731,87), (7328,338), (24023,379), (650,299), (651,275), (28732,3), (7267,6), (13939,70), (6488,512)] (by decide +kernel)
private theorem r28734 : OptReplay.Span certDb 28734 28735 :=
  OptReplay.advanceRup certDb 28734 [(1079,23), (1080,15), (27222,115), (25623,27), (27883,83), (651,275), (4647,355), (5024,315), (7315,62), (23547,103), (25253,71), (7336,98), (13939,2), (6917,512)] (by decide +kernel)
private theorem r28735 : OptReplay.Span certDb 28735 28736 :=
  OptReplay.advanceRup certDb 28735 [(27222,115), (25623,27), (27883,83), (1045,127), (28734,339), (7328,86), (6480,63), (6481,47), (7315,314), (707,299), (3600,379), (13983,106), (7305,42), (1120,512)] (by decide +kernel)
private theorem r28736 : OptReplay.Span certDb 28736 28737 :=
  OptReplay.advanceRup certDb 28736 [(6242,23), (6243,15), (25251,71), (13939,512)] (by decide +kernel)
private theorem r28737 : OptReplay.Span certDb 28737 28738 :=
  OptReplay.advanceRup certDb 28737 [(27222,115), (25623,27), (27883,83), (1120,107), (7039,3), (28736,127), (13983,46), (6728,71), (6695,103), (22803,38), (26561,7), (13939,22), (7273,30), (25849,512)] (by decide +kernel)
private theorem r28738 : OptReplay.Span certDb 28738 28739 :=
  OptReplay.advanceRup certDb 28738 [(27222,115), (25623,27), (27883,83), (28733,258), (28735,119), (7342,370), (3496,379), (486,275), (483,339), (478,355), (4062,299), (7328,86), (28737,43), (23543,99), (7305,46), (7336,102), (6695,512)] (by decide +kernel)
private theorem r28739 : OptReplay.Span certDb 28739 28740 :=
  OptReplay.advanceRup certDb 28739 [(27222,115), (25623,27), (27883,83), (507,367), (665,303), (7497,382), (3217,375), (3303,343), (28024,263), (3274,359), (28738,322), (28728,259), (1158,67), (28731,119), (7342,370), (486,275), (478,355), (4051,315), (4015,347), (7315,62), (1114,23), (6731,7), (6710,95), (7267,2), (6917,99), (7039,43), (7041,19), (7336,102), (7286,278), (17733,47), (6698,39), (5085,327), (7305,298), (13973,290), (723,512)] (by decide +kernel)
private theorem r28740 : OptReplay.Span certDb 28740 28741 :=
  OptReplay.advanceRup certDb 28740 [(507,367), (665,303), (7497,382), (3303,343), (3274,359), (3217,375), (28024,263), (27222,115), (25623,27), (27883,83), (1158,67), (28738,322), (28739,87), (7328,338), (483,371), (5019,283), (5018,291), (5015,315), (606,347), (7342,118), (7315,62), (1080,15), (6489,55), (6490,39), (6475,95), (23547,103), (13973,326), (23915,78), (3318,287), (6485,31), (7291,512)] (by decide +kernel)
private theorem r28741 : OptReplay.Span certDb 28741 28742 :=
  OptReplay.advanceRup certDb 28741 [(650,299), (4386,363), (4644,355), (5015,315), (7339,106), (7315,62), (1120,43), (23543,99), (7305,46), (7336,102), (6512,512)] (by decide +kernel)
private theorem r28742 : OptReplay.Span certDb 28742 28743 :=
  OptReplay.advanceRup certDb 28742 [(6509,71), (6512,47), (6514,23), (13939,2), (7305,42), (7039,512)] (by decide +kernel)
private theorem r28743 : OptReplay.Span certDb 28743 28744 :=
  OptReplay.advanceRup certDb 28743 [(24023,379), (651,275), (650,299), (27222,115), (25623,27), (27883,83), (1046,127), (28742,63), (7309,46), (7315,314), (6516,7), (4389,363), (5024,259), (7267,2), (6416,123), (7039,43), (16609,512)] (by decide +kernel)
private theorem r28744 : OptReplay.Span certDb 28744 28745 :=
  OptReplay.advanceRup certDb 28744 [(665,303), (507,367), (7497,382), (3274,359), (28740,111), (27222,115), (3217,375), (483,371), (7342,118), (28741,323), (24023,379), (651,275), (650,299), (1158,67), (7315,314), (4389,363), (4843,347), (708,291), (7339,106), (20467,123), (1120,43), (6798,19), (16609,126), (7305,46), (6227,23), (6226,39), (1047,95), (7286,278), (13973,326), (5085,512)] (by decide +kernel)
private theorem r28745 : OptReplay.Span certDb 28745 28746 :=
  OptReplay.advanceRup certDb 28745 [(28744,62), (665,303), (507,367), (28024,263), (7497,382), (3303,343), (28740,111), (27222,115), (3217,375), (483,371), (7342,118), (3274,359), (28741,323), (28743,103), (651,275), (650,299), (1158,67), (23543,99), (7305,46), (7336,354), (6527,95), (23557,23), (4348,363), (4626,347), (7339,106), (26674,291), (6798,19), (26475,326), (7286,278), (5085,512)] (by decide +kernel)
private theorem r28746 : OptReplay.Span certDb 28746 28747 :=
  OptReplay.advanceRup certDb 28746 [(507,367), (665,303), (7497,382), (3217,375), (7342,118), (3303,343), (28024,263), (6527,95), (23557,23), (6565,15), (13939,70), (16570,278), (7133,79), (5085,327), (13985,512)] (by decide +kernel)
private theorem r28747 : OptReplay.Span certDb 28747 28748 :=
  OptReplay.advanceRup certDb 28747 [(28740,111), (507,367), (665,303), (7497,382), (3303,343), (3274,359), (3217,375), (28024,263), (27222,115), (25623,27), (27883,83), (1158,67), (483,371), (650,299), (651,275), (646,331), (7342,118), (28741,323), (24023,379), (28743,103), (28744,62), (28745,42), (1191,11), (1120,107), (7039,3), (7339,362), (4391,267), (4348,355), (28746,47), (13983,126), (6220,39), (6215,71), (19062,23), (13939,512)] (by decide +kernel)
private theorem r28748 : OptReplay.Span certDb 28748 28749 :=
  OptReplay.advanceRup certDb 28748 [(4404,291), (4405,283), (7296,294), (7291,286), (3345,512)] (by decide +kernel)
private theorem r28749 : OptReplay.Span certDb 28749 28750 :=
  OptReplay.advanceRup certDb 28749 [(507,367), (665,303), (7497,382), (3303,343), (28024,263), (27883,83), (1158,67), (1120,107), (7038,35), (7039,3), (7339,362), (28748,323), (7319,326), (13939,274), (3318,287), (724,283), (7291,512)] (by decide +kernel)
private theorem r28750 : OptReplay.Span certDb 28750 28751 :=
  OptReplay.advanceRup certDb 28750 [(5235,323), (724,283), (7319,326), (7291,286), (3318,512)] (by decide +kernel)
private theorem r28751 : OptReplay.Span certDb 28751 28752 :=
  OptReplay.advanceRup certDb 28751 [(707,315), (723,291), (7319,326), (7482,346), (3318,287), (4882,283), (7291,512)] (by decide +kernel)
private theorem r28752 : OptReplay.Span certDb 28752 28753 :=
  OptReplay.advanceRup certDb 28752 [(507,367), (665,303), (7497,382), (3303,343), (27222,115), (25623,27), (27883,83), (28747,339), (7328,86), (1087,23), (28740,111), (3274,359), (1158,67), (6542,39), (6538,71), (6543,31), (6541,47), (28749,43), (23543,99), (7305,298), (723,291), (28750,275), (23638,355), (7336,102), (6499,95), (28751,322), (4403,363), (4867,347), (7339,106), (13973,326), (6798,19), (5085,279), (7286,512)] (by decide +kernel)
private theorem r28753 : OptReplay.Span certDb 28753 28754 :=
  OptReplay.advanceRup certDb 28753 [(507,367), (665,303), (7497,382), (3303,343), (27222,115), (25623,27), (27883,83), (28747,339), (7328,86), (28740,111), (3274,359), (1158,67), (1048,127), (28752,63), (7315,314), (7309,46), (708,291), (22839,355), (6504,103), (6544,39), (1169,79), (7336,98), (23543,42), (6940,35), (1120,107), (7296,294), (7339,362), (5082,327), (4394,331), (13985,512)] (by decide +kernel)
private theorem r28754 : OptReplay.Span certDb 28754 28755 :=
  OptReplay.advanceRup certDb 28754 [(7315,314), (707,299), (3978,363), (3490,379), (7339,106), (20467,123), (1120,43), (7305,46), (16609,126), (1056,512)] (by decide +kernel)
private theorem r28755 : OptReplay.Span certDb 28755 28756 :=
  OptReplay.advanceRup certDb 28755 [(665,303), (507,367), (28740,111), (7497,382), (3303,343), (27222,115), (25623,27), (27883,83), (28747,339), (7328,86), (3217,375), (28753,119), (7342,370), (28754,62), (7086,23), (7076,71), (3274,359), (478,355), (7336,102), (6874,31), (6873,39), (20463,7), (486,275), (28024,263), (587,351), (1158,67), (7339,106), (20467,123), (26203,11), (6798,19), (7286,278), (743,287), (5085,327), (7291,282), (7487,294), (7319,322), (3495,379), (4022,347), (4064,259), (5237,291), (28562,512)] (by decide +kernel)
private theorem r28756 : OptReplay.Span certDb 28756 28757 :=
  OptReplay.advanceRup certDb 28756 [(507,367), (665,303), (7497,382), (3274,359), (27222,115), (3217,375), (28753,119), (7342,370), (478,355), (7336,102), (28740,111), (3303,343), (25623,27), (27883,83), (28747,339), (7328,86), (28754,62), (1158,67), (6874,31), (7076,71), (28755,362), (3975,323), (3982,283), (7319,326), (7291,286), (3318,512)] (by decide +kernel)
private theorem r28757 : OptReplay.Span certDb 28757 28758 :=
  OptReplay.advanceRup certDb 28757 [(3274,359), (7336,102), (20463,7), (3318,287), (5082,295), (28586,39), (7296,512)] (by decide +kernel)
private theorem r28758 : OptReplay.Span certDb 28758 28759 :=
  OptReplay.advanceRup certDb 28758 [(27222,115), (507,367), (665,303), (7497,382), (3217,375), (28753,119), (7342,370), (478,355), (486,275), (3303,343), (25623,27), (27883,83), (28747,339), (7328,86), (3274,359), (28024,263), (587,351), (1158,67), (23543,99), (7336,102), (20463,7), (28756,47), (7305,298), (723,291), (4062,259), (3981,363), (4021,347), (3494,379), (7267,2), (7040,35), (7041,19), (22115,11), (28757,327), (7487,294), (3345,287), (28586,39), (28562,512)] (by decide +kernel)
private theorem r28759 : OptReplay.Span certDb 28759 28760 :=
  OptReplay.advanceRup certDb 28759 [(7487,294), (7319,70), (3345,287), (7077,31), (7291,512)] (by decide +kernel)
private theorem r28760 : OptReplay.Span certDb 28760 28761 :=
  OptReplay.advanceRup certDb 28760 [(507,367), (665,303), (7497,382), (3303,343), (3217,375), (587,351), (27222,115), (25623,27), (27883,83), (1158,67), (28740,111), (28747,339), (7328,86), (28753,119), (7342,370), (28754,62), (28758,42), (1120,107), (7038,35), (7339,362), (3975,323), (3982,283), (27422,291), (28759,326), (3318,287), (5082,295), (7291,30), (7296,38), (25631,127), (7232,15), (6898,103), (25993,512)] (by decide +kernel)
private theorem r28761 : OptReplay.Span certDb 28761 28762 :=
  OptReplay.advanceRup certDb 28761 [(7085,47), (7077,71), (7305,42), (24637,23), (7039,3), (13939,512)] (by decide +kernel)
private theorem r28762 : OptReplay.Span certDb 28762 28763 :=
  OptReplay.advanceRup certDb 28762 [(7038,35), (28737,111), (7296,38), (25631,127), (7309,46), (25242,15), (6544,119), (7096,23), (7281,512)] (by decide +kernel)
private theorem r28763 : OptReplay.Span certDb 28763 28764 :=
  OptReplay.advanceRup certDb 28763 [(475,355), (476,275), (27222,115), (25623,27), (27883,83), (7451,258), (28383,379), (28546,299), (3986,283), (3985,291), (7291,30), (28761,63), (28762,43), (23543,99), (7305,46), (7336,102), (6874,512)] (by decide +kernel)
private theorem r28764 : OptReplay.Span certDb 28764 28765 :=
  OptReplay.advanceRup certDb 28764 [(7267,6), (20463,103), (7088,39), (25334,15), (7336,98), (7296,34), (13938,42), (6940,512)] (by decide +kernel)
private theorem r28765 : OptReplay.Span certDb 28765 28766 :=
  OptReplay.advanceRup certDb 28765 [(475,355), (477,267), (5082,295), (507,367), (665,303), (7497,382), (3318,287), (28760,307), (3303,343), (3274,359), (28024,263), (27222,115), (25623,27), (28763,322), (24206,315), (20473,291), (3977,259), (23496,379), (7315,62), (28764,2), (6917,99), (7040,35), (28757,512)] (by decide +kernel)
private theorem r28766 : OptReplay.Span certDb 28766 28767 :=
  OptReplay.advanceRup certDb 28766 [(6917,99), (7039,43), (7041,19), (7336,102), (7305,46), (7286,22), (28365,512)] (by decide +kernel)
private theorem r28767 : OptReplay.Span certDb 28767 28768 :=
  OptReplay.advanceRup certDb 28767 [(5085,279), (28760,307), (507,367), (665,303), (7497,382), (3303,343), (3274,359), (28024,263), (27222,115), (25623,27), (27883,83), (476,275), (475,355), (28765,338), (3968,323), (3971,259), (3969,315), (3970,299), (3967,331), (7315,62), (28766,3), (7267,6), (1171,71), (1175,23), (13939,512)] (by decide +kernel)
private theorem r28768 : OptReplay.Span certDb 28768 28769 :=
  OptReplay.advanceRup certDb 28768 [(414,379), (652,299), (7492,512)] (by decide +kernel)
private theorem r28769 : OptReplay.Span certDb 28769 28770 :=
  OptReplay.advanceRup certDb 28769 [(28768,339), (23562,291), (7491,330), (7492,378), (3481,323), (3558,347), (7482,512)] (by decide +kernel)
private theorem r28770 : OptReplay.Span certDb 28770 28771 :=
  OptReplay.advanceRup certDb 28770 [(6724,79), (6730,55), (25623,27), (27883,83), (23562,291), (28769,298), (24966,331), (4007,355), (13977,42), (7038,35), (7296,38), (13967,102), (23792,512)] (by decide +kernel)
private theorem r28771 : OptReplay.Span certDb 28771 28772 :=
  OptReplay.advanceRup certDb 28771 [(5273,283), (4057,275), (5231,323), (7291,30), (13939,70), (7077,512)] (by decide +kernel)
private theorem r28772 : OptReplay.Span certDb 28772 28773 :=
  OptReplay.advanceRup certDb 28772 [(1107,103), (25253,512)] (by decide +kernel)
private theorem r28773 : OptReplay.Span certDb 28773 28774 :=
  OptReplay.advanceRup certDb 28773 [(27222,115), (25623,27), (27883,83), (1158,67), (7269,18), (6798,107), (7339,110), (1114,23), (1050,127), (6731,7), (7267,258), (28770,314), (28771,299), (28772,71), (27751,379), (13983,46), (6695,103), (7085,31), (7273,512)] (by decide +kernel)
private theorem r28774 : OptReplay.Span certDb 28774 28775 :=
  OptReplay.advanceRup certDb 28774 [(1200,55), (6877,79), (6874,31), (13977,330), (7291,282), (4050,512)] (by decide +kernel)
private theorem r28775 : OptReplay.Span certDb 28775 28776 :=
  OptReplay.advanceRup certDb 28775 [(28774,47), (7305,298), (4066,291), (4048,331), (7296,38), (28362,512)] (by decide +kernel)
private theorem r28776 : OptReplay.Span certDb 28776 28777 :=
  OptReplay.advanceRup certDb 28776 [(488,267), (28775,103), (7336,354), (23600,55), (412,379), (4010,259), (3998,331), (13977,78), (23671,291), (28363,512)] (by decide +kernel)
private theorem r28777 : OptReplay.Span certDb 28777 28778 :=
  OptReplay.advanceRup certDb 28777 [(27222,115), (25623,27), (27883,83), (28773,2), (6917,99), (7040,35), (7039,43), (7041,19), (22115,11), (28776,275), (7286,22), (7087,39), (24880,14), (27462,55), (7086,47), (7153,79), (7296,290), (7305,298), (13977,330), (4047,512)] (by decide +kernel)
private theorem r28778 : OptReplay.Span certDb 28778 28779 :=
  OptReplay.advanceRup certDb 28778 [(4047,299), (19548,339), (4049,283), (3491,379), (24110,258), (572,355), (7305,46), (7291,30), (7336,102), (6874,512)] (by decide +kernel)
private theorem r28779 : OptReplay.Span certDb 28779 28780 :=
  OptReplay.advanceRup certDb 28779 [(7095,47), (6875,103), (7305,298), (7336,354), (4003,512)] (by decide +kernel)
private theorem r28780 : OptReplay.Span certDb 28780 28781 :=
  OptReplay.advanceRup certDb 28780 [(1087,119), (27462,55), (1170,71), (28779,39), (7300,94), (7296,290), (7299,102), (25683,330), (28778,512)] (by decide +kernel)
private theorem r28781 : OptReplay.Span certDb 28781 28782 :=
  OptReplay.advanceRup certDb 28781 [(27883,83), (6917,99), (7040,35), (7039,43), (7041,19), (28780,23), (7286,274), (4057,299), (712,283), (4005,355), (7305,46), (7291,30), (7336,102), (6874,512)] (by decide +kernel)
private theorem r28782 : OptReplay.Span certDb 28782 28783 :=
  OptReplay.advanceRup certDb 28782 [(20463,7), (24483,79), (6695,47), (1107,71), (6696,23), (6694,55), (7267,258), (13977,330), (7305,298), (5144,323), (4057,275), (13939,512)] (by decide +kernel)
private theorem r28783 : OptReplay.Span certDb 28783 28784 :=
  OptReplay.advanceRup certDb 28783 [(27883,83), (23543,99), (28782,103), (7336,354), (412,379), (4005,275), (4004,283), (4003,299), (4000,323), (7291,30), (7305,46), (28736,127), (6728,71), (26561,7), (6763,23), (17706,258), (25152,512)] (by decide +kernel)
private theorem r28784 : OptReplay.Span certDb 28784 28785 :=
  OptReplay.advanceRup certDb 28784 [(1172,55), (6728,71), (26561,7), (13967,354), (25152,259), (7267,512)] (by decide +kernel)
private theorem r28785 : OptReplay.Span certDb 28785 28786 :=
  OptReplay.advanceRup certDb 28785 [(7267,6), (26813,127), (13983,378), (414,339), (3486,323), (3492,275), (7451,512)] (by decide +kernel)
private theorem r28786 : OptReplay.Span certDb 28786 28787 :=
  OptReplay.advanceRup certDb 28786 [(28784,47), (27751,379), (25152,355), (13983,126), (13967,54), (6241,512)] (by decide +kernel)
private theorem r28787 : OptReplay.Span certDb 28787 28788 :=
  OptReplay.advanceRup certDb 28787 [(28784,47), (28785,258), (28786,70), (6729,15), (6727,55), (25251,127), (13967,354), (13983,378), (412,512)] (by decide +kernel)
private theorem r28788 : OptReplay.Span certDb 28788 28789 :=
  OptReplay.advanceRup certDb 28788 [(28787,298), (4057,275), (711,291), (4003,355), (7296,38), (13967,54), (6743,71), (7091,7), (13939,322), (7267,258), (5231,512)] (by decide +kernel)
private theorem r28789 : OptReplay.Span certDb 28789 28790 :=
  OptReplay.advanceRup certDb 28789 [(28788,22), (1087,119), (27462,55), (6712,95), (6725,79), (27738,15), (13967,354), (7299,38), (7282,30), (412,379), (4003,299), (25849,512)] (by decide +kernel)
private theorem r28790 : OptReplay.Span certDb 28790 28791 :=
  OptReplay.advanceRup certDb 28790 [(28760,307), (507,367), (665,303), (7497,382), (3303,343), (3274,359), (3217,375), (28024,263), (27222,115), (25623,27), (27883,83), (1158,67), (3318,287), (5082,295), (5085,279), (28767,363), (28777,63), (7315,314), (28781,3), (7269,18), (6798,107), (7339,110), (28783,42), (7038,35), (28789,102), (20463,7), (6695,47), (1107,71), (6696,23), (6694,55), (7267,258), (7288,30), (27751,379), (1052,127), (13983,298), (4057,275), (5231,323), (13939,512)] (by decide +kernel)
private theorem r28791 : OptReplay.Span certDb 28791 28792 :=
  OptReplay.advanceRup certDb 28791 [(1172,47), (6694,111), (6265,127), (7309,512)] (by decide +kernel)
private theorem r28792 : OptReplay.Span certDb 28792 28793 :=
  OptReplay.advanceRup certDb 28792 [(25329,7), (7339,362), (7267,258), (532,299), (4390,339), (28684,512)] (by decide +kernel)
private theorem r28793 : OptReplay.Span certDb 28793 28794 :=
  OptReplay.advanceRup certDb 28793 [(1168,79), (1172,47), (7315,314), (28791,103), (28792,110), (6727,71), (6241,127), (7319,322), (3486,379), (23118,299), (13983,512)] (by decide +kernel)
private theorem r28794 : OptReplay.Span certDb 28794 28795 :=
  OptReplay.advanceRup certDb 28794 [(28793,62), (7075,71), (6730,111), (7084,7), (7319,322), (7339,362), (7267,258), (3977,512)] (by decide +kernel)
private theorem r28795 : OptReplay.Span certDb 28795 28796 :=
  OptReplay.advanceRup certDb 28795 [(27222,115), (25623,27), (27883,83), (1158,67), (7269,18), (6798,107), (7037,51), (7312,54), (28794,512)] (by decide +kernel)
private theorem r28796 : OptReplay.Span certDb 28796 28797 :=
  OptReplay.advanceRup certDb 28796 [(6969,95), (7075,71), (23600,102), (1201,39), (7084,7), (6303,127), (7319,322), (1133,31), (20051,259), (7291,282), (13946,378), (3500,291), (413,347), (13973,512)] (by decide +kernel)
private theorem r28797 : OptReplay.Span certDb 28797 28798 :=
  OptReplay.advanceRup certDb 28797 [(1172,47), (7305,298), (28796,63), (7315,314), (28791,103), (4003,355), (7336,512)] (by decide +kernel)
private theorem r28798 : OptReplay.Span certDb 28798 28799 :=
  OptReplay.advanceRup certDb 28798 [(7315,314), (412,379), (475,363), (4004,283), (4003,299), (4000,323), (7291,30), (7305,46), (7319,70), (6302,127), (6728,111), (16609,512)] (by decide +kernel)
private theorem r28799 : OptReplay.Span certDb 28799 28800 :=
  OptReplay.advanceRup certDb 28799 [(6874,31), (6870,71), (7291,282), (7319,322), (5137,512)] (by decide +kernel)
private theorem r28800 : OptReplay.Span certDb 28800 28801 :=
  OptReplay.advanceRup certDb 28800 [(28797,55), (7315,314), (28798,355), (7336,102), (24483,79), (13977,330), (28799,47), (7305,298), (5152,283), (5136,323), (7291,30), (7319,70), (6871,512)] (by decide +kernel)
private theorem r28801 : OptReplay.Span certDb 28801 28802 :=
  OptReplay.advanceRup certDb 28801 [(1193,39), (24611,95), (13973,512)] (by decide +kernel)
private theorem r28802 : OptReplay.Span certDb 28802 28803 :=
  OptReplay.advanceRup certDb 28802 [(20463,7), (4057,275), (532,363), (711,291), (4003,355), (4019,347), (28801,71), (7319,322), (5231,259), (3486,379), (28586,39), (28562,512)] (by decide +kernel)
private theorem r28803 : OptReplay.Span certDb 28803 28804 :=
  OptReplay.advanceRup certDb 28803 [(28797,55), (28802,299), (7305,46), (6877,79), (28799,331), (13977,512)] (by decide +kernel)
private theorem r28804 : OptReplay.Span certDb 28804 28805 :=
  OptReplay.advanceRup certDb 28804 [(6877,79), (6970,95), (7076,71), (6873,39), (13977,330), (7319,322), (20053,512)] (by decide +kernel)
private theorem r28805 : OptReplay.Span certDb 28805 28806 :=
  OptReplay.advanceRup certDb 28805 [(20463,7), (24966,259), (3997,355), (3483,379), (528,363), (4048,275), (25780,347), (4047,291), (28586,39), (28562,512)] (by decide +kernel)
private theorem r28806 : OptReplay.Span certDb 28806 28807 :=
  OptReplay.advanceRup certDb 28806 [(28797,55), (20463,7), (28803,315), (28804,47), (7305,298), (28805,331), (28362,39), (25683,95), (13977,78), (6268,127), (1167,71), (7319,322), (20051,259), (13946,378), (413,347), (3497,291), (13973,512)] (by decide +kernel)
private theorem r28807 : OptReplay.Span certDb 28807 28808 :=
  OptReplay.advanceRup certDb 28807 [(3997,331), (3994,339), (4007,259), (13977,78), (25757,291), (7068,31), (1145,95), (7067,39), (13973,346), (7291,282), (3990,512)] (by decide +kernel)
private theorem r28808 : OptReplay.Span certDb 28808 28809 :=
  OptReplay.advanceRup certDb 28808 [(28760,307), (507,367), (665,303), (7497,382), (3303,343), (3274,359), (3217,375), (28024,263), (587,351), (27222,115), (25623,27), (27883,83), (1158,67), (28790,327), (7487,294), (25333,311), (3345,287), (28795,2), (6416,123), (6917,99), (7039,43), (7041,19), (22115,11), (28797,55), (28800,62), (28806,103), (7336,354), (412,379), (475,363), (28807,299), (7305,46), (7492,314), (7085,31), (4004,283), (7291,512)] (by decide +kernel)
private theorem r28809 : OptReplay.Span certDb 28809 28810 :=
  OptReplay.advanceRup certDb 28809 [(1048,127), (6543,31), (6538,71), (6541,47), (7291,282), (7319,322), (7305,298), (23106,267), (25250,363), (7463,274), (690,259), (24629,339), (3599,379), (4667,355), (13946,6), (25256,512)] (by decide +kernel)
private theorem r28810 : OptReplay.Span certDb 28810 28811 :=
  OptReplay.advanceRup certDb 28810 [(27222,115), (507,367), (665,303), (7497,382), (3217,375), (28808,371), (7342,118), (1086,55), (1087,23), (1048,127), (28760,307), (3303,343), (3274,359), (28024,263), (25623,27), (27883,83), (1158,67), (25333,311), (7458,278), (7312,50), (7037,19), (1189,43), (23222,99), (28809,63), (7315,314), (7288,30), (6505,103), (6536,79), (6548,7), (7336,354), (13977,330), (3541,379), (4630,347), (13946,258), (24101,512)] (by decide +kernel)
private theorem r28811 : OptReplay.Span certDb 28811 28812 :=
  OptReplay.advanceRup certDb 28811 [(4630,347), (3541,379), (24101,259), (13946,512)] (by decide +kernel)
private theorem r28812 : OptReplay.Span certDb 28812 28813 :=
  OptReplay.advanceRup certDb 28812 [(25623,27), (27883,83), (7336,354), (28811,331), (13977,42), (1191,11), (1120,107), (26520,19), (7279,512)] (by decide +kernel)
private theorem r28813 : OptReplay.Span certDb 28813 28814 :=
  OptReplay.advanceRup certDb 28813 [(27222,115), (7342,118), (1086,55), (1087,23), (1048,127), (7315,314), (7288,30), (6505,103), (6536,79), (6548,7), (28812,98), (6917,3), (23543,42), (6940,35), (7267,258), (1120,107), (13967,354), (4672,299), (569,323), (4675,275), (24480,379), (4355,363), (7339,110), (28737,512)] (by decide +kernel)
private theorem r28814 : OptReplay.Span certDb 28814 28815 :=
  OptReplay.advanceRup certDb 28814 [(418,379), (4681,299), (13983,512)] (by decide +kernel)
private theorem r28815 : OptReplay.Span certDb 28815 28816 :=
  OptReplay.advanceRup certDb 28815 [(6541,47), (6538,71), (6542,39), (6480,111), (1086,55), (1048,127), (27222,115), (1158,67), (6917,3), (23543,42), (6940,35), (1120,107), (7296,290), (7339,362), (28814,355), (13967,102), (20463,7), (6499,95), (7267,258), (4890,347), (4410,323), (5277,315), (16595,512)] (by decide +kernel)
private theorem r28816 : OptReplay.Span certDb 28816 28817 :=
  OptReplay.advanceRup certDb 28816 [(1191,11), (1120,107), (26520,19), (7279,512)] (by decide +kernel)
private theorem r28817 : OptReplay.Span certDb 28817 28818 :=
  OptReplay.advanceRup certDb 28817 [(27222,115), (25623,27), (27883,83), (23244,18), (7339,362), (7041,3), (25250,323), (4424,275), (13939,512)] (by decide +kernel)
private theorem r28818 : OptReplay.Span certDb 28818 28819 :=
  OptReplay.advanceRup certDb 28818 [(27222,115), (507,367), (665,303), (7497,382), (3217,375), (28808,371), (7342,118), (1087,23), (28760,307), (3303,343), (3274,359), (28024,263), (587,351), (25623,27), (28810,326), (5082,295), (5085,279), (28813,62), (6543,31), (6480,111), (6542,39), (6538,71), (6541,47), (7291,282), (28815,99), (28816,43), (7305,298), (28817,106), (6798,19), (6797,35), (7286,274), (7296,290), (5321,512)] (by decide +kernel)
private theorem r28819 : OptReplay.Span certDb 28819 28820 :=
  OptReplay.advanceRup certDb 28819 [(507,367), (665,303), (7497,382), (3303,343), (28024,263), (743,279), (3318,327), (7458,512)] (by decide +kernel)
private theorem r28820 : OptReplay.Span certDb 28820 28821 :=
  OptReplay.advanceRup certDb 28820 [(7305,298), (4649,355), (4850,347), (7336,102), (6509,71), (6499,95), (6514,23), (7272,6), (7319,322), (24405,39), (5020,291), (13973,512)] (by decide +kernel)
private theorem r28821 : OptReplay.Span certDb 28821 28822 :=
  OptReplay.advanceRup certDb 28821 [(7328,338), (28820,46), (1200,55), (6512,103), (7336,354), (567,331), (4646,323), (7319,70), (13977,78), (7133,512)] (by decide +kernel)
private theorem r28822 : OptReplay.Span certDb 28822 28823 :=
  OptReplay.advanceRup certDb 28822 [(7328,338), (1200,55), (6564,23), (7229,7), (7149,79), (13977,330), (565,323), (3992,371), (4642,275), (24082,259), (16560,512)] (by decide +kernel)
private theorem r28823 : OptReplay.Span certDb 28823 28824 :=
  OptReplay.advanceRup certDb 28823 [(23543,99), (6513,103), (7336,354), (6566,39), (18449,15), (25623,27), (27883,83), (7328,338), (1158,67), (6798,19), (6797,35), (28822,47), (7305,298), (7271,6), (23196,371), (4648,291), (6572,55), (16594,512)] (by decide +kernel)
private theorem r28824 : OptReplay.Span certDb 28824 28825 :=
  OptReplay.advanceRup certDb 28824 [(23543,99), (27222,115), (25623,27), (27883,83), (1158,67), (28821,283), (7291,30), (6513,103), (18449,15), (28823,107), (23244,18), (7037,51), (7312,54), (6572,7), (24308,512)] (by decide +kernel)
private theorem r28825 : OptReplay.Span certDb 28825 28826 :=
  OptReplay.advanceRup certDb 28825 [(7291,30), (23196,299), (7305,46), (1200,55), (6896,103), (23558,70), (7299,38), (1193,512)] (by decide +kernel)
private theorem r28826 : OptReplay.Span certDb 28826 28827 :=
  OptReplay.advanceRup certDb 28826 [(6856,95), (6268,127), (7330,512)] (by decide +kernel)
private theorem r28827 : OptReplay.Span certDb 28827 28828 :=
  OptReplay.advanceRup certDb 28827 [(27222,115), (25623,27), (27883,83), (7328,338), (23543,99), (28824,119), (7342,370), (28825,282), (3995,355), (4028,331), (7336,102), (28826,79), (13977,54), (6862,95), (6274,127), (7330,512)] (by decide +kernel)
private theorem r28828 : OptReplay.Span certDb 28828 28829 :=
  OptReplay.advanceRup certDb 28828 [(6862,95), (6274,127), (7330,512)] (by decide +kernel)
private theorem r28829 : OptReplay.Span certDb 28829 28830 :=
  OptReplay.advanceRup certDb 28829 [(480,347), (7330,126), (13973,290), (23623,7), (4038,259), (7267,512)] (by decide +kernel)
private theorem r28830 : OptReplay.Span certDb 28830 28831 :=
  OptReplay.advanceRup certDb 28830 [(1201,39), (1200,47), (7342,370), (414,379), (28828,103), (28829,94), (26696,71), (23670,15), (6984,79), (26476,127), (23117,299), (13983,512)] (by decide +kernel)
private theorem r28831 : OptReplay.Span certDb 28831 28832 :=
  OptReplay.advanceRup certDb 28831 [(27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (28827,42), (1189,51), (1120,107), (7039,3), (7312,54), (1200,47), (28830,118), (6219,127), (6489,111), (6559,71), (7339,362), (7319,322), (3512,379), (4387,299), (13983,512)] (by decide +kernel)
private theorem r28832 : OptReplay.Span certDb 28832 28833 :=
  OptReplay.advanceRup certDb 28832 [(7309,110), (28661,274), (25642,71), (24629,323), (7319,512)] (by decide +kernel)
private theorem r28833 : OptReplay.Span certDb 28833 28834 :=
  OptReplay.advanceRup certDb 28833 [(1158,67), (1189,51), (1120,107), (7039,3), (28832,46), (6570,7), (6491,111), (7267,258), (7339,362), (4390,512)] (by decide +kernel)
private theorem r28834 : OptReplay.Span certDb 28834 28835 :=
  OptReplay.advanceRup certDb 28834 [(27222,115), (25623,27), (28833,43), (23543,99), (1158,67), (7287,18), (21515,107), (28832,46), (7041,3), (6570,7), (6491,111), (7267,258), (7339,362), (4355,512)] (by decide +kernel)
private theorem r28835 : OptReplay.Span certDb 28835 28836 :=
  OptReplay.advanceRup certDb 28835 [(7328,338), (24206,323), (533,275), (4390,259), (16560,512)] (by decide +kernel)
private theorem r28836 : OptReplay.Span certDb 28836 28837 :=
  OptReplay.advanceRup certDb 28836 [(7328,338), (13946,378), (3549,275), (3537,323), (16560,512)] (by decide +kernel)
private theorem r28837 : OptReplay.Span certDb 28837 28838 :=
  OptReplay.advanceRup certDb 28837 [(1081,103), (7336,354), (1089,23), (7315,314), (7328,338), (6570,7), (6491,111), (28835,363), (28836,258), (652,299), (424,379), (16609,512)] (by decide +kernel)
private theorem r28838 : OptReplay.Span certDb 28838 28839 :=
  OptReplay.advanceRup certDb 28838 [(1081,103), (7315,314), (27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (28833,43), (23543,99), (7336,354), (28834,50), (7037,19), (6414,123), (28837,47), (7309,110), (7305,298), (25642,71), (4645,323), (7319,512)] (by decide +kernel)
private theorem r28839 : OptReplay.Span certDb 28839 28840 :=
  OptReplay.advanceRup certDb 28839 [(7315,314), (27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (1089,23), (28838,126), (6224,31), (6225,7), (7291,282), (712,275), (5017,323), (5029,259), (16560,18), (7267,2), (7041,512)] (by decide +kernel)
private theorem r28840 : OptReplay.Span certDb 28840 28841 :=
  OptReplay.advanceRup certDb 28840 [(1047,95), (6210,79), (6216,39), (13977,330), (647,299), (17734,347), (5006,291), (13973,512)] (by decide +kernel)
private theorem r28841 : OptReplay.Span certDb 28841 28842 :=
  OptReplay.advanceRup certDb 28841 [(1045,111), (1046,103), (7336,354), (28840,71), (7319,322), (7321,78), (5016,299), (6212,47), (7305,512)] (by decide +kernel)
private theorem r28842 : OptReplay.Span certDb 28842 28843 :=
  OptReplay.advanceRup certDb 28842 [(7315,314), (27222,115), (25623,27), (24206,363), (5016,299), (649,259), (24629,275), (3574,379), (28732,111), (16609,512)] (by decide +kernel)
private theorem r28843 : OptReplay.Span certDb 28843 28844 :=
  OptReplay.advanceRup certDb 28843 [(7305,46), (7315,314), (13946,6), (16609,362), (7141,79), (4383,331), (13977,512)] (by decide +kernel)
private theorem r28844 : OptReplay.Span certDb 28844 28845 :=
  OptReplay.advanceRup certDb 28844 [(7305,46), (7328,338), (7315,314), (28841,127), (28843,378), (414,371), (3571,331), (426,283), (3578,291), (13977,78), (7291,30), (7481,354), (6558,23), (7141,7), (28836,512)] (by decide +kernel)
private theorem r28845 : OptReplay.Span certDb 28845 28846 :=
  OptReplay.advanceRup certDb 28845 [(7328,338), (7315,314), (28841,127), (28844,258), (424,379), (4390,363), (16609,512)] (by decide +kernel)
private theorem r28846 : OptReplay.Span certDb 28846 28847 :=
  OptReplay.advanceRup certDb 28846 [(7328,338), (7315,314), (28841,127), (7305,46), (28845,110), (1107,103), (1108,79), (1079,23), (6494,7), (7336,354), (13977,330), (28836,258), (4643,512)] (by decide +kernel)
private theorem r28847 : OptReplay.Span certDb 28847 28848 :=
  OptReplay.advanceRup certDb 28847 [(7315,314), (27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (28839,55), (7312,50), (7037,19), (1189,43), (6414,123), (23222,99), (7269,2), (28841,127), (28842,323), (7319,70), (28846,298), (652,259), (647,331), (423,379), (5025,283), (13977,78), (13946,6), (7291,30), (7145,512)] (by decide +kernel)
private theorem r28848 : OptReplay.Span certDb 28848 28849 :=
  OptReplay.advanceRup certDb 28848 [(7312,50), (18292,127), (1189,43), (6414,123), (7330,94), (16609,110), (7305,46), (6717,512)] (by decide +kernel)
private theorem r28849 : OptReplay.Span certDb 28849 28850 :=
  OptReplay.advanceRup certDb 28849 [(507,367), (665,303), (7497,382), (3303,343), (27222,115), (25623,27), (27883,83), (28819,287), (28818,87), (7328,338), (28760,307), (3274,359), (3217,375), (28024,263), (1158,67), (25333,311), (28831,63), (7315,314), (28847,119), (7342,370), (414,379), (480,347), (3969,363), (4035,283), (4034,291), (4033,299), (4030,323), (7291,30), (7319,70), (28848,54), (6994,95), (7203,39), (13973,512)] (by decide +kernel)
private theorem r28850 : OptReplay.Span certDb 28850 28851 :=
  OptReplay.advanceRup certDb 28850 [(6744,111), (7203,39), (7339,106), (7296,34), (6797,512)] (by decide +kernel)
private theorem r28851 : OptReplay.Span certDb 28851 28852 :=
  OptReplay.advanceRup certDb 28851 [(1133,103), (28850,71), (26633,79), (7321,110), (6757,47), (6251,127), (7305,42), (13983,106), (1120,512)] (by decide +kernel)
private theorem r28852 : OptReplay.Span certDb 28852 28853 :=
  OptReplay.advanceRup certDb 28852 [(1120,43), (6797,35), (7305,46), (7296,38), (22804,512)] (by decide +kernel)
private theorem r28853 : OptReplay.Span certDb 28853 28854 :=
  OptReplay.advanceRup certDb 28853 [(27222,115), (25623,27), (27883,83), (28852,107), (23244,18), (7041,3), (13939,22), (6739,79), (6763,47), (7308,512)] (by decide +kernel)
private theorem r28854 : OptReplay.Span certDb 28854 28855 :=
  OptReplay.advanceRup certDb 28854 [(7339,106), (20467,123), (1120,43), (6798,19), (16609,126), (7305,46), (7286,22), (6335,512)] (by decide +kernel)
private theorem r28855 : OptReplay.Span certDb 28855 28856 :=
  OptReplay.advanceRup certDb 28855 [(7315,314), (27222,115), (25623,27), (27883,83), (7328,338), (7342,370), (414,379), (480,347), (3969,363), (4035,283), (4034,291), (4033,299), (4030,323), (24093,275), (7291,30), (28851,55), (28854,110), (28853,70), (18292,127), (6718,95), (7330,512)] (by decide +kernel)
private theorem r28856 : OptReplay.Span certDb 28856 28857 :=
  OptReplay.advanceRup certDb 28856 [(7315,314), (27222,115), (25623,27), (27883,83), (7328,338), (414,379), (480,347), (3969,363), (4035,283), (4034,291), (4033,299), (4030,323), (24093,275), (7291,30), (28851,55), (28854,110), (1079,23), (6496,7), (28853,70), (7286,18), (1107,103), (20440,39), (7041,3), (7296,34), (7267,258), (6916,99), (3996,355), (7336,512)] (by decide +kernel)
private theorem r28857 : OptReplay.Span certDb 28857 28858 :=
  OptReplay.advanceRup certDb 28857 [(1079,23), (1045,127), (25623,27), (27883,83), (7328,338), (7288,30), (6485,79), (6496,7), (7308,46), (7267,258), (6704,103), (22804,39), (424,379), (4845,347), (24101,331), (28812,98), (7296,34), (13977,42), (6940,512)] (by decide +kernel)
private theorem r28858 : OptReplay.Span certDb 28858 28859 :=
  OptReplay.advanceRup certDb 28858 [(27222,115), (28852,107), (23244,18), (7041,3), (28857,54), (1088,39), (6491,47), (7296,34), (7305,42), (7038,512)] (by decide +kernel)
private theorem r28859 : OptReplay.Span certDb 28859 28860 :=
  OptReplay.advanceRup certDb 28859 [(27222,115), (25623,27), (27883,83), (7328,338), (1079,23), (28858,298), (5025,283), (5026,275), (7291,30), (7286,18), (6492,55), (7041,3), (28857,512)] (by decide +kernel)
private theorem r28860 : OptReplay.Span certDb 28860 28861 :=
  OptReplay.advanceRup certDb 28860 [(27883,83), (7328,338), (6798,107), (7041,3), (7339,362), (4383,331), (4390,259), (4354,283), (7267,6), (7291,30), (26806,39), (20454,79), (7296,34), (13977,42), (7038,512)] (by decide +kernel)
private theorem r28861 : OptReplay.Span certDb 28861 28862 :=
  OptReplay.advanceRup certDb 28861 [(26806,7), (6557,79), (6229,127), (28811,331), (13977,512)] (by decide +kernel)
private theorem r28862 : OptReplay.Span certDb 28862 28863 :=
  OptReplay.advanceRup certDb 28862 [(7481,354), (27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (28860,19), (23222,99), (7269,2), (28816,43), (7040,35), (7296,38), (28861,31), (7288,22), (7291,282), (6574,47), (5025,299), (7305,512)] (by decide +kernel)
private theorem r28863 : OptReplay.Span certDb 28863 28864 :=
  OptReplay.advanceRup certDb 28863 [(27222,115), (25623,27), (27883,83), (7328,338), (28859,111), (28862,54), (23457,79), (1081,103), (1088,39), (7321,70), (7296,34), (6561,7), (6797,107), (7040,3), (7267,258), (7339,362), (4390,512)] (by decide +kernel)
private theorem r28864 : OptReplay.Span certDb 28864 28865 :=
  OptReplay.advanceRup certDb 28864 [(1089,23), (7286,18), (6798,107), (7041,3), (7267,6), (6570,47), (6225,127), (13983,512)] (by decide +kernel)
private theorem r28865 : OptReplay.Span certDb 28865 28866 :=
  OptReplay.advanceRup certDb 28865 [(7315,314), (711,299), (27222,115), (25623,27), (27883,83), (7288,30), (6496,111), (28854,362), (20454,79), (4413,267), (13977,42), (23486,15), (16570,10), (1191,512)] (by decide +kernel)
private theorem r28866 : OptReplay.Span certDb 28866 28867 :=
  OptReplay.advanceRup certDb 28866 [(28865,22), (1079,111), (6575,47), (6233,127), (7309,512)] (by decide +kernel)
private theorem r28867 : OptReplay.Span certDb 28867 28868 :=
  OptReplay.advanceRup certDb 28867 [(7315,314), (711,299), (28864,55), (27222,115), (25623,27), (27883,83), (1158,67), (7269,18), (7267,6), (6798,107), (28866,512)] (by decide +kernel)
private theorem r28868 : OptReplay.Span certDb 28868 28869 :=
  OptReplay.advanceRup certDb 28868 [(27222,115), (25623,27), (27883,83), (7328,338), (7315,314), (28855,118), (28856,371), (28863,290), (5006,331), (5027,275), (3578,379), (711,299), (5028,259), (28864,55), (28867,2), (7039,43), (7041,19), (13977,78), (7305,46), (7286,22), (6556,512)] (by decide +kernel)
private theorem r28869 : OptReplay.Span certDb 28869 28870 :=
  OptReplay.advanceRup certDb 28869 [(7039,43), (7041,19), (13977,78), (7305,46), (7286,22), (7150,512)] (by decide +kernel)
private theorem r28870 : OptReplay.Span certDb 28870 28871 :=
  OptReplay.advanceRup certDb 28870 [(6221,127), (6564,47), (13983,512)] (by decide +kernel)
private theorem r28871 : OptReplay.Span certDb 28871 28872 :=
  OptReplay.advanceRup certDb 28871 [(27222,115), (7342,118), (25623,27), (27883,83), (1158,67), (7269,18), (6798,107), (28870,23), (7308,78), (7305,42), (13983,126), (6246,111), (1191,11), (7038,35), (6222,15), (27841,267), (16570,512)] (by decide +kernel)
private theorem r28872 : OptReplay.Span certDb 28872 28873 :=
  OptReplay.advanceRup certDb 28872 [(27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (4034,371), (5006,331), (5027,275), (3578,379), (711,299), (5028,259), (7342,118), (28864,55), (28869,3), (7269,18), (7267,6), (6798,107), (28870,23), (28871,46), (7197,71), (6494,111), (13939,322), (7339,362), (24206,512)] (by decide +kernel)
private theorem r28873 : OptReplay.Span certDb 28873 28874 :=
  OptReplay.advanceRup certDb 28873 [(6494,111), (7229,31), (7339,362), (7291,282), (4354,512)] (by decide +kernel)
private theorem r28874 : OptReplay.Span certDb 28874 28875 :=
  OptReplay.advanceRup certDb 28874 [(6512,103), (27222,115), (25623,27), (23244,18), (7041,3), (28873,7), (7272,70), (7267,258), (25253,111), (4390,363), (7339,512)] (by decide +kernel)
private theorem r28875 : OptReplay.Span certDb 28875 28876 :=
  OptReplay.advanceRup certDb 28875 [(6798,19), (6797,35), (7286,274), (7296,38), (712,283), (6566,31), (7291,512)] (by decide +kernel)
private theorem r28876 : OptReplay.Span certDb 28876 28877 :=
  OptReplay.advanceRup certDb 28876 [(27222,115), (1200,55), (6512,103), (28874,355), (7336,98), (13967,34), (23543,42), (6940,512)] (by decide +kernel)
private theorem r28877 : OptReplay.Span certDb 28877 28878 :=
  OptReplay.advanceRup certDb 28877 [(27222,115), (25623,27), (28875,107), (28876,47), (7305,42), (13983,126), (7038,35), (6220,39), (7296,512)] (by decide +kernel)
private theorem r28878 : OptReplay.Span certDb 28878 28879 :=
  OptReplay.advanceRup certDb 28878 [(28877,22), (6564,47), (28870,106), (7305,42), (1120,512)] (by decide +kernel)
private theorem r28879 : OptReplay.Span certDb 28879 28880 :=
  OptReplay.advanceRup certDb 28879 [(652,259), (5025,283), (532,363), (7291,30), (6566,39), (7296,34), (6797,107), (7040,3), (7339,110), (7267,6), (6755,512)] (by decide +kernel)
private theorem r28880 : OptReplay.Span certDb 28880 28881 :=
  OptReplay.advanceRup certDb 28880 [(27222,115), (25623,27), (28879,299), (28878,378), (426,283), (416,363), (25297,266), (7291,30), (6566,39), (7296,34), (6797,107), (7040,3), (7339,110), (28699,512)] (by decide +kernel)
private theorem r28881 : OptReplay.Span certDb 28881 28882 :=
  OptReplay.advanceRup certDb 28881 [(28868,62), (27222,115), (25623,27), (27883,83), (7328,338), (28872,291), (28880,119), (7342,370), (414,379), (480,347), (3969,363), (4035,283), (4033,299), (4030,323), (24093,275), (7291,30), (28825,42), (28851,55), (1120,107), (7339,110), (28772,71), (28853,512)] (by decide +kernel)
private theorem r28882 : OptReplay.Span certDb 28882 28883 :=
  OptReplay.advanceRup certDb 28882 [(27222,115), (25623,27), (23244,18), (7339,110), (7041,3), (1050,127), (7267,6), (7330,94), (17282,15), (6755,31), (6753,39), (6690,103), (16554,122), (13938,42), (7336,98), (6400,512)] (by decide +kernel)
private theorem r28883 : OptReplay.Span certDb 28883 28884 :=
  OptReplay.advanceRup certDb 28883 [(27222,115), (7342,370), (414,379), (480,347), (24093,275), (7482,322), (3993,355), (649,259), (4032,267), (3968,363), (28882,106), (1120,43), (6798,19), (6797,35), (23543,99), (7286,22), (7296,38), (7336,102), (6899,512)] (by decide +kernel)
private theorem r28884 : OptReplay.Span certDb 28884 28885 :=
  OptReplay.advanceRup certDb 28884 [(1120,43), (6798,19), (6797,35), (7296,38), (6566,31), (1193,71), (6567,23), (23791,78), (7291,282), (7286,274), (6555,47), (5036,299), (7305,512)] (by decide +kernel)
private theorem r28885 : OptReplay.Span certDb 28885 28886 :=
  OptReplay.advanceRup certDb 28885 [(6566,31), (6490,111), (1193,71), (23791,78), (7291,282), (7339,362), (6555,47), (6878,103), (7305,298), (7336,354), (4360,512)] (by decide +kernel)
private theorem r28886 : OptReplay.Span certDb 28886 28887 :=
  OptReplay.advanceRup certDb 28886 [(652,259), (5037,267), (4649,355), (7267,6), (13938,14), (7336,102), (23785,512)] (by decide +kernel)
private theorem r28887 : OptReplay.Span certDb 28887 28888 :=
  OptReplay.advanceRup certDb 28887 [(28886,299), (7305,46), (6512,103), (6565,15), (7336,354), (13938,266), (25706,512)] (by decide +kernel)
private theorem r28888 : OptReplay.Span certDb 28888 28889 :=
  OptReplay.advanceRup certDb 28888 [(23543,99), (28885,39), (28887,283), (7291,30), (7472,274), (6513,103), (6568,15), (7336,354), (13938,266), (3540,379), (24936,298), (5038,512)] (by decide +kernel)
private theorem r28889 : OptReplay.Span certDb 28889 28890 :=
  OptReplay.advanceRup certDb 28889 [(27222,115), (25623,27), (28883,118), (28884,107), (23244,18), (7041,3), (28888,42), (1191,11), (7038,35), (7296,38), (6566,31), (6490,111), (1193,71), (6567,23), (1201,55), (1090,15), (23791,78), (7291,282), (6878,103), (13967,354), (3995,371), (4651,275), (25706,267), (16570,512)] (by decide +kernel)
private theorem r28890 : OptReplay.Span certDb 28890 28891 :=
  OptReplay.advanceRup certDb 28890 [(7339,362), (13939,322), (16570,370), (3968,512)] (by decide +kernel)
private theorem r28891 : OptReplay.Span certDb 28891 28892 :=
  OptReplay.advanceRup certDb 28891 [(5036,299), (3583,379), (13983,512)] (by decide +kernel)
private theorem r28892 : OptReplay.Span certDb 28892 28893 :=
  OptReplay.advanceRup certDb 28892 [(1200,47), (1089,23), (6219,127), (6489,111), (6559,71), (6563,15), (28891,275), (13939,322), (28890,266), (5022,512)] (by decide +kernel)
private theorem r28893 : OptReplay.Span certDb 28893 28894 :=
  OptReplay.advanceRup certDb 28893 [(7328,338), (28892,55), (6512,47), (6509,71), (1046,127), (6514,23), (7308,78), (28891,275), (1106,111), (6508,15), (13939,322), (28890,266), (5022,512)] (by decide +kernel)
private theorem r28894 : OptReplay.Span certDb 28894 28895 :=
  OptReplay.advanceRup certDb 28894 [(7038,35), (1191,11), (23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (7328,338), (28892,55), (28893,103), (13967,354), (568,323), (4648,299), (3995,371), (573,259), (418,379), (4651,275), (7267,6), (28870,23), (28871,46), (13939,70), (7197,512)] (by decide +kernel)
private theorem r28895 : OptReplay.Span certDb 28895 28896 :=
  OptReplay.advanceRup certDb 28895 [(23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (7328,338), (7038,35), (28894,283), (7291,30), (7472,274), (22087,259), (6513,103), (4650,355), (7267,6), (13967,54), (6572,512)] (by decide +kernel)
private theorem r28896 : OptReplay.Span certDb 28896 28897 :=
  OptReplay.advanceRup certDb 28896 [(7328,338), (28893,103), (7336,354), (568,323), (4648,299), (573,259), (418,379), (4651,275), (7305,46), (7267,6), (28870,23), (13939,70), (7197,512)] (by decide +kernel)
private theorem r28897 : OptReplay.Span certDb 28897 28898 :=
  OptReplay.advanceRup certDb 28897 [(27222,115), (25623,27), (27883,83), (7328,338), (28868,62), (28881,315), (28889,290), (23244,18), (7041,3), (28895,43), (23543,99), (7307,122), (6426,11), (28896,283), (7291,30), (7472,274), (6513,103), (4650,355), (7336,512)] (by decide +kernel)
private theorem r28898 : OptReplay.Span certDb 28898 28899 :=
  OptReplay.advanceRup certDb 28898 [(27222,115), (25623,27), (27883,83), (4648,299), (4641,331), (4650,275), (3539,379), (572,259), (28869,54), (28864,512)] (by decide +kernel)
private theorem r28899 : OptReplay.Span certDb 28899 28900 :=
  OptReplay.advanceRup certDb 28899 [(27222,115), (25623,27), (27883,83), (7328,338), (28868,62), (28881,315), (28889,290), (28897,106), (20467,123), (26203,11), (1120,43), (6798,19), (23543,99), (26204,2), (28898,355), (7336,102), (6513,31), (6512,47), (6514,23), (7291,282), (7305,298), (7286,274), (5036,512)] (by decide +kernel)
private theorem r28900 : OptReplay.Span certDb 28900 28901 :=
  OptReplay.advanceRup certDb 28900 [(507,367), (665,303), (27222,115), (25623,27), (27883,83), (1158,67), (28024,263), (7497,382), (3217,375), (3274,359), (3303,343), (28760,307), (28819,287), (28818,87), (7328,338), (28849,326), (5082,295), (5085,279), (28868,62), (28881,315), (28889,290), (28899,119), (7342,370), (414,379), (4038,259), (19548,362), (4036,299), (3973,331), (23671,275), (475,355), (28766,3), (7269,18), (7267,6), (6798,107), (23623,127), (7330,94), (13983,46), (7004,512)] (by decide +kernel)
private theorem r28901 : OptReplay.Span certDb 28901 28902 :=
  OptReplay.advanceRup certDb 28901 [(7345,126), (7492,362), (1050,111), (6315,79), (25142,95), (26622,371), (13985,330), (13990,346), (4373,512)] (by decide +kernel)
private theorem r28902 : OptReplay.Span certDb 28902 28903 :=
  OptReplay.advanceRup certDb 28902 [(28901,378), (414,371), (25298,347), (3598,323), (13990,94), (7319,70), (26696,512)] (by decide +kernel)
private theorem r28903 : OptReplay.Span certDb 28903 28904 :=
  OptReplay.advanceRup certDb 28903 [(7472,282), (28902,512)] (by decide +kernel)
private theorem r28904 : OptReplay.Span certDb 28904 28905 :=
  OptReplay.advanceRup certDb 28904 [(5006,331), (3578,379), (13985,78), (7345,126), (6315,512)] (by decide +kernel)
private theorem r28905 : OptReplay.Span certDb 28905 28906 :=
  OptReplay.advanceRup certDb 28905 [(28903,298), (647,331), (423,379), (13985,78), (7345,126), (6315,512)] (by decide +kernel)
private theorem r28906 : OptReplay.Span certDb 28906 28907 :=
  OptReplay.advanceRup certDb 28906 [(1158,67), (7336,98), (6389,123), (28904,315), (28905,512)] (by decide +kernel)
private theorem r28907 : OptReplay.Span certDb 28907 28908 :=
  OptReplay.advanceRup certDb 28907 [(1158,67), (568,323), (4648,299), (4627,347), (7319,70), (7305,42), (25253,111), (26696,95), (6415,123), (7339,362), (13990,370), (475,512)] (by decide +kernel)
private theorem r28908 : OptReplay.Span certDb 28908 28909 :=
  OptReplay.advanceRup certDb 28908 [(27883,83), (7328,338), (1158,67), (7312,54), (1200,47), (28828,103), (28907,355), (7336,98), (28906,274), (6389,123), (6916,35), (26612,30), (4852,347), (24037,371), (26634,70), (13990,94), (26696,512)] (by decide +kernel)
private theorem r28909 : OptReplay.Span certDb 28909 28910 :=
  OptReplay.advanceRup certDb 28909 [(27883,83), (7328,338), (1158,67), (28908,306), (483,371), (651,275), (5018,323), (5030,267), (4846,347), (7463,362), (7319,70), (24264,355), (26696,95), (28687,122), (7330,126), (6389,99), (6271,103), (7336,512)] (by decide +kernel)
private theorem r28910 : OptReplay.Span certDb 28910 28911 :=
  OptReplay.advanceRup certDb 28910 [(6389,99), (6415,43), (7336,102), (13971,38), (7305,46), (28826,79), (6898,31), (1152,95), (1216,15), (7282,512)] (by decide +kernel)
private theorem r28911 : OptReplay.Span certDb 28911 28912 :=
  OptReplay.advanceRup certDb 28911 [(651,275), (483,371), (23244,18), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (7307,42), (7038,35), (7296,38), (28688,363), (1152,95), (7463,266), (13990,346), (4848,512)] (by decide +kernel)
private theorem r28912 : OptReplay.Span certDb 28912 28913 :=
  OptReplay.advanceRup certDb 28912 [(27222,115), (25623,27), (23244,18), (7037,51), (28909,291), (27883,83), (7328,338), (483,371), (650,299), (28911,122), (6389,99), (6415,43), (28910,354), (13971,38), (7305,46), (571,283), (1193,71), (23558,31), (7291,512)] (by decide +kernel)
private theorem r28913 : OptReplay.Span certDb 28913 28914 :=
  OptReplay.advanceRup certDb 28913 [(27222,115), (25623,27), (27883,83), (7328,338), (23244,18), (7037,51), (28909,291), (28912,307), (7312,54), (1200,47), (1201,39), (28828,103), (7296,34), (6916,99), (7038,43), (7336,354), (13971,370), (28825,282), (7305,298), (4649,512)] (by decide +kernel)
private theorem r28914 : OptReplay.Span certDb 28914 28915 :=
  OptReplay.advanceRup certDb 28914 [(7328,338), (1152,95), (1193,71), (7330,126), (7319,322), (1057,47), (6275,103), (606,347), (7305,298), (7336,354), (13990,370), (3994,512)] (by decide +kernel)
private theorem r28915 : OptReplay.Span certDb 28915 28916 :=
  OptReplay.advanceRup certDb 28915 [(4648,299), (3539,379), (7305,46), (7345,126), (1057,512)] (by decide +kernel)
private theorem r28916 : OptReplay.Span certDb 28916 28917 :=
  OptReplay.advanceRup certDb 28916 [(27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (28913,106), (20467,123), (1120,43), (6797,35), (23543,99), (28914,39), (7296,290), (28915,355), (7336,102), (28826,79), (28828,55), (7308,46), (1057,127), (6887,71), (23558,31), (7345,378), (7319,322), (7291,282), (3598,512)] (by decide +kernel)
private theorem r28917 : OptReplay.Span certDb 28917 28918 :=
  OptReplay.advanceRup certDb 28917 [(20467,123), (1120,43), (6798,19), (28884,290), (23543,99), (28915,355), (7336,102), (6513,31), (6512,47), (6514,23), (7291,282), (7305,298), (7286,274), (5036,512)] (by decide +kernel)
private theorem r28918 : OptReplay.Span certDb 28918 28919 :=
  OptReplay.advanceRup certDb 28918 [(6513,31), (6509,71), (1081,55), (7291,282), (7319,322), (7312,306), (5019,512)] (by decide +kernel)
private theorem r28919 : OptReplay.Span certDb 28919 28920 :=
  OptReplay.advanceRup certDb 28919 [(26617,30), (26634,512)] (by decide +kernel)
private theorem r28920 : OptReplay.Span certDb 28920 28921 :=
  OptReplay.advanceRup certDb 28920 [(1158,67), (28918,103), (27883,83), (7336,98), (6389,123), (6916,35), (28919,70), (6559,55), (6215,127), (7312,306), (7345,378), (3580,512)] (by decide +kernel)
private theorem r28921 : OptReplay.Span certDb 28921 28922 :=
  OptReplay.advanceRup certDb 28921 [(1158,67), (28920,354), (568,323), (4627,347), (7319,70), (6559,55), (28772,111), (7312,306), (7339,362), (24264,512)] (by decide +kernel)
private theorem r28922 : OptReplay.Span certDb 28922 28923 :=
  OptReplay.advanceRup certDb 28922 [(1193,39), (6559,55), (28772,111), (7296,34), (7312,306), (7339,362), (6916,99), (4348,355), (7336,512)] (by decide +kernel)
private theorem r28923 : OptReplay.Span certDb 28923 28924 :=
  OptReplay.advanceRup certDb 28923 [(27883,83), (1158,67), (7336,98), (6389,123), (6916,35), (28919,512)] (by decide +kernel)
private theorem r28924 : OptReplay.Span certDb 28924 28925 :=
  OptReplay.advanceRup certDb 28924 [(27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (28916,118), (28917,107), (23244,18), (7037,51), (28918,103), (28921,291), (28922,71), (7319,322), (28923,354), (4646,283), (526,363), (4644,307), (7291,30), (7339,110), (7312,54), (6492,512)] (by decide +kernel)
private theorem r28925 : OptReplay.Span certDb 28925 28926 :=
  OptReplay.advanceRup certDb 28925 [(4646,283), (526,363), (4644,307), (7291,30), (7339,110), (7312,54), (6492,512)] (by decide +kernel)
private theorem r28926 : OptReplay.Span certDb 28926 28927 :=
  OptReplay.advanceRup certDb 28926 [(7037,51), (6798,107), (27883,83), (1158,67), (7319,322), (24629,275), (28925,355), (28923,102), (1081,55), (7312,306), (5015,315), (25618,378), (13961,22), (28352,512)] (by decide +kernel)
private theorem r28927 : OptReplay.Span certDb 28927 28928 :=
  OptReplay.advanceRup certDb 28927 [(651,275), (5015,315), (25618,378), (13961,22), (28352,512)] (by decide +kernel)
private theorem r28928 : OptReplay.Span certDb 28928 28929 :=
  OptReplay.advanceRup certDb 28928 [(27883,83), (1158,67), (651,275), (646,331), (28927,323), (7504,362), (4389,315), (28687,122), (13961,22), (6389,99), (6510,103), (7336,512)] (by decide +kernel)
private theorem r28929 : OptReplay.Span certDb 28929 28930 :=
  OptReplay.advanceRup certDb 28929 [(1158,67), (28928,307), (7312,54), (23457,79), (1089,23), (1081,103), (6486,111), (13985,330), (7339,362), (4383,315), (4384,275), (13961,512)] (by decide +kernel)
private theorem r28930 : OptReplay.Span certDb 28930 28931 :=
  OptReplay.advanceRup certDb 28930 [(1089,23), (1088,39), (6486,111), (6561,7), (7339,362), (4350,275), (4351,259), (13961,314), (4353,291), (4354,283), (416,379), (7296,34), (7291,30), (6916,99), (6224,127), (13946,512)] (by decide +kernel)
private theorem r28931 : OptReplay.Span certDb 28931 28932 :=
  OptReplay.advanceRup certDb 28931 [(27883,83), (7328,338), (6798,107), (7037,51), (28926,70), (28929,354), (28930,55), (7312,306), (4647,259), (4348,363), (3538,379), (7339,110), (26674,291), (1045,127), (6488,7), (20440,39), (7296,34), (13946,98), (6916,512)] (by decide +kernel)
private theorem r28932 : OptReplay.Span certDb 28932 28933 :=
  OptReplay.advanceRup certDb 28932 [(1045,127), (20440,39), (7345,378), (7296,290), (3539,512)] (by decide +kernel)
private theorem r28933 : OptReplay.Span certDb 28933 28934 :=
  OptReplay.advanceRup certDb 28933 [(423,299), (3539,291), (3579,275), (7305,46), (7296,38), (7286,22), (6574,512)] (by decide +kernel)
private theorem r28934 : OptReplay.Span certDb 28934 28935 :=
  OptReplay.advanceRup certDb 28934 [(28933,379), (7345,126), (6217,23), (6216,39), (7286,274), (7296,290), (5027,512)] (by decide +kernel)
private theorem r28935 : OptReplay.Span certDb 28935 28936 :=
  OptReplay.advanceRup certDb 28935 [(7328,338), (28932,111), (28934,315), (13979,362), (4350,275), (4348,307), (525,331), (7286,22), (13977,78), (6552,512)] (by decide +kernel)
private theorem r28936 : OptReplay.Span certDb 28936 28937 :=
  OptReplay.advanceRup certDb 28936 [(7328,338), (28935,355), (7336,102), (1046,127), (1131,39), (1107,111), (6510,23), (7345,378), (7296,290), (7286,274), (3578,315), (3514,363), (13979,512)] (by decide +kernel)
private theorem r28937 : OptReplay.Span certDb 28937 28938 :=
  OptReplay.advanceRup certDb 28937 [(1046,127), (6517,31), (7345,378), (7291,282), (3576,512)] (by decide +kernel)
private theorem r28938 : OptReplay.Span certDb 28938 28939 :=
  OptReplay.advanceRup certDb 28938 [(7319,322), (24629,275), (7286,22), (1079,111), (28937,103), (7336,354), (7321,78), (4646,283), (6558,31), (7291,512)] (by decide +kernel)
private theorem r28939 : OptReplay.Span certDb 28939 28940 :=
  OptReplay.advanceRup certDb 28939 [(28924,63), (27222,115), (25623,27), (27883,83), (7328,338), (1158,67), (28931,19), (23222,99), (7269,2), (28816,43), (6416,123), (7040,35), (28938,70), (28936,54), (1089,23), (1081,103), (1088,39), (7286,274), (7336,354), (7296,290), (4650,512)] (by decide +kernel)
private theorem r28940 : OptReplay.Span certDb 28940 28941 :=
  OptReplay.advanceRup certDb 28940 [(4651,283), (24629,323), (4650,291), (3540,379), (7291,30), (7319,70), (7296,38), (7345,126), (6321,512)] (by decide +kernel)
private theorem r28941 : OptReplay.Span certDb 28941 28942 :=
  OptReplay.advanceRup certDb 28941 [(7208,31), (7206,47), (7291,282), (7305,298), (4649,512)] (by decide +kernel)
private theorem r28942 : OptReplay.Span certDb 28942 28943 :=
  OptReplay.advanceRup certDb 28942 [(28941,39), (7296,290), (4648,299), (3539,379), (7305,46), (7345,126), (24876,102), (6272,512)] (by decide +kernel)
private theorem r28943 : OptReplay.Span certDb 28943 28944 :=
  OptReplay.advanceRup certDb 28943 [(27883,83), (1158,67), (7040,35), (7039,43), (7041,19), (28940,275), (7286,22), (28942,71), (7319,322), (606,347), (568,291), (3993,371), (4646,283), (4645,299), (7296,38), (13990,94), (7291,30), (7305,46), (7013,512)] (by decide +kernel)
private theorem r28944 : OptReplay.Span certDb 28944 28945 :=
  OptReplay.advanceRup certDb 28944 [(7319,322), (26617,30), (26636,512)] (by decide +kernel)
private theorem r28945 : OptReplay.Span certDb 28945 28946 :=
  OptReplay.advanceRup certDb 28945 [(1151,95), (6321,127), (7330,512)] (by decide +kernel)
private theorem r28946 : OptReplay.Span certDb 28946 28947 :=
  OptReplay.advanceRup certDb 28946 [(7328,338), (26654,323), (26655,103), (28945,39), (7296,290), (7299,54), (4627,347), (6994,95), (6744,111), (13990,370), (7339,362), (475,512)] (by decide +kernel)
private theorem r28947 : OptReplay.Span certDb 28947 28948 :=
  OptReplay.advanceRup certDb 28947 [(27883,83), (7328,338), (1158,67), (28943,3), (7269,18), (7270,98), (6798,107), (7037,51), (6916,35), (28940,275), (28944,70), (28946,31), (7291,282), (3995,371), (418,379), (4646,323), (4628,347), (13990,94), (7345,126), (24616,23), (1151,39), (6236,111), (13961,314), (7296,290), (7339,362), (4353,512)] (by decide +kernel)
private theorem r28948 : OptReplay.Span certDb 28948 28949 :=
  OptReplay.advanceRup certDb 28948 [(7291,282), (571,307), (573,259), (4649,299), (27608,15), (7312,54), (7305,46), (20405,79), (6993,95), (7282,512)] (by decide +kernel)
private theorem r28949 : OptReplay.Span certDb 28949 28950 :=
  OptReplay.advanceRup certDb 28949 [(6248,111), (18292,54), (6329,47), (7339,362), (7305,298), (4349,512)] (by decide +kernel)
private theorem r28950 : OptReplay.Span certDb 28950 28951 :=
  OptReplay.advanceRup certDb 28950 [(7328,338), (28948,30), (28949,127), (7330,94), (26678,15), (6998,23), (6718,111), (7281,512)] (by decide +kernel)
private theorem r28951 : OptReplay.Span certDb 28951 28952 :=
  OptReplay.advanceRup certDb 28951 [(27883,83), (7328,338), (1158,67), (28947,122), (6389,99), (20467,107), (6415,43), (6414,51), (28950,71), (7319,322), (568,291), (3993,371), (526,363), (4645,299), (13971,38), (7339,110), (7305,46), (22804,512)] (by decide +kernel)
private theorem r28952 : OptReplay.Span certDb 28952 28953 :=
  OptReplay.advanceRup certDb 28952 [(645,331), (24629,275), (1106,79), (25996,31), (7291,282), (5019,307), (5017,315), (7312,54), (13961,22), (6701,512)] (by decide +kernel)
private theorem r28953 : OptReplay.Span certDb 28953 28954 :=
  OptReplay.advanceRup certDb 28953 [(649,259), (1158,67), (6389,99), (20467,107), (6415,43), (6414,51), (7336,102), (28952,111), (7339,362), (4387,299), (3512,379), (4386,307), (7305,46), (7312,54), (6902,7), (6277,127), (13946,512)] (by decide +kernel)
private theorem r28954 : OptReplay.Span certDb 28954 28955 :=
  OptReplay.advanceRup certDb 28954 [(27222,115), (25623,27), (27883,83), (1158,67), (7287,18), (6798,107), (7307,42), (28923,102), (7038,35), (26643,31), (26617,512)] (by decide +kernel)
private theorem r28955 : OptReplay.Span certDb 28955 28956 :=
  OptReplay.advanceRup certDb 28955 [(24629,275), (7286,22), (7291,282), (5019,307), (5017,315), (3576,379), (16586,54), (7345,126), (6278,512)] (by decide +kernel)
private theorem r28956 : OptReplay.Span certDb 28956 28957 :=
  OptReplay.advanceRup certDb 28956 [(27222,115), (25623,27), (28924,63), (28939,119), (28951,355), (27883,83), (7328,338), (1158,67), (7319,322), (24629,275), (28953,123), (28954,50), (7037,19), (7036,35), (23222,99), (7286,22), (7336,102), (28955,30), (1052,127), (6908,39), (7345,378), (7296,290), (3575,512)] (by decide +kernel)
private theorem r28957 : OptReplay.Span certDb 28957 28958 :=
  OptReplay.advanceRup certDb 28957 [(24629,275), (28955,30), (7286,22), (6892,512)] (by decide +kernel)
private theorem r28958 : OptReplay.Span certDb 28958 28959 :=
  OptReplay.advanceRup certDb 28958 [(1052,127), (6860,95), (7330,512)] (by decide +kernel)
private theorem r28959 : OptReplay.Span certDb 28959 28960 :=
  OptReplay.advanceRup certDb 28959 [(1128,79), (7328,338), (7330,94), (7345,378), (6859,55), (424,259), (3572,331), (26663,307), (13977,512)] (by decide +kernel)
private theorem r28960 : OptReplay.Span certDb 28960 28961 :=
  OptReplay.advanceRup certDb 28960 [(27222,115), (25623,27), (27883,83), (7328,338), (7037,19), (1189,43), (23222,99), (7336,102), (28957,323), (28958,31), (7291,282), (28959,126), (6273,23), (6272,47), (7286,274), (7305,298), (5036,512)] (by decide +kernel)
private theorem r28961 : OptReplay.Span certDb 28961 28962 :=
  OptReplay.advanceRup certDb 28961 [(26640,30), (28958,512)] (by decide +kernel)
private theorem r28962 : OptReplay.Span certDb 28962 28963 :=
  OptReplay.advanceRup certDb 28962 [(7328,338), (28945,39), (7296,290), (7299,54), (6994,95), (6744,111), (7330,126), (7339,362), (6314,79), (13985,330), (3967,371), (4373,347), (13990,512)] (by decide +kernel)
private theorem r28963 : OptReplay.Span certDb 28963 28964 :=
  OptReplay.advanceRup certDb 28963 [(26621,315), (13961,22), (26623,330), (7204,39), (6252,111), (4028,371), (7296,290), (7339,362), (13990,346), (4373,512)] (by decide +kernel)
private theorem r28964 : OptReplay.Span certDb 28964 28965 :=
  OptReplay.advanceRup certDb 28964 [(26641,307), (7312,54), (28963,94), (6287,23), (1147,79), (6236,111), (13961,314), (13985,330), (7339,362), (4396,512)] (by decide +kernel)
private theorem r28965 : OptReplay.Span certDb 28965 28966 :=
  OptReplay.advanceRup certDb 28965 [(28956,70), (27222,115), (25623,27), (28924,63), (28939,119), (28951,355), (27883,83), (7328,338), (1158,67), (28960,51), (7287,18), (6798,107), (7307,42), (7038,35), (28961,103), (28962,31), (26612,275), (7291,282), (28964,127), (7330,94), (7345,378), (1147,79), (3572,331), (13985,512)] (by decide +kernel)
private theorem r28966 : OptReplay.Span certDb 28966 28967 :=
  OptReplay.advanceRup certDb 28966 [(28958,31), (7291,282), (1107,111), (7330,94), (7309,46), (6859,55), (6997,7), (7312,306), (25682,512)] (by decide +kernel)
private theorem r28967 : OptReplay.Span certDb 28967 28968 :=
  OptReplay.advanceRup certDb 28967 [(28900,318), (5091,295), (5087,311), (5074,327), (3321,383), (5092,279), (587,351), (507,367), (665,303), (27222,115), (25623,27), (27883,83), (7515,374), (28691,359), (7328,338), (3841,287), (28924,63), (28939,119), (28951,355), (28956,70), (28965,122), (6389,99), (20467,107), (6415,43), (6414,51), (7336,102), (1107,111), (28958,31), (7339,362), (7291,282), (28966,126), (6273,23), (6272,47), (7305,298), (5036,275), (5025,315), (13961,512)] (by decide +kernel)
private theorem r28968 : OptReplay.Span certDb 28968 28969 :=
  OptReplay.advanceRup certDb 28968 [(6248,111), (18292,54), (6329,47), (7339,362), (7305,298), (3984,512)] (by decide +kernel)
private theorem r28969 : OptReplay.Span certDb 28969 28970 :=
  OptReplay.advanceRup certDb 28969 [(19080,7), (7267,258), (28968,31), (7291,282), (3986,363), (4064,307), (7339,110), (7312,54), (1107,103), (1108,79), (23493,47), (13985,330), (7305,298), (5164,512)] (by decide +kernel)
private theorem r28970 : OptReplay.Span certDb 28970 28971 :=
  OptReplay.advanceRup certDb 28970 [(1147,79), (1107,103), (6718,31), (6717,47), (7273,6), (13985,330), (7305,298), (1195,23), (4048,275), (5152,315), (13961,512)] (by decide +kernel)
private theorem r28971 : OptReplay.Span certDb 28971 28972 :=
  OptReplay.advanceRup certDb 28971 [(28970,111), (7339,362), (7309,46), (3982,307), (6993,55), (7312,512)] (by decide +kernel)
private theorem r28972 : OptReplay.Span certDb 28972 28973 :=
  OptReplay.advanceRup certDb 28972 [(1151,39), (6860,103), (6994,55), (7299,512)] (by decide +kernel)
private theorem r28973 : OptReplay.Span certDb 28973 28974 :=
  OptReplay.advanceRup certDb 28973 [(1158,67), (20467,107), (6415,43), (6416,3), (6414,51), (28969,127), (7330,94), (28972,31), (26696,63), (7291,282), (28971,512)] (by decide +kernel)
private theorem r28974 : OptReplay.Span certDb 28974 28975 :=
  OptReplay.advanceRup certDb 28974 [(6797,107), (7038,43), (7307,512)] (by decide +kernel)
private theorem r28975 : OptReplay.Span certDb 28975 28976 :=
  OptReplay.advanceRup certDb 28975 [(3500,379), (4069,259), (7345,126), (7267,6), (19080,512)] (by decide +kernel)
private theorem r28976 : OptReplay.Span certDb 28976 28977 :=
  OptReplay.advanceRup certDb 28976 [(28974,35), (23244,18), (7041,3), (28975,291), (7296,38), (1151,95), (20440,111), (24938,7), (7339,362), (7267,258), (3986,512)] (by decide +kernel)
private theorem r28977 : OptReplay.Span certDb 28977 28978 :=
  OptReplay.advanceRup certDb 28977 [(3986,363), (5164,331), (21313,315), (13979,512)] (by decide +kernel)
private theorem r28978 : OptReplay.Span certDb 28978 28979 :=
  OptReplay.advanceRup certDb 28978 [(1193,63), (1151,95), (20440,111), (7330,126), (24938,7), (6319,47), (7305,298), (28977,259), (13944,338), (4035,315), (3970,363), (13979,512)] (by decide +kernel)
private theorem r28979 : OptReplay.Span certDb 28979 28980 :=
  OptReplay.advanceRup certDb 28979 [(28974,35), (1158,67), (28976,106), (1120,43), (6798,19), (28978,39), (7296,290), (3500,379), (23671,275), (4069,259), (7345,126), (7286,22), (19080,7), (6320,47), (13944,338), (7305,298), (19548,362), (3970,512)] (by decide +kernel)
private theorem r28980 : OptReplay.Span certDb 28980 28981 :=
  OptReplay.advanceRup certDb 28980 [(7267,2), (7452,378), (7039,43), (3497,299), (7305,512)] (by decide +kernel)
private theorem r28981 : OptReplay.Span certDb 28981 28982 :=
  OptReplay.advanceRup certDb 28981 [(27222,115), (25623,27), (27883,83), (7342,370), (28973,123), (28974,35), (28979,283), (7291,30), (28945,39), (28958,103), (28972,95), (7296,290), (7299,54), (7330,126), (20410,7), (6329,47), (28980,258), (3501,379), (4038,339), (23562,314), (16626,346), (612,512)] (by decide +kernel)
private theorem r28982 : OptReplay.Span certDb 28982 28983 :=
  OptReplay.advanceRup certDb 28982 [(3501,379), (23562,314), (7345,126), (708,307), (1046,103), (6224,55), (13967,512)] (by decide +kernel)
private theorem r28983 : OptReplay.Span certDb 28983 28984 :=
  OptReplay.advanceRup certDb 28983 [(1158,67), (7312,50), (13967,102), (7037,19), (1135,7), (13944,512)] (by decide +kernel)
private theorem r28984 : OptReplay.Span certDb 28984 28985 :=
  OptReplay.advanceRup certDb 28984 [(25623,27), (7291,30), (28982,259), (7452,378), (414,339), (3487,323), (3491,315), (27422,307), (28383,363), (28983,54), (6559,63), (6486,111), (13979,42), (7339,106), (1120,512)] (by decide +kernel)
private theorem r28985 : OptReplay.Span certDb 28985 28986 :=
  OptReplay.advanceRup certDb 28985 [(28974,35), (27222,115), (28984,282), (28976,106), (3500,379), (4068,275), (6798,19), (7345,126), (7286,22), (6217,512)] (by decide +kernel)
private theorem r28986 : OptReplay.Span certDb 28986 28987 :=
  OptReplay.advanceRup certDb 28986 [(28974,35), (27222,115), (1158,67), (28985,291), (7296,38), (1088,55), (6551,79), (1151,95), (1131,103), (6216,127), (24938,7), (13967,306), (7345,378), (483,339), (3482,331), (3496,259), (13944,18), (13985,106), (6798,512)] (by decide +kernel)
private theorem r28987 : OptReplay.Span certDb 28987 28988 :=
  OptReplay.advanceRup certDb 28987 [(7286,274), (651,339), (3610,259), (13944,512)] (by decide +kernel)
private theorem r28988 : OptReplay.Span certDb 28988 28989 :=
  OptReplay.advanceRup certDb 28988 [(1158,67), (7481,306), (7296,38), (1193,63), (6487,111), (1151,95), (6562,23), (6216,127), (24938,7), (7345,378), (28987,18), (6798,107), (7037,51), (7339,362), (26659,512)] (by decide +kernel)
private theorem r28989 : OptReplay.Span certDb 28989 28990 :=
  OptReplay.advanceRup certDb 28989 [(3522,363), (3609,259), (7339,110), (7267,6), (6488,512)] (by decide +kernel)
private theorem r28990 : OptReplay.Span certDb 28990 28991 :=
  OptReplay.advanceRup certDb 28990 [(1158,67), (23244,18), (7037,51), (7041,3), (28989,307), (7312,54), (1081,103), (6486,111), (6561,7), (6550,79), (7339,362), (7267,258), (13985,330), (3518,512)] (by decide +kernel)
private theorem r28991 : OptReplay.Span certDb 28991 28992 :=
  OptReplay.advanceRup certDb 28991 [(1089,55), (6510,103), (13967,512)] (by decide +kernel)
private theorem r28992 : OptReplay.Span certDb 28992 28993 :=
  OptReplay.advanceRup certDb 28992 [(3526,259), (3514,339), (13944,512)] (by decide +kernel)
private theorem r28993 : OptReplay.Span certDb 28993 28994 :=
  OptReplay.advanceRup certDb 28993 [(3579,339), (3602,259), (13944,512)] (by decide +kernel)
private theorem r28994 : OptReplay.Span certDb 28994 28995 :=
  OptReplay.advanceRup certDb 28994 [(6559,55), (6509,103), (13967,512)] (by decide +kernel)
private theorem r28995 : OptReplay.Span certDb 28995 28996 :=
  OptReplay.advanceRup certDb 28995 [(6486,55), (1107,103), (13967,512)] (by decide +kernel)
private theorem r28996 : OptReplay.Span certDb 28996 28997 :=
  OptReplay.advanceRup certDb 28996 [(28991,23), (7286,274), (25623,27), (1158,67), (3579,339), (426,283), (3602,259), (28993,6), (7291,30), (28983,54), (6561,512)] (by decide +kernel)
private theorem r28997 : OptReplay.Span certDb 28997 28998 :=
  OptReplay.advanceRup certDb 28997 [(25623,27), (1158,67), (28991,23), (7286,274), (28994,63), (28995,111), (28996,315), (13979,362), (3526,259), (3527,283), (3514,339), (28992,6), (7291,30), (6561,55), (28983,512)] (by decide +kernel)
private theorem r28998 : OptReplay.Span certDb 28998 28999 :=
  OptReplay.advanceRup certDb 28998 [(27222,115), (25623,27), (28974,35), (28986,371), (28988,290), (1158,67), (28990,106), (1120,43), (6798,19), (28997,306), (708,315), (3522,363), (3580,339), (3608,283), (3609,259), (7291,30), (13944,6), (7199,63), (6496,111), (13979,512)] (by decide +kernel)
private theorem r28999 : OptReplay.Span certDb 28999 29000 :=
  OptReplay.advanceRup certDb 28999 [(7339,106), (1120,43), (6798,19), (13979,314), (7286,274), (26703,512)] (by decide +kernel)
private theorem r29000 : OptReplay.Span certDb 29000 29001 :=
  OptReplay.advanceRup certDb 29000 [(1158,67), (4395,331), (533,275), (13985,106), (7286,18), (6798,512)] (by decide +kernel)
private theorem r29001 : OptReplay.Span certDb 29001 29002 :=
  OptReplay.advanceRup certDb 29001 [(1158,67), (6798,107), (7037,51), (7041,3), (13985,330), (13961,274), (7267,258), (4402,512)] (by decide +kernel)
private theorem r29002 : OptReplay.Span certDb 29002 29003 :=
  OptReplay.advanceRup certDb 29002 [(27222,115), (25623,27), (28974,35), (28986,371), (28988,290), (28998,379), (7345,126), (1045,111), (1046,103), (6215,63), (6217,23), (6210,79), (19080,7), (28999,362), (29000,315), (29001,19), (23222,99), (7286,274), (28816,43), (4420,307), (4423,299), (7305,46), (13967,54), (6223,512)] (by decide +kernel)
private theorem r29003 : OptReplay.Span certDb 29003 29004 :=
  OptReplay.advanceRup certDb 29003 [(476,371), (4381,347), (7512,338), (28645,512)] (by decide +kernel)
private theorem r29004 : OptReplay.Span certDb 29004 29005 :=
  OptReplay.advanceRup certDb 29004 [(27222,115), (25623,27), (1158,67), (28990,379), (29003,275), (13961,22), (1089,55), (1195,7), (6510,103), (6552,79), (6217,127), (7312,306), (16544,282), (20442,512)] (by decide +kernel)
private theorem r29005 : OptReplay.Span certDb 29005 29006 :=
  OptReplay.advanceRup certDb 29005 [(1089,55), (1195,7), (6510,103), (6552,79), (6217,127), (7312,306), (16544,282), (20442,512)] (by decide +kernel)
private theorem r29006 : OptReplay.Span certDb 29006 29007 :=
  OptReplay.advanceRup certDb 29006 [(1131,39), (6511,15), (13938,512)] (by decide +kernel)
private theorem r29007 : OptReplay.Span certDb 29007 29008 :=
  OptReplay.advanceRup certDb 29007 [(29005,23), (13961,274), (476,371), (535,267), (7481,306), (20457,283), (4398,331), (4419,299), (7305,46), (17722,7), (29006,103), (16544,126), (13985,78), (6210,512)] (by decide +kernel)
private theorem r29008 : OptReplay.Span certDb 29008 29009 :=
  OptReplay.advanceRup certDb 29008 [(476,371), (3524,307), (7481,512)] (by decide +kernel)
private theorem r29009 : OptReplay.Span certDb 29009 29010 :=
  OptReplay.advanceRup certDb 29009 [(29007,378), (29008,275), (13961,22), (1089,55), (6510,103), (6552,79), (7312,306), (13985,330), (3516,512)] (by decide +kernel)
private theorem r29010 : OptReplay.Span certDb 29010 29011 :=
  OptReplay.advanceRup certDb 29010 [(27222,115), (25623,27), (1158,67), (29004,291), (29009,512)] (by decide +kernel)
private theorem r29011 : OptReplay.Span certDb 29011 29012 :=
  OptReplay.advanceRup certDb 29011 [(532,299), (7305,46), (23549,267), (416,379), (29006,103), (7450,258), (17722,7), (4416,283), (7291,30), (16544,126), (6216,39), (6232,15), (13938,512)] (by decide +kernel)
private theorem r29012 : OptReplay.Span certDb 29012 29013 :=
  OptReplay.advanceRup certDb 29012 [(533,275), (416,379), (23549,267), (29005,23), (29011,290), (3979,371), (4414,259), (708,307), (16570,14), (7267,6), (7312,54), (25129,512)] (by decide +kernel)
private theorem r29013 : OptReplay.Span certDb 29013 29014 :=
  OptReplay.advanceRup certDb 29013 [(27222,115), (25623,27), (1158,67), (28990,379), (4404,323), (4421,267), (4420,275), (29005,23), (27422,371), (16570,512)] (by decide +kernel)
private theorem r29014 : OptReplay.Span certDb 29014 29015 :=
  OptReplay.advanceRup certDb 29014 [(27222,115), (25623,27), (1158,67), (29012,315), (29010,62), (1193,39), (6559,55), (6509,103), (6560,15), (6215,127), (7312,306), (29013,291), (13938,266), (26894,299), (4422,283), (7305,46), (7133,79), (7197,7), (13985,330), (7267,258), (16544,378), (3594,512)] (by decide +kernel)
private theorem r29015 : OptReplay.Span certDb 29015 29016 :=
  OptReplay.advanceRup certDb 29015 [(1158,67), (29014,110), (28772,63), (6486,55), (25642,46), (26026,330), (29010,314), (7312,306), (4394,512)] (by decide +kernel)
private theorem r29016 : OptReplay.Span certDb 29016 29017 :=
  OptReplay.advanceRup certDb 29016 [(27222,115), (25623,27), (1158,67), (28981,118), (29002,122), (6389,99), (20467,107), (6415,43), (6416,3), (6414,51), (23244,18), (6426,11), (29015,363), (7339,110), (1045,127), (6486,55), (6488,7), (25642,46), (1107,103), (1108,79), (26026,330), (7312,306), (7267,258), (20442,283), (3592,379), (16544,512)] (by decide +kernel)
private theorem r29017 : OptReplay.Span certDb 29017 29018 :=
  OptReplay.advanceRup certDb 29017 [(5237,291), (5304,267), (13938,512)] (by decide +kernel)
private theorem r29018 : OptReplay.Span certDb 29018 29019 :=
  OptReplay.advanceRup certDb 29018 [(7319,322), (1045,127), (1080,15), (1079,23), (7272,6), (6496,31), (6495,39), (6494,47), (7291,282), (7305,298), (29017,307), (7312,54), (1081,103), (6489,63), (6483,79), (28832,339), (13985,330), (22781,370), (674,267), (4049,291), (13938,512)] (by decide +kernel)
private theorem r29019 : OptReplay.Span certDb 29019 29020 :=
  OptReplay.advanceRup certDb 29019 [(1089,23), (1088,39), (7272,6), (6570,47), (6572,31), (25129,15), (7305,298), (7291,282), (4406,291), (4409,267), (13938,512)] (by decide +kernel)
private theorem r29020 : OptReplay.Span certDb 29020 29021 :=
  OptReplay.advanceRup certDb 29020 [(1135,103), (20454,79), (7321,512)] (by decide +kernel)
private theorem r29021 : OptReplay.Span certDb 29021 29022 :=
  OptReplay.advanceRup certDb 29021 [(7319,322), (29018,111), (7339,362), (29019,55), (7312,306), (4405,283), (4403,299), (7291,30), (7305,46), (23558,63), (29020,7), (7272,22), (6558,79), (6517,103), (7321,512)] (by decide +kernel)
private theorem r29022 : OptReplay.Span certDb 29022 29023 :=
  OptReplay.advanceRup certDb 29022 [(7272,22), (7267,258), (6227,127), (3521,379), (7345,512)] (by decide +kernel)
private theorem r29023 : OptReplay.Span certDb 29023 29024 :=
  OptReplay.advanceRup certDb 29023 [(29022,6), (1217,39), (6570,55), (7296,290), (7312,306), (4404,512)] (by decide +kernel)
private theorem r29024 : OptReplay.Span certDb 29024 29025 :=
  OptReplay.advanceRup certDb 29024 [(4405,283), (4404,291), (7291,30), (7296,38), (26806,512)] (by decide +kernel)
private theorem r29025 : OptReplay.Span certDb 29025 29026 :=
  OptReplay.advanceRup certDb 29025 [(29024,307), (7312,54), (1088,39), (6225,127), (7296,290), (7345,378), (3519,512)] (by decide +kernel)
private theorem r29026 : OptReplay.Span certDb 29026 29027 :=
  OptReplay.advanceRup certDb 29026 [(29023,47), (29025,7), (7272,22), (7267,258), (26753,78), (4410,283), (6558,31), (7291,512)] (by decide +kernel)
private theorem r29027 : OptReplay.Span certDb 29027 29028 :=
  OptReplay.advanceRup certDb 29027 [(1158,67), (7319,322), (27222,115), (25623,27), (23244,18), (7037,51), (7041,3), (29021,42), (7038,35), (6415,123), (29026,363), (7339,110), (1045,127), (1079,23), (7345,378), (7272,6), (6496,31), (6495,39), (7291,282), (7296,290), (3598,512)] (by decide +kernel)
private theorem r29028 : OptReplay.Span certDb 29028 29029 :=
  OptReplay.advanceRup certDb 29028 [(1045,127), (1079,23), (7345,378), (7272,6), (7286,274), (6496,31), (3599,283), (7291,512)] (by decide +kernel)
private theorem r29029 : OptReplay.Span certDb 29029 29030 :=
  OptReplay.advanceRup certDb 29029 [(6572,55), (1135,103), (26806,39), (1225,23), (13967,306), (7296,290), (7286,274), (5238,512)] (by decide +kernel)
private theorem r29030 : OptReplay.Span certDb 29030 29031 :=
  OptReplay.advanceRup certDb 29030 [(3599,379), (5242,291), (7345,126), (7296,38), (6230,512)] (by decide +kernel)
private theorem r29031 : OptReplay.Span certDb 29031 29032 :=
  OptReplay.advanceRup certDb 29031 [(29029,31), (7291,282), (29030,275), (7286,22), (1089,55), (6519,103), (6578,39), (6233,127), (13967,306), (7296,290), (7345,378), (3608,512)] (by decide +kernel)
private theorem r29032 : OptReplay.Span certDb 29032 29033 :=
  OptReplay.advanceRup certDb 29032 [(5237,307), (3598,379), (13967,102), (7345,126), (1046,512)] (by decide +kernel)
private theorem r29033 : OptReplay.Span certDb 29033 29034 :=
  OptReplay.advanceRup certDb 29033 [(1089,55), (29032,291), (7296,38), (6567,63), (23791,78), (6574,47), (6507,103), (7305,298), (13967,306), (4403,363), (709,315), (13979,512)] (by decide +kernel)
private theorem r29034 : OptReplay.Span certDb 29034 29035 :=
  OptReplay.advanceRup certDb 29034 [(1158,67), (7319,322), (27222,115), (25623,27), (29027,106), (20467,123), (1120,43), (6798,19), (6797,35), (29028,111), (29031,7), (7272,22), (29033,283), (7291,30), (6231,127), (24439,79), (6517,103), (7321,512)] (by decide +kernel)
private theorem r29035 : OptReplay.Span certDb 29035 29036 :=
  OptReplay.advanceRup certDb 29035 [(1225,7), (7319,322), (7160,47), (26633,55), (7305,298), (13967,306), (23196,339), (5236,259), (13944,512)] (by decide +kernel)
private theorem r29036 : OptReplay.Span certDb 29036 29037 :=
  OptReplay.advanceRup certDb 29036 [(1225,7), (29035,79), (7321,110), (23555,55), (6763,47), (7308,512)] (by decide +kernel)
private theorem r29037 : OptReplay.Span certDb 29037 29038 :=
  OptReplay.advanceRup certDb 29037 [(7319,322), (29036,102), (1052,127), (6908,39), (7345,378), (7296,290), (3487,512)] (by decide +kernel)
private theorem r29038 : OptReplay.Span certDb 29038 29039 :=
  OptReplay.advanceRup certDb 29038 [(7319,322), (7291,30), (29037,23), (7272,6), (7286,274), (26806,39), (4054,291), (7296,512)] (by decide +kernel)
private theorem r29039 : OptReplay.Span certDb 29039 29040 :=
  OptReplay.advanceRup certDb 29039 [(7272,6), (7286,274), (17282,15), (3599,379), (5242,291), (7281,110), (7345,126), (7296,38), (6254,512)] (by decide +kernel)
private theorem r29040 : OptReplay.Span certDb 29040 29041 :=
  OptReplay.advanceRup certDb 29040 [(7235,63), (6766,111), (27225,103), (1217,47), (7251,55), (7305,298), (13967,306), (4403,363), (709,315), (13979,512)] (by decide +kernel)
private theorem r29041 : OptReplay.Span certDb 29041 29042 :=
  OptReplay.advanceRup certDb 29041 [(5239,259), (5019,339), (13944,512)] (by decide +kernel)
private theorem r29042 : OptReplay.Span certDb 29042 29043 :=
  OptReplay.advanceRup certDb 29042 [(7296,38), (1212,47), (28591,126), (23622,63), (7250,15), (7305,298), (28977,259), (13944,338), (16556,266), (23618,512)] (by decide +kernel)
private theorem r29043 : OptReplay.Span certDb 29043 29044 :=
  OptReplay.advanceRup certDb 29043 [(7319,322), (29038,282), (7296,38), (29040,7), (29041,307), (29042,55), (13967,102), (6908,31), (6899,63), (28955,339), (13944,258), (28977,299), (3977,363), (5233,315), (28769,512)] (by decide +kernel)
private theorem r29044 : OptReplay.Span certDb 29044 29045 :=
  OptReplay.advanceRup certDb 29044 [(29038,282), (7319,322), (7296,38), (29040,7), (29041,307), (29043,110), (23555,55), (6706,103), (13967,512)] (by decide +kernel)
private theorem r29045 : OptReplay.Span certDb 29045 29046 :=
  OptReplay.advanceRup certDb 29045 [(27222,115), (7342,370), (1158,67), (7319,322), (25623,27), (27883,83), (20467,123), (26203,11), (1120,43), (6798,19), (6797,35), (29038,282), (29039,22), (29044,290), (25211,347), (3598,379), (4031,339), (4069,259), (7345,126), (16626,94), (13944,6), (6295,512)] (by decide +kernel)
private theorem r29046 : OptReplay.Span certDb 29046 29047 :=
  OptReplay.advanceRup certDb 29046 [(5237,307), (3598,379), (3976,363), (7312,54), (7345,126), (7339,110), (6252,512)] (by decide +kernel)
private theorem r29047 : OptReplay.Span certDb 29047 29048 :=
  OptReplay.advanceRup certDb 29047 [(6766,111), (7251,55), (7339,362), (7312,306), (29024,512)] (by decide +kernel)
private theorem r29048 : OptReplay.Span certDb 29048 29049 :=
  OptReplay.advanceRup certDb 29048 [(7342,370), (25623,27), (27883,83), (7297,98), (6389,123), (29046,291), (7296,38), (29047,7), (7267,258), (3489,379), (4064,307), (649,339), (4017,347), (7345,126), (7312,54), (16626,94), (6290,512)] (by decide +kernel)
private theorem r29049 : OptReplay.Span certDb 29049 29050 :=
  OptReplay.advanceRup certDb 29049 [(7267,258), (23555,111), (3977,363), (7339,512)] (by decide +kernel)
private theorem r29050 : OptReplay.Span certDb 29050 29051 :=
  OptReplay.advanceRup certDb 29050 [(29049,6), (17282,15), (7251,39), (7157,79), (6904,103), (7247,47), (13938,266), (13985,330), (7305,298), (673,512)] (by decide +kernel)
private theorem r29051 : OptReplay.Span certDb 29051 29052 :=
  OptReplay.advanceRup certDb 29051 [(29050,55), (7312,306), (4405,363), (5239,259), (4063,267), (7339,110), (7267,6), (17722,47), (6741,79), (7308,512)] (by decide +kernel)
private theorem r29052 : OptReplay.Span certDb 29052 29053 :=
  OptReplay.advanceRup certDb 29052 [(29051,290), (4043,331), (3976,363), (4069,259), (7339,110), (7267,6), (6741,79), (6709,103), (13985,512)] (by decide +kernel)
private theorem r29053 : OptReplay.Span certDb 29053 29054 :=
  OptReplay.advanceRup certDb 29053 [(7342,370), (1158,67), (29048,34), (7038,43), (29052,512)] (by decide +kernel)
private theorem r29054 : OptReplay.Span certDb 29054 29055 :=
  OptReplay.advanceRup certDb 29054 [(4043,331), (5237,307), (5242,275), (4059,315), (7312,54), (13961,62), (6733,79), (6697,103), (13985,512)] (by decide +kernel)
private theorem r29055 : OptReplay.Span certDb 29055 29056 :=
  OptReplay.advanceRup certDb 29055 [(674,267), (4050,275), (5137,315), (13938,38), (13961,62), (6753,512)] (by decide +kernel)
private theorem r29056 : OptReplay.Span certDb 29056 29057 :=
  OptReplay.advanceRup certDb 29056 [(6705,47), (27225,39), (23547,63), (7305,298), (13938,266), (4058,315), (488,275), (13961,512)] (by decide +kernel)
private theorem r29057 : OptReplay.Span certDb 29057 29058 :=
  OptReplay.advanceRup certDb 29057 [(17282,15), (7281,110), (29054,291), (29055,331), (29056,103), (13985,78), (1109,47), (6738,39), (7305,298), (7299,54), (13938,266), (6733,63), (4058,315), (488,275), (13961,512)] (by decide +kernel)
private theorem r29058 : OptReplay.Span certDb 29058 29059 :=
  OptReplay.advanceRup certDb 29058 [(7342,370), (1158,67), (7319,322), (25623,27), (29053,23), (7272,6), (17282,15), (7281,110), (29054,291), (29057,42), (7038,35), (6415,123), (7296,38), (27225,103), (27221,127), (6738,79), (7345,378), (13985,330), (3588,512)] (by decide +kernel)
private theorem r29059 : OptReplay.Span certDb 29059 29060 :=
  OptReplay.advanceRup certDb 29059 [(1158,67), (7319,322), (7272,6), (17282,15), (1135,103), (26806,39), (1059,127), (7281,110), (6740,79), (13985,330), (3481,379), (4043,291), (4045,267), (7345,122), (13938,42), (6415,512)] (by decide +kernel)
private theorem r29060 : OptReplay.Span certDb 29060 29061 :=
  OptReplay.advanceRup certDb 29060 [(27222,115), (25623,27), (1158,67), (29016,71), (7319,322), (29034,119), (7342,370), (29045,107), (23244,18), (7037,51), (7041,3), (29058,283), (7291,30), (29059,22), (1225,7), (7267,258), (29049,55), (4053,307), (7312,512)] (by decide +kernel)
private theorem r29061 : OptReplay.Span certDb 29061 29062 :=
  OptReplay.advanceRup certDb 29061 [(25742,15), (25623,27), (1079,119), (1225,31), (6766,39), (7342,370), (7291,282), (7296,34), (4009,267), (7038,43), (13938,512)] (by decide +kernel)
private theorem r29062 : OptReplay.Span certDb 29062 29063 :=
  OptReplay.advanceRup certDb 29062 [(569,259), (7267,6), (25742,15), (568,291), (412,379), (4000,315), (4001,275), (4002,267), (13961,62), (1050,127), (6753,39), (7345,122), (13938,42), (6415,512)] (by decide +kernel)
private theorem r29063 : OptReplay.Span certDb 29063 29064 :=
  OptReplay.advanceRup certDb 29063 [(526,363), (568,291), (569,259), (27222,115), (25623,27), (23244,18), (7339,110), (7037,51), (7041,3), (7267,6), (29061,23), (29062,371), (7342,118), (6496,31), (28925,339), (7291,282), (418,379), (4634,347), (7512,512)] (by decide +kernel)
private theorem r29064 : OptReplay.Span certDb 29064 29065 :=
  OptReplay.advanceRup certDb 29064 [(7272,6), (7286,274), (26806,31), (4667,283), (7291,512)] (by decide +kernel)
private theorem r29065 : OptReplay.Span certDb 29065 29066 :=
  OptReplay.advanceRup certDb 29065 [(526,363), (6578,119), (6766,111), (7235,63), (7342,370), (13979,314), (4000,512)] (by decide +kernel)
private theorem r29066 : OptReplay.Span certDb 29066 29067 :=
  OptReplay.advanceRup certDb 29066 [(27222,115), (25623,27), (1158,67), (7319,322), (569,259), (568,291), (526,363), (29063,106), (20467,123), (1120,43), (6798,19), (6797,35), (7296,38), (29064,22), (29065,7), (13944,338), (24629,275), (3993,371), (3537,379), (4645,299), (7463,266), (7345,126), (7305,46), (28374,512)] (by decide +kernel)
private theorem r29067 : OptReplay.Span certDb 29067 29068 :=
  OptReplay.advanceRup certDb 29067 [(27222,115), (25623,27), (6562,119), (28945,31), (7342,370), (7291,282), (28979,512)] (by decide +kernel)
private theorem r29068 : OptReplay.Span certDb 29068 29069 :=
  OptReplay.advanceRup certDb 29068 [(6797,35), (6798,19), (1120,43), (20467,123), (27222,115), (25623,27), (1158,67), (1195,7), (29067,39), (7296,290), (19424,379), (572,259), (7345,126), (13944,338), (6217,119), (28942,512)] (by decide +kernel)
private theorem r29069 : OptReplay.Span certDb 29069 29070 :=
  OptReplay.advanceRup certDb 29069 [(572,259), (4674,315), (4683,283), (4362,363), (13944,6), (7291,30), (6749,111), (7199,63), (13979,512)] (by decide +kernel)
private theorem r29070 : OptReplay.Span certDb 29070 29071 :=
  OptReplay.advanceRup certDb 29070 [(27222,115), (25623,27), (1158,67), (20467,123), (1120,43), (6798,19), (6797,35), (29068,23), (7286,274), (28940,339), (29069,291), (7296,38), (1193,63), (1151,95), (20440,111), (24938,7), (13944,258), (4675,315), (4366,363), (13979,512)] (by decide +kernel)
private theorem r29071 : OptReplay.Span certDb 29071 29072 :=
  OptReplay.advanceRup certDb 29071 [(1193,63), (1151,95), (20440,111), (24938,7), (7339,362), (7267,258), (4355,315), (4366,275), (13961,512)] (by decide +kernel)
private theorem r29072 : OptReplay.Span certDb 29072 29073 :=
  OptReplay.advanceRup certDb 29072 [(475,371), (4355,315), (4367,267), (4361,299), (4366,275), (7342,118), (13938,14), (7305,46), (13961,62), (6565,512)] (by decide +kernel)
private theorem r29073 : OptReplay.Span certDb 29073 29074 :=
  OptReplay.advanceRup certDb 29073 [(7296,34), (7038,43), (25623,27), (573,283), (7291,30), (29072,363), (7339,110), (28850,55), (6748,15), (7312,306), (13938,266), (4680,512)] (by decide +kernel)
private theorem r29074 : OptReplay.Span certDb 29074 29075 :=
  OptReplay.advanceRup certDb 29074 [(6488,119), (6746,47), (7342,370), (7305,298), (4006,512)] (by decide +kernel)
private theorem r29075 : OptReplay.Span certDb 29075 29076 :=
  OptReplay.advanceRup certDb 29075 [(7296,34), (7038,43), (29073,259), (7267,6), (22137,15), (13938,266), (29074,111), (7339,362), (7281,118), (4358,307), (6561,55), (7312,512)] (by decide +kernel)
private theorem r29076 : OptReplay.Span certDb 29076 29077 :=
  OptReplay.advanceRup certDb 29076 [(475,371), (4345,347), (7342,118), (24264,307), (6561,55), (7312,512)] (by decide +kernel)
private theorem r29077 : OptReplay.Span certDb 29077 29078 :=
  OptReplay.advanceRup certDb 29077 [(572,259), (7267,6), (29076,363), (26674,307), (7339,110), (6488,119), (6749,31), (7342,370), (7291,282), (412,379), (19548,339), (24654,267), (24075,298), (25757,512)] (by decide +kernel)
private theorem r29078 : OptReplay.Span certDb 29078 29079 :=
  OptReplay.advanceRup certDb 29078 [(25623,27), (29077,291), (29071,39), (29075,512)] (by decide +kernel)
private theorem r29079 : OptReplay.Span certDb 29079 29080 :=
  OptReplay.advanceRup certDb 29079 [(28900,318), (5091,295), (5087,311), (5074,327), (3321,383), (5092,279), (587,351), (507,367), (665,303), (27222,115), (25623,27), (28967,342), (3809,375), (4946,263), (4939,287), (29060,354), (29066,70), (29070,107), (23244,18), (7037,51), (7041,3), (29077,291), (29078,22), (1195,7), (7267,258), (573,283), (7291,30), (7208,39), (1224,15), (7296,34), (7271,46), (7038,43), (7201,55), (13938,266), (7312,306), (4680,512)] (by decide +kernel)
private theorem r29080 : OptReplay.Span certDb 29080 29081 :=
  OptReplay.advanceRup certDb 29080 [(23244,18), (7041,3), (7037,51), (29079,86), (28900,318), (5091,295), (5087,311), (5074,327), (3321,383), (507,367), (665,303), (27222,115), (25623,27), (1158,67), (22428,263), (20477,287), (29063,323), (7319,70), (1170,23), (29077,291), (29075,38), (7078,55), (6539,119), (7312,306), (7342,370), (478,512)] (by decide +kernel)
private theorem r29081 : OptReplay.Span certDb 29081 29082 :=
  OptReplay.advanceRup certDb 29081 [(7345,122), (6389,99), (6415,43), (13946,258), (7305,298), (4677,512)] (by decide +kernel)
private theorem r29082 : OptReplay.Span certDb 29082 29083 :=
  OptReplay.advanceRup certDb 29082 [(26627,338), (3538,512)] (by decide +kernel)
private theorem r29083 : OptReplay.Span certDb 29083 29084 :=
  OptReplay.advanceRup certDb 29083 [(1171,7), (1170,23), (1193,63), (7078,55), (7080,47), (6301,127), (7312,306), (29081,378), (29082,512)] (by decide +kernel)
private theorem r29084 : OptReplay.Span certDb 29084 29085 :=
  OptReplay.advanceRup certDb 29084 [(1170,23), (1171,7), (29083,39), (7296,34), (6916,99), (7038,43), (25696,55), (7312,306), (478,371), (13971,118), (1048,127), (6538,63), (6479,111), (29082,379), (7339,362), (13946,258), (4355,315), (4366,275), (13961,512)] (by decide +kernel)
private theorem r29085 : OptReplay.Span certDb 29085 29086 :=
  OptReplay.advanceRup certDb 29085 [(1158,67), (7319,322), (526,363), (7339,110), (27883,83), (571,283), (4664,299), (4661,315), (7291,30), (26650,122), (7492,378), (6415,43), (7305,46), (7085,63), (7096,23), (29082,512)] (by decide +kernel)
private theorem r29086 : OptReplay.Span certDb 29086 29087 :=
  OptReplay.advanceRup certDb 29086 [(412,371), (3532,347), (3546,275), (3537,339), (24079,512)] (by decide +kernel)
private theorem r29087 : OptReplay.Span certDb 29087 29088 :=
  OptReplay.advanceRup certDb 29087 [(1158,67), (7319,322), (569,259), (526,363), (7339,110), (29085,307), (7312,54), (1172,47), (27462,23), (6730,63), (26613,127), (29086,379), (7345,122), (6389,99), (6415,43), (13946,6), (7305,298), (7093,31), (4662,315), (7291,282), (13961,274), (4667,512)] (by decide +kernel)
private theorem r29088 : OptReplay.Span certDb 29088 29089 :=
  OptReplay.advanceRup certDb 29088 [(6727,111), (7339,362), (4362,275), (4353,315), (27491,512)] (by decide +kernel)
private theorem r29089 : OptReplay.Span certDb 29089 29090 :=
  OptReplay.advanceRup certDb 29089 [(29088,55), (7312,306), (571,283), (26680,347), (26674,362), (4421,267), (24265,331), (7464,512)] (by decide +kernel)
private theorem r29090 : OptReplay.Span certDb 29090 29091 :=
  OptReplay.advanceRup certDb 29090 [(29084,290), (29089,512)] (by decide +kernel)
private theorem r29091 : OptReplay.Span certDb 29091 29092 :=
  OptReplay.advanceRup certDb 29091 [(23244,18), (7037,51), (29079,86), (28900,318), (5091,295), (5087,311), (5074,327), (3321,383), (507,367), (665,303), (27222,115), (25623,27), (29080,374), (3841,287), (3779,359), (3809,343), (29087,70), (29090,512)] (by decide +kernel)
private theorem r29092 : OptReplay.Span certDb 29092 29093 :=
  OptReplay.advanceRup certDb 29092 [(723,299), (1167,79), (27883,83), (1158,67), (28687,122), (4397,331), (6415,43), (13985,102), (7305,46), (6870,512)] (by decide +kernel)
private theorem r29093 : OptReplay.Span certDb 29093 29094 :=
  OptReplay.advanceRup certDb 29093 [(24611,95), (1170,23), (27883,83), (723,299), (708,315), (29092,363), (7339,110), (7492,378), (28772,63), (6479,119), (1107,103), (28711,122), (7336,98), (6389,512)] (by decide +kernel)
private theorem r29094 : OptReplay.Span certDb 29094 29095 :=
  OptReplay.advanceRup certDb 29094 [(1170,23), (1167,79), (27883,83), (1158,67), (6869,103), (6727,111), (7079,31), (7336,98), (13985,330), (7339,362), (7291,282), (6389,123), (25700,338), (4400,275), (26620,512)] (by decide +kernel)
private theorem r29095 : OptReplay.Span certDb 29095 29096 :=
  OptReplay.advanceRup certDb 29095 [(23657,343), (29094,55), (7312,306), (27883,83), (1158,67), (28687,122), (6389,99), (7336,102), (6503,119), (1131,39), (6871,31), (13971,370), (27856,512)] (by decide +kernel)
private theorem r29096 : OptReplay.Span certDb 29096 29097 :=
  OptReplay.advanceRup certDb 29096 [(24611,95), (1167,79), (27883,83), (1158,67), (23657,343), (7486,374), (29094,55), (7312,306), (29093,291), (29095,363), (7339,110), (6479,119), (1107,103), (6729,15), (7336,98), (13985,330), (25251,127), (6389,123), (26626,379), (7345,512)] (by decide +kernel)
private theorem r29097 : OptReplay.Span certDb 29097 29098 :=
  OptReplay.advanceRup certDb 29097 [(1171,7), (1170,23), (1167,79), (25623,27), (1158,67), (28772,63), (6479,119), (1107,103), (6729,15), (20457,283), (7342,370), (13985,330), (25251,127), (3482,379), (7345,122), (16544,98), (6389,512)] (by decide +kernel)
private theorem r29098 : OptReplay.Span certDb 29098 29099 :=
  OptReplay.advanceRup certDb 29098 [(27222,115), (23244,18), (7037,51), (7041,3), (29097,111), (7339,362), (1170,23), (25623,27), (6389,99), (6415,43), (6426,11), (29015,119), (7342,370), (7281,14), (476,275), (28651,346), (7083,31), (24612,512)] (by decide +kernel)
private theorem r29099 : OptReplay.Span certDb 29099 29100 :=
  OptReplay.advanceRup certDb 29099 [(1170,23), (7342,370), (7281,14), (483,339), (476,275), (28651,346), (7083,31), (24615,512)] (by decide +kernel)
private theorem r29100 : OptReplay.Span certDb 29100 29101 :=
  OptReplay.advanceRup certDb 29100 [(1170,23), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (29097,111), (7339,362), (29098,123), (28974,35), (29099,118), (1048,127), (6538,63), (7345,378), (26659,512)] (by decide +kernel)
private theorem r29101 : OptReplay.Span certDb 29101 29102 :=
  OptReplay.advanceRup certDb 29101 [(29091,355), (23244,18), (7037,51), (29079,86), (28900,318), (5091,295), (5087,311), (5074,327), (3321,383), (5092,279), (507,367), (665,303), (27222,115), (25623,27), (1158,67), (1167,79), (29096,358), (3779,375), (4540,263), (29100,307), (7312,54), (1086,119), (6869,103), (6727,111), (7079,31), (7342,370), (13985,330), (7339,362), (7291,282), (3974,512)] (by decide +kernel)
private theorem r29102 : OptReplay.Span certDb 29102 29103 :=
  OptReplay.advanceRup certDb 29102 [(26652,102), (3977,259), (20463,7), (7267,512)] (by decide +kernel)
private theorem r29103 : OptReplay.Span certDb 29103 29104 :=
  OptReplay.advanceRup certDb 29103 [(1158,67), (7319,322), (25623,27), (1086,119), (1172,47), (1168,79), (27462,23), (26613,127), (7342,370), (29102,363), (7339,110), (6694,103), (6730,63), (13985,330), (3481,379), (4044,275), (7345,122), (13961,314), (6415,43), (23118,299), (7305,512)] (by decide +kernel)
private theorem r29104 : OptReplay.Span certDb 29104 29105 :=
  OptReplay.advanceRup certDb 29104 [(4053,259), (28652,31), (7267,6), (7291,282), (1175,23), (6731,63), (20457,512)] (by decide +kernel)
private theorem r29105 : OptReplay.Span certDb 29105 29106 :=
  OptReplay.advanceRup certDb 29105 [(7312,306), (29104,371), (7342,118), (1087,23), (6480,63), (6478,79), (6482,7), (7288,30), (7267,258), (6505,103), (5141,331), (13985,512)] (by decide +kernel)
private theorem r29106 : OptReplay.Span certDb 29106 29107 :=
  OptReplay.advanceRup certDb 29106 [(1158,67), (7319,322), (7041,3), (7037,51), (507,367), (665,303), (25623,27), (3779,375), (4540,263), (29103,55), (7312,306), (29105,111), (7339,362), (3975,371), (24206,315), (4405,283), (7342,118), (7291,30), (1087,23), (6543,63), (6536,79), (6548,7), (6505,103), (29001,512)] (by decide +kernel)
private theorem r29107 : OptReplay.Span certDb 29107 29108 :=
  OptReplay.advanceRup certDb 29107 [(4404,291), (3975,371), (4403,299), (24269,47), (7305,512)] (by decide +kernel)
private theorem r29108 : OptReplay.Span certDb 29108 29109 :=
  OptReplay.advanceRup certDb 29108 [(20463,7), (527,331), (29107,307), (7312,54), (28362,39), (1172,47), (1133,31), (7271,14), (7305,298), (7291,282), (25250,370), (27469,512)] (by decide +kernel)
private theorem r29109 : OptReplay.Span certDb 29109 29110 :=
  OptReplay.advanceRup certDb 29109 [(29091,355), (23244,18), (7041,3), (7037,51), (29079,86), (28900,318), (5091,295), (5087,311), (5074,327), (3321,383), (5092,279), (507,367), (665,303), (27222,115), (25623,27), (27883,83), (1158,67), (29101,71), (7319,322), (29106,359), (23657,343), (28954,122), (28923,102), (6389,99), (6415,43), (20463,7), (29108,363), (7339,110), (6694,55), (6696,23), (6695,47), (7312,306), (7305,298), (5236,259), (650,339), (5235,275), (16543,512)] (by decide +kernel)
private theorem r29110 : OptReplay.Span certDb 29110 29111 :=
  OptReplay.advanceRup certDb 29110 [(20477,262), (23198,358), (555,512)] (by decide +kernel)
private theorem r29111 : OptReplay.Span certDb 29111 29112 :=
  OptReplay.advanceRup certDb 29111 [(723,291), (5235,275), (7296,38), (7286,22), (6875,512)] (by decide +kernel)
private theorem r29112 : OptReplay.Span certDb 29112 29113 :=
  OptReplay.advanceRup certDb 29112 [(29111,299), (7305,46), (1056,127), (6874,31), (6873,39), (7345,378), (7291,282), (7296,290), (3608,512)] (by decide +kernel)
private theorem r29113 : OptReplay.Span certDb 29113 29114 :=
  OptReplay.advanceRup certDb 29113 [(1056,127), (1169,79), (26561,7), (7321,110), (7273,30), (6481,119), (6763,23), (7342,370), (7286,274), (486,512)] (by decide +kernel)
private theorem r29114 : OptReplay.Span certDb 29114 29115 :=
  OptReplay.advanceRup certDb 29114 [(29112,103), (29113,47), (7305,298), (5236,259), (723,291), (5235,275), (7296,38), (7286,22), (1087,119), (1175,7), (7099,15), (7342,370), (16556,266), (4061,512)] (by decide +kernel)
private theorem r29115 : OptReplay.Span certDb 29115 29116 :=
  OptReplay.advanceRup certDb 29115 [(569,259), (568,291), (29086,379), (7345,126), (1048,119), (26813,7), (1056,47), (28372,15), (7342,370), (16556,266), (4002,512)] (by decide +kernel)
private theorem r29116 : OptReplay.Span certDb 29116 29117 :=
  OptReplay.advanceRup certDb 29116 [(6875,23), (6266,127), (7286,274), (7345,378), (3488,512)] (by decide +kernel)
private theorem r29117 : OptReplay.Span certDb 29117 29118 :=
  OptReplay.advanceRup certDb 29117 [(20463,7), (29116,39), (7271,14), (7296,290), (28372,127), (3487,379), (7345,512)] (by decide +kernel)
private theorem r29118 : OptReplay.Span certDb 29118 29119 :=
  OptReplay.advanceRup certDb 29118 [(7305,298), (29117,371), (7342,118), (7481,290), (1048,127), (5240,275), (23668,379), (7345,512)] (by decide +kernel)
private theorem r29119 : OptReplay.Span certDb 29119 29120 :=
  OptReplay.advanceRup certDb 29119 [(29118,46), (1056,127), (6504,119), (6873,39), (7345,378), (7342,370), (7296,290), (3487,512)] (by decide +kernel)
private theorem r29120 : OptReplay.Span certDb 29120 29121 :=
  OptReplay.advanceRup certDb 29120 [(29114,307), (29115,355), (29119,103), (13967,54), (1086,119), (1172,47), (27462,23), (26613,127), (7342,370), (7305,298), (7286,274), (7345,378), (3498,512)] (by decide +kernel)
private theorem r29121 : OptReplay.Span certDb 29121 29122 :=
  OptReplay.advanceRup certDb 29121 [(7319,322), (29120,512)] (by decide +kernel)
private theorem r29122 : OptReplay.Span certDb 29122 29123 :=
  OptReplay.advanceRup certDb 29122 [(1086,119), (1172,47), (7078,39), (7342,370), (7305,298), (7296,290), (4066,512)] (by decide +kernel)
private theorem r29123 : OptReplay.Span certDb 29123 29124 :=
  OptReplay.advanceRup certDb 29123 [(724,283), (486,371), (7291,30), (7342,118), (7077,63), (6302,127), (6479,111), (6539,39), (7345,378), (7296,290), (3524,363), (708,315), (13979,512)] (by decide +kernel)
private theorem r29124 : OptReplay.Span certDb 29124 29125 :=
  OptReplay.advanceRup certDb 29124 [(29122,55), (1048,127), (6538,63), (6503,103), (6479,111), (7345,378), (13967,354), (3548,315), (4362,363), (13979,512)] (by decide +kernel)
private theorem r29125 : OptReplay.Span certDb 29125 29126 :=
  OptReplay.advanceRup certDb 29125 [(29122,55), (29124,119), (7342,370), (4066,299), (23671,378), (7305,46), (412,355), (6870,103), (13967,512)] (by decide +kernel)
private theorem r29126 : OptReplay.Span certDb 29126 29127 :=
  OptReplay.advanceRup certDb 29126 [(29125,291), (7296,38), (7080,47), (6539,119), (6301,127), (7305,298), (7342,370), (7345,378), (3498,512)] (by decide +kernel)
private theorem r29127 : OptReplay.Span certDb 29127 29128 :=
  OptReplay.advanceRup certDb 29127 [(29123,307), (29126,512)] (by decide +kernel)
private theorem r29128 : OptReplay.Span certDb 29128 29129 :=
  OptReplay.advanceRup certDb 29128 [(29121,70), (1170,23), (7286,274), (29127,512)] (by decide +kernel)
private theorem r29129 : OptReplay.Span certDb 29129 29130 :=
  OptReplay.advanceRup certDb 29129 [(665,303), (3779,375), (4540,263), (29128,512)] (by decide +kernel)
private theorem r29130 : OptReplay.Span certDb 29130 29131 :=
  OptReplay.advanceRup certDb 29130 [(1167,79), (7296,38), (7078,55), (7080,47), (6301,127), (1131,103), (13977,330), (7305,298), (7345,378), (7336,354), (22545,346), (24174,512)] (by decide +kernel)
private theorem r29131 : OptReplay.Span certDb 29131 29132 :=
  OptReplay.advanceRup certDb 29131 [(24611,95), (28376,371), (3552,355), (24283,347), (7336,102), (13990,118), (6503,512)] (by decide +kernel)
private theorem r29132 : OptReplay.Span certDb 29132 29133 :=
  OptReplay.advanceRup certDb 29132 [(1170,23), (7286,274), (29130,290), (1167,79), (29131,299), (7305,46), (1172,55), (7076,63), (6870,103), (6728,111), (13977,330), (7336,354), (525,363), (3541,315), (13979,512)] (by decide +kernel)
private theorem r29133 : OptReplay.Span certDb 29133 29134 :=
  OptReplay.advanceRup certDb 29133 [(1170,23), (1048,119), (28372,15), (25251,111), (7281,512)] (by decide +kernel)
private theorem r29134 : OptReplay.Span certDb 29134 29135 :=
  OptReplay.advanceRup certDb 29134 [(1170,23), (7286,274), (29133,127), (7345,378), (29132,306), (724,283), (3551,355), (7291,30), (7336,102), (6871,512)] (by decide +kernel)
private theorem r29135 : OptReplay.Span certDb 29135 29136 :=
  OptReplay.advanceRup certDb 29135 [(3546,355), (3599,283), (3597,299), (7336,102), (7291,30), (7305,46), (6874,512)] (by decide +kernel)
private theorem r29136 : OptReplay.Span certDb 29136 29137 :=
  OptReplay.advanceRup certDb 29136 [(28371,267), (23496,363), (29135,275), (7463,370), (3487,291), (28376,299), (3489,259), (7450,512)] (by decide +kernel)
private theorem r29137 : OptReplay.Span certDb 29137 29138 :=
  OptReplay.advanceRup certDb 29137 [(27222,115), (25623,27), (27883,83), (1158,67), (665,303), (28900,318), (5092,279), (3321,383), (5074,327), (5091,295), (29079,86), (29110,287), (29109,106), (20467,123), (26203,11), (1120,43), (6798,19), (6797,35), (23543,99), (29129,359), (23657,343), (29134,71), (7319,322), (29136,379), (7345,126), (26813,7), (1056,47), (28372,15), (26613,55), (7305,298), (7271,38), (6266,103), (6304,63), (7336,354), (565,331), (526,363), (4664,307), (4662,315), (13977,78), (13979,110), (6240,512)] (by decide +kernel)
private theorem r29138 : OptReplay.Span certDb 29138 29139 :=
  OptReplay.advanceRup certDb 29138 [(28214,282), (3503,512)] (by decide +kernel)
private theorem r29139 : OptReplay.Span certDb 29139 29140 :=
  OptReplay.advanceRup certDb 29139 [(24611,95), (28710,118), (6540,15), (6539,39), (7278,266), (7296,290), (5244,512)] (by decide +kernel)
private theorem r29140 : OptReplay.Span certDb 29140 29141 :=
  OptReplay.advanceRup certDb 29140 [(7081,47), (7083,31), (7305,298), (7291,282), (3612,512)] (by decide +kernel)
private theorem r29141 : OptReplay.Span certDb 29141 29142 :=
  OptReplay.advanceRup certDb 29141 [(27462,55), (7278,14), (23496,363), (25399,282), (7074,79), (7463,370), (3484,331), (3495,307), (13977,512)] (by decide +kernel)
private theorem r29142 : OptReplay.Span certDb 29142 29143 :=
  OptReplay.advanceRup certDb 29142 [(1048,119), (6302,31), (7342,370), (7291,282), (4008,512)] (by decide +kernel)
private theorem r29143 : OptReplay.Span certDb 29143 29144 :=
  OptReplay.advanceRup certDb 29143 [(1171,7), (29142,127), (13946,258), (24540,267), (573,283), (7278,14), (7291,30), (7083,512)] (by decide +kernel)
private theorem r29144 : OptReplay.Span certDb 29144 29145 :=
  OptReplay.advanceRup certDb 29144 [(1171,7), (29143,355), (7336,102), (6503,119), (6870,47), (6264,127), (7342,370), (7305,298), (13946,258), (4067,512)] (by decide +kernel)
private theorem r29145 : OptReplay.Span certDb 29145 29146 :=
  OptReplay.advanceRup certDb 29145 [(7336,354), (1171,7), (1167,79), (13946,258), (7273,30), (7079,55), (7083,15), (7278,266), (4660,331), (4680,307), (13977,512)] (by decide +kernel)
private theorem r29146 : OptReplay.Span certDb 29146 29147 :=
  OptReplay.advanceRup certDb 29146 [(526,363), (1048,119), (7342,370), (4002,267), (7278,14), (6311,23), (6243,111), (13950,512)] (by decide +kernel)
private theorem r29147 : OptReplay.Span certDb 29147 29148 :=
  OptReplay.advanceRup certDb 29147 [(569,259), (29146,127), (13946,6), (26561,47), (25334,15), (7305,298), (7278,266), (4666,512)] (by decide +kernel)
private theorem r29148 : OptReplay.Span certDb 29148 29149 :=
  OptReplay.advanceRup certDb 29148 [(649,339), (23566,347), (4055,371), (7512,512)] (by decide +kernel)
private theorem r29149 : OptReplay.Span certDb 29149 29150 :=
  OptReplay.advanceRup certDb 29149 [(6694,55), (6695,47), (1106,79), (7305,298), (13977,330), (5144,512)] (by decide +kernel)
private theorem r29150 : OptReplay.Span certDb 29150 29151 :=
  OptReplay.advanceRup certDb 29150 [(690,259), (486,307), (4001,355), (4044,331), (7336,102), (25683,95), (28362,39), (20463,7), (7300,62), (13946,126), (6274,55), (6297,79), (13977,512)] (by decide +kernel)
private theorem r29151 : OptReplay.Span certDb 29151 29152 :=
  OptReplay.advanceRup certDb 29151 [(526,355), (3520,283), (7336,102), (7291,30), (6505,512)] (by decide +kernel)
private theorem r29152 : OptReplay.Span certDb 29152 29153 :=
  OptReplay.advanceRup certDb 29152 [(29135,275), (1087,23), (1086,55), (29151,363), (13950,110), (6481,47), (6480,63), (7305,298), (7288,30), (3545,355), (6505,103), (7336,512)] (by decide +kernel)
private theorem r29153 : OptReplay.Span certDb 29153 29154 :=
  OptReplay.advanceRup certDb 29153 [(6876,23), (6874,47), (13950,110), (7305,298), (6708,15), (3499,267), (7278,512)] (by decide +kernel)
private theorem r29154 : OptReplay.Span certDb 29154 29155 :=
  OptReplay.advanceRup certDb 29154 [(3481,331), (29153,31), (7291,282), (3495,307), (3503,267), (29141,23), (13950,110), (6694,55), (1106,79), (13977,512)] (by decide +kernel)
private theorem r29155 : OptReplay.Span certDb 29155 29156 :=
  OptReplay.advanceRup certDb 29155 [(29154,362), (23496,266), (3975,307), (27313,512)] (by decide +kernel)
private theorem r29156 : OptReplay.Span certDb 29156 29157 :=
  OptReplay.advanceRup certDb 29156 [(29135,275), (29152,119), (7342,370), (412,355), (7336,102), (29155,512)] (by decide +kernel)
private theorem r29157 : OptReplay.Span certDb 29157 29158 :=
  OptReplay.advanceRup certDb 29157 [(28383,363), (412,355), (7504,330), (7336,102), (3484,283), (6871,31), (7291,512)] (by decide +kernel)
private theorem r29158 : OptReplay.Span certDb 29158 29159 :=
  OptReplay.advanceRup certDb 29158 [(22137,7), (6232,127), (13946,512)] (by decide +kernel)
private theorem r29159 : OptReplay.Span certDb 29159 29160 :=
  OptReplay.advanceRup certDb 29159 [(4035,315), (3995,355), (4039,267), (28504,299), (7336,102), (7278,14), (7305,46), (6891,512)] (by decide +kernel)
private theorem r29160 : OptReplay.Span certDb 29160 29161 :=
  OptReplay.advanceRup certDb 29160 [(1107,111), (6894,23), (13950,512)] (by decide +kernel)
private theorem r29161 : OptReplay.Span certDb 29161 29162 :=
  OptReplay.advanceRup certDb 29161 [(1081,55), (6515,47), (6508,79), (7308,512)] (by decide +kernel)
private theorem r29162 : OptReplay.Span certDb 29162 29163 :=
  OptReplay.advanceRup certDb 29162 [(24629,323), (653,259), (651,307), (23238,331), (7319,70), (13946,6), (7205,55), (7145,79), (13977,512)] (by decide +kernel)
private theorem r29163 : OptReplay.Span certDb 29163 29164 :=
  OptReplay.advanceRup certDb 29163 [(7291,282), (7273,102), (13946,258), (649,323), (751,267), (7319,70), (7278,14), (6894,512)] (by decide +kernel)
private theorem r29164 : OptReplay.Span certDb 29164 29165 :=
  OptReplay.advanceRup certDb 29164 [(5037,299), (751,259), (5023,323), (7319,70), (19080,7), (6320,47), (13942,512)] (by decide +kernel)
private theorem r29165 : OptReplay.Span certDb 29165 29166 :=
  OptReplay.advanceRup certDb 29165 [(24538,7), (6337,47), (13942,512)] (by decide +kernel)
private theorem r29166 : OptReplay.Span certDb 29166 29167 :=
  OptReplay.advanceRup certDb 29166 [(423,299), (7305,46), (24023,307), (7319,70), (13977,54), (7201,512)] (by decide +kernel)
private theorem r29167 : OptReplay.Span certDb 29167 29168 :=
  OptReplay.advanceRup certDb 29167 [(1046,119), (6282,15), (6273,71), (7342,370), (7278,266), (7319,322), (4032,512)] (by decide +kernel)
private theorem r29168 : OptReplay.Span certDb 29168 29169 :=
  OptReplay.advanceRup certDb 29168 [(5021,299), (4032,371), (7305,46), (7342,118), (6227,512)] (by decide +kernel)
private theorem r29169 : OptReplay.Span certDb 29169 29170 :=
  OptReplay.advanceRup certDb 29169 [(29168,323), (7319,70), (6217,119), (6320,47), (7342,370), (7305,298), (4006,512)] (by decide +kernel)
private theorem r29170 : OptReplay.Span certDb 29170 29171 :=
  OptReplay.advanceRup certDb 29170 [(29167,103), (7336,354), (29169,267), (7278,14), (6337,47), (6326,63), (7305,298), (7315,314), (28490,512)] (by decide +kernel)
private theorem r29171 : OptReplay.Span certDb 29171 29172 :=
  OptReplay.advanceRup certDb 29171 [(4640,347), (4011,371), (7512,512)] (by decide +kernel)
private theorem r29172 : OptReplay.Span certDb 29172 29173 :=
  OptReplay.advanceRup certDb 29172 [(29171,259), (7451,322), (22774,315), (25619,307), (4666,299), (4668,283), (24936,512)] (by decide +kernel)
private theorem r29173 : OptReplay.Span certDb 29173 29174 :=
  OptReplay.advanceRup certDb 29173 [(427,299), (3505,267), (3489,323), (7305,46), (7278,14), (7319,70), (6891,512)] (by decide +kernel)
private theorem r29174 : OptReplay.Span certDb 29174 29175 :=
  OptReplay.advanceRup certDb 29174 [(7451,258), (25125,267), (3567,347), (23914,512)] (by decide +kernel)
private theorem r29175 : OptReplay.Span certDb 29175 29176 :=
  OptReplay.advanceRup certDb 29175 [(1088,119), (6289,95), (25299,512)] (by decide +kernel)
private theorem r29176 : OptReplay.Span certDb 29176 29177 :=
  OptReplay.advanceRup certDb 29176 [(1904,429), (1906,405), (1905,413), (1242,426), (1233,402), (1236,410), (3211,512)] (by decide +kernel)
private theorem r29177 : OptReplay.Span certDb 29177 29178 :=
  OptReplay.advanceRup certDb 29177 [(6797,35), (6798,19), (1120,43), (20467,123), (27222,115), (25623,27), (85,493), (89,421), (1239,418), (29176,445), (7555,452), (1245,442), (7563,428), (23577,405), (25311,499), (28644,469), (28230,512)] (by decide +kernel)
private theorem r29178 : OptReplay.Span certDb 29178 29179 :=
  OptReplay.advanceRup certDb 29178 [(7568,492), (86,405), (23650,445), (1233,402), (1245,442), (8897,418), (2617,512)] (by decide +kernel)
private theorem r29179 : OptReplay.Span certDb 29179 29180 :=
  OptReplay.advanceRup certDb 29179 [(1960,421), (18275,429), (1962,397), (7532,512)] (by decide +kernel)
private theorem r29180 : OptReplay.Span certDb 29180 29181 :=
  OptReplay.advanceRup certDb 29180 [(20467,123), (7534,412), (29179,445), (1245,442), (20086,411), (21535,419), (24885,499), (1239,420), (27232,405), (19532,459), (20082,512)] (by decide +kernel)
private theorem r29181 : OptReplay.Span certDb 29181 29182 :=
  OptReplay.advanceRup certDb 29181 [(27222,115), (25623,27), (6798,19), (7287,50), (1120,43), (23543,99), (6797,35), (27883,83), (1158,67), (29177,485), (1257,482), (29178,452), (29180,388), (306,405), (1954,437), (262,469), (1956,397), (305,421), (7562,428), (25660,444), (18275,512)] (by decide +kernel)
private theorem r29182 : OptReplay.Span certDb 29182 29183 :=
  OptReplay.advanceRup certDb 29182 [(20467,123), (26203,11), (26204,2), (21,469), (25439,405), (26213,512)] (by decide +kernel)
private theorem r29183 : OptReplay.Span certDb 29183 29184 :=
  OptReplay.advanceRup certDb 29183 [(27222,115), (25623,27), (27883,83), (1120,43), (23543,99), (29182,509), (6797,35), (6798,19), (20467,123), (29177,485), (29181,460), (1257,482), (25444,403), (21317,437), (28486,451), (21381,466), (1233,404), (27415,427), (24096,444), (24365,429), (1242,512)] (by decide +kernel)
private theorem r29184 : OptReplay.Span certDb 29184 29185 :=
  OptReplay.advanceRup certDb 29184 [(27222,115), (25623,27), (27883,83), (20467,123), (1120,43), (6797,35), (23543,99), (29182,509), (29183,476), (27224,469), (24221,421), (8903,498), (26222,428), (1239,418), (26533,461), (25311,443), (23644,445), (1245,512)] (by decide +kernel)
private theorem r29185 : OptReplay.Span certDb 29185 29186 :=
  OptReplay.advanceRup certDb 29185 [(85,493), (1260,490), (23642,437), (1905,413), (1902,453), (18151,483), (8900,458), (25316,403), (26730,443), (8885,512)] (by decide +kernel)
private theorem r29186 : OptReplay.Span certDb 29186 29187 :=
  OptReplay.advanceRup certDb 29186 [(26806,86), (7093,55), (6982,95), (25741,15), (24938,71), (7312,306), (7278,266), (7319,322), (25619,512)] (by decide +kernel)
private theorem r29187 : OptReplay.Span certDb 29187 29188 :=
  OptReplay.advanceRup certDb 29187 [(7248,15), (7203,71), (7278,266), (7319,322), (29148,512)] (by decide +kernel)
private theorem r29188 : OptReplay.Span certDb 29188 29189 :=
  OptReplay.advanceRup certDb 29188 [(7512,370), (29186,7), (7267,258), (29187,55), (7312,306), (4053,323), (4065,267), (7319,70), (7278,14), (7209,512)] (by decide +kernel)
private theorem r29189 : OptReplay.Span certDb 29189 29190 :=
  OptReplay.advanceRup certDb 29189 [(4061,299), (4051,315), (28652,366), (7305,302), (7315,318), (510,512)] (by decide +kernel)
private theorem r29190 : OptReplay.Span certDb 29190 29191 :=
  OptReplay.advanceRup certDb 29190 [(1135,103), (26806,86), (7233,63), (6577,119), (25632,110), (7093,55), (6982,95), (25741,15), (1217,47), (24938,71), (1225,23), (7312,306), (7278,266), (7319,322), (29189,371), (7342,374), (3216,287), (28561,359), (26645,355), (7336,512)] (by decide +kernel)
private theorem r29191 : OptReplay.Span certDb 29191 29192 :=
  OptReplay.advanceRup certDb 29191 [(24480,355), (7312,54), (24079,370), (28104,342), (1133,103), (3267,359), (7336,512)] (by decide +kernel)
private theorem r29192 : OptReplay.Span certDb 29192 29193 :=
  OptReplay.advanceRup certDb 29192 [(3273,303), (28685,294), (4521,343), (28561,375), (7305,46), (7328,86), (7342,118), (6544,512)] (by decide +kernel)
private theorem r29193 : OptReplay.Span certDb 29193 29194 :=
  OptReplay.advanceRup certDb 29193 [(29188,378), (29190,7), (7267,258), (24480,355), (427,299), (24153,275), (29191,306), (3496,371), (3600,315), (29192,359), (7336,102), (6908,23), (6898,63), (6906,47), (13961,286), (7315,318), (7305,302), (5088,512)] (by decide +kernel)
private theorem r29194 : OptReplay.Span certDb 29194 29195 :=
  OptReplay.advanceRup certDb 29194 [(29186,7), (7267,258), (26803,307), (29187,55), (7312,512)] (by decide +kernel)
private theorem r29195 : OptReplay.Span certDb 29195 29196 :=
  OptReplay.advanceRup certDb 29195 [(29193,338), (29194,378), (424,259), (29190,7), (7267,512)] (by decide +kernel)
private theorem r29196 : OptReplay.Span certDb 29196 29197 :=
  OptReplay.advanceRup certDb 29196 [(1052,103), (6334,47), (6338,15), (6331,55), (7336,354), (7305,298), (7278,266), (7312,306), (4678,275), (23638,512)] (by decide +kernel)
private theorem r29197 : OptReplay.Span certDb 29197 29198 :=
  OptReplay.advanceRup certDb 29197 [(29186,7), (17706,258), (29187,55), (7312,306), (26803,339), (7512,370), (478,355), (4053,323), (7336,102), (7319,70), (1131,512)] (by decide +kernel)
private theorem r29198 : OptReplay.Span certDb 29198 29199 :=
  OptReplay.advanceRup certDb 29198 [(7312,54), (1133,103), (7203,71), (7336,354), (7319,322), (29086,512)] (by decide +kernel)
private theorem r29199 : OptReplay.Span certDb 29199 29200 :=
  OptReplay.advanceRup certDb 29199 [(6908,23), (1131,71), (6909,15), (6898,63), (6906,47), (7272,86), (7319,322), (7278,266), (7305,298), (29135,275), (5230,315), (13961,512)] (by decide +kernel)
private theorem r29200 : OptReplay.Span certDb 29200 29201 :=
  OptReplay.advanceRup certDb 29200 [(3550,299), (24264,363), (7305,46), (7339,110), (7260,23), (22804,86), (29082,62), (7085,512)] (by decide +kernel)
private theorem r29201 : OptReplay.Span certDb 29201 29202 :=
  OptReplay.advanceRup certDb 29201 [(29195,262), (392,287), (383,359), (3249,367), (391,303), (29196,127), (29197,378), (29198,306), (29200,355), (7336,102), (27225,7), (29199,512)] (by decide +kernel)
private theorem r29202 : OptReplay.Span certDb 29202 29203 :=
  OptReplay.advanceRup certDb 29202 [(7041,3), (7037,51), (27222,115), (25623,27), (7312,54), (1088,119), (7249,7), (1201,63), (1212,47), (28591,86), (7342,370), (7309,110), (7315,314), (28783,512)] (by decide +kernel)
private theorem r29203 : OptReplay.Span certDb 29203 29204 :=
  OptReplay.advanceRup certDb 29203 [(26803,339), (7512,370), (478,355), (4065,267), (7336,102), (7278,14), (6909,512)] (by decide +kernel)
private theorem r29204 : OptReplay.Span certDb 29204 29205 :=
  OptReplay.advanceRup certDb 29204 [(1135,103), (6577,119), (7336,354), (7342,370), (478,512)] (by decide +kernel)
private theorem r29205 : OptReplay.Span certDb 29205 29206 :=
  OptReplay.advanceRup certDb 29205 [(29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (29201,326), (3213,375), (3318,287), (547,359), (3317,303), (3316,319), (23500,343), (505,367), (3319,263), (29196,127), (29202,306), (29204,7), (7267,258), (26803,339), (29203,378), (7328,86), (29200,355), (23631,363), (3592,331), (29156,323), (7504,512)] (by decide +kernel)
private theorem r29206 : OptReplay.Span certDb 29206 29207 :=
  OptReplay.advanceRup certDb 29206 [(28685,294), (4521,343), (28596,367), (3273,303), (7328,86), (25435,79), (13985,330), (25780,299), (4012,371), (29192,512)] (by decide +kernel)
private theorem r29207 : OptReplay.Span certDb 29207 29208 :=
  OptReplay.advanceRup certDb 29207 [(649,323), (5024,315), (7319,70), (7315,62), (1193,512)] (by decide +kernel)
private theorem r29208 : OptReplay.Span certDb 29208 29209 :=
  OptReplay.advanceRup certDb 29208 [(6908,23), (6906,47), (27590,299), (7305,512)] (by decide +kernel)
private theorem r29209 : OptReplay.Span certDb 29209 29210 :=
  OptReplay.advanceRup certDb 29209 [(3273,303), (28685,294), (3272,319), (4521,343), (25280,287), (29207,339), (29208,103), (29206,354), (478,371), (4677,299), (29192,512)] (by decide +kernel)
private theorem r29210 : OptReplay.Span certDb 29210 29211 :=
  OptReplay.advanceRup certDb 29210 [(1131,71), (6909,15), (7319,322), (7278,266), (25619,512)] (by decide +kernel)
private theorem r29211 : OptReplay.Span certDb 29211 29212 :=
  OptReplay.advanceRup certDb 29211 [(29186,7), (7267,258), (29187,55), (7312,306), (29209,359), (29210,103), (7336,354), (569,323), (4680,267), (7319,70), (7278,14), (7209,512)] (by decide +kernel)
private theorem r29212 : OptReplay.Span certDb 29212 29213 :=
  OptReplay.advanceRup certDb 29212 [(29211,378), (29190,7), (7267,258), (3561,323), (3570,267), (7319,70), (7278,14), (7209,512)] (by decide +kernel)
private theorem r29213 : OptReplay.Span certDb 29213 29214 :=
  OptReplay.advanceRup certDb 29213 [(6909,15), (6906,47), (7278,266), (7305,298), (26553,512)] (by decide +kernel)
private theorem r29214 : OptReplay.Span certDb 29214 29215 :=
  OptReplay.advanceRup certDb 29214 [(7336,354), (478,371), (4680,267), (4647,339), (7342,118), (7278,14), (7328,86), (22384,512)] (by decide +kernel)
private theorem r29215 : OptReplay.Span certDb 29215 29216 :=
  OptReplay.advanceRup certDb 29215 [(29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (29212,326), (3213,375), (3318,287), (547,359), (3317,303), (3316,319), (23500,343), (29196,127), (29202,306), (29204,7), (7267,258), (29214,102), (6906,47), (29213,378), (7305,298), (3562,512)] (by decide +kernel)
private theorem r29216 : OptReplay.Span certDb 29216 29217 :=
  OptReplay.advanceRup certDb 29216 [(29186,7), (17706,258), (29187,55), (7312,306), (29210,103), (7336,354), (569,323), (4680,267), (7319,70), (7278,14), (7209,512)] (by decide +kernel)
private theorem r29217 : OptReplay.Span certDb 29217 29218 :=
  OptReplay.advanceRup certDb 29217 [(29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (1158,67), (29205,346), (29215,262), (3319,327), (383,359), (391,303), (29196,127), (29216,378), (29198,306), (3533,355), (3562,299), (7336,102), (7305,46), (6906,512)] (by decide +kernel)
private theorem r29218 : OptReplay.Span certDb 29218 29219 :=
  OptReplay.advanceRup certDb 29218 [(1133,103), (3273,303), (28685,294), (3272,319), (4521,343), (28561,375), (13973,94), (28596,367), (6974,87), (6530,119), (1148,79), (7008,47), (7328,338), (7342,370), (7305,298), (23117,512)] (by decide +kernel)
private theorem r29219 : OptReplay.Span certDb 29219 29220 :=
  OptReplay.advanceRup certDb 29219 [(1133,103), (7336,354), (20410,94), (7205,71), (6533,119), (25129,15), (7319,322), (13971,370), (7278,266), (4002,512)] (by decide +kernel)
private theorem r29220 : OptReplay.Span certDb 29220 29221 :=
  OptReplay.advanceRup certDb 29220 [(1133,103), (29218,359), (7336,354), (29219,7), (7267,258), (569,323), (7319,70), (7482,314), (6994,95), (6744,111), (4355,363), (13973,318), (7339,366), (25949,351), (20477,287), (20210,295), (26669,375), (25776,512)] (by decide +kernel)
private theorem r29221 : OptReplay.Span certDb 29221 29222 :=
  OptReplay.advanceRup certDb 29221 [(7205,71), (7093,87), (7319,322), (7328,338), (606,512)] (by decide +kernel)
private theorem r29222 : OptReplay.Span certDb 29222 29223 :=
  OptReplay.advanceRup certDb 29222 [(3273,303), (28685,294), (4521,343), (29221,7), (7267,258), (23636,267), (27589,15), (7278,512)] (by decide +kernel)
private theorem r29223 : OptReplay.Span certDb 29223 29224 :=
  OptReplay.advanceRup certDb 29223 [(7312,54), (1133,103), (29220,346), (29222,359), (7336,354), (29219,7), (7267,258), (23636,267), (3991,371), (7278,14), (13971,118), (6571,512)] (by decide +kernel)
private theorem r29224 : OptReplay.Span certDb 29224 29225 :=
  OptReplay.advanceRup certDb 29224 [(28685,294), (3272,319), (4521,343), (25280,287), (28561,375), (13973,94), (28596,367), (20164,87), (28647,275), (7328,338), (28660,512)] (by decide +kernel)
private theorem r29225 : OptReplay.Span certDb 29225 29226 :=
  OptReplay.advanceRup certDb 29225 [(1135,103), (7299,118), (7336,354), (6533,95), (6496,111), (478,371), (24264,363), (13973,318), (7512,338), (7339,366), (20477,287), (28620,374), (26669,512)] (by decide +kernel)
private theorem r29226 : OptReplay.Span certDb 29226 29227 :=
  OptReplay.advanceRup certDb 29226 [(29223,306), (29220,55), (29224,359), (29225,7), (7267,258), (26803,339), (7512,370), (478,355), (4053,323), (4065,267), (7336,102), (7319,70), (7278,14), (6893,512)] (by decide +kernel)
private theorem r29227 : OptReplay.Span certDb 29227 29228 :=
  OptReplay.advanceRup certDb 29227 [(1135,103), (29221,55), (7299,118), (6548,87), (6496,111), (7328,338), (7339,362), (28666,512)] (by decide +kernel)
private theorem r29228 : OptReplay.Span certDb 29228 29229 :=
  OptReplay.advanceRup certDb 29228 [(25435,79), (25151,70), (7083,15), (13985,330), (7278,266), (5161,512)] (by decide +kernel)
private theorem r29229 : OptReplay.Span certDb 29229 29230 :=
  OptReplay.advanceRup certDb 29229 [(653,275), (5034,267), (483,371), (28666,363), (7463,512)] (by decide +kernel)
private theorem r29230 : OptReplay.Span certDb 29230 29231 :=
  OptReplay.advanceRup certDb 29230 [(29229,339), (7328,86), (25151,70), (7077,63), (29228,354), (7315,314), (4670,512)] (by decide +kernel)
private theorem r29231 : OptReplay.Span certDb 29231 29232 :=
  OptReplay.advanceRup certDb 29231 [(29230,119), (7342,370), (7299,54), (4065,267), (27589,15), (7278,512)] (by decide +kernel)
private theorem r29232 : OptReplay.Span certDb 29232 29233 :=
  OptReplay.advanceRup certDb 29232 [(6876,23), (6874,47), (27590,299), (7305,512)] (by decide +kernel)
private theorem r29233 : OptReplay.Span certDb 29233 29234 :=
  OptReplay.advanceRup certDb 29233 [(29231,102), (29232,87), (7328,338), (483,371), (29229,119), (7342,512)] (by decide +kernel)
private theorem r29234 : OptReplay.Span certDb 29234 29235 :=
  OptReplay.advanceRup certDb 29234 [(3273,303), (28685,294), (3272,319), (4521,343), (25280,287), (28561,375), (28596,367), (29227,7), (7267,258), (29233,512)] (by decide +kernel)
private theorem r29235 : OptReplay.Span certDb 29235 29236 :=
  OptReplay.advanceRup certDb 29235 [(7267,6), (1135,103), (7336,354), (571,283), (4638,267), (7278,14), (25433,274), (24548,512)] (by decide +kernel)
private theorem r29236 : OptReplay.Span certDb 29236 29237 :=
  OptReplay.advanceRup certDb 29236 [(7336,354), (478,371), (4647,339), (4670,315), (4638,267), (13971,118), (7278,14), (18449,63), (6547,87), (7315,318), (7328,342), (3301,512)] (by decide +kernel)
private theorem r29237 : OptReplay.Span certDb 29237 29238 :=
  OptReplay.advanceRup certDb 29237 [(6505,119), (6871,71), (13971,370), (7319,322), (4053,512)] (by decide +kernel)
private theorem r29238 : OptReplay.Span certDb 29238 29239 :=
  OptReplay.advanceRup certDb 29238 [(25618,323), (5034,267), (7319,70), (7278,14), (6893,512)] (by decide +kernel)
private theorem r29239 : OptReplay.Span certDb 29239 29240 :=
  OptReplay.advanceRup certDb 29239 [(23566,323), (5271,315), (7319,70), (7315,62), (6888,512)] (by decide +kernel)
private theorem r29240 : OptReplay.Span certDb 29240 29241 :=
  OptReplay.advanceRup certDb 29240 [(29223,306), (29226,346), (29234,359), (29235,258), (29236,102), (1052,127), (29237,87), (29238,339), (7328,342), (3301,319), (29239,267), (7278,14), (6518,119), (7330,94), (1135,7), (26679,512)] (by decide +kernel)
private theorem r29241 : OptReplay.Span certDb 29241 29242 :=
  OptReplay.advanceRup certDb 29241 [(1135,103), (7336,354), (7299,118), (3538,339), (6548,87), (6533,95), (7328,342), (13973,318), (3301,512)] (by decide +kernel)
private theorem r29242 : OptReplay.Span certDb 29242 29243 :=
  OptReplay.advanceRup certDb 29242 [(29240,378), (29223,306), (29220,55), (29224,359), (29241,7), (7267,258), (3600,315), (26803,339), (24480,355), (24153,275), (3496,371), (7336,102), (13971,118), (29237,87), (6517,23), (6513,63), (7328,342), (13961,286), (3302,512)] (by decide +kernel)
private theorem r29243 : OptReplay.Span certDb 29243 29244 :=
  OptReplay.advanceRup certDb 29243 [(29223,306), (29240,378), (29242,346), (29234,359), (413,371), (3533,355), (13971,118), (7336,102), (6505,87), (29161,15), (1135,7), (7278,266), (7267,258), (3570,512)] (by decide +kernel)
private theorem r29244 : OptReplay.Span certDb 29244 29245 :=
  OptReplay.advanceRup certDb 29244 [(6572,119), (25129,15), (7245,47), (7093,87), (13971,370), (7278,266), (7305,298), (7328,338), (4037,512)] (by decide +kernel)
private theorem r29245 : OptReplay.Span certDb 29245 29246 :=
  OptReplay.advanceRup certDb 29245 [(1133,103), (7336,354), (29244,7), (7267,258), (27589,15), (7278,266), (7271,46), (24540,275), (4367,363), (23493,111), (23654,23), (13950,512)] (by decide +kernel)
private theorem r29246 : OptReplay.Span certDb 29246 29247 :=
  OptReplay.advanceRup certDb 29246 [(1135,103), (7336,354), (7299,118), (24264,363), (6496,111), (7339,512)] (by decide +kernel)
private theorem r29247 : OptReplay.Span certDb 29247 29248 :=
  OptReplay.advanceRup certDb 29247 [(29245,55), (7312,306), (29246,7), (7267,258), (26803,339), (29214,102), (7328,86), (6505,119), (6874,47), (13971,370), (7305,298), (4062,512)] (by decide +kernel)
private theorem r29248 : OptReplay.Span certDb 29248 29249 :=
  OptReplay.advanceRup certDb 29248 [(1135,103), (7336,354), (7299,118), (4626,339), (6548,87), (7328,512)] (by decide +kernel)
private theorem r29249 : OptReplay.Span certDb 29249 29250 :=
  OptReplay.advanceRup certDb 29249 [(6505,119), (6874,47), (24268,299), (7305,512)] (by decide +kernel)
private theorem r29250 : OptReplay.Span certDb 29250 29251 :=
  OptReplay.advanceRup certDb 29250 [(29243,326), (3213,375), (547,359), (3317,303), (23500,343), (505,367), (29245,55), (7312,306), (29247,346), (29248,7), (7267,258), (29236,102), (29249,87), (7328,338), (5034,267), (483,371), (7278,14), (13971,118), (6518,512)] (by decide +kernel)
private theorem r29251 : OptReplay.Span certDb 29251 29252 :=
  OptReplay.advanceRup certDb 29251 [(1133,103), (7079,71), (20164,95), (23600,63), (7300,512)] (by decide +kernel)
private theorem r29252 : OptReplay.Span certDb 29252 29253 :=
  OptReplay.advanceRup certDb 29252 [(7328,338), (28950,71), (13971,370), (7319,322), (3993,512)] (by decide +kernel)
private theorem r29253 : OptReplay.Span certDb 29253 29254 :=
  OptReplay.advanceRup certDb 29253 [(6224,127), (6492,111), (6571,15), (13946,378), (7339,362), (7278,266), (27313,512)] (by decide +kernel)
private theorem r29254 : OptReplay.Span certDb 29254 29255 :=
  OptReplay.advanceRup certDb 29254 [(27356,294), (4942,512)] (by decide +kernel)
private theorem r29255 : OptReplay.Span certDb 29255 29256 :=
  OptReplay.advanceRup certDb 29255 [(7312,54), (1133,103), (29219,7), (7336,354), (29251,87), (7328,338), (29252,118), (6492,111), (29253,258), (7339,362), (4351,512)] (by decide +kernel)
private theorem r29256 : OptReplay.Span certDb 29256 29257 :=
  OptReplay.advanceRup certDb 29256 [(6543,63), (1048,127), (1087,23), (29082,379), (13946,512)] (by decide +kernel)
private theorem r29257 : OptReplay.Span certDb 29257 29258 :=
  OptReplay.advanceRup certDb 29257 [(29256,87), (7328,338), (4644,323), (3538,379), (4348,363), (7319,70), (17706,126), (7339,110), (6248,512)] (by decide +kernel)
private theorem r29258 : OptReplay.Span certDb 29258 29259 :=
  OptReplay.advanceRup certDb 29258 [(29219,55), (29227,347), (29246,512)] (by decide +kernel)
private theorem r29259 : OptReplay.Span certDb 29259 29260 :=
  OptReplay.advanceRup certDb 29259 [(29258,7), (7336,354), (478,371), (13971,118), (29257,258), (29236,347), (4670,315), (569,323), (7482,512)] (by decide +kernel)
private theorem r29260 : OptReplay.Span certDb 29260 29261 :=
  OptReplay.advanceRup certDb 29260 [(483,339), (3494,299), (7328,86), (7305,46), (6874,512)] (by decide +kernel)
private theorem r29261 : OptReplay.Span certDb 29261 29262 :=
  OptReplay.advanceRup certDb 29261 [(1052,127), (6389,99), (27883,83), (1158,67), (13946,378), (29260,371), (13971,118), (6505,87), (6513,63), (29257,355), (7328,338), (28953,323), (24023,512)] (by decide +kernel)
private theorem r29262 : OptReplay.Span certDb 29262 29263 :=
  OptReplay.advanceRup certDb 29262 [(6389,99), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (29217,39), (29250,262), (3319,327), (392,287), (383,359), (3249,367), (391,303), (29254,343), (29255,306), (29258,7), (29259,102), (29261,258), (27591,15), (29232,87), (7278,266), (7328,338), (5034,512)] (by decide +kernel)
private theorem r29263 : OptReplay.Span certDb 29263 29264 :=
  OptReplay.advanceRup certDb 29263 [(3273,303), (28685,294), (3272,319), (4521,343), (25280,287), (28561,375), (7305,298), (28596,367), (7342,370), (28677,363), (28676,512)] (by decide +kernel)
private theorem r29264 : OptReplay.Span certDb 29264 29265 :=
  OptReplay.advanceRup certDb 29264 [(1088,119), (25741,15), (7251,23), (7278,266), (7281,110), (6743,71), (7319,322), (25779,302), (4002,371), (3215,375), (7342,512)] (by decide +kernel)
private theorem r29265 : OptReplay.Span certDb 29265 29266 :=
  OptReplay.advanceRup certDb 29265 [(7458,278), (7328,338), (5099,303), (652,299), (7305,512)] (by decide +kernel)
private theorem r29266 : OptReplay.Span certDb 29266 29267 :=
  OptReplay.advanceRup certDb 29266 [(1132,103), (1212,47), (29264,7), (7267,258), (7273,126), (573,283), (6306,87), (7291,286), (29265,342), (20475,366), (3248,512)] (by decide +kernel)
private theorem r29267 : OptReplay.Span certDb 29267 29268 :=
  OptReplay.advanceRup certDb 29267 [(1132,103), (1212,47), (1201,63), (1088,119), (29263,359), (7336,354), (29266,326), (3213,375), (3318,287), (3316,319), (7342,370), (7291,282), (7315,314), (4004,512)] (by decide +kernel)
private theorem r29268 : OptReplay.Span certDb 29268 29269 :=
  OptReplay.advanceRup certDb 29268 [(1212,47), (1132,103), (29267,262), (3319,327), (392,287), (383,359), (391,303), (29254,343), (7291,282), (7336,354), (7305,298), (418,379), (573,259), (29264,7), (4649,339), (17706,126), (7328,86), (6306,512)] (by decide +kernel)
private theorem r29269 : OptReplay.Span certDb 29269 29270 :=
  OptReplay.advanceRup certDb 29269 [(28685,294), (3272,319), (4521,343), (25280,287), (7291,282), (709,315), (7315,62), (1193,71), (7319,322), (5239,259), (5019,339), (7267,6), (7328,86), (7088,512)] (by decide +kernel)
private theorem r29270 : OptReplay.Span certDb 29270 29271 :=
  OptReplay.advanceRup certDb 29270 [(7336,354), (478,371), (571,283), (7291,286), (3216,375), (3248,367), (3302,343), (29214,259), (7342,118), (7267,6), (1090,15), (6495,111), (6546,87), (7278,266), (7339,362), (7328,338), (4391,512)] (by decide +kernel)
private theorem r29271 : OptReplay.Span certDb 29271 29272 :=
  OptReplay.advanceRup certDb 29271 [(29269,359), (29270,102), (27225,7), (1131,71), (7267,258), (7319,322), (4053,371), (649,339), (5229,315), (5239,283), (7291,286), (20477,319), (3216,375), (3302,343), (7315,62), (7342,118), (7328,86), (6542,512)] (by decide +kernel)
private theorem r29272 : OptReplay.Span certDb 29272 29273 :=
  OptReplay.advanceRup certDb 29272 [(29268,55), (7312,306), (29271,326), (3318,287), (547,359), (3317,303), (23500,343), (7291,282), (29270,102), (27588,259), (27225,7), (7267,512)] (by decide +kernel)
private theorem r29273 : OptReplay.Span certDb 29273 29274 :=
  OptReplay.advanceRup certDb 29273 [(29268,55), (7312,306), (29272,262), (3319,327), (392,287), (383,359), (3249,367), (391,303), (29254,343), (7291,282), (25691,347), (571,355), (709,315), (7336,102), (7482,322), (5019,339), (4405,363), (7328,86), (7339,110), (6866,79), (6853,95), (6707,15), (7282,512)] (by decide +kernel)
private theorem r29274 : OptReplay.Span certDb 29274 29275 :=
  OptReplay.advanceRup certDb 29274 [(7267,6), (27222,115), (28795,371), (23600,63), (25329,110), (25705,512)] (by decide +kernel)
private theorem r29275 : OptReplay.Span certDb 29275 29276 :=
  OptReplay.advanceRup certDb 29275 [(27222,115), (25623,27), (27883,83), (1158,67), (7267,6), (25129,15), (7278,266), (29274,87), (7328,338), (5023,323), (4039,371), (7319,70), (7342,118), (6561,512)] (by decide +kernel)
private theorem r29276 : OptReplay.Span certDb 29276 29277 :=
  OptReplay.advanceRup certDb 29276 [(27222,115), (25623,27), (27883,83), (573,355), (7481,370), (28795,87), (4040,339), (7328,512)] (by decide +kernel)
private theorem r29277 : OptReplay.Span certDb 29277 29278 :=
  OptReplay.advanceRup certDb 29277 [(23244,18), (7037,51), (7312,54), (29137,271), (7041,3), (27222,115), (25623,27), (27883,83), (28685,294), (3272,319), (4521,343), (25280,287), (28561,375), (28596,367), (7291,282), (29276,259), (7267,6), (29275,102), (6902,47), (1081,119), (29263,512)] (by decide +kernel)
private theorem r29278 : OptReplay.Span certDb 29278 29279 :=
  OptReplay.advanceRup certDb 29278 [(4009,371), (4668,323), (13971,118), (7319,70), (6561,512)] (by decide +kernel)
private theorem r29279 : OptReplay.Span certDb 29279 29280 :=
  OptReplay.advanceRup certDb 29279 [(1171,71), (1086,119), (7319,322), (7342,370), (4002,512)] (by decide +kernel)
private theorem r29280 : OptReplay.Span certDb 29280 29281 :=
  OptReplay.advanceRup certDb 29280 [(475,363), (23196,299), (3993,323), (7339,110), (7305,46), (7319,70), (6746,512)] (by decide +kernel)
private theorem r29281 : OptReplay.Span certDb 29281 29282 :=
  OptReplay.advanceRup certDb 29281 [(25129,15), (7278,266), (29278,283), (7291,286), (3216,375), (3248,367), (3323,303), (29279,87), (7328,338), (29280,371), (13971,118), (6561,71), (6570,47), (7319,322), (7305,298), (5021,512)] (by decide +kernel)
private theorem r29282 : OptReplay.Span certDb 29282 29283 :=
  OptReplay.advanceRup certDb 29282 [(7336,354), (29273,39), (29281,7), (7267,258), (7273,126), (573,283), (569,323), (7291,286), (7319,70), (20477,319), (3216,375), (3248,367), (3323,303), (25696,87), (7328,338), (29265,46), (4629,347), (29170,23), (17721,95), (13973,512)] (by decide +kernel)
private theorem r29283 : OptReplay.Span certDb 29283 29284 :=
  OptReplay.advanceRup certDb 29283 [(29273,39), (7336,354), (29282,342), (3302,287), (7291,282), (573,259), (7267,6), (25129,15), (29278,267), (7278,512)] (by decide +kernel)
private theorem r29284 : OptReplay.Span certDb 29284 29285 :=
  OptReplay.advanceRup certDb 29284 [(1129,79), (6895,63), (20463,87), (25129,15), (6904,23), (24374,94), (7278,266), (24583,71), (488,275), (7319,322), (4032,339), (4052,315), (7328,342), (13961,286), (3302,512)] (by decide +kernel)
private theorem r29285 : OptReplay.Span certDb 29285 29286 :=
  OptReplay.advanceRup certDb 29285 [(751,267), (3986,363), (7278,14), (7339,366), (6903,23), (6901,47), (26669,375), (27535,303), (13950,274), (7305,298), (4067,512)] (by decide +kernel)
private theorem r29286 : OptReplay.Span certDb 29286 29287 :=
  OptReplay.advanceRup certDb 29286 [(23244,18), (7037,51), (7312,54), (1158,67), (27222,115), (25623,27), (27883,83), (7041,3), (29137,271), (29273,39), (29277,359), (29283,102), (1081,119), (13971,370), (29284,7), (7267,258), (28592,111), (29285,283), (7291,286), (3248,367), (3302,343), (7339,362), (23439,323), (3971,339), (7319,70), (7328,86), (6869,512)] (by decide +kernel)
private theorem r29287 : OptReplay.Span certDb 29287 29288 :=
  OptReplay.advanceRup certDb 29287 [(573,259), (7267,6), (25129,15), (7278,266), (4365,363), (4009,371), (4682,299), (7339,110), (13971,118), (7305,46), (6494,512)] (by decide +kernel)
private theorem r29288 : OptReplay.Span certDb 29288 29289 :=
  OptReplay.advanceRup certDb 29288 [(1081,119), (25129,15), (6904,23), (29056,111), (7281,512)] (by decide +kernel)
private theorem r29289 : OptReplay.Span certDb 29289 29290 :=
  OptReplay.advanceRup certDb 29289 [(23244,18), (7037,51), (7312,54), (1158,67), (27222,115), (25623,27), (27883,83), (7041,3), (29137,271), (29273,39), (29286,326), (3318,287), (547,359), (3317,303), (505,367), (7291,282), (29287,355), (7481,370), (7336,102), (29288,7), (7267,258), (28592,111), (29285,512)] (by decide +kernel)
private theorem r29290 : OptReplay.Span certDb 29290 29291 :=
  OptReplay.advanceRup certDb 29290 [(7336,354), (29281,7), (573,259), (7273,126), (28335,267), (7278,14), (7450,298), (28334,512)] (by decide +kernel)
private theorem r29291 : OptReplay.Span certDb 29291 29292 :=
  OptReplay.advanceRup certDb 29291 [(1158,67), (27222,115), (25623,27), (27883,83), (23244,18), (7037,51), (7041,3), (29137,271), (29273,39), (7312,54), (29289,262), (3319,327), (392,287), (383,359), (3249,367), (391,303), (29254,343), (7291,282), (29290,102), (1081,119), (13971,370), (29284,7), (28592,111), (29285,259), (7339,362), (476,275), (477,267), (3980,315), (7278,14), (7450,298), (27465,127), (417,379), (17706,512)] (by decide +kernel)
private theorem r29292 : OptReplay.Span certDb 29292 29293 :=
  OptReplay.advanceRup certDb 29292 [(571,355), (650,339), (22781,370), (3981,363), (28676,512)] (by decide +kernel)
private theorem r29293 : OptReplay.Span certDb 29293 29294 :=
  OptReplay.advanceRup certDb 29293 [(7267,6), (7450,266), (5032,339), (26561,87), (7328,512)] (by decide +kernel)
private theorem r29294 : OptReplay.Span certDb 29294 29295 :=
  OptReplay.advanceRup certDb 29294 [(3273,303), (28685,294), (3272,319), (4521,343), (25280,287), (28561,375), (28596,367), (7291,282), (724,275), (29292,299), (7305,46), (29293,258), (4064,371), (5033,339), (5239,323), (751,267), (7328,86), (7342,118), (7463,362), (28667,512)] (by decide +kernel)
private theorem r29295 : OptReplay.Span certDb 29295 29296 :=
  OptReplay.advanceRup certDb 29295 [(650,299), (5032,267), (7450,512)] (by decide +kernel)
private theorem r29296 : OptReplay.Span certDb 29296 29297 :=
  OptReplay.advanceRup certDb 29296 [(724,275), (571,355), (709,315), (7336,102), (20463,87), (29295,339), (7328,342), (7451,322), (3301,319), (4868,347), (7315,62), (13973,94), (6863,512)] (by decide +kernel)
private theorem r29297 : OptReplay.Span certDb 29297 29298 :=
  OptReplay.advanceRup certDb 29297 [(1171,71), (26561,47), (7319,322), (7305,298), (4664,512)] (by decide +kernel)
private theorem r29298 : OptReplay.Span certDb 29298 29299 :=
  OptReplay.advanceRup certDb 29298 [(29297,87), (7328,338), (651,275), (4644,323), (3538,379), (4348,363), (25433,266), (7319,70), (7339,110), (29074,512)] (by decide +kernel)
private theorem r29299 : OptReplay.Span certDb 29299 29300 :=
  OptReplay.advanceRup certDb 29299 [(29294,359), (29273,39), (7267,6), (29296,283), (7291,286), (3216,375), (3248,367), (3302,343), (3323,303), (29298,355), (7336,102), (7452,378), (20463,87), (28152,266), (7328,338), (3515,363), (483,371), (650,299), (7339,110), (13971,118), (7305,46), (6494,512)] (by decide +kernel)
private theorem r29300 : OptReplay.Span certDb 29300 29301 :=
  OptReplay.advanceRup certDb 29300 [(571,355), (4064,371), (5239,323), (7336,102), (13971,118), (7319,70), (25983,512)] (by decide +kernel)
private theorem r29301 : OptReplay.Span certDb 29301 29302 :=
  OptReplay.advanceRup certDb 29301 [(4053,323), (4062,299), (7319,70), (7305,46), (6870,512)] (by decide +kernel)
private theorem r29302 : OptReplay.Span certDb 29302 29303 :=
  OptReplay.advanceRup certDb 29302 [(29301,371), (13971,118), (24269,47), (25983,71), (24646,95), (7305,298), (7319,322), (13973,346), (4871,512)] (by decide +kernel)
private theorem r29303 : OptReplay.Span certDb 29303 29304 :=
  OptReplay.advanceRup certDb 29303 [(29291,306), (1158,67), (27222,115), (25623,27), (27883,83), (23244,18), (7037,51), (7041,3), (29137,271), (29273,39), (29294,359), (29299,258), (29300,283), (7291,286), (20477,319), (3216,375), (3248,367), (3302,343), (3323,303), (29214,102), (29302,87), (7328,338), (483,371), (649,323), (13971,118), (28743,110), (28734,512)] (by decide +kernel)
private theorem r29304 : OptReplay.Span certDb 29304 29305 :=
  OptReplay.advanceRup certDb 29304 [(29291,306), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (29303,326), (3213,375), (3318,287), (547,359), (3317,303), (23500,343), (505,367), (7291,282), (27588,259), (29292,299), (29293,47), (7305,512)] (by decide +kernel)
private theorem r29305 : OptReplay.Span certDb 29305 29306 :=
  OptReplay.advanceRup certDb 29305 [(6389,99), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (29262,31), (29273,39), (29291,306), (29304,262), (3319,327), (392,287), (383,359), (3249,367), (391,303), (29254,343), (7291,282), (25691,347), (27588,259), (724,275), (571,355), (709,315), (29295,339), (29296,7), (7336,102), (7482,322), (7328,86), (4405,363), (7339,110), (1107,71), (6696,23), (6689,95), (16543,278), (13973,318), (3334,512)] (by decide +kernel)
private theorem r29306 : OptReplay.Span certDb 29306 29307 :=
  OptReplay.advanceRup certDb 29306 [(1133,103), (7267,6), (6572,119), (7205,71), (7245,47), (25129,15), (29263,359), (7278,266), (7336,354), (733,299), (568,323), (7305,302), (7319,326), (3317,512)] (by decide +kernel)
private theorem r29307 : OptReplay.Span certDb 29307 29308 :=
  OptReplay.advanceRup certDb 29307 [(7312,54), (1133,103), (29306,262), (3319,327), (392,287), (383,359), (3249,367), (391,303), (29254,343), (7336,354), (568,323), (7319,70), (7205,7), (7079,87), (28950,118), (29253,512)] (by decide +kernel)
private theorem r29308 : OptReplay.Span certDb 29308 29309 :=
  OptReplay.advanceRup certDb 29308 [(7312,54), (1133,103), (29307,258), (25125,267), (572,355), (7278,14), (7336,358), (6571,119), (7244,47), (383,263), (29263,512)] (by decide +kernel)
private theorem r29309 : OptReplay.Span certDb 29309 29310 :=
  OptReplay.advanceRup certDb 29309 [(7267,6), (29137,271), (27222,115), (25623,27), (547,327), (3273,303), (28685,294), (3272,319), (4521,343), (25280,287), (28561,375), (7305,46), (28596,367), (7291,282), (6902,103), (29275,512)] (by decide +kernel)
private theorem r29310 : OptReplay.Span certDb 29310 29311 :=
  OptReplay.advanceRup certDb 29310 [(733,299), (614,347), (568,323), (3554,379), (4684,283), (4363,363), (7319,70), (7492,314), (7291,286), (25126,338), (6561,119), (4034,371), (3216,375), (7342,512)] (by decide +kernel)
private theorem r29311 : OptReplay.Span certDb 29311 29312 :=
  OptReplay.advanceRup certDb 29311 [(25129,15), (7278,266), (733,299), (29310,355), (7336,102), (1081,119), (6902,47), (29284,371), (7305,302), (7342,374), (3215,512)] (by decide +kernel)
private theorem r29312 : OptReplay.Span certDb 29312 29313 :=
  OptReplay.advanceRup certDb 29312 [(7037,51), (7312,54), (29137,271), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (7267,6), (25129,15), (7278,266), (733,299), (29309,359), (29311,326), (3318,287), (3317,303), (7291,282), (7305,46), (4684,355), (6902,103), (7336,512)] (by decide +kernel)
private theorem r29313 : OptReplay.Span certDb 29313 29314 :=
  OptReplay.advanceRup certDb 29313 [(4684,267), (4681,299), (7278,14), (27608,512)] (by decide +kernel)
private theorem r29314 : OptReplay.Span certDb 29314 29315 :=
  OptReplay.advanceRup certDb 29314 [(7037,51), (7312,54), (29137,271), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (29312,262), (3319,327), (392,287), (383,359), (391,303), (29254,343), (7291,282), (29311,7), (29313,355), (7336,102), (24401,379), (17706,126), (6278,23), (27470,14), (6274,63), (27608,298), (5321,275), (711,315), (13961,512)] (by decide +kernel)
private theorem r29315 : OptReplay.Span certDb 29315 29316 :=
  OptReplay.advanceRup certDb 29315 [(547,327), (28685,294), (3272,319), (4521,343), (25280,287), (28561,375), (28596,367), (7291,282), (28647,275), (23561,338), (5277,315), (26828,379), (4069,371), (649,323), (652,299), (7492,362), (7342,118), (7319,70), (28664,512)] (by decide +kernel)
private theorem r29316 : OptReplay.Span certDb 29316 29317 :=
  OptReplay.advanceRup certDb 29316 [(7291,282), (23561,338), (5277,315), (653,275), (649,323), (13961,62), (7319,70), (6886,512)] (by decide +kernel)
private theorem r29317 : OptReplay.Span certDb 29317 29318 :=
  OptReplay.advanceRup certDb 29317 [(3216,375), (3248,367), (3323,303), (7342,370), (7339,362), (7305,298), (3983,512)] (by decide +kernel)
private theorem r29318 : OptReplay.Span certDb 29318 29319 :=
  OptReplay.advanceRup certDb 29318 [(25129,7), (1081,119), (28592,111), (6903,23), (6901,47), (29317,287), (7291,282), (29316,326), (23561,338), (5277,315), (26828,379), (3316,319), (505,367), (653,275), (652,299), (27465,127), (13983,512)] (by decide +kernel)
private theorem r29319 : OptReplay.Span certDb 29319 29320 :=
  OptReplay.advanceRup certDb 29319 [(29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (7312,54), (29308,31), (29314,258), (25125,267), (572,355), (23637,347), (7278,14), (29318,103), (7336,358), (383,263), (29315,512)] (by decide +kernel)
private theorem r29320 : OptReplay.Span certDb 29320 29321 :=
  OptReplay.advanceRup certDb 29320 [(3273,303), (3272,319), (7305,46), (7315,62), (7229,512)] (by decide +kernel)
private theorem r29321 : OptReplay.Span certDb 29321 29322 :=
  OptReplay.advanceRup certDb 29321 [(26674,362), (26680,347), (24264,512)] (by decide +kernel)
private theorem r29322 : OptReplay.Span certDb 29322 29323 :=
  OptReplay.advanceRup certDb 29322 [(1135,103), (29320,359), (7336,512)] (by decide +kernel)
private theorem r29323 : OptReplay.Span certDb 29323 29324 :=
  OptReplay.advanceRup certDb 29323 [(7267,262), (383,359), (391,303), (29254,343), (7336,102), (7305,46), (1052,127), (6907,15), (6874,87), (17706,378), (7278,266), (7328,338), (3582,512)] (by decide +kernel)
private theorem r29324 : OptReplay.Span certDb 29324 29325 :=
  OptReplay.advanceRup certDb 29324 [(547,327), (29234,512)] (by decide +kernel)
private theorem r29325 : OptReplay.Span certDb 29325 29326 :=
  OptReplay.advanceRup certDb 29325 [(6893,71), (6518,119), (7319,326), (7342,374), (3213,512)] (by decide +kernel)
private theorem r29326 : OptReplay.Span certDb 29326 29327 :=
  OptReplay.advanceRup certDb 29326 [(29321,355), (708,315), (723,299), (29322,7), (29323,258), (25125,267), (3609,379), (5031,339), (17188,346), (23562,371), (7278,14), (7492,362), (20473,323), (29325,103), (7336,358), (547,327), (383,263), (29206,39), (29324,512)] (by decide +kernel)
private theorem r29327 : OptReplay.Span certDb 29327 29328 :=
  OptReplay.advanceRup certDb 29327 [(708,315), (723,299), (3273,303), (28685,294), (3272,319), (4521,343), (25280,287), (7305,46), (7315,62), (7291,282), (7231,23), (26561,87), (7197,71), (7328,338), (28460,512)] (by decide +kernel)
private theorem r29328 : OptReplay.Span certDb 29328 29329 :=
  OptReplay.advanceRup certDb 29328 [(7267,6), (29321,355), (708,315), (723,299), (724,275), (5237,323), (5308,267), (672,331), (25702,338), (7504,362), (23483,118), (28659,512)] (by decide +kernel)
private theorem r29329 : OptReplay.Span certDb 29329 29330 :=
  OptReplay.advanceRup certDb 29329 [(7267,6), (29321,355), (29328,283), (7291,286), (7452,378), (3302,343), (28152,266), (3582,339), (7328,512)] (by decide +kernel)
private theorem r29330 : OptReplay.Span certDb 29330 29331 :=
  OptReplay.advanceRup certDb 29330 [(29321,355), (708,315), (723,299), (7267,6), (29327,359), (7336,102), (20463,87), (29329,326), (3317,303), (3316,319), (7305,46), (7315,62), (6897,512)] (by decide +kernel)
private theorem r29331 : OptReplay.Span certDb 29331 29332 :=
  OptReplay.advanceRup certDb 29331 [(723,299), (29330,262), (3319,327), (392,287), (383,359), (391,303), (29254,343), (7291,282), (27608,15), (5308,267), (7278,512)] (by decide +kernel)
private theorem r29332 : OptReplay.Span certDb 29332 29333 :=
  OptReplay.advanceRup certDb 29332 [(6389,99), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (29305,290), (29319,306), (723,299), (708,315), (29326,31), (29331,258), (3609,379), (5031,339), (5309,283), (23562,371), (7492,362), (20473,323), (7291,286), (3216,375), (3318,327), (3302,343), (382,359), (7342,118), (7319,70), (29214,102), (25983,512)] (by decide +kernel)
private theorem r29333 : OptReplay.Span certDb 29333 29334 :=
  OptReplay.advanceRup certDb 29333 [(4360,363), (4682,267), (7339,110), (7278,14), (25742,512)] (by decide +kernel)
private theorem r29334 : OptReplay.Span certDb 29334 29335 :=
  OptReplay.advanceRup certDb 29334 [(23660,371), (673,331), (4666,323), (7342,118), (7319,70), (6572,55), (7145,79), (13977,512)] (by decide +kernel)
private theorem r29335 : OptReplay.Span certDb 29335 29336 :=
  OptReplay.advanceRup certDb 29335 [(1135,103), (18449,63), (23486,78), (20454,512)] (by decide +kernel)
private theorem r29336 : OptReplay.Span certDb 29336 29337 :=
  OptReplay.advanceRup certDb 29336 [(29335,15), (7278,266), (29333,283), (29334,512)] (by decide +kernel)
private theorem r29337 : OptReplay.Span certDb 29337 29338 :=
  OptReplay.advanceRup certDb 29337 [(1135,103), (7336,354), (29336,299), (7305,46), (7245,55), (7229,63), (6764,111), (7014,95), (1217,39), (26561,87), (29020,70), (13973,346), (7328,338), (25687,512)] (by decide +kernel)
private theorem r29338 : OptReplay.Span certDb 29338 29339 :=
  OptReplay.advanceRup certDb 29338 [(4361,363), (4007,371), (7339,110), (28673,512)] (by decide +kernel)
private theorem r29339 : OptReplay.Span certDb 29339 29340 :=
  OptReplay.advanceRup certDb 29339 [(569,323), (7319,70), (23636,347), (4367,363), (20444,111), (7339,512)] (by decide +kernel)
private theorem r29340 : OptReplay.Span certDb 29340 29341 :=
  OptReplay.advanceRup certDb 29340 [(7267,258), (569,323), (7319,70), (29338,299), (7305,46), (29339,267), (7278,14), (26679,95), (7228,63), (7209,39), (6748,111), (7315,314), (13973,346), (7339,362), (4344,512)] (by decide +kernel)
private theorem r29341 : OptReplay.Span certDb 29341 29342 :=
  OptReplay.advanceRup certDb 29341 [(3984,363), (28555,267), (7339,110), (7278,14), (6708,512)] (by decide +kernel)
private theorem r29342 : OptReplay.Span certDb 29342 29343 :=
  OptReplay.advanceRup certDb 29342 [(29337,7), (7267,258), (29340,355), (7481,370), (7336,102), (29341,299), (7305,46), (6907,15), (6704,111), (7278,266), (7339,362), (23636,347), (22674,512)] (by decide +kernel)
private theorem r29343 : OptReplay.Span certDb 29343 29344 :=
  OptReplay.advanceRup certDb 29343 [(7336,354), (567,331), (29333,299), (7491,338), (7450,266), (7305,46), (4651,275), (4039,371), (4646,323), (4365,363), (22088,23), (13950,110), (7342,118), (7319,70), (6488,512)] (by decide +kernel)
private theorem r29344 : OptReplay.Span certDb 29344 29345 :=
  OptReplay.advanceRup certDb 29344 [(7267,6), (29343,102), (27225,39), (20463,87), (13973,94), (7328,338), (26555,15), (6501,119), (7278,266), (7342,370), (4039,512)] (by decide +kernel)
private theorem r29345 : OptReplay.Span certDb 29345 29346 :=
  OptReplay.advanceRup certDb 29345 [(29344,258), (573,355), (7481,370), (7336,102), (3986,363), (4040,339), (7339,110), (7328,86), (1107,71), (29149,323), (7319,512)] (by decide +kernel)
private theorem r29346 : OptReplay.Span certDb 29346 29347 :=
  OptReplay.advanceRup certDb 29346 [(29342,31), (7291,282), (25691,347), (29345,512)] (by decide +kernel)
private theorem r29347 : OptReplay.Span certDb 29347 29348 :=
  OptReplay.advanceRup certDb 29347 [(1135,103), (29335,15), (7336,354), (7278,266), (568,323), (4363,363), (7319,70), (7339,110), (6749,512)] (by decide +kernel)
private theorem r29348 : OptReplay.Span certDb 29348 29349 :=
  OptReplay.advanceRup certDb 29348 [(29347,7), (7267,258), (25125,267), (572,355), (7278,14), (7336,102), (6909,39), (6893,71), (6518,119), (26679,95), (7319,322), (7342,370), (20051,512)] (by decide +kernel)
private theorem r29349 : OptReplay.Span certDb 29349 29350 :=
  OptReplay.advanceRup certDb 29349 [(568,323), (4684,267), (7319,70), (7278,14), (22137,512)] (by decide +kernel)
private theorem r29350 : OptReplay.Span certDb 29350 29351 :=
  OptReplay.advanceRup certDb 29350 [(733,299), (5276,315), (7305,46), (7315,62), (6897,512)] (by decide +kernel)
private theorem r29351 : OptReplay.Span certDb 29351 29352 :=
  OptReplay.advanceRup certDb 29351 [(29349,355), (7336,102), (20463,87), (29350,267), (7278,14), (17282,118), (29161,512)] (by decide +kernel)
private theorem r29352 : OptReplay.Span certDb 29352 29353 :=
  OptReplay.advanceRup certDb 29352 [(29348,31), (7291,282), (29351,7), (7267,258), (572,355), (23561,338), (5277,315), (7336,102), (649,323), (652,299), (7315,62), (7319,70), (7305,46), (6887,512)] (by decide +kernel)
private theorem r29353 : OptReplay.Span certDb 29353 29354 :=
  OptReplay.advanceRup certDb 29353 [(7267,6), (1135,103), (29204,39), (7336,354), (29296,283), (29298,512)] (by decide +kernel)
private theorem r29354 : OptReplay.Span certDb 29354 29355 :=
  OptReplay.advanceRup certDb 29354 [(4065,371), (5034,339), (7342,118), (7328,86), (6505,512)] (by decide +kernel)
private theorem r29355 : OptReplay.Span certDb 29355 29356 :=
  OptReplay.advanceRup certDb 29355 [(29353,258), (29214,102), (1135,7), (29354,267), (7278,14), (6909,39), (6893,71), (6518,119), (26679,95), (7319,322), (7342,370), (20051,512)] (by decide +kernel)
private theorem r29356 : OptReplay.Span certDb 29356 29357 :=
  OptReplay.advanceRup certDb 29356 [(6389,99), (29137,271), (23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (29332,310), (23625,375), (3247,367), (3322,263), (628,343), (664,287), (663,303), (3320,319), (7468,278), (17729,327), (7457,294), (3281,359), (29352,291), (29346,306), (29355,31), (7291,282), (724,275), (709,315), (25691,347), (7315,62), (28660,339), (7482,322), (7328,86), (5239,259), (4405,363), (26543,512)] (by decide +kernel)
private theorem r29357 : OptReplay.Span certDb 29357 29358 :=
  OptReplay.advanceRup certDb 29357 [(547,327), (21488,295), (28561,375), (7319,322), (7457,302), (7342,370), (4045,331), (4002,355), (27535,367), (13985,512)] (by decide +kernel)
private theorem r29358 : OptReplay.Span certDb 29358 29359 :=
  OptReplay.advanceRup certDb 29358 [(1133,103), (7336,354), (7205,71), (7249,39), (7319,322), (29219,290), (568,512)] (by decide +kernel)
private theorem r29359 : OptReplay.Span certDb 29359 29360 :=
  OptReplay.advanceRup certDb 29359 [(7278,266), (7267,6), (16546,298), (13971,370), (29333,283), (23660,512)] (by decide +kernel)
private theorem r29360 : OptReplay.Span certDb 29360 29361 :=
  OptReplay.advanceRup certDb 29360 [(1133,103), (7267,6), (1059,127), (29335,15), (6572,119), (20410,94), (7249,39), (7205,71), (7245,47), (7278,266), (1148,79), (29357,359), (7459,286), (7336,354), (20477,319), (29358,326), (5081,295), (505,367), (29359,290), (733,299), (3554,379), (13983,512)] (by decide +kernel)
private theorem r29361 : OptReplay.Span certDb 29361 29362 :=
  OptReplay.advanceRup certDb 29361 [(23244,18), (7037,51), (7312,54), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (28795,87), (7328,338), (653,275), (652,299), (3971,363), (28662,512)] (by decide +kernel)
private theorem r29362 : OptReplay.Span certDb 29362 29363 :=
  OptReplay.advanceRup certDb 29362 [(23244,18), (7037,51), (7312,54), (29137,271), (7041,3), (27222,115), (25623,27), (27883,83), (547,327), (21488,295), (28561,375), (7457,302), (27535,367), (4532,319), (23495,350), (25280,287), (583,343), (29361,371), (7342,118), (6572,7), (1086,87), (6492,111), (1089,23), (7328,338), (7339,362), (7272,70), (653,275), (28664,512)] (by decide +kernel)
private theorem r29363 : OptReplay.Span certDb 29363 29364 :=
  OptReplay.advanceRup certDb 29363 [(23636,267), (4637,315), (7278,14), (7315,62), (18449,512)] (by decide +kernel)
private theorem r29364 : OptReplay.Span certDb 29364 29365 :=
  OptReplay.advanceRup certDb 29364 [(29187,39), (7319,70), (13973,94), (6994,512)] (by decide +kernel)
private theorem r29365 : OptReplay.Span certDb 29365 29366 :=
  OptReplay.advanceRup certDb 29365 [(23244,18), (7037,51), (7312,54), (29137,271), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (1133,103), (29360,258), (29362,359), (7459,286), (7336,354), (20477,319), (572,291), (24480,379), (569,323), (29363,347), (7482,314), (4675,275), (4355,363), (29364,326), (5081,295), (505,367), (24088,374), (28850,71), (7339,110), (3808,343), (13939,22), (1225,7), (23555,512)] (by decide +kernel)
private theorem r29366 : OptReplay.Span certDb 29366 29367 :=
  OptReplay.advanceRup certDb 29366 [(27222,115), (25623,27), (27883,83), (7481,370), (23618,339), (28795,87), (7328,512)] (by decide +kernel)
private theorem r29367 : OptReplay.Span certDb 29367 29368 :=
  OptReplay.advanceRup certDb 29367 [(23244,18), (7037,51), (7312,54), (7041,3), (7267,6), (25129,15), (7278,266), (25076,275), (27222,115), (25623,27), (1158,67), (29366,354), (25706,314), (29333,299), (4365,363), (22774,338), (28662,512)] (by decide +kernel)
private theorem r29368 : OptReplay.Span certDb 29368 29369 :=
  OptReplay.advanceRup certDb 29368 [(23244,18), (7037,51), (7041,3), (28175,379), (7312,54), (27222,115), (25623,27), (1158,67), (7267,6), (25129,15), (7278,266), (674,331), (25076,275), (29367,290), (733,299), (5276,315), (24654,371), (5243,323), (7492,362), (7491,338), (7342,118), (7319,70), (28664,512)] (by decide +kernel)
private theorem r29369 : OptReplay.Span certDb 29369 29370 :=
  OptReplay.advanceRup certDb 29369 [(23244,18), (7037,51), (7312,54), (29137,271), (7041,3), (27222,115), (25623,27), (547,327), (21488,295), (28561,375), (7457,302), (27535,367), (4532,319), (23495,350), (25280,287), (583,343), (7291,282), (29368,258), (29361,371), (751,267), (29276,290), (7342,118), (7278,14), (5277,315), (6563,63), (7315,512)] (by decide +kernel)
private theorem r29370 : OptReplay.Span certDb 29370 29371 :=
  OptReplay.advanceRup certDb 29370 [(7481,370), (7336,102), (23618,339), (488,275), (6895,63), (7451,322), (7315,314), (4052,512)] (by decide +kernel)
private theorem r29371 : OptReplay.Span certDb 29371 29372 :=
  OptReplay.advanceRup certDb 29371 [(4002,323), (4006,299), (7319,70), (7305,46), (7202,512)] (by decide +kernel)
private theorem r29372 : OptReplay.Span certDb 29372 29373 :=
  OptReplay.advanceRup certDb 29372 [(29371,371), (7342,118), (6561,71), (6570,47), (7319,322), (7305,298), (4666,512)] (by decide +kernel)
private theorem r29373 : OptReplay.Span certDb 29373 29374 :=
  OptReplay.advanceRup certDb 29373 [(7267,6), (25129,15), (7278,266), (29372,355), (7336,102), (29370,290), (6902,47), (733,299), (7305,512)] (by decide +kernel)
private theorem r29374 : OptReplay.Span certDb 29374 29375 :=
  OptReplay.advanceRup certDb 29374 [(1132,39), (6901,47), (6864,95), (7305,298), (13973,346), (4023,512)] (by decide +kernel)
private theorem r29375 : OptReplay.Span certDb 29375 29376 :=
  OptReplay.advanceRup certDb 29375 [(7336,102), (7481,370), (1129,79), (29173,379), (29374,15), (7278,266), (7282,94), (29148,323), (6859,71), (7319,512)] (by decide +kernel)
private theorem r29376 : OptReplay.Span certDb 29376 29377 :=
  OptReplay.advanceRup certDb 29376 [(29372,7), (4367,363), (4011,371), (28555,299), (7342,118), (7305,46), (1081,103), (6223,127), (7273,512)] (by decide +kernel)
private theorem r29377 : OptReplay.Span certDb 29377 29378 :=
  OptReplay.advanceRup certDb 29377 [(569,323), (7319,70), (475,363), (4007,299), (4010,275), (3991,347), (7305,46), (28168,111), (6337,23), (13950,512)] (by decide +kernel)
private theorem r29378 : OptReplay.Span certDb 29378 29379 :=
  OptReplay.advanceRup certDb 29378 [(569,323), (7319,70), (1089,23), (24854,95), (1088,39), (6559,63), (13973,346), (7315,314), (4637,512)] (by decide +kernel)
private theorem r29379 : OptReplay.Span certDb 29379 29380 :=
  OptReplay.advanceRup certDb 29379 [(29375,354), (29376,267), (7278,14), (25129,7), (29378,119), (7342,370), (29374,103), (29377,127), (7273,512)] (by decide +kernel)
private theorem r29380 : OptReplay.Span certDb 29380 29381 :=
  OptReplay.advanceRup certDb 29380 [(29379,290), (25125,267), (572,355), (7278,14), (7336,102), (1081,119), (6901,47), (7342,370), (7305,298), (24041,512)] (by decide +kernel)
private theorem r29381 : OptReplay.Span certDb 29381 29382 :=
  OptReplay.advanceRup certDb 29381 [(20477,319), (586,351), (7487,294), (5098,303), (3829,375), (29373,258), (29380,512)] (by decide +kernel)
private theorem r29382 : OptReplay.Span certDb 29382 29383 :=
  OptReplay.advanceRup certDb 29382 [(28351,127), (22088,47), (13983,512)] (by decide +kernel)
private theorem r29383 : OptReplay.Span certDb 29383 29384 :=
  OptReplay.advanceRup certDb 29383 [(7312,54), (412,379), (4009,283), (4002,323), (4006,299), (488,275), (29382,23), (13939,70), (16588,62), (7195,512)] (by decide +kernel)
private theorem r29384 : OptReplay.Span certDb 29384 29385 :=
  OptReplay.advanceRup certDb 29384 [(1201,63), (7251,23), (7315,314), (13939,274), (5274,512)] (by decide +kernel)
private theorem r29385 : OptReplay.Span certDb 29385 29386 :=
  OptReplay.advanceRup certDb 29385 [(29384,39), (23134,118), (1086,87), (1089,23), (7328,338), (13939,274), (5038,512)] (by decide +kernel)
private theorem r29386 : OptReplay.Span certDb 29386 29387 :=
  OptReplay.advanceRup certDb 29386 [(7267,6), (25129,15), (7138,79), (7202,47), (6561,119), (24374,94), (29359,38), (1151,512)] (by decide +kernel)
private theorem r29387 : OptReplay.Span certDb 29387 29388 :=
  OptReplay.advanceRup certDb 29387 [(4666,323), (29385,512)] (by decide +kernel)
private theorem r29388 : OptReplay.Span certDb 29388 29389 :=
  OptReplay.advanceRup certDb 29388 [(23244,18), (7037,51), (7312,54), (7041,3), (7267,6), (29370,354), (23548,275), (28708,379), (526,363), (28864,119), (13971,38), (1201,63), (7091,87), (6332,127), (25792,95), (21829,512)] (by decide +kernel)
private theorem r29389 : OptReplay.Span certDb 29389 29390 :=
  OptReplay.advanceRup certDb 29389 [(1212,47), (7091,87), (7251,23), (6332,127), (7328,338), (13939,274), (13983,378), (3540,512)] (by decide +kernel)
private theorem r29390 : OptReplay.Span certDb 29390 29391 :=
  OptReplay.advanceRup certDb 29390 [(23244,18), (7037,51), (7312,54), (29137,271), (7041,3), (7267,6), (25129,15), (7278,266), (29370,354), (7457,302), (27222,115), (25623,27), (27883,83), (29387,299), (29388,323), (29389,39), (23134,118), (16546,46), (6570,512)] (by decide +kernel)
private theorem r29391 : OptReplay.Span certDb 29391 29392 :=
  OptReplay.advanceRup certDb 29391 [(29137,271), (23244,18), (7037,51), (7312,54), (7041,3), (7267,6), (25129,15), (7278,266), (27222,115), (25623,27), (27883,83), (29370,354), (29386,71), (29390,370), (4002,323), (488,275), (29383,102), (13939,22), (6904,512)] (by decide +kernel)
private theorem r29392 : OptReplay.Span certDb 29392 29393 :=
  OptReplay.advanceRup certDb 29392 [(7336,102), (23563,315), (6895,63), (7315,512)] (by decide +kernel)
private theorem r29393 : OptReplay.Span certDb 29393 29394 :=
  OptReplay.advanceRup certDb 29393 [(22088,47), (6252,127), (13983,512)] (by decide +kernel)
private theorem r29394 : OptReplay.Span certDb 29394 29395 :=
  OptReplay.advanceRup certDb 29394 [(7312,54), (13939,70), (16588,62), (7195,512)] (by decide +kernel)
private theorem r29395 : OptReplay.Span certDb 29395 29396 :=
  OptReplay.advanceRup certDb 29395 [(23244,18), (7037,51), (7312,54), (29137,271), (7041,3), (27222,115), (25623,27), (27883,83), (7267,6), (25129,15), (7278,266), (29391,290), (733,299), (29392,354), (4684,283), (568,323), (3554,379), (4363,363), (4685,275), (7339,110), (29394,22), (6701,103), (29393,512)] (by decide +kernel)
private theorem r29396 : OptReplay.Span certDb 29396 29397 :=
  OptReplay.advanceRup certDb 29396 [(4041,339), (477,363), (7328,86), (7339,110), (6694,512)] (by decide +kernel)
private theorem r29397 : OptReplay.Span certDb 29397 29398 :=
  OptReplay.advanceRup certDb 29397 [(7312,54), (7336,102), (7481,370), (29396,267), (7278,14), (6901,47), (6702,111), (7339,362), (23439,323), (28677,299), (28383,379), (27881,127), (13983,512)] (by decide +kernel)
private theorem r29398 : OptReplay.Span certDb 29398 29399 :=
  OptReplay.advanceRup certDb 29398 [(7312,54), (23555,23), (7273,126), (16588,62), (1050,512)] (by decide +kernel)
private theorem r29399 : OptReplay.Span certDb 29399 29400 :=
  OptReplay.advanceRup certDb 29399 [(7312,54), (29398,6), (29394,22), (29393,512)] (by decide +kernel)
private theorem r29400 : OptReplay.Span certDb 29400 29401 :=
  OptReplay.advanceRup certDb 29400 [(569,323), (24480,379), (573,283), (7312,54), (24540,275), (4367,363), (4011,371), (28555,299), (7339,110), (29399,102), (1132,39), (1081,119), (23134,512)] (by decide +kernel)
private theorem r29401 : OptReplay.Span certDb 29401 29402 :=
  OptReplay.advanceRup certDb 29401 [(4361,363), (652,339), (7339,110), (7328,86), (6732,512)] (by decide +kernel)
private theorem r29402 : OptReplay.Span certDb 29402 29403 :=
  OptReplay.advanceRup certDb 29402 [(24480,379), (7463,274), (7492,314), (4675,512)] (by decide +kernel)
private theorem r29403 : OptReplay.Span certDb 29403 29404 :=
  OptReplay.advanceRup certDb 29403 [(573,283), (4366,275), (4355,315), (7472,512)] (by decide +kernel)
private theorem r29404 : OptReplay.Span certDb 29404 29405 :=
  OptReplay.advanceRup certDb 29404 [(7312,54), (29397,354), (573,283), (24480,379), (29400,267), (7278,14), (25129,7), (29401,299), (29403,363), (7339,110), (7492,314), (6702,103), (29398,274), (4675,512)] (by decide +kernel)
private theorem r29405 : OptReplay.Span certDb 29405 29406 :=
  OptReplay.advanceRup certDb 29405 [(23244,18), (7037,51), (7312,54), (29137,271), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (29365,31), (29369,359), (7459,286), (20477,319), (29381,326), (5081,295), (505,367), (24088,374), (5083,279), (7457,302), (3808,343), (29395,258), (29404,290), (25125,267), (572,355), (7278,14), (7336,102), (6702,111), (6901,47), (7339,362), (4414,315), (3526,379), (4427,275), (7315,62), (25781,299), (6274,127), (13983,512)] (by decide +kernel)
private theorem r29406 : OptReplay.Span certDb 29406 29407 :=
  OptReplay.advanceRup certDb 29406 [(7312,54), (1133,103), (27883,83), (1158,67), (7481,370), (477,363), (23618,339), (488,275), (28850,71), (7339,110), (7328,86), (26633,79), (28648,331), (13985,512)] (by decide +kernel)
private theorem r29407 : OptReplay.Span certDb 29407 29408 :=
  OptReplay.advanceRup certDb 29407 [(7312,54), (1133,103), (29406,290), (733,299), (23563,315), (7305,46), (6757,111), (1200,63), (23654,23), (7339,362), (13961,274), (535,512)] (by decide +kernel)
private theorem r29408 : OptReplay.Span certDb 29408 29409 :=
  OptReplay.advanceRup certDb 29408 [(7312,54), (1133,103), (27883,83), (1158,67), (29407,267), (7278,14), (18449,63), (29335,7), (26679,95), (7244,47), (7248,39), (7092,87), (6761,111), (7300,70), (7309,126), (7305,298), (7328,338), (6314,79), (647,331), (13985,512)] (by decide +kernel)
private theorem r29409 : OptReplay.Span certDb 29409 29410 :=
  OptReplay.advanceRup certDb 29409 [(1158,67), (4666,323), (7319,70), (7079,87), (28850,362), (7328,338), (4349,512)] (by decide +kernel)
private theorem r29410 : OptReplay.Span certDb 29410 29411 :=
  OptReplay.advanceRup certDb 29410 [(443,297), (26704,512)] (by decide +kernel)
private theorem r29411 : OptReplay.Span certDb 29411 29412 :=
  OptReplay.advanceRup certDb 29411 [(28492,257), (21378,384), (26027,473), (7516,344), (4695,353), (26028,377), (25378,512)] (by decide +kernel)
private theorem r29412 : OptReplay.Span certDb 29412 29413 :=
  OptReplay.advanceRup certDb 29412 [(29411,321), (7502,448), (24979,473), (7516,344), (496,369), (24790,257), (7522,496), (21378,384), (1628,505), (2139,401), (2137,433), (3074,425), (7524,376), (7470,272), (21379,304), (7488,296), (3733,512)] (by decide +kernel)
private theorem r29413 : OptReplay.Span certDb 29413 29414 :=
  OptReplay.advanceRup certDb 29413 [(26027,385), (21378,256), (578,353), (27489,377), (693,289), (27449,305), (7524,504), (21379,432), (1695,512)] (by decide +kernel)
private theorem r29414 : OptReplay.Span certDb 29414 29415 :=
  OptReplay.advanceRup certDb 29414 [(7508,456), (22389,507), (29413,473), (7516,344), (622,289), (28468,257), (7447,296), (21378,384), (3688,377), (4916,305), (25081,433), (21379,512)] (by decide +kernel)
private theorem r29415 : OptReplay.Span certDb 29415 29416 :=
  OptReplay.advanceRup certDb 29415 [(26481,401), (3071,433), (1727,505), (7470,272), (21379,304), (7524,376), (3693,512)] (by decide +kernel)
private theorem r29416 : OptReplay.Span certDb 29416 29417 :=
  OptReplay.advanceRup certDb 29416 [(22389,507), (7508,456), (29412,265), (29414,321), (7502,448), (24979,473), (7516,344), (29415,385), (21378,256), (26488,273), (26824,377), (7470,400), (7524,504), (1735,425), (1627,497), (3070,433), (7488,296), (7522,368), (21379,304), (4125,512)] (by decide +kernel)
private theorem r29417 : OptReplay.Span certDb 29417 29418 :=
  OptReplay.advanceRup certDb 29417 [(538,361), (574,353), (5180,273), (678,281), (5177,289), (5181,257), (5170,313), (26473,377), (7449,512)] (by decide +kernel)
private theorem r29418 : OptReplay.Span certDb 29418 29419 :=
  OptReplay.advanceRup certDb 29418 [(29417,265), (618,345), (26492,505), (2855,425), (7524,376), (7488,296), (3715,512)] (by decide +kernel)
private theorem r29419 : OptReplay.Span certDb 29419 29420 :=
  OptReplay.advanceRup certDb 29419 [(5172,305), (27428,512)] (by decide +kernel)
private theorem r29420 : OptReplay.Span certDb 29420 29421 :=
  OptReplay.advanceRup certDb 29420 [(618,345), (7516,472), (29417,265), (14096,408), (29418,385), (21378,256), (29419,512)] (by decide +kernel)
private theorem r29421 : OptReplay.Span certDb 29421 29422 :=
  OptReplay.advanceRup certDb 29421 [(2838,385), (1698,505), (21378,256), (7524,376), (3722,512)] (by decide +kernel)
private theorem r29422 : OptReplay.Span certDb 29422 29423 :=
  OptReplay.advanceRup certDb 29422 [(677,297), (540,361), (7488,424), (29421,473), (7516,344), (616,337), (26033,257), (24160,377), (25367,313), (7490,512)] (by decide +kernel)
private theorem r29423 : OptReplay.Span certDb 29423 29424 :=
  OptReplay.advanceRup certDb 29423 [(7516,472), (14096,408), (2840,385), (248,393), (2839,401), (2835,433), (21378,256), (23599,505), (7470,272), (21379,304), (7524,376), (3656,361), (23305,368), (3630,512)] (by decide +kernel)
private theorem r29424 : OptReplay.Span certDb 29424 29425 :=
  OptReplay.advanceRup certDb 29424 [(29420,321), (7502,448), (29422,265), (29423,344), (616,337), (26033,257), (7448,272), (21378,384), (4911,305), (4120,369), (21379,432), (7522,496), (2148,512)] (by decide +kernel)
private theorem r29425 : OptReplay.Span certDb 29425 29426 :=
  OptReplay.advanceRup certDb 29425 [(24979,473), (7516,344), (26033,257), (29415,385), (21378,512)] (by decide +kernel)
private theorem r29426 : OptReplay.Span certDb 29426 29427 :=
  OptReplay.advanceRup certDb 29426 [(29425,449), (7502,320), (618,345), (29419,257), (7516,472), (21378,384), (26027,512)] (by decide +kernel)
private theorem r29427 : OptReplay.Span certDb 29427 29428 :=
  OptReplay.advanceRup certDb 29427 [(29424,456), (29426,512)] (by decide +kernel)
private theorem r29428 : OptReplay.Span certDb 29428 29429 :=
  OptReplay.advanceRup certDb 29428 [(1133,103), (22389,507), (7305,46), (6757,111), (1185,79), (1172,87), (7339,362), (7328,338), (475,371), (26652,323), (4350,275), (4347,347), (4365,283), (525,331), (27313,379), (29416,328), (29427,512)] (by decide +kernel)
private theorem r29429 : OptReplay.Span certDb 29429 29430 :=
  OptReplay.advanceRup certDb 29429 [(1158,67), (29428,298), (733,291), (29409,512)] (by decide +kernel)
private theorem r29430 : OptReplay.Span certDb 29430 29431 :=
  OptReplay.advanceRup certDb 29430 [(1133,103), (18449,63), (29335,7), (26679,95), (6571,119), (7244,47), (7248,39), (7092,87), (6761,111), (7300,70), (7309,126), (7328,338), (28949,512)] (by decide +kernel)
private theorem r29431 : OptReplay.Span certDb 29431 29432 :=
  OptReplay.advanceRup certDb 29431 [(7312,54), (27883,83), (1158,67), (29408,354), (29430,15), (7278,266), (29429,258), (572,291), (569,323), (29403,363), (7319,70), (28850,512)] (by decide +kernel)
private theorem r29432 : OptReplay.Span certDb 29432 29433 :=
  OptReplay.advanceRup certDb 29432 [(674,331), (23106,370), (5037,339), (477,363), (7328,86), (7339,110), (1168,79), (6694,103), (13985,512)] (by decide +kernel)
private theorem r29433 : OptReplay.Span certDb 29433 29434 :=
  OptReplay.advanceRup certDb 29433 [(7312,54), (674,331), (25076,275), (29432,299), (7305,46), (23113,371), (7491,338), (1200,63), (7481,290), (23817,315), (5023,323), (13961,22), (7319,70), (7201,512)] (by decide +kernel)
private theorem r29434 : OptReplay.Span certDb 29434 29435 :=
  OptReplay.advanceRup certDb 29434 [(6732,87), (23808,79), (7328,338), (23117,512)] (by decide +kernel)
private theorem r29435 : OptReplay.Span certDb 29435 29436 :=
  OptReplay.advanceRup certDb 29435 [(25129,7), (7291,282), (7273,126), (29434,111), (7339,362), (26652,78), (4424,275), (532,315), (7154,39), (24962,63), (24102,23), (13961,512)] (by decide +kernel)
private theorem r29436 : OptReplay.Span certDb 29436 29437 :=
  OptReplay.advanceRup certDb 29436 [(25129,7), (6702,111), (6903,23), (7339,362), (4424,275), (532,315), (3970,339), (16543,70), (13961,62), (6886,512)] (by decide +kernel)
private theorem r29437 : OptReplay.Span certDb 29437 29438 :=
  OptReplay.advanceRup certDb 29437 [(7312,54), (25129,7), (7291,282), (7481,370), (29436,103), (7273,126), (29435,323), (29434,111), (27423,347), (7482,314), (7339,362), (3980,512)] (by decide +kernel)
private theorem r29438 : OptReplay.Span certDb 29438 29439 :=
  OptReplay.advanceRup certDb 29438 [(25129,7), (7154,39), (24962,63), (24102,23), (13961,512)] (by decide +kernel)
private theorem r29439 : OptReplay.Span certDb 29439 29440 :=
  OptReplay.advanceRup certDb 29439 [(7291,282), (7312,54), (29437,290), (5162,331), (711,315), (5321,275), (29438,79), (13985,102), (6702,111), (6903,23), (7339,362), (13961,62), (4406,323), (6886,71), (7319,512)] (by decide +kernel)
private theorem r29440 : OptReplay.Span certDb 29440 29441 :=
  OptReplay.advanceRup certDb 29440 [(7291,282), (7312,54), (29433,267), (7278,14), (29439,299), (7305,46), (1200,63), (1185,79), (1172,87), (7246,23), (6901,103), (7328,338), (13985,330), (5011,275), (23347,315), (13961,512)] (by decide +kernel)
private theorem r29441 : OptReplay.Span certDb 29441 29442 :=
  OptReplay.advanceRup certDb 29441 [(4668,323), (4682,299), (4365,363), (7319,70), (7305,46), (7339,110), (6742,512)] (by decide +kernel)
private theorem r29442 : OptReplay.Span certDb 29442 29443 :=
  OptReplay.advanceRup certDb 29442 [(25129,7), (4360,363), (28334,127), (7339,110), (7273,102), (6702,512)] (by decide +kernel)
private theorem r29443 : OptReplay.Span certDb 29443 29444 :=
  OptReplay.advanceRup certDb 29443 [(7291,282), (7312,54), (29440,354), (29441,267), (7278,14), (29442,299), (7450,290), (7305,46), (4683,275), (4673,315), (1200,63), (7246,23), (13961,512)] (by decide +kernel)
private theorem r29444 : OptReplay.Span certDb 29444 29445 :=
  OptReplay.advanceRup certDb 29444 [(652,339), (4425,363), (7328,86), (7339,110), (6732,512)] (by decide +kernel)
private theorem r29445 : OptReplay.Span certDb 29445 29446 :=
  OptReplay.advanceRup certDb 29445 [(7312,54), (27883,83), (1158,67), (547,327), (21488,295), (4523,343), (555,287), (4536,303), (4539,279), (28689,367), (29431,31), (7291,282), (29443,258), (573,355), (751,267), (7278,14), (29444,299), (7305,46), (1185,79), (1172,87), (6901,103), (7328,338), (13985,330), (5012,512)] (by decide +kernel)
private theorem r29446 : OptReplay.Span certDb 29446 29447 :=
  OptReplay.advanceRup certDb 29446 [(7312,54), (7336,102), (29433,283), (1133,31), (7291,512)] (by decide +kernel)
private theorem r29447 : OptReplay.Span certDb 29447 29448 :=
  OptReplay.advanceRup certDb 29447 [(7312,54), (29446,354), (29441,283), (7291,30), (733,291), (4666,323), (7319,70), (29255,38), (7203,512)] (by decide +kernel)
private theorem r29448 : OptReplay.Span certDb 29448 29449 :=
  OptReplay.advanceRup certDb 29448 [(7312,54), (20443,303), (5102,287), (29446,354), (29441,283), (7291,30), (29447,299), (7305,46), (29428,258), (6757,111), (29403,363), (7339,512)] (by decide +kernel)
private theorem r29449 : OptReplay.Span certDb 29449 29450 :=
  OptReplay.advanceRup certDb 29449 [(733,291), (29432,283), (7481,370), (23660,512)] (by decide +kernel)
private theorem r29450 : OptReplay.Span certDb 29450 29451 :=
  OptReplay.advanceRup certDb 29450 [(7312,54), (1133,31), (7291,282), (674,331), (25076,275), (23113,371), (7491,338), (7481,290), (5023,323), (23563,315), (7319,70), (6890,23), (6886,63), (13961,512)] (by decide +kernel)
private theorem r29451 : OptReplay.Span certDb 29451 29452 :=
  OptReplay.advanceRup certDb 29451 [(7312,54), (7336,102), (29449,299), (29450,286), (5100,303), (7305,46), (6700,111), (6889,71), (7339,362), (7319,322), (27313,379), (19551,512)] (by decide +kernel)
private theorem r29452 : OptReplay.Span certDb 29452 29453 :=
  OptReplay.advanceRup certDb 29452 [(27883,83), (1158,67), (733,291), (4682,283), (4666,323), (4006,371), (29409,31), (7291,286), (7319,70), (5100,303), (25696,87), (7328,338), (4349,363), (7339,110), (6743,39), (6486,119), (13971,512)] (by decide +kernel)
private theorem r29453 : OptReplay.Span certDb 29453 29454 :=
  OptReplay.advanceRup certDb 29453 [(1158,67), (4668,323), (4365,363), (4684,291), (7319,70), (28850,512)] (by decide +kernel)
private theorem r29454 : OptReplay.Span certDb 29454 29455 :=
  OptReplay.advanceRup certDb 29454 [(1158,67), (28850,71), (7339,110), (7319,322), (6251,127), (569,259), (28708,379), (13946,512)] (by decide +kernel)
private theorem r29455 : OptReplay.Span certDb 29455 29456 :=
  OptReplay.advanceRup certDb 29455 [(22389,507), (475,371), (4367,259), (4347,347), (526,323), (525,331), (27313,379), (535,275), (29416,328), (29427,512)] (by decide +kernel)
private theorem r29456 : OptReplay.Span certDb 29456 29457 :=
  OptReplay.advanceRup certDb 29456 [(7339,110), (6251,127), (29454,290), (25125,259), (3554,379), (13946,512)] (by decide +kernel)
private theorem r29457 : OptReplay.Span certDb 29457 29458 :=
  OptReplay.advanceRup certDb 29457 [(7312,54), (1158,67), (29358,7), (29453,283), (29455,363), (7339,110), (6757,47), (29456,286), (7305,302), (5100,512)] (by decide +kernel)
private theorem r29458 : OptReplay.Span certDb 29458 29459 :=
  OptReplay.advanceRup certDb 29458 [(7312,54), (7291,282), (674,331), (25076,275), (23113,371), (4668,323), (4365,363), (4684,291), (7491,338), (7319,70), (7339,110), (28661,119), (6743,39), (13971,512)] (by decide +kernel)
private theorem r29459 : OptReplay.Span certDb 29459 29460 :=
  OptReplay.advanceRup certDb 29459 [(7312,54), (27883,83), (1158,67), (29448,295), (29451,354), (29452,299), (29457,31), (29458,286), (5100,303), (7305,46), (29441,283), (1212,39), (29455,363), (7339,110), (6742,71), (23493,6), (6494,119), (7319,322), (29371,371), (568,291), (13971,512)] (by decide +kernel)
private theorem r29460 : OptReplay.Span certDb 29460 29461 :=
  OptReplay.advanceRup certDb 29460 [(7312,54), (7336,102), (1133,31), (1129,79), (29450,298), (7291,282), (673,331), (751,259), (5037,339), (27609,15), (7328,86), (7282,94), (25683,512)] (by decide +kernel)
private theorem r29461 : OptReplay.Span certDb 29461 29462 :=
  OptReplay.advanceRup certDb 29461 [(733,291), (3553,379), (4666,323), (4006,371), (7319,70), (7203,39), (7079,87), (13971,118), (7328,338), (6224,127), (652,259), (13946,512)] (by decide +kernel)
private theorem r29462 : OptReplay.Span certDb 29462 29463 :=
  OptReplay.advanceRup certDb 29462 [(25707,379), (751,259), (13946,512)] (by decide +kernel)
private theorem r29463 : OptReplay.Span certDb 29463 29464 :=
  OptReplay.advanceRup certDb 29463 [(24979,473), (7516,344), (19275,440), (26481,401), (3071,433), (3074,425), (3080,393), (19059,496), (7470,272), (21379,304), (7488,296), (23590,489), (26486,377), (25753,265), (4125,369), (14095,512)] (by decide +kernel)
private theorem r29464 : OptReplay.Span certDb 29464 29465 :=
  OptReplay.advanceRup certDb 29464 [(21379,432), (2137,497), (3069,417), (3070,401), (7522,368), (21390,352), (7470,272), (4116,512)] (by decide +kernel)
private theorem r29465 : OptReplay.Span certDb 29465 29466 :=
  OptReplay.advanceRup certDb 29465 [(4125,297), (490,273), (7488,424), (7470,400), (3073,512)] (by decide +kernel)
private theorem r29466 : OptReplay.Span certDb 29466 29467 :=
  OptReplay.advanceRup certDb 29466 [(24979,473), (7516,344), (29463,385), (21378,256), (24790,265), (29464,304), (25751,360), (29465,369), (7522,496), (23591,489), (2139,401), (14095,512)] (by decide +kernel)
private theorem r29467 : OptReplay.Span certDb 29467 29468 :=
  OptReplay.advanceRup certDb 29467 [(7508,456), (29466,449), (7502,320), (21378,384), (26482,401), (7470,272), (542,361), (692,313), (657,337), (26485,377), (7490,296), (5250,265), (5247,305), (21379,432), (295,425), (3091,393), (3088,417), (21397,288), (622,345), (4169,369), (7511,512)] (by decide +kernel)
private theorem r29468 : OptReplay.Span certDb 29468 29469 :=
  OptReplay.advanceRup certDb 29468 [(7508,456), (29466,449), (7502,320), (29467,256), (578,353), (693,289), (26490,273), (27449,305), (28468,345), (14124,488), (7470,400), (21379,432), (7516,472), (2067,497), (1645,505), (25953,512)] (by decide +kernel)
private theorem r29469 : OptReplay.Span certDb 29469 29470 :=
  OptReplay.advanceRup certDb 29469 [(2148,497), (3144,425), (7522,368), (7488,296), (21885,512)] (by decide +kernel)
private theorem r29470 : OptReplay.Span certDb 29470 29471 :=
  OptReplay.advanceRup certDb 29470 [(21378,384), (26481,401), (278,465), (7470,272), (29469,433), (21379,304), (7558,424), (4911,345), (2838,473), (7516,512)] (by decide +kernel)
private theorem r29471 : OptReplay.Span certDb 29471 29472 :=
  OptReplay.advanceRup certDb 29471 [(244,417), (2110,497), (2834,425), (2631,481), (19395,352), (7488,296), (4716,512)] (by decide +kernel)
private theorem r29472 : OptReplay.Span certDb 29472 29473 :=
  OptReplay.advanceRup certDb 29472 [(21379,432), (29471,473), (7516,344), (4915,273), (4913,297), (7470,400), (7488,424), (3143,512)] (by decide +kernel)
private theorem r29473 : OptReplay.Span certDb 29473 29474 :=
  OptReplay.advanceRup certDb 29473 [(7516,472), (14096,408), (7480,312), (2839,401), (716,273), (7470,512)] (by decide +kernel)
private theorem r29474 : OptReplay.Span certDb 29474 29475 :=
  OptReplay.advanceRup certDb 29474 [(963,181), (926,205), (5851,237), (6058,165), (7400,176), (7415,200), (7434,232), (7380,160), (5915,512)] (by decide +kernel)
private theorem r29475 : OptReplay.Span certDb 29475 29476 :=
  OptReplay.advanceRup certDb 29475 [(29474,213), (1252,214), (7419,208), (969,193), (972,177), (7409,198), (7400,180), (948,207), (6064,205), (1249,512)] (by decide +kernel)
private theorem r29476 : OptReplay.Span certDb 29476 29477 :=
  OptReplay.advanceRup certDb 29476 [(969,193), (972,177), (6084,153), (7409,198), (14036,190), (920,512)] (by decide +kernel)
private theorem r29477 : OptReplay.Span certDb 29477 29478 :=
  OptReplay.advanceRup certDb 29477 [(7370,144), (29475,221), (1255,222), (7426,216), (29476,209), (7420,214), (768,255), (916,199), (7443,248), (7409,192), (5533,512)] (by decide +kernel)
private theorem r29478 : OptReplay.Span certDb 29478 29479 :=
  OptReplay.advanceRup certDb 29478 [(969,193), (6083,161), (7409,198), (7381,166), (921,512)] (by decide +kernel)
private theorem r29479 : OptReplay.Span certDb 29479 29480 :=
  OptReplay.advanceRup certDb 29479 [(951,199), (7409,192), (970,129), (7346,132), (1043,141), (7359,136), (6141,153), (7377,158), (5382,255), (6116,175), (7443,248), (7391,168), (807,512)] (by decide +kernel)
private theorem r29480 : OptReplay.Span certDb 29480 29481 :=
  OptReplay.advanceRup certDb 29480 [(29479,215), (1252,212), (963,181), (965,133), (29474,221), (7400,176), (7346,128), (1255,222), (7426,216), (5994,225), (808,249), (970,193), (7431,230), (7443,254), (7409,198), (5353,512)] (by decide +kernel)
private theorem r29481 : OptReplay.Span certDb 29481 29482 :=
  OptReplay.advanceRup certDb 29481 [(29477,150), (29480,209), (7420,214), (7419,212), (951,199), (29474,221), (7409,192), (1255,222), (7426,216), (943,161), (6035,167), (7381,512)] (by decide +kernel)
private theorem r29482 : OptReplay.Span certDb 29482 29483 :=
  OptReplay.advanceRup certDb 29482 [(861,239), (951,215), (988,191), (1261,236), (1252,212), (1246,188), (5849,512)] (by decide +kernel)
private theorem r29483 : OptReplay.Span certDb 29483 29484 :=
  OptReplay.advanceRup certDb 29483 [(6035,167), (768,255), (7381,160), (7443,248), (5540,512)] (by decide +kernel)
private theorem r29484 : OptReplay.Span certDb 29484 29485 :=
  OptReplay.advanceRup certDb 29484 [(1252,214), (822,247), (29483,223), (8904,252), (787,189), (788,157), (1246,190), (7374,180), (6103,207), (5447,205), (1249,512)] (by decide +kernel)
private theorem r29485 : OptReplay.Span certDb 29485 29486 :=
  OptReplay.advanceRup certDb 29485 [(29482,199), (7409,192), (970,129), (7346,132), (29484,212), (790,253), (926,205), (7442,248), (7415,200), (798,241), (5515,225), (5540,161), (967,177), (7382,512)] (by decide +kernel)
private theorem r29486 : OptReplay.Span certDb 29486 29487 :=
  OptReplay.advanceRup certDb 29486 [(29485,221), (1255,222), (7426,216), (804,249), (938,193), (7443,254), (7409,198), (5371,183), (768,215), (5390,175), (917,207), (7398,512)] (by decide +kernel)
private theorem r29487 : OptReplay.Span certDb 29487 29488 :=
  OptReplay.advanceRup certDb 29487 [(786,253), (926,205), (7442,248), (1249,206), (7415,200), (950,175), (5549,169), (7391,512)] (by decide +kernel)
private theorem r29488 : OptReplay.Span certDb 29488 29489 :=
  OptReplay.advanceRup certDb 29488 [(7502,448), (29470,256), (29472,304), (575,353), (676,281), (3720,377), (24055,297), (5191,265), (5189,289), (7488,424), (29473,344), (616,337), (4911,273), (4907,313), (4118,369), (7470,400), (7522,496), (23267,417), (1735,505), (3143,433), (312,441), (2163,385), (121,465), (2096,481), (3149,393), (2111,473), (19335,408), (2468,489), (29481,149), (1234,150), (29486,209), (7420,214), (7419,212), (951,199), (7409,192), (29487,221), (1255,222), (7426,216), (6035,167), (943,161), (7381,512)] (by decide +kernel)
private theorem r29489 : OptReplay.Span certDb 29489 29490 :=
  OptReplay.advanceRup certDb 29489 [(29488,320), (574,353), (618,345), (29417,265), (29419,257), (7516,472), (14096,408), (21378,384), (28524,305), (2857,417), (2120,497), (204,481), (19395,512)] (by decide +kernel)
private theorem r29490 : OptReplay.Span certDb 29490 29491 :=
  OptReplay.advanceRup certDb 29490 [(24979,473), (29463,385), (7516,344), (21378,256), (4915,273), (4913,297), (7470,400), (7488,424), (3073,512)] (by decide +kernel)
private theorem r29491 : OptReplay.Span certDb 29491 29492 :=
  OptReplay.advanceRup certDb 29491 [(29489,456), (29490,449), (7502,320), (574,353), (618,345), (29419,257), (7516,472), (21378,384), (28524,305), (26493,433), (21379,512)] (by decide +kernel)
private theorem r29492 : OptReplay.Span certDb 29492 29493 :=
  OptReplay.advanceRup certDb 29492 [(29462,283), (29455,363), (13946,378), (412,371), (3555,275), (29086,323), (17732,347), (3573,331), (29468,328), (29491,512)] (by decide +kernel)
private theorem r29493 : OptReplay.Span certDb 29493 29494 :=
  OptReplay.advanceRup certDb 29493 [(5854,237), (6062,189), (1261,238), (1246,190), (860,512)] (by decide +kernel)
private theorem r29494 : OptReplay.Span certDb 29494 29495 :=
  OptReplay.advanceRup certDb 29494 [(29493,205), (1249,206), (19048,237), (857,239), (1261,512)] (by decide +kernel)
private theorem r29495 : OptReplay.Span certDb 29495 29496 :=
  OptReplay.advanceRup certDb 29495 [(5854,237), (6062,189), (7434,232), (7404,184), (882,512)] (by decide +kernel)
private theorem r29496 : OptReplay.Span certDb 29496 29497 :=
  OptReplay.advanceRup certDb 29496 [(970,129), (938,217), (7346,132), (965,213), (1252,214), (949,183), (7401,176), (6139,153), (6138,161), (7377,158), (14040,190), (6102,512)] (by decide +kernel)
private theorem r29497 : OptReplay.Span certDb 29497 29498 :=
  OptReplay.advanceRup certDb 29497 [(29494,199), (7409,192), (29495,205), (1249,206), (29496,209), (7420,214), (7419,212), (949,183), (5851,237), (6058,165), (7401,176), (7434,232), (7380,160), (5919,512)] (by decide +kernel)
private theorem r29498 : OptReplay.Span certDb 29498 29499 :=
  OptReplay.advanceRup certDb 29498 [(916,215), (917,207), (920,191), (1252,212), (1249,204), (1246,188), (6119,512)] (by decide +kernel)
private theorem r29499 : OptReplay.Span certDb 29499 29500 :=
  OptReplay.advanceRup certDb 29499 [(29497,221), (1255,222), (7426,216), (29498,199), (7409,192), (938,209), (942,185), (943,161), (7419,212), (7404,188), (7380,164), (6129,512)] (by decide +kernel)
private theorem r29500 : OptReplay.Span certDb 29500 29501 :=
  OptReplay.advanceRup certDb 29500 [(29482,199), (7409,192), (969,209), (883,233), (995,185), (7419,212), (7434,236), (7404,188), (5849,512)] (by decide +kernel)
private theorem r29501 : OptReplay.Span certDb 29501 29502 :=
  OptReplay.advanceRup certDb 29501 [(19274,441), (24984,465), (24979,473), (21379,432), (2137,497), (3069,417), (3070,401), (7522,368), (24291,504), (21390,352), (7470,272), (4111,313), (4097,281), (494,337), (25215,289), (1655,489), (29499,149), (1234,150), (7369,144), (29500,221), (1255,222), (7426,216), (29478,209), (7420,214), (951,199), (954,183), (7409,192), (7401,176), (6093,512)] (by decide +kernel)
private theorem r29502 : OptReplay.Span certDb 29502 29503 :=
  OptReplay.advanceRup certDb 29502 [(499,289), (4125,297), (496,265), (7447,512)] (by decide +kernel)
private theorem r29503 : OptReplay.Span certDb 29503 29504 :=
  OptReplay.advanceRup certDb 29503 [(7522,496), (23591,489), (2139,401), (7470,272), (14095,264), (4932,512)] (by decide +kernel)
private theorem r29504 : OptReplay.Span certDb 29504 29505 :=
  OptReplay.advanceRup certDb 29504 [(7502,448), (24979,473), (29463,385), (7516,344), (29501,304), (29503,368), (4122,313), (4125,297), (431,377), (29465,361), (7490,512)] (by decide +kernel)
private theorem r29505 : OptReplay.Span certDb 29505 29506 :=
  OptReplay.advanceRup certDb 29505 [(7508,456), (26027,473), (25081,376), (7516,344), (25786,512)] (by decide +kernel)
private theorem r29506 : OptReplay.Span certDb 29506 29507 :=
  OptReplay.advanceRup certDb 29506 [(275,465), (7527,400), (2829,473), (22865,489), (123,497), (7516,344), (14124,352), (7522,368), (4095,512)] (by decide +kernel)
private theorem r29507 : OptReplay.Span certDb 29507 29508 :=
  OptReplay.advanceRup certDb 29507 [(7508,456), (21379,432), (295,425), (7488,296), (29505,385), (29506,448), (19138,392), (24979,473), (3070,401), (163,489), (7516,344), (7470,272), (22419,512)] (by decide +kernel)
private theorem r29508 : OptReplay.Span certDb 29508 29509 :=
  OptReplay.advanceRup certDb 29508 [(29507,304), (7508,456), (22389,507), (26482,401), (29463,449), (28525,505), (7470,272), (7524,376), (26485,512)] (by decide +kernel)
private theorem r29509 : OptReplay.Span certDb 29509 29510 :=
  OptReplay.advanceRup certDb 29509 [(7470,272), (7527,464), (5247,297), (276,425), (7488,512)] (by decide +kernel)
private theorem r29510 : OptReplay.Span certDb 29510 29511 :=
  OptReplay.advanceRup certDb 29510 [(2109,497), (2423,489), (7522,368), (14124,352), (4157,257), (4155,313), (430,377), (4723,297), (4108,265), (17607,512)] (by decide +kernel)
private theorem r29511 : OptReplay.Span certDb 29511 29512 :=
  OptReplay.advanceRup certDb 29511 [(621,313), (28574,337), (622,289), (28468,257), (4693,353), (4917,281), (4918,273), (4916,297), (29502,369), (27523,512)] (by decide +kernel)
private theorem r29512 : OptReplay.Span certDb 29512 29513 :=
  OptReplay.advanceRup certDb 29512 [(7508,456), (29504,320), (29507,304), (29508,385), (29511,345), (7516,472), (24979,449), (29510,401), (29509,512)] (by decide +kernel)
private theorem r29513 : OptReplay.Span certDb 29513 29514 :=
  OptReplay.advanceRup certDb 29513 [(2148,497), (29469,256), (26481,401), (3144,425), (7522,368), (7470,272), (7488,296), (4170,512)] (by decide +kernel)
private theorem r29514 : OptReplay.Span certDb 29514 29515 :=
  OptReplay.advanceRup certDb 29514 [(25636,489), (244,417), (2110,497), (24467,345), (21390,352), (7522,368), (27376,512)] (by decide +kernel)
private theorem r29515 : OptReplay.Span certDb 29515 29516 :=
  OptReplay.advanceRup certDb 29515 [(7470,272), (29514,473), (7516,344), (24467,488), (4120,369), (2070,497), (7522,512)] (by decide +kernel)
private theorem r29516 : OptReplay.Span certDb 29516 29517 :=
  OptReplay.advanceRup certDb 29516 [(21379,432), (29513,385), (29515,400), (3143,425), (3146,417), (123,497), (7488,296), (21390,352), (7522,368), (4104,512)] (by decide +kernel)
private theorem r29517 : OptReplay.Span certDb 29517 29518 :=
  OptReplay.advanceRup certDb 29517 [(26481,401), (200,481), (2838,473), (28461,505), (7470,272), (7516,344), (7524,376), (26487,512)] (by decide +kernel)
private theorem r29518 : OptReplay.Span certDb 29518 29519 :=
  OptReplay.advanceRup certDb 29518 [(7470,272), (4911,345), (5190,265), (7516,472), (29473,288), (25636,489), (499,369), (14095,512)] (by decide +kernel)
private theorem r29519 : OptReplay.Span certDb 29519 29520 :=
  OptReplay.advanceRup certDb 29519 [(7502,448), (29504,457), (29516,304), (24055,297), (7488,424), (29517,385), (29518,400), (1735,505), (7524,376), (3685,345), (3617,369), (7516,472), (7522,496), (2111,512)] (by decide +kernel)
private theorem r29520 : OptReplay.Span certDb 29520 29521 :=
  OptReplay.advanceRup certDb 29520 [(29417,265), (618,345), (26027,457), (29418,409), (14096,512)] (by decide +kernel)
private theorem r29521 : OptReplay.Span certDb 29521 29522 :=
  OptReplay.advanceRup certDb 29521 [(7470,272), (7527,464), (5174,297), (279,425), (7488,512)] (by decide +kernel)
private theorem r29522 : OptReplay.Span certDb 29522 29523 :=
  OptReplay.advanceRup certDb 29522 [(2829,457), (346,409), (14096,512)] (by decide +kernel)
private theorem r29523 : OptReplay.Span certDb 29523 29524 :=
  OptReplay.advanceRup certDb 29523 [(29519,320), (618,345), (29417,265), (29419,257), (7516,472), (28524,305), (21379,432), (29520,385), (29522,401), (29515,449), (29521,512)] (by decide +kernel)
private theorem r29524 : OptReplay.Span certDb 29524 29525 :=
  OptReplay.advanceRup certDb 29524 [(29462,283), (29455,363), (22389,507), (29492,258), (24480,379), (569,323), (23636,347), (4660,331), (4011,371), (24540,275), (29512,328), (29523,512)] (by decide +kernel)
private theorem r29525 : OptReplay.Span certDb 29525 29526 :=
  OptReplay.advanceRup certDb 29525 [(29524,290), (25125,259), (3554,379), (13946,512)] (by decide +kernel)
private theorem r29526 : OptReplay.Span certDb 29526 29527 :=
  OptReplay.advanceRup certDb 29526 [(7312,54), (1133,103), (29358,7), (29461,299), (7305,46), (7008,95), (6757,111), (1200,63), (1185,79), (1172,87), (6329,127), (23654,23), (7328,338), (29525,512)] (by decide +kernel)
private theorem r29527 : OptReplay.Span certDb 29527 29528 :=
  OptReplay.advanceRup certDb 29527 [(29526,31), (7291,282), (674,331), (4682,299), (4668,323), (7491,338), (7319,70), (28948,512)] (by decide +kernel)
private theorem r29528 : OptReplay.Span certDb 29528 29529 :=
  OptReplay.advanceRup certDb 29528 [(27222,115), (25623,27), (23244,18), (7037,51), (7041,3), (29137,271), (1260,490), (1245,442), (26730,459), (156,403), (23512,466), (26479,499), (27415,427), (21392,410), (2933,451), (2387,395), (27421,418), (25327,11), (26579,122), (29356,383), (6389,99), (29405,262), (29445,359), (20086,483), (27883,83), (1158,67), (29459,366), (4232,279), (27535,303), (16956,351), (4229,295), (4231,287), (7475,318), (7515,374), (29460,354), (29527,512)] (by decide +kernel)
private theorem r29529 : OptReplay.Span certDb 29529 29530 :=
  OptReplay.advanceRup certDb 29529 [(733,291), (7312,54), (7336,102), (7481,370), (477,363), (488,275), (4058,315), (7339,110), (6697,63), (6701,23), (13961,512)] (by decide +kernel)
private theorem r29530 : OptReplay.Span certDb 29530 29531 :=
  OptReplay.advanceRup certDb 29530 [(7312,54), (1158,67), (733,291), (29529,354), (29441,283), (4666,323), (7291,30), (7319,70), (28850,362), (4347,347), (4349,339), (28545,512)] (by decide +kernel)
private theorem r29531 : OptReplay.Span certDb 29531 29532 :=
  OptReplay.advanceRup certDb 29531 [(7336,102), (29450,512)] (by decide +kernel)
private theorem r29532 : OptReplay.Span certDb 29532 29533 :=
  OptReplay.advanceRup certDb 29532 [(27222,115), (25623,27), (23244,18), (7037,51), (7041,3), (29137,271), (1260,490), (1245,442), (26730,459), (156,403), (23512,466), (26479,499), (27415,427), (21392,410), (2933,451), (2387,395), (27421,418), (25327,11), (26579,122), (29356,383), (6389,99), (29405,262), (29445,359), (1158,67), (29528,342), (4216,367), (4944,287), (4942,295), (24342,303), (29530,299), (29531,354), (29457,31), (29458,512)] (by decide +kernel)
private theorem r29533 : OptReplay.Span certDb 29533 29534 :=
  OptReplay.advanceRup certDb 29533 [(3553,379), (29171,338), (652,512)] (by decide +kernel)
private theorem r29534 : OptReplay.Span certDb 29534 29535 :=
  OptReplay.advanceRup certDb 29534 [(6251,127), (6492,119), (13946,6), (13971,38), (7249,512)] (by decide +kernel)
private theorem r29535 : OptReplay.Span certDb 29535 29536 :=
  OptReplay.advanceRup certDb 29535 [(7312,54), (733,291), (29529,354), (4682,283), (3553,379), (4666,323), (4006,371), (7291,30), (29533,259), (29534,111), (7339,362), (4347,347), (4349,339), (28545,512)] (by decide +kernel)
private theorem r29536 : OptReplay.Span certDb 29536 29537 :=
  OptReplay.advanceRup certDb 29536 [(1133,31), (6902,7), (6277,127), (7291,282), (29462,512)] (by decide +kernel)
private theorem r29537 : OptReplay.Span certDb 29537 29538 :=
  OptReplay.advanceRup certDb 29537 [(27883,83), (1172,87), (7328,338), (1212,39), (1200,63), (29430,15), (7245,7), (7272,70), (24039,118), (28930,512)] (by decide +kernel)
private theorem r29538 : OptReplay.Span certDb 29538 29539 :=
  OptReplay.advanceRup certDb 29538 [(27222,115), (25623,27), (23244,18), (7037,51), (7041,3), (29137,271), (1260,490), (1245,442), (26730,459), (156,403), (23512,466), (26479,499), (27415,427), (21392,410), (2933,451), (2387,395), (27421,418), (25327,11), (26579,122), (29356,383), (6389,99), (29405,262), (29445,359), (7312,54), (29532,326), (505,367), (5080,303), (681,295), (631,343), (5084,287), (29535,299), (7305,46), (1212,39), (29536,103), (7336,354), (23654,23), (29537,31), (7291,282), (25707,379), (751,259), (23113,371), (28335,127), (4684,291), (13946,6), (13971,118), (6570,512)] (by decide +kernel)
private theorem r29539 : OptReplay.Span certDb 29539 29540 :=
  OptReplay.advanceRup certDb 29539 [(1133,31), (7291,282), (25129,7), (417,379), (4424,275), (532,315), (4425,259), (27465,127), (13946,512)] (by decide +kernel)
private theorem r29540 : OptReplay.Span certDb 29540 29541 :=
  OptReplay.advanceRup certDb 29540 [(275,465), (3090,401), (3071,449), (3091,393), (1730,505), (26823,272), (7460,264), (24207,512)] (by decide +kernel)
private theorem r29541 : OptReplay.Span certDb 29541 29542 :=
  OptReplay.advanceRup certDb 29541 [(7508,456), (275,465), (7527,400), (2829,473), (3089,393), (22865,489), (7516,344), (16954,481), (7460,264), (16826,360), (7518,352), (4432,512)] (by decide +kernel)
private theorem r29542 : OptReplay.Span certDb 29542 29543 :=
  OptReplay.advanceRup certDb 29542 [(19336,230), (1261,238), (856,512)] (by decide +kernel)
private theorem r29543 : OptReplay.Span certDb 29543 29544 :=
  OptReplay.advanceRup certDb 29543 [(928,197), (5854,237), (29542,512)] (by decide +kernel)
private theorem r29544 : OptReplay.Span certDb 29544 29545 :=
  OptReplay.advanceRup certDb 29544 [(19109,229), (29543,205), (1249,206), (857,239), (1261,236), (19306,191), (828,245), (5859,165), (5416,253), (8889,172), (1264,246), (1240,166), (17267,512)] (by decide +kernel)
private theorem r29545 : OptReplay.Span certDb 29545 29546 :=
  OptReplay.advanceRup certDb 29545 [(1261,238), (7434,232), (858,175), (882,185), (1243,172), (7404,188), (931,197), (933,165), (5679,245), (7413,228), (1240,166), (1264,246), (19038,512)] (by decide +kernel)
private theorem r29546 : OptReplay.Span certDb 29546 29547 :=
  OptReplay.advanceRup certDb 29546 [(29544,199), (7409,192), (29495,205), (1249,206), (29545,236), (828,245), (5859,165), (5860,157), (1264,246), (1240,166), (1237,158), (5625,512)] (by decide +kernel)
private theorem r29547 : OptReplay.Span certDb 29547 29548 :=
  OptReplay.advanceRup certDb 29547 [(916,215), (921,167), (7420,208), (7381,160), (804,249), (5995,225), (6079,177), (7443,254), (14049,246), (761,512)] (by decide +kernel)
private theorem r29548 : OptReplay.Span certDb 29548 29549 :=
  OptReplay.advanceRup certDb 29548 [(29546,221), (1255,222), (7426,216), (29547,199), (7409,192), (938,209), (942,185), (943,161), (7419,212), (7404,188), (7380,164), (6129,512)] (by decide +kernel)
private theorem r29549 : OptReplay.Span certDb 29549 29550 :=
  OptReplay.advanceRup certDb 29549 [(861,239), (951,215), (1261,236), (7420,208), (972,177), (7401,182), (824,247), (6191,175), (6192,167), (1264,244), (1243,172), (1240,164), (5655,512)] (by decide +kernel)
private theorem r29550 : OptReplay.Span certDb 29550 29551 :=
  OptReplay.advanceRup certDb 29550 [(496,369), (625,289), (3664,377), (4906,337), (29548,149), (1234,150), (7369,144), (29549,199), (7409,192), (969,209), (883,233), (995,185), (7420,214), (7419,212), (7434,236), (7404,188), (822,247), (5643,245), (1264,512)] (by decide +kernel)
private theorem r29551 : OptReplay.Span certDb 29551 29552 :=
  OptReplay.advanceRup certDb 29551 [(7409,198), (29546,221), (1255,222), (7426,216), (916,215), (917,207), (921,167), (7420,208), (7381,160), (1240,164), (29478,145), (804,249), (944,185), (14010,134), (7443,254), (7404,188), (767,231), (874,237), (990,197), (8901,512)] (by decide +kernel)
private theorem r29552 : OptReplay.Span certDb 29552 29553 :=
  OptReplay.advanceRup certDb 29552 [(7409,198), (29551,149), (1234,150), (7369,144), (29549,512)] (by decide +kernel)
private theorem r29553 : OptReplay.Span certDb 29553 29554 :=
  OptReplay.advanceRup certDb 29553 [(1255,222), (7426,216), (916,215), (938,209), (7420,512)] (by decide +kernel)
private theorem r29554 : OptReplay.Span certDb 29554 29555 :=
  OptReplay.advanceRup certDb 29554 [(29546,221), (7426,216), (938,209), (942,185), (943,161), (7419,212), (7404,188), (7380,164), (6129,512)] (by decide +kernel)
private theorem r29555 : OptReplay.Span certDb 29555 29556 :=
  OptReplay.advanceRup certDb 29555 [(7508,456), (22389,507), (21379,432), (275,465), (295,425), (29540,385), (29541,448), (196,481), (24979,473), (3069,417), (3065,441), (3070,401), (19138,392), (7518,352), (7516,344), (7470,272), (163,489), (29550,265), (14095,368), (494,337), (25215,289), (4130,257), (431,377), (29552,192), (29554,149), (1234,150), (7369,144), (969,209), (883,233), (995,185), (7420,214), (7419,212), (7434,236), (7404,188), (822,247), (5643,245), (1264,512)] (by decide +kernel)
private theorem r29556 : OptReplay.Span certDb 29556 29557 :=
  OptReplay.advanceRup certDb 29556 [(7508,456), (22389,507), (29540,385), (29541,512)] (by decide +kernel)
private theorem r29557 : OptReplay.Span certDb 29557 29558 :=
  OptReplay.advanceRup certDb 29557 [(4735,353), (546,361), (7503,512)] (by decide +kernel)
private theorem r29558 : OptReplay.Span certDb 29558 29559 :=
  OptReplay.advanceRup certDb 29558 [(26823,272), (726,281), (29557,265), (7460,392), (27347,377), (7462,344), (7524,504), (24208,464), (1712,512)] (by decide +kernel)
private theorem r29559 : OptReplay.Span certDb 29559 29560 :=
  OptReplay.advanceRup certDb 29559 [(7508,456), (242,393), (2423,489), (7460,264), (25752,257), (7448,336), (659,297), (4474,361), (21386,416), (16826,480), (2629,512)] (by decide +kernel)
private theorem r29560 : OptReplay.Span certDb 29560 29561 :=
  OptReplay.advanceRup certDb 29560 [(4898,337), (25755,512)] (by decide +kernel)
private theorem r29561 : OptReplay.Span certDb 29561 29562 :=
  OptReplay.advanceRup certDb 29561 [(7508,456), (22389,507), (29559,473), (7516,344), (26824,377), (7524,504), (29560,265), (7460,392), (1694,481), (1741,441), (163,489), (7518,352), (16826,360), (14116,296), (24301,368), (489,512)] (by decide +kernel)
private theorem r29562 : OptReplay.Span certDb 29562 29563 :=
  OptReplay.advanceRup certDb 29562 [(7508,456), (22389,507), (29556,433), (29558,400), (29561,272), (29557,265), (7460,392), (27347,377), (163,489), (3086,441), (2656,481), (14116,296), (16826,360), (4497,512)] (by decide +kernel)
private theorem r29563 : OptReplay.Span certDb 29563 29564 :=
  OptReplay.advanceRup certDb 29563 [(22389,507), (7508,456), (29555,304), (29562,448), (196,481), (24979,473), (7518,352), (7516,344), (23534,377), (4698,265), (29415,385), (7524,504), (7460,392), (19274,441), (22418,432), (163,489), (3089,401), (14116,296), (14095,368), (4125,512)] (by decide +kernel)
private theorem r29564 : OptReplay.Span certDb 29564 29565 :=
  OptReplay.advanceRup certDb 29564 [(7460,264), (677,297), (24653,257), (4718,353), (21386,416), (7518,480), (201,512)] (by decide +kernel)
private theorem r29565 : OptReplay.Span certDb 29565 29566 :=
  OptReplay.advanceRup certDb 29565 [(677,297), (540,361), (4718,353), (5047,337), (5187,313), (7490,376), (7518,480), (24160,345), (2636,473), (7516,512)] (by decide +kernel)
private theorem r29566 : OptReplay.Span certDb 29566 29567 :=
  OptReplay.advanceRup certDb 29566 [(2815,465), (2636,481), (7527,384), (7518,352), (1709,505), (4105,369), (7524,376), (14128,344), (3661,512)] (by decide +kernel)
private theorem r29567 : OptReplay.Span certDb 29567 29568 :=
  OptReplay.advanceRup certDb 29567 [(29564,392), (29566,473), (7516,344), (24467,488), (2465,417), (2456,441), (7551,512)] (by decide +kernel)
private theorem r29568 : OptReplay.Span certDb 29568 29569 :=
  OptReplay.advanceRup certDb 29568 [(26823,272), (29567,433), (21379,304), (575,353), (24055,297), (4481,361), (4911,345), (716,313), (5190,265), (7518,480), (7490,376), (7516,472), (7460,392), (2399,489), (3617,369), (14095,512)] (by decide +kernel)
private theorem r29569 : OptReplay.Span certDb 29569 29570 :=
  OptReplay.advanceRup certDb 29569 [(346,409), (23350,417), (7460,264), (7539,472), (677,297), (1703,505), (25697,377), (7524,512)] (by decide +kernel)
private theorem r29570 : OptReplay.Span certDb 29570 29571 :=
  OptReplay.advanceRup certDb 29570 [(29569,392), (169,489), (2674,481), (7566,512)] (by decide +kernel)
private theorem r29571 : OptReplay.Span certDb 29571 29572 :=
  OptReplay.advanceRup certDb 29571 [(575,353), (5190,273), (5191,257), (19436,337), (7448,512)] (by decide +kernel)
private theorem r29572 : OptReplay.Span certDb 29572 29573 :=
  OptReplay.advanceRup certDb 29572 [(23482,281), (575,353), (7518,480), (29571,265), (7460,392), (26546,257), (1694,505), (7449,376), (3685,345), (3617,369), (7516,472), (14128,464), (2823,512)] (by decide +kernel)
private theorem r29573 : OptReplay.Span certDb 29573 29574 :=
  OptReplay.advanceRup certDb 29573 [(29568,400), (29572,305), (21379,432), (29570,456), (2829,473), (3089,393), (7516,344), (7460,264), (29564,273), (616,337), (24790,257), (7448,512)] (by decide +kernel)
private theorem r29574 : OptReplay.Span certDb 29574 29575 :=
  OptReplay.advanceRup certDb 29574 [(2425,489), (2636,481), (14095,368), (7518,352), (4105,512)] (by decide +kernel)
private theorem r29575 : OptReplay.Span certDb 29575 29576 :=
  OptReplay.advanceRup certDb 29575 [(1255,222), (7426,216), (29547,512)] (by decide +kernel)
private theorem r29576 : OptReplay.Span certDb 29576 29577 :=
  OptReplay.advanceRup certDb 29576 [(29575,220), (29544,149), (1234,150), (7369,144), (29549,512)] (by decide +kernel)
private theorem r29577 : OptReplay.Span certDb 29577 29578 :=
  OptReplay.advanceRup certDb 29577 [(969,209), (997,129), (7419,212), (7346,132), (965,512)] (by decide +kernel)
private theorem r29578 : OptReplay.Span certDb 29578 29579 :=
  OptReplay.advanceRup certDb 29578 [(1261,238), (5779,231), (918,207), (8901,512)] (by decide +kernel)
private theorem r29579 : OptReplay.Span certDb 29579 29580 :=
  OptReplay.advanceRup certDb 29579 [(976,183), (890,231), (858,175), (5572,247), (7401,176), (7388,166), (1243,172), (1264,244), (967,201), (17270,205), (7415,512)] (by decide +kernel)
private theorem r29580 : OptReplay.Span certDb 29580 29581 :=
  OptReplay.advanceRup certDb 29580 [(1261,238), (29579,207), (1249,204), (8901,230), (5675,245), (5790,175), (894,183), (1264,246), (7398,214), (5587,512)] (by decide +kernel)
private theorem r29581 : OptReplay.Span certDb 29581 29582 :=
  OptReplay.advanceRup certDb 29581 [(970,129), (7346,132), (993,197), (1038,157), (1237,158), (29580,236), (19043,229), (5859,165), (13997,248), (7380,160), (5540,512)] (by decide +kernel)
private theorem r29582 : OptReplay.Span certDb 29582 29583 :=
  OptReplay.advanceRup certDb 29582 [(29581,209), (7419,212), (836,245), (965,133), (786,253), (6058,165), (6059,157), (926,205), (1264,246), (7355,228), (1240,166), (1249,206), (19038,512)] (by decide +kernel)
private theorem r29583 : OptReplay.Span certDb 29583 29584 :=
  OptReplay.advanceRup certDb 29583 [(29582,221), (7426,216), (938,209), (939,201), (942,185), (7419,212), (7415,204), (7404,188), (6119,512)] (by decide +kernel)
private theorem r29584 : OptReplay.Span certDb 29584 29585 :=
  OptReplay.advanceRup certDb 29584 [(616,337), (21414,296), (4912,289), (3671,377), (29576,199), (7409,192), (29583,149), (1234,150), (7369,144), (969,209), (995,185), (997,129), (7420,214), (7419,212), (7404,188), (7346,132), (822,247), (964,173), (1264,244), (17280,167), (5689,165), (1240,512)] (by decide +kernel)
private theorem r29585 : OptReplay.Span certDb 29585 29586 :=
  OptReplay.advanceRup certDb 29585 [(29564,392), (29565,265), (29574,473), (7516,344), (24467,488), (4911,305), (4120,369), (2455,385), (2070,497), (2431,465), (2448,417), (2449,409), (19346,425), (24077,441), (2409,481), (7518,352), (29584,456), (163,512)] (by decide +kernel)
private theorem r29586 : OptReplay.Span certDb 29586 29587 :=
  OptReplay.advanceRup certDb 29586 [(29585,433), (21379,304), (575,353), (29571,265), (4911,345), (7518,480), (7460,392), (7516,472), (2633,512)] (by decide +kernel)
private theorem r29587 : OptReplay.Span certDb 29587 29588 :=
  OptReplay.advanceRup certDb 29587 [(7470,272), (29586,512)] (by decide +kernel)
private theorem r29588 : OptReplay.Span certDb 29588 29589 :=
  OptReplay.advanceRup certDb 29588 [(7409,198), (951,215), (989,135), (29549,145), (14010,512)] (by decide +kernel)
private theorem r29589 : OptReplay.Span certDb 29589 29590 :=
  OptReplay.advanceRup certDb 29589 [(779,253), (5639,173), (8889,512)] (by decide +kernel)
private theorem r29590 : OptReplay.Span certDb 29590 29591 :=
  OptReplay.advanceRup certDb 29590 [(970,129), (1261,238), (7434,232), (865,143), (878,225), (5499,249), (7360,136), (7350,152), (6141,512)] (by decide +kernel)
private theorem r29591 : OptReplay.Span certDb 29591 29592 :=
  OptReplay.advanceRup certDb 29591 [(5640,157), (5639,173), (5636,205), (1237,158), (1243,174), (1249,206), (6162,512)] (by decide +kernel)
private theorem r29592 : OptReplay.Span certDb 29592 29593 :=
  OptReplay.advanceRup certDb 29592 [(29590,236), (29591,245), (1264,246), (824,183), (814,239), (7401,176), (967,201), (6138,161), (7415,204), (7381,166), (19362,512)] (by decide +kernel)
private theorem r29593 : OptReplay.Span certDb 29593 29594 :=
  OptReplay.advanceRup certDb 29593 [(29592,209), (7420,214), (7419,212), (822,247), (832,245), (1264,512)] (by decide +kernel)
private theorem r29594 : OptReplay.Span certDb 29594 29595 :=
  OptReplay.advanceRup certDb 29594 [(22389,507), (29563,328), (29573,448), (29587,400), (312,441), (277,465), (26481,385), (29572,305), (21379,432), (3070,457), (3143,425), (2662,481), (2836,473), (3146,417), (22865,489), (7518,352), (7516,344), (27483,369), (4691,289), (3661,377), (4692,257), (616,337), (29548,149), (14116,296), (1234,150), (677,265), (29588,192), (29593,221), (1255,222), (7426,216), (938,209), (943,161), (7420,214), (7381,166), (6035,512)] (by decide +kernel)
private theorem r29595 : OptReplay.Span certDb 29595 29596 :=
  OptReplay.advanceRup certDb 29595 [(26490,257), (242,393), (7460,264), (4726,353), (5250,297), (7518,480), (21386,416), (2629,512)] (by decide +kernel)
private theorem r29596 : OptReplay.Span certDb 29596 29597 :=
  OptReplay.advanceRup certDb 29596 [(657,337), (22389,507), (7508,456), (29595,473), (7516,344), (4918,305), (3689,377), (21379,432), (7489,296), (7524,504), (22419,488), (1655,512)] (by decide +kernel)
private theorem r29597 : OptReplay.Span certDb 29597 29598 :=
  OptReplay.advanceRup certDb 29597 [(7470,272), (26490,257), (29596,328), (574,353), (618,345), (29417,265), (28524,305), (7518,480), (7516,472), (7460,392), (21379,432), (2636,512)] (by decide +kernel)
private theorem r29598 : OptReplay.Span certDb 29598 29599 :=
  OptReplay.advanceRup certDb 29598 [(14116,296), (25755,336), (659,512)] (by decide +kernel)
private theorem r29599 : OptReplay.Span certDb 29599 29600 :=
  OptReplay.advanceRup certDb 29599 [(21379,304), (497,369), (5051,289), (3666,353), (21410,416), (7518,480), (2629,512)] (by decide +kernel)
private theorem r29600 : OptReplay.Span certDb 29600 29601 :=
  OptReplay.advanceRup certDb 29600 [(838,245), (6072,165), (1264,246), (1240,166), (17274,172), (17265,512)] (by decide +kernel)
private theorem r29601 : OptReplay.Span certDb 29601 29602 :=
  OptReplay.advanceRup certDb 29601 [(828,237), (5683,157), (5675,205), (1261,238), (1237,158), (1249,206), (5820,512)] (by decide +kernel)
private theorem r29602 : OptReplay.Span certDb 29602 29603 :=
  OptReplay.advanceRup certDb 29602 [(29544,199), (29600,181), (7400,176), (971,169), (972,145), (7391,174), (7370,150), (29601,245), (1264,246), (822,215), (814,239), (5624,207), (5633,167), (5629,191), (14010,134), (7414,230), (7389,222), (5584,512)] (by decide +kernel)
private theorem r29603 : OptReplay.Span certDb 29603 29604 :=
  OptReplay.advanceRup certDb 29603 [(972,177), (974,129), (7400,180), (7346,132), (838,245), (963,213), (1007,189), (1019,157), (993,197), (1043,141), (7424,252), (7387,164), (7366,204), (8531,512)] (by decide +kernel)
private theorem r29604 : OptReplay.Span certDb 29604 29605 :=
  OptReplay.advanceRup certDb 29604 [(828,237), (838,181), (840,141), (1261,238), (7434,232), (7400,176), (7359,136), (5807,159), (5806,167), (7377,152), (7381,160), (8630,512)] (by decide +kernel)
private theorem r29605 : OptReplay.Span certDb 29605 29606 :=
  OptReplay.advanceRup certDb 29605 [(29602,221), (1255,222), (29603,145), (7370,150), (29604,245), (1264,246), (5604,199), (822,215), (814,239), (5602,207), (14010,134), (7414,230), (5584,512)] (by decide +kernel)
private theorem r29606 : OptReplay.Span certDb 29606 29607 :=
  OptReplay.advanceRup certDb 29606 [(7420,214), (7419,212), (836,245), (963,181), (1264,246), (7400,176), (822,151), (818,223), (7370,144), (1255,220), (1013,185), (6053,189), (7404,512)] (by decide +kernel)
private theorem r29607 : OptReplay.Span certDb 29607 29608 :=
  OptReplay.advanceRup certDb 29607 [(29606,208), (29605,192), (29577,145), (970,129), (938,217), (7370,150), (7346,132), (7427,222), (29604,245), (1038,157), (1264,246), (1237,158), (5610,512)] (by decide +kernel)
private theorem r29608 : OptReplay.Span certDb 29608 29609 :=
  OptReplay.advanceRup certDb 29608 [(834,141), (29591,237), (7359,136), (1261,238), (7434,232), (886,169), (7391,174), (858,207), (17281,165), (5826,167), (1240,512)] (by decide +kernel)
private theorem r29609 : OptReplay.Span certDb 29609 29610 :=
  OptReplay.advanceRup certDb 29609 [(5602,207), (5610,159), (1249,204), (1237,156), (929,512)] (by decide +kernel)
private theorem r29610 : OptReplay.Span certDb 29610 29611 :=
  OptReplay.advanceRup certDb 29610 [(804,249), (974,129), (6077,185), (13997,156), (7404,188), (934,512)] (by decide +kernel)
private theorem r29611 : OptReplay.Span certDb 29611 29612 :=
  OptReplay.advanceRup certDb 29611 [(1237,156), (21806,175), (5858,173), (1243,512)] (by decide +kernel)
private theorem r29612 : OptReplay.Span certDb 29612 29613 :=
  OptReplay.advanceRup certDb 29612 [(29608,245), (1264,246), (822,215), (814,239), (1261,236), (19043,229), (29609,223), (7427,216), (29610,145), (29611,158), (938,193), (14010,134), (1035,512)] (by decide +kernel)
private theorem r29613 : OptReplay.Span certDb 29613 29614 :=
  OptReplay.advanceRup certDb 29613 [(837,165), (1240,166), (17280,172), (5806,239), (5653,237), (1261,512)] (by decide +kernel)
private theorem r29614 : OptReplay.Span certDb 29614 29615 :=
  OptReplay.advanceRup certDb 29614 [(5806,167), (5800,207), (1240,164), (17281,512)] (by decide +kernel)
private theorem r29615 : OptReplay.Span certDb 29615 29616 :=
  OptReplay.advanceRup certDb 29615 [(1261,236), (17620,190), (17281,206), (6037,512)] (by decide +kernel)
private theorem r29616 : OptReplay.Span certDb 29616 29617 :=
  OptReplay.advanceRup certDb 29616 [(29613,181), (7400,176), (971,169), (7391,174), (29614,239), (29615,165), (1240,166), (17280,172), (6041,207), (17270,205), (1249,512)] (by decide +kernel)
private theorem r29617 : OptReplay.Span certDb 29617 29618 :=
  OptReplay.advanceRup certDb 29617 [(29612,221), (1255,222), (29616,245), (1264,246), (814,239), (5602,207), (5607,191), (5610,159), (1261,236), (1249,204), (1237,156), (17617,512)] (by decide +kernel)
private theorem r29618 : OptReplay.Span certDb 29618 29619 :=
  OptReplay.advanceRup certDb 29618 [(28492,257), (2423,489), (2827,441), (2833,385), (2829,433), (242,393), (241,409), (4723,297), (3683,289), (25791,416), (25626,281), (2629,481), (2819,465), (29607,149), (1234,150), (29617,209), (7420,214), (7419,212), (822,247), (1264,244), (832,221), (1255,222), (5796,239), (6035,167), (6029,191), (1261,236), (1240,164), (17620,512)] (by decide +kernel)
private theorem r29619 : OptReplay.Span certDb 29619 29620 :=
  OptReplay.advanceRup certDb 29619 [(242,393), (2829,433), (2109,497), (2833,385), (2827,441), (2423,489), (29595,273), (7460,264), (21379,304), (28492,257), (29511,345), (29598,376), (29599,337), (29618,353), (7518,480), (25345,465), (23862,505), (2629,417), (14128,368), (21386,296), (3628,512)] (by decide +kernel)
private theorem r29620 : OptReplay.Span certDb 29620 29621 :=
  OptReplay.advanceRup certDb 29620 [(22389,507), (7508,456), (29619,473), (7516,344), (28574,337), (29511,305), (21379,432), (7489,296), (3089,393), (4919,265), (7460,512)] (by decide +kernel)
private theorem r29621 : OptReplay.Span certDb 29621 29622 :=
  OptReplay.advanceRup certDb 29621 [(29620,328), (574,353), (29417,265), (29419,257), (28524,305), (7518,480), (7460,392), (21379,432), (2674,512)] (by decide +kernel)
private theorem r29622 : OptReplay.Span certDb 29622 29623 :=
  OptReplay.advanceRup certDb 29622 [(7278,14), (7312,54), (1245,442), (1260,490), (156,403), (21392,410), (2387,395), (20086,483), (23512,466), (2933,451), (27421,418), (27415,427), (26730,459), (7336,102), (1133,31), (1132,39), (1081,119), (1129,79), (6901,47), (6702,111), (6903,23), (6864,95), (7291,282), (29539,363), (7339,366), (4232,279), (27535,303), (16956,351), (4229,295), (4216,343), (7475,318), (7515,374), (27609,258), (427,379), (652,339), (5273,315), (4888,347), (29316,291), (5164,331), (7328,86), (22781,370), (6265,127), (6869,71), (4067,275), (29594,320), (29597,400), (29621,512)] (by decide +kernel)
private theorem r29623 : OptReplay.Span certDb 29623 29624 :=
  OptReplay.advanceRup certDb 29623 [(6761,31), (1080,119), (6760,39), (6751,63), (27738,23), (7291,282), (4671,315), (4681,291), (13961,274), (13971,370), (4008,512)] (by decide +kernel)
private theorem r29624 : OptReplay.Span certDb 29624 29625 :=
  OptReplay.advanceRup certDb 29624 [(7312,54), (7092,87), (7328,338), (27610,275), (23151,315), (4649,283), (7472,512)] (by decide +kernel)
private theorem r29625 : OptReplay.Span certDb 29625 29626 :=
  OptReplay.advanceRup certDb 29625 [(7312,54), (6571,119), (7248,39), (29624,342), (4216,367), (7339,362), (475,371), (4359,291), (13971,512)] (by decide +kernel)
private theorem r29626 : OptReplay.Span certDb 29626 29627 :=
  OptReplay.advanceRup certDb 29626 [(7278,14), (7312,54), (29622,354), (29623,111), (29625,31), (7291,282), (573,259), (4360,363), (7339,366), (4232,279), (16956,351), (4216,343), (7475,318), (7515,374), (27609,512)] (by decide +kernel)
private theorem r29627 : OptReplay.Span certDb 29627 29628 :=
  OptReplay.advanceRup certDb 29627 [(1133,103), (7244,47), (1224,23), (18449,63), (6571,119), (7248,39), (7092,87), (6761,111), (7336,354), (7305,302), (27535,367), (5101,279), (24342,343), (7339,362), (7468,374), (7328,338), (475,371), (525,331), (4343,347), (4350,275), (23134,290), (7464,282), (13961,314), (4673,512)] (by decide +kernel)
private theorem r29628 : OptReplay.Span certDb 29628 29629 :=
  OptReplay.advanceRup certDb 29628 [(25129,7), (23493,47), (6702,103), (6751,63), (27738,23), (6732,87), (7305,302), (7336,354), (24342,343), (573,259), (7328,338), (7450,290), (4651,275), (4673,315), (13961,512)] (by decide +kernel)
private theorem r29629 : OptReplay.Span certDb 29629 29630 :=
  OptReplay.advanceRup certDb 29629 [(7450,258), (7481,370), (3971,512)] (by decide +kernel)
private theorem r29630 : OptReplay.Span certDb 29630 29631 :=
  OptReplay.advanceRup certDb 29630 [(7336,102), (1158,67), (29094,71), (6265,127), (7319,322), (13946,378), (3598,512)] (by decide +kernel)
private theorem r29631 : OptReplay.Span certDb 29631 29632 :=
  OptReplay.advanceRup certDb 29631 [(29426,457), (7502,448), (29422,265), (29470,256), (7460,392), (26033,345), (7516,472), (119,497), (2841,401), (2633,481), (7522,368), (7470,272), (7518,352), (4105,512)] (by decide +kernel)
private theorem r29632 : OptReplay.Span certDb 29632 29633 :=
  OptReplay.advanceRup certDb 29632 [(29631,320), (574,353), (618,345), (29417,265), (29419,257), (7518,480), (7516,472), (7460,392), (21378,384), (2638,512)] (by decide +kernel)
private theorem r29633 : OptReplay.Span certDb 29633 29634 :=
  OptReplay.advanceRup certDb 29633 [(29629,290), (22389,507), (13961,314), (3980,371), (23347,331), (612,347), (24206,323), (426,379), (29416,328), (29632,512)] (by decide +kernel)
private theorem r29634 : OptReplay.Span certDb 29634 29635 :=
  OptReplay.advanceRup certDb 29634 [(22389,507), (7460,264), (28488,505), (7524,376), (24056,329), (18297,257), (7508,456), (21378,384), (24979,473), (26486,273), (7516,344), (26824,512)] (by decide +kernel)
private theorem r29635 : OptReplay.Span certDb 29635 29636 :=
  OptReplay.advanceRup certDb 29635 [(24979,457), (119,497), (2837,425), (2633,481), (7508,328), (7522,368), (7488,296), (7518,352), (4104,512)] (by decide +kernel)
private theorem r29636 : OptReplay.Span certDb 29636 29637 :=
  OptReplay.advanceRup certDb 29636 [(196,481), (20185,432), (2140,497), (3091,385), (7518,352), (295,425), (7522,368), (21378,256), (4113,297), (7488,512)] (by decide +kernel)
private theorem r29637 : OptReplay.Span certDb 29637 29638 :=
  OptReplay.advanceRup certDb 29637 [(575,305), (4692,257), (4094,369), (21871,512)] (by decide +kernel)
private theorem r29638 : OptReplay.Span certDb 29638 29639 :=
  OptReplay.advanceRup certDb 29638 [(23238,331), (24629,323), (7502,448), (29634,392), (29635,473), (7516,344), (29636,457), (7508,328), (29637,353), (7518,480), (2663,425), (200,385), (7488,296), (21378,256), (4913,512)] (by decide +kernel)
private theorem r29639 : OptReplay.Span certDb 29639 29640 :=
  OptReplay.advanceRup certDb 29639 [(22389,507), (7460,264), (28492,257), (29417,329), (21378,384), (7508,456), (21951,505), (7524,376), (28549,304), (29511,345), (7516,472), (2831,425), (2630,481), (7488,296), (7518,352), (4733,512)] (by decide +kernel)
private theorem r29640 : OptReplay.Span certDb 29640 29641 :=
  OptReplay.advanceRup certDb 29640 [(22389,507), (7508,456), (242,473), (29636,449), (7516,344), (28494,505), (29511,305), (7524,376), (25786,512)] (by decide +kernel)
private theorem r29641 : OptReplay.Span certDb 29641 29642 :=
  OptReplay.advanceRup certDb 29641 [(29640,328), (574,353), (618,345), (29419,257), (7518,480), (7516,472), (21378,384), (2638,512)] (by decide +kernel)
private theorem r29642 : OptReplay.Span certDb 29642 29643 :=
  OptReplay.advanceRup certDb 29642 [(27883,83), (7312,54), (7291,282), (29628,111), (25129,7), (1158,67), (7336,102), (1081,119), (6901,47), (6903,23), (7305,302), (27535,367), (24342,343), (7339,362), (28684,338), (29629,290), (29316,259), (29630,87), (28828,63), (29633,274), (24629,323), (3583,379), (23238,331), (4068,371), (4370,347), (29638,320), (29639,392), (29641,512)] (by decide +kernel)
private theorem r29643 : OptReplay.Span certDb 29643 29644 :=
  OptReplay.advanceRup certDb 29643 [(29426,457), (7502,448), (29470,256), (29422,265), (26033,345), (7460,392), (7516,472), (119,497), (2837,425), (2841,401), (7522,368), (7488,296), (7470,272), (4152,512)] (by decide +kernel)
private theorem r29644 : OptReplay.Span certDb 29644 29645 :=
  OptReplay.advanceRup certDb 29644 [(29643,320), (618,345), (29417,265), (29419,257), (7516,472), (7460,392), (21378,384), (119,497), (1709,505), (7522,368), (7524,376), (3616,512)] (by decide +kernel)
private theorem r29645 : OptReplay.Span certDb 29645 29646 :=
  OptReplay.advanceRup certDb 29645 [(29137,271), (1245,442), (23244,18), (27222,115), (25623,27), (7037,51), (1260,490), (156,403), (21392,410), (23512,466), (27421,418), (25327,11), (29538,267), (7278,14), (7041,3), (26730,459), (26479,499), (27415,427), (2933,451), (2387,395), (26579,122), (29356,383), (6389,99), (29405,262), (29445,359), (7312,54), (20086,483), (22389,507), (27883,83), (1158,67), (29626,299), (29627,31), (7291,282), (29642,354), (418,379), (573,259), (567,331), (7450,290), (7491,338), (4639,347), (568,323), (4683,275), (3995,371), (29416,328), (29644,512)] (by decide +kernel)
private theorem r29646 : OptReplay.Span certDb 29646 29647 :=
  OptReplay.advanceRup certDb 29646 [(7328,86), (16543,70), (25696,512)] (by decide +kernel)
private theorem r29647 : OptReplay.Span certDb 29647 29648 :=
  OptReplay.advanceRup certDb 29647 [(22389,507), (242,473), (3079,401), (3080,385), (7516,344), (7470,272), (21378,256), (26488,512)] (by decide +kernel)
private theorem r29648 : OptReplay.Span certDb 29648 29649 :=
  OptReplay.advanceRup certDb 29648 [(119,497), (2841,401), (2633,481), (7522,368), (7470,272), (7518,352), (27849,297), (25202,512)] (by decide +kernel)
private theorem r29649 : OptReplay.Span certDb 29649 29650 :=
  OptReplay.advanceRup certDb 29649 [(616,337), (21378,384), (7448,272), (2150,497), (4120,369), (7522,512)] (by decide +kernel)
private theorem r29650 : OptReplay.Span certDb 29650 29651 :=
  OptReplay.advanceRup certDb 29650 [(22389,507), (7502,448), (29634,392), (29647,457), (7508,328), (29648,473), (7516,344), (29649,256), (4692,353), (4915,273), (7518,480), (7470,400), (26546,512)] (by decide +kernel)
private theorem r29651 : OptReplay.Span certDb 29651 29652 :=
  OptReplay.advanceRup certDb 29651 [(1697,505), (2630,481), (2833,401), (7524,376), (7518,352), (7470,272), (3675,512)] (by decide +kernel)
private theorem r29652 : OptReplay.Span certDb 29652 29653 :=
  OptReplay.advanceRup certDb 29652 [(22389,507), (25712,297), (28492,257), (29417,329), (21378,384), (7508,456), (29651,473), (7516,344), (28574,337), (29511,305), (7489,512)] (by decide +kernel)
private theorem r29653 : OptReplay.Span certDb 29653 29654 :=
  OptReplay.advanceRup certDb 29653 [(22389,507), (7508,456), (242,473), (29647,449), (7516,344), (28544,505), (29511,305), (7524,376), (25786,512)] (by decide +kernel)
private theorem r29654 : OptReplay.Span certDb 29654 29655 :=
  OptReplay.advanceRup certDb 29654 [(528,331), (417,379), (7312,54), (7452,282), (4380,347), (4424,275), (29646,338), (3970,371), (4387,323), (29650,320), (29652,265), (7460,392), (29653,328), (574,353), (618,345), (29419,257), (7518,480), (7516,472), (21378,384), (2638,512)] (by decide +kernel)
private theorem r29655 : OptReplay.Span certDb 29655 29656 :=
  OptReplay.advanceRup certDb 29655 [(25781,274), (4426,512)] (by decide +kernel)
private theorem r29656 : OptReplay.Span certDb 29656 29657 :=
  OptReplay.advanceRup certDb 29656 [(29654,258), (29655,512)] (by decide +kernel)
private theorem r29657 : OptReplay.Span certDb 29657 29658 :=
  OptReplay.advanceRup certDb 29657 [(7312,54), (25129,7), (7336,102), (6901,47), (6702,111), (6903,23), (7305,298), (7339,362), (29656,512)] (by decide +kernel)
private theorem r29658 : OptReplay.Span certDb 29658 29659 :=
  OptReplay.advanceRup certDb 29658 [(25129,7), (6702,103), (1080,119), (6760,39), (6732,87), (7273,126), (7328,338), (29434,371), (4648,291), (13971,512)] (by decide +kernel)
private theorem r29659 : OptReplay.Span certDb 29659 29660 :=
  OptReplay.advanceRup certDb 29659 [(29430,31), (29658,111), (7339,362), (526,323), (4349,339), (7319,70), (7328,86), (25696,512)] (by decide +kernel)
private theorem r29660 : OptReplay.Span certDb 29660 29661 :=
  OptReplay.advanceRup certDb 29660 [(23244,18), (7037,51), (7312,54), (29137,271), (1245,442), (27222,115), (25623,27), (1260,490), (156,403), (21392,410), (23512,466), (27421,418), (25327,11), (29538,267), (7278,14), (25129,7), (7041,3), (26730,459), (26479,499), (27415,427), (2933,451), (2387,395), (26579,122), (29356,383), (6389,99), (29405,262), (29445,359), (20086,483), (22389,507), (27883,83), (1158,67), (29645,286), (5100,303), (25388,279), (4231,367), (4944,343), (29657,354), (29659,299), (7305,46), (1172,87), (23493,111), (7328,338), (7339,362), (24258,379), (4351,259), (475,371), (526,323), (525,331), (4343,347), (4350,275), (29644,329), (29416,512)] (by decide +kernel)
private theorem r29661 : OptReplay.Span certDb 29661 29662 :=
  OptReplay.advanceRup certDb 29661 [(6901,47), (6702,111), (7305,298), (7339,362), (29539,512)] (by decide +kernel)
private theorem r29662 : OptReplay.Span certDb 29662 29663 :=
  OptReplay.advanceRup certDb 29662 [(27222,115), (25623,27), (1245,442), (1260,490), (156,403), (23512,466), (26730,459), (26479,499), (23244,18), (7041,3), (26579,122), (7037,51), (21392,410), (27421,418), (25327,11), (29356,383), (6389,99), (2387,395), (2933,451), (27415,427), (29137,271), (27883,83), (7312,54), (29405,262), (29445,359), (29538,267), (7278,14), (25129,7), (29660,326), (505,367), (5080,303), (631,343), (5084,287), (29661,103), (7336,354), (29430,31), (7291,282), (7273,126), (28334,299), (573,259), (7305,46), (27607,274), (27606,512)] (by decide +kernel)
private theorem r29663 : OptReplay.Span certDb 29663 29664 :=
  OptReplay.advanceRup certDb 29663 [(7267,6), (28561,375), (1225,23), (28673,111), (13950,512)] (by decide +kernel)
private theorem r29664 : OptReplay.Span certDb 29664 29665 :=
  OptReplay.advanceRup certDb 29664 [(7068,63), (7072,23), (13961,512)] (by decide +kernel)
private theorem r29665 : OptReplay.Span certDb 29665 29666 :=
  OptReplay.advanceRup certDb 29665 [(7291,30), (29663,262), (4523,343), (7328,86), (28689,367), (7339,110), (29664,79), (23992,38), (13985,102), (6898,63), (6706,23), (13961,512)] (by decide +kernel)
private theorem r29666 : OptReplay.Span certDb 29666 29667 :=
  OptReplay.advanceRup certDb 29666 [(25280,318), (555,263), (20477,512)] (by decide +kernel)
private theorem r29667 : OptReplay.Span certDb 29667 29668 :=
  OptReplay.advanceRup certDb 29667 [(29665,286), (29666,512)] (by decide +kernel)
private theorem r29668 : OptReplay.Span certDb 29668 29669 :=
  OptReplay.advanceRup certDb 29668 [(21488,295), (29667,512)] (by decide +kernel)
private theorem r29669 : OptReplay.Span certDb 29669 29670 :=
  OptReplay.advanceRup certDb 29669 [(7339,110), (1106,79), (6699,63), (25996,86), (13961,22), (6876,512)] (by decide +kernel)
private theorem r29670 : OptReplay.Span certDb 29670 29671 :=
  OptReplay.advanceRup certDb 29670 [(7336,102), (427,259), (7459,262), (7291,30), (1135,7), (29669,366), (4232,279), (27535,303), (4216,343), (27613,15), (29199,39), (7328,86), (7271,46), (24269,512)] (by decide +kernel)
private theorem r29671 : OptReplay.Span certDb 29671 29672 :=
  OptReplay.advanceRup certDb 29671 [(7267,6), (20477,319), (27225,39), (13973,94), (13971,118), (6501,512)] (by decide +kernel)
private theorem r29672 : OptReplay.Span certDb 29672 29673 :=
  OptReplay.advanceRup certDb 29672 [(427,259), (7336,102), (29670,286), (29671,262), (25388,279), (4231,367), (4944,343), (7339,110), (7328,86), (1107,71), (20463,7), (6696,23), (16543,512)] (by decide +kernel)
private theorem r29673 : OptReplay.Span certDb 29673 29674 :=
  OptReplay.advanceRup certDb 29673 [(427,259), (29672,358), (21488,295), (29666,287), (29668,54), (7291,30), (1133,103), (29360,262), (4523,343), (7328,86), (28689,367), (1168,79), (13985,512)] (by decide +kernel)
private theorem r29674 : OptReplay.Span certDb 29674 29675 :=
  OptReplay.advanceRup certDb 29674 [(18390,343), (7291,30), (7328,86), (6699,63), (6696,23), (13961,512)] (by decide +kernel)
private theorem r29675 : OptReplay.Span certDb 29675 29676 :=
  OptReplay.advanceRup certDb 29675 [(650,339), (5306,275), (733,291), (707,315), (671,331), (4061,371), (26553,378), (4883,347), (26894,363), (5304,283), (427,259), (29673,326), (547,359), (505,367), (7336,102), (7339,110), (1106,79), (29674,286), (5084,263), (5081,295), (5073,319), (7267,6), (7457,302), (24088,374), (7315,62), (1135,31), (27225,39), (24374,94), (23134,118), (6499,512)] (by decide +kernel)
private theorem r29676 : OptReplay.Span certDb 29676 29677 :=
  OptReplay.advanceRup certDb 29676 [(547,327), (28561,375), (7457,302), (7342,118), (4532,319), (28165,512)] (by decide +kernel)
private theorem r29677 : OptReplay.Span certDb 29677 29678 :=
  OptReplay.advanceRup certDb 29677 [(25619,378), (547,327), (23703,371), (29676,262), (4523,343), (4536,303), (7328,86), (28689,367), (7305,46), (7339,110), (1109,79), (6695,103), (20442,512)] (by decide +kernel)
private theorem r29678 : OptReplay.Span certDb 29678 29679 :=
  OptReplay.advanceRup certDb 29678 [(547,327), (7267,6), (28561,375), (7457,302), (1225,23), (27535,367), (13950,110), (28652,512)] (by decide +kernel)
private theorem r29679 : OptReplay.Span certDb 29679 29680 :=
  OptReplay.advanceRup certDb 29679 [(7451,322), (25619,378), (29666,287), (547,327), (4046,331), (4052,315), (29678,262), (4523,343), (4536,303), (7328,86), (28689,367), (29260,103), (29664,79), (13985,512)] (by decide +kernel)
private theorem r29680 : OptReplay.Span certDb 29680 29681 :=
  OptReplay.advanceRup certDb 29680 [(7267,6), (28561,375), (1225,23), (7342,118), (13950,110), (6496,512)] (by decide +kernel)
private theorem r29681 : OptReplay.Span certDb 29681 29682 :=
  OptReplay.advanceRup certDb 29681 [(29666,287), (547,327), (7451,322), (29677,283), (7291,30), (29679,371), (29680,262), (4523,343), (4536,303), (4539,279), (7328,86), (28689,367), (7305,46), (7339,110), (22803,38), (6762,23), (26561,7), (6728,71), (16543,512)] (by decide +kernel)
private theorem r29682 : OptReplay.Span certDb 29682 29683 :=
  OptReplay.advanceRup certDb 29682 [(28561,375), (7457,302), (27535,367), (4532,319), (23495,350), (7339,110), (28729,342), (583,512)] (by decide +kernel)
private theorem r29683 : OptReplay.Span certDb 29683 29684 :=
  OptReplay.advanceRup certDb 29683 [(29666,287), (547,327), (29681,258), (751,283), (25125,291), (17704,347), (5271,315), (5161,331), (7291,30), (7482,322), (29682,262), (4523,343), (4536,303), (7328,86), (28689,367), (29232,103), (29664,79), (13985,512)] (by decide +kernel)
private theorem r29684 : OptReplay.Span certDb 29684 29685 :=
  OptReplay.advanceRup certDb 29684 [(29666,287), (547,327), (646,331), (5032,283), (7504,322), (7291,30), (29682,262), (4523,343), (4536,303), (28689,367), (7305,46), (7339,110), (24610,78), (1109,512)] (by decide +kernel)
private theorem r29685 : OptReplay.Span certDb 29685 29686 :=
  OptReplay.advanceRup certDb 29685 [(29666,287), (547,327), (29684,339), (29683,274), (724,283), (5310,291), (5159,331), (27308,322), (7291,30), (29682,262), (4523,343), (4536,303), (28689,367), (7305,46), (7339,110), (1109,79), (6704,103), (13985,512)] (by decide +kernel)
private theorem r29686 : OptReplay.Span certDb 29686 29687 :=
  OptReplay.advanceRup certDb 29686 [(28561,375), (7457,302), (7342,118), (4532,319), (23495,350), (7315,62), (583,343), (6543,87), (7328,512)] (by decide +kernel)
private theorem r29687 : OptReplay.Span certDb 29687 29688 :=
  OptReplay.advanceRup certDb 29687 [(21488,295), (29666,287), (29685,362), (4422,283), (4412,315), (477,371), (4391,339), (535,275), (7291,30), (29686,262), (4523,343), (4536,303), (7328,86), (7305,46), (7096,23), (7085,63), (13961,512)] (by decide +kernel)
private theorem r29688 : OptReplay.Span certDb 29688 29689 :=
  OptReplay.advanceRup certDb 29688 [(27535,303), (4216,343), (7305,46), (7328,86), (24269,512)] (by decide +kernel)
private theorem r29689 : OptReplay.Span certDb 29689 29690 :=
  OptReplay.advanceRup certDb 29689 [(1107,71), (7328,86), (24269,47), (20463,7), (6696,23), (7305,302), (16543,278), (5101,512)] (by decide +kernel)
private theorem r29690 : OptReplay.Span certDb 29690 29691 :=
  OptReplay.advanceRup certDb 29690 [(6703,39), (17733,94), (13971,118), (6476,512)] (by decide +kernel)
private theorem r29691 : OptReplay.Span certDb 29691 29692 :=
  OptReplay.advanceRup certDb 29691 [(29688,367), (7339,110), (29690,47), (7305,302), (24342,343), (5080,327), (29689,512)] (by decide +kernel)
private theorem r29692 : OptReplay.Span certDb 29692 29693 :=
  OptReplay.advanceRup certDb 29692 [(7336,102), (724,275), (5308,291), (672,331), (751,259), (23113,371), (5032,339), (7504,322), (4868,347), (29691,263), (7459,286), (7267,6), (29671,326), (20463,87), (24088,374), (7328,342), (3808,512)] (by decide +kernel)
private theorem r29693 : OptReplay.Span certDb 29693 29694 :=
  OptReplay.advanceRup certDb 29693 [(20477,319), (4065,259), (4056,315), (7451,322), (7452,378), (7267,6), (7315,62), (4015,347), (3487,291), (20463,87), (27225,39), (6897,47), (6863,95), (7328,342), (7305,302), (13973,326), (4952,295), (25120,374), (3808,512)] (by decide +kernel)
private theorem r29694 : OptReplay.Span certDb 29694 29695 :=
  OptReplay.advanceRup certDb 29694 [(20477,319), (20443,303), (3829,375), (7305,46), (7342,118), (6516,7), (6512,63), (7267,258), (7315,314), (5271,512)] (by decide +kernel)
private theorem r29695 : OptReplay.Span certDb 29695 29696 :=
  OptReplay.advanceRup certDb 29695 [(7459,286), (20477,319), (29692,283), (7336,102), (29693,371), (29694,295), (7486,374), (3754,367), (3808,343), (7339,110), (7328,86), (1107,71), (20463,7), (6696,23), (13939,322), (7267,258), (5229,315), (25125,291), (7315,62), (6698,39), (6480,119), (13971,512)] (by decide +kernel)
private theorem r29696 : OptReplay.Span certDb 29696 29697 :=
  OptReplay.advanceRup certDb 29696 [(7336,102), (7459,286), (29695,274), (486,371), (24540,259), (29694,295), (7267,6), (7486,374), (20463,87), (3808,343), (7328,512)] (by decide +kernel)
private theorem r29697 : OptReplay.Span certDb 29697 29698 :=
  OptReplay.advanceRup certDb 29697 [(1135,7), (7328,86), (6871,71), (6874,47), (6876,23), (7305,302), (27535,367), (5101,279), (5080,327), (7339,110), (7319,322), (16543,258), (6699,63), (5229,315), (13961,512)] (by decide +kernel)
private theorem r29698 : OptReplay.Span certDb 29698 29699 :=
  OptReplay.advanceRup certDb 29698 [(4216,367), (24342,303), (7339,110), (7305,46), (6704,512)] (by decide +kernel)
private theorem r29699 : OptReplay.Span certDb 29699 29700 :=
  OptReplay.advanceRup certDb 29699 [(241,409), (21378,384), (2831,425), (2630,481), (7488,296), (7518,352), (21388,376), (22758,512)] (by decide +kernel)
private theorem r29700 : OptReplay.Span certDb 29700 29701 :=
  OptReplay.advanceRup certDb 29700 [(2831,425), (2630,481), (7488,296), (7518,352), (661,337), (25748,512)] (by decide +kernel)
private theorem r29701 : OptReplay.Span certDb 29701 29702 :=
  OptReplay.advanceRup certDb 29701 [(25342,464), (661,297), (276,425), (7488,512)] (by decide +kernel)
private theorem r29702 : OptReplay.Span certDb 29702 29703 :=
  OptReplay.advanceRup certDb 29702 [(29699,256), (29700,385), (29701,337), (25748,353), (7503,360), (7518,480), (25345,465), (2082,497), (14087,272), (7522,368), (490,512)] (by decide +kernel)
private theorem r29703 : OptReplay.Span certDb 29703 29704 :=
  OptReplay.advanceRup certDb 29703 [(241,409), (21378,384), (2831,425), (2832,417), (2630,481), (7488,296), (7518,352), (21388,376), (3694,289), (3682,265), (21397,512)] (by decide +kernel)
private theorem r29704 : OptReplay.Span certDb 29704 29705 :=
  OptReplay.advanceRup certDb 29704 [(2831,425), (2630,481), (7488,296), (7518,352), (4127,369), (23895,305), (7522,496), (21391,464), (117,512)] (by decide +kernel)
private theorem r29705 : OptReplay.Span certDb 29705 29706 :=
  OptReplay.advanceRup certDb 29705 [(2108,425), (118,417), (7526,512)] (by decide +kernel)
private theorem r29706 : OptReplay.Span certDb 29706 29707 :=
  OptReplay.advanceRup certDb 29706 [(22389,507), (29702,344), (29703,256), (29704,385), (29705,497), (7522,368), (4098,353), (4130,273), (7518,480), (14087,464), (25345,512)] (by decide +kernel)
private theorem r29707 : OptReplay.Span certDb 29707 29708 :=
  OptReplay.advanceRup certDb 29707 [(21378,384), (24284,496), (2654,425), (2641,465), (116,417), (7488,296), (25790,265), (21391,304), (21397,288), (725,512)] (by decide +kernel)
private theorem r29708 : OptReplay.Span certDb 29708 29709 :=
  OptReplay.advanceRup certDb 29708 [(7522,368), (25078,304), (29502,512)] (by decide +kernel)
private theorem r29709 : OptReplay.Span certDb 29709 29710 :=
  OptReplay.advanceRup certDb 29709 [(7488,296), (29707,481), (21378,384), (22389,507), (21391,304), (25790,265), (23534,377), (725,289), (21388,408), (21397,416), (3096,512)] (by decide +kernel)
private theorem r29710 : OptReplay.Span certDb 29710 29711 :=
  OptReplay.advanceRup certDb 29710 [(7508,456), (22389,507), (2430,489), (278,449), (2135,409), (16826,360), (21388,376), (26665,512)] (by decide +kernel)
private theorem r29711 : OptReplay.Span certDb 29711 29712 :=
  OptReplay.advanceRup certDb 29711 [(21378,384), (7508,456), (22389,507), (29707,481), (29710,465), (29709,424), (162,489), (3074,449), (3094,409), (16826,360), (21388,376), (26665,512)] (by decide +kernel)
private theorem r29712 : OptReplay.Span certDb 29712 29713 :=
  OptReplay.advanceRup certDb 29712 [(7508,456), (21378,384), (29708,496), (29711,353), (7503,360), (7518,480), (26665,377), (2654,425), (2641,465), (7449,280), (7488,296), (21391,304), (4928,512)] (by decide +kernel)
private theorem r29713 : OptReplay.Span certDb 29713 29714 :=
  OptReplay.advanceRup certDb 29713 [(61,505), (2641,465), (16833,512)] (by decide +kernel)
private theorem r29714 : OptReplay.Span certDb 29714 29715 :=
  OptReplay.advanceRup certDb 29714 [(7508,456), (7488,296), (4445,361), (23895,305), (21391,464), (2430,489), (278,449), (16826,512)] (by decide +kernel)
private theorem r29715 : OptReplay.Span certDb 29715 29716 :=
  OptReplay.advanceRup certDb 29715 [(7516,344), (7508,456), (22389,507), (4689,337), (4098,369), (27487,377), (29713,481), (29714,424), (26029,505), (276,465), (16833,512)] (by decide +kernel)
private theorem r29716 : OptReplay.Span certDb 29716 29717 :=
  OptReplay.advanceRup certDb 29716 [(7516,344), (7508,456), (22389,507), (29715,353), (7503,360), (7518,480), (26665,377), (2654,425), (7488,296), (4127,369), (661,337), (29713,512)] (by decide +kernel)
private theorem r29717 : OptReplay.Span certDb 29717 29718 :=
  OptReplay.advanceRup certDb 29717 [(7508,456), (23608,481), (23591,489), (7488,296), (7526,416), (4445,361), (2138,449), (16826,512)] (by decide +kernel)
private theorem r29718 : OptReplay.Span certDb 29718 29719 :=
  OptReplay.advanceRup certDb 29718 [(29716,385), (7516,344), (7508,456), (22389,507), (4098,369), (7522,496), (27487,377), (29717,424), (276,465), (1622,505), (16833,512)] (by decide +kernel)
private theorem r29719 : OptReplay.Span certDb 29719 29720 :=
  OptReplay.advanceRup certDb 29719 [(7508,456), (29706,473), (7516,344), (29712,256), (29716,385), (29701,337), (29718,353), (7518,480), (25345,465), (23608,497), (14087,272), (7522,368), (4130,512)] (by decide +kernel)
private theorem r29720 : OptReplay.Span certDb 29720 29721 :=
  OptReplay.advanceRup certDb 29720 [(7508,456), (163,489), (358,425), (2954,465), (2658,481), (7488,296), (21391,304), (7518,352), (16826,360), (4440,512)] (by decide +kernel)
private theorem r29721 : OptReplay.Span certDb 29721 29722 :=
  OptReplay.advanceRup certDb 29721 [(242,473), (7516,344), (4098,369), (7522,496), (27487,377), (27318,505), (2124,465), (16833,512)] (by decide +kernel)
private theorem r29722 : OptReplay.Span certDb 29722 29723 :=
  OptReplay.advanceRup certDb 29722 [(7508,456), (22389,507), (29719,392), (242,473), (29636,449), (7516,344), (29720,385), (21378,256), (29701,337), (29721,353), (7518,480), (1682,505), (2094,497), (7522,368), (27480,425), (4127,297), (7488,512)] (by decide +kernel)
private theorem r29723 : OptReplay.Span certDb 29723 29724 :=
  OptReplay.advanceRup certDb 29723 [(29699,344), (29703,512)] (by decide +kernel)
private theorem r29724 : OptReplay.Span certDb 29724 29725 :=
  OptReplay.advanceRup certDb 29724 [(21378,384), (22389,507), (29707,481), (29723,473), (7516,344), (29511,305), (25786,377), (21388,408), (3094,425), (2952,465), (21391,512)] (by decide +kernel)
private theorem r29725 : OptReplay.Span certDb 29725 29726 :=
  OptReplay.advanceRup certDb 29725 [(242,473), (358,425), (2954,465), (7516,344), (21391,304), (29511,512)] (by decide +kernel)
private theorem r29726 : OptReplay.Span certDb 29726 29727 :=
  OptReplay.advanceRup certDb 29726 [(22389,507), (21378,384), (29725,393), (29723,473), (29724,353), (7516,344), (7518,480), (29511,305), (2654,425), (2641,465), (21391,512)] (by decide +kernel)
private theorem r29727 : OptReplay.Span certDb 29727 29728 :=
  OptReplay.advanceRup certDb 29727 [(7508,456), (29722,320), (29726,256), (578,353), (693,289), (28468,345), (7518,480), (27449,305), (7516,472), (2629,417), (2082,497), (21390,512)] (by decide +kernel)
private theorem r29728 : OptReplay.Span certDb 29728 29729 :=
  OptReplay.advanceRup certDb 29728 [(204,409), (2086,497), (14096,264), (7522,368), (24065,512)] (by decide +kernel)
private theorem r29729 : OptReplay.Span certDb 29729 29730 :=
  OptReplay.advanceRup certDb 29729 [(574,321), (4712,313), (4715,289), (7480,512)] (by decide +kernel)
private theorem r29730 : OptReplay.Span certDb 29730 29731 :=
  OptReplay.advanceRup certDb 29730 [(575,305), (29728,481), (29729,297), (7488,424), (2118,497), (357,417), (2855,409), (24059,377), (21388,512)] (by decide +kernel)
private theorem r29731 : OptReplay.Span certDb 29731 29732 :=
  OptReplay.advanceRup certDb 29731 [(574,321), (21378,384), (29730,344), (616,337), (4691,289), (4094,369), (7448,272), (7522,496), (4718,265), (2118,425), (119,393), (118,417), (21397,512)] (by decide +kernel)
private theorem r29732 : OptReplay.Span certDb 29732 29733 :=
  OptReplay.advanceRup certDb 29732 [(7522,496), (24397,505), (2135,465), (16833,512)] (by decide +kernel)
private theorem r29733 : OptReplay.Span certDb 29733 29734 :=
  OptReplay.advanceRup certDb 29733 [(21378,384), (29731,473), (7516,344), (616,337), (3661,377), (4094,369), (7522,496), (29732,409), (21388,480), (7539,392), (2106,512)] (by decide +kernel)
private theorem r29734 : OptReplay.Span certDb 29734 29735 :=
  OptReplay.advanceRup certDb 29734 [(7516,472), (29728,512)] (by decide +kernel)
private theorem r29735 : OptReplay.Span certDb 29735 29736 :=
  OptReplay.advanceRup certDb 29735 [(21378,384), (29733,353), (7518,480), (29734,344), (618,321), (26472,288), (4912,297), (25215,369), (7488,424), (7522,496), (2102,512)] (by decide +kernel)
private theorem r29736 : OptReplay.Span certDb 29736 29737 :=
  OptReplay.advanceRup certDb 29736 [(29419,321), (4719,273), (4703,337), (4716,297), (25347,265), (7488,424), (14096,408), (2817,465), (2855,385), (14087,512)] (by decide +kernel)
private theorem r29737 : OptReplay.Span certDb 29737 29738 :=
  OptReplay.advanceRup certDb 29737 [(204,409), (2635,441), (14096,264), (677,297), (3722,377), (7488,424), (14116,488), (2412,512)] (by decide +kernel)
private theorem r29738 : OptReplay.Span certDb 29738 29739 :=
  OptReplay.advanceRup certDb 29738 [(29419,321), (677,265), (5195,273), (14096,408), (14087,464), (2627,512)] (by decide +kernel)
private theorem r29739 : OptReplay.Span certDb 29739 29740 :=
  OptReplay.advanceRup certDb 29739 [(4485,361), (24653,265), (3638,377), (24058,417), (24083,312), (21390,304), (716,512)] (by decide +kernel)
private theorem r29740 : OptReplay.Span certDb 29740 29741 :=
  OptReplay.advanceRup certDb 29740 [(2419,489), (2811,441), (2817,409), (14116,376), (14096,264), (18297,512)] (by decide +kernel)
private theorem r29741 : OptReplay.Span certDb 29741 29742 :=
  OptReplay.advanceRup certDb 29741 [(29419,321), (7516,472), (29736,353), (7518,480), (29737,385), (29738,297), (7488,424), (29740,465), (14087,272), (4485,361), (24653,265), (14096,408), (24058,417), (246,441), (2427,489), (2085,497), (21390,304), (25760,512)] (by decide +kernel)
private theorem r29742 : OptReplay.Span certDb 29742 29743 :=
  OptReplay.advanceRup certDb 29742 [(2412,489), (2102,497), (358,393), (20013,401), (7538,512)] (by decide +kernel)
private theorem r29743 : OptReplay.Span certDb 29743 29744 :=
  OptReplay.advanceRup certDb 29743 [(29735,256), (29419,321), (29741,344), (4692,353), (3687,377), (4915,273), (4913,297), (7518,480), (7488,424), (29742,385), (14087,464), (2089,497), (2646,417), (7522,368), (21390,304), (4118,512)] (by decide +kernel)
private theorem r29744 : OptReplay.Span certDb 29744 29745 :=
  OptReplay.advanceRup certDb 29744 [(7516,472), (29699,512)] (by decide +kernel)
private theorem r29745 : OptReplay.Span certDb 29745 29746 :=
  OptReplay.advanceRup certDb 29745 [(242,393), (29723,512)] (by decide +kernel)
private theorem r29746 : OptReplay.Span certDb 29746 29747 :=
  OptReplay.advanceRup certDb 29746 [(29713,481), (29732,409), (21388,512)] (by decide +kernel)
private theorem r29747 : OptReplay.Span certDb 29747 29748 :=
  OptReplay.advanceRup certDb 29747 [(21378,384), (29744,344), (618,321), (616,337), (7448,272), (4120,369), (29745,473), (29746,376), (3661,353), (3686,297), (7518,480), (7488,424), (2654,512)] (by decide +kernel)
private theorem r29748 : OptReplay.Span certDb 29748 29749 :=
  OptReplay.advanceRup certDb 29748 [(4716,297), (26338,289), (7488,424), (26474,377), (162,489), (2826,441), (14116,512)] (by decide +kernel)
private theorem r29749 : OptReplay.Span certDb 29749 29750 :=
  OptReplay.advanceRup certDb 29749 [(29748,353), (7518,480), (2629,417), (27885,489), (2082,497), (27481,424), (2654,385), (2650,441), (7522,368), (21390,304), (276,465), (4081,361), (25760,512)] (by decide +kernel)
private theorem r29750 : OptReplay.Span certDb 29750 29751 :=
  OptReplay.advanceRup certDb 29750 [(29743,456), (29747,256), (29749,473), (7516,344), (4692,353), (3687,377), (4913,297), (7518,480), (7488,424), (27885,489), (2650,441), (14116,512)] (by decide +kernel)
private theorem r29751 : OptReplay.Span certDb 29751 29752 :=
  OptReplay.advanceRup certDb 29751 [(22389,507), (486,371), (24540,259), (5310,291), (5159,331), (4886,347), (7452,378), (20117,315), (29727,328), (29750,512)] (by decide +kernel)
private theorem r29752 : OptReplay.Span certDb 29752 29753 :=
  OptReplay.advanceRup certDb 29752 [(5100,303), (4231,367), (4944,343), (7305,46), (7339,110), (7328,86), (6695,512)] (by decide +kernel)
private theorem r29753 : OptReplay.Span certDb 29753 29754 :=
  OptReplay.advanceRup certDb 29753 [(29692,283), (7336,102), (29696,262), (29751,275), (29752,287), (7291,30), (29698,343), (29697,512)] (by decide +kernel)
private theorem r29754 : OptReplay.Span certDb 29754 29755 :=
  OptReplay.advanceRup certDb 29754 [(7459,286), (7267,6), (29671,326), (20477,319), (20463,87), (27225,39), (505,367), (7315,62), (13971,118), (7339,110), (23547,14), (29161,512)] (by decide +kernel)
private theorem r29755 : OptReplay.Span certDb 29755 29756 :=
  OptReplay.advanceRup certDb 29755 [(25215,289), (496,265), (21397,512)] (by decide +kernel)
private theorem r29756 : OptReplay.Span certDb 29756 29757 :=
  OptReplay.advanceRup certDb 29756 [(7339,110), (29669,326), (6704,47), (5080,303), (7305,512)] (by decide +kernel)
private theorem r29757 : OptReplay.Span certDb 29757 29758 :=
  OptReplay.advanceRup certDb 29757 [(7336,102), (7291,30), (1135,7), (29756,366), (505,327), (27535,303), (7305,46), (29199,39), (6896,63), (13971,118), (13961,22), (6517,512)] (by decide +kernel)
private theorem r29758 : OptReplay.Span certDb 29758 29759 :=
  OptReplay.advanceRup certDb 29758 [(29675,299), (29687,359), (7336,102), (29692,283), (29753,338), (651,275), (5034,259), (483,371), (646,331), (4848,347), (5030,291), (7452,378), (3577,315), (29754,262), (29757,286), (5100,303), (4231,367), (7305,46), (7339,110), (29690,512)] (by decide +kernel)
private theorem r29759 : OptReplay.Span certDb 29759 29760 :=
  OptReplay.advanceRup certDb 29759 [(21378,384), (29707,392), (2658,512)] (by decide +kernel)
private theorem r29760 : OptReplay.Span certDb 29760 29761 :=
  OptReplay.advanceRup certDb 29760 [(7459,286), (7267,6), (29671,326), (20463,87), (24088,374), (7328,342), (3808,512)] (by decide +kernel)
private theorem r29761 : OptReplay.Span certDb 29761 29762 :=
  OptReplay.advanceRup certDb 29761 [(1135,7), (7451,322), (7328,86), (29107,302), (6871,71), (6876,23), (5101,279), (5080,327), (16543,512)] (by decide +kernel)
private theorem r29762 : OptReplay.Span certDb 29762 29763 :=
  OptReplay.advanceRup certDb 29762 [(7291,30), (1135,7), (29761,342), (18390,327), (24342,303), (7305,46), (29199,39), (6896,63), (13971,118), (26659,22), (6517,512)] (by decide +kernel)
private theorem r29763 : OptReplay.Span certDb 29763 29764 :=
  OptReplay.advanceRup certDb 29763 [(535,275), (4391,339), (477,371), (4422,283), (4421,291), (7336,102), (7451,322), (23039,347), (7452,378), (29760,262), (29762,286), (5100,303), (4944,343), (29107,87), (7328,512)] (by decide +kernel)
private theorem r29764 : OptReplay.Span certDb 29764 29765 :=
  OptReplay.advanceRup certDb 29764 [(7459,286), (20477,319), (29694,295), (7315,62), (7486,374), (3754,367), (3808,343), (7328,86), (24269,47), (13983,126), (6271,71), (6267,23), (13939,512)] (by decide +kernel)
private theorem r29765 : OptReplay.Span certDb 29765 29766 :=
  OptReplay.advanceRup certDb 29765 [(24269,47), (6871,71), (7305,302), (7319,326), (5080,512)] (by decide +kernel)
private theorem r29766 : OptReplay.Span certDb 29766 29767 :=
  OptReplay.advanceRup certDb 29766 [(7291,30), (29765,87), (7328,342), (18390,327), (7319,70), (6888,63), (6892,23), (13961,512)] (by decide +kernel)
private theorem r29767 : OptReplay.Span certDb 29767 29768 :=
  OptReplay.advanceRup certDb 29767 [(29766,286), (5084,327), (5100,303), (4944,343), (7319,70), (7305,46), (7328,86), (6870,512)] (by decide +kernel)
private theorem r29768 : OptReplay.Span certDb 29768 29769 :=
  OptReplay.advanceRup certDb 29768 [(29675,299), (29687,359), (7336,102), (29758,362), (4421,291), (4422,283), (4412,315), (477,371), (4391,339), (535,275), (29763,258), (3530,379), (4411,323), (29764,262), (29767,512)] (by decide +kernel)
private theorem r29769 : OptReplay.Span certDb 29769 29770 :=
  OptReplay.advanceRup certDb 29769 [(22839,315), (571,283), (478,371), (21488,295), (29666,287), (7291,30), (29686,262), (4523,343), (4536,303), (7328,86), (28689,367), (7305,46), (29200,39), (7339,110), (22803,512)] (by decide +kernel)
private theorem r29770 : OptReplay.Span certDb 29770 29771 :=
  OptReplay.advanceRup certDb 29770 [(586,351), (7328,86), (7515,374), (6731,111), (3754,367), (7339,512)] (by decide +kernel)
private theorem r29771 : OptReplay.Span certDb 29771 29772 :=
  OptReplay.advanceRup certDb 29771 [(7459,286), (7267,6), (20477,319), (7315,62), (29770,342), (3808,375), (24088,327), (7486,294), (7342,118), (20443,303), (28153,38), (25779,512)] (by decide +kernel)
private theorem r29772 : OptReplay.Span certDb 29772 29773 :=
  OptReplay.advanceRup certDb 29772 [(571,283), (7291,30), (7096,23), (7085,63), (26645,512)] (by decide +kernel)
private theorem r29773 : OptReplay.Span certDb 29773 29774 :=
  OptReplay.advanceRup certDb 29773 [(23595,281), (22758,377), (27376,369), (7462,264), (7511,336), (5070,512)] (by decide +kernel)
private theorem r29774 : OptReplay.Span certDb 29774 29775 :=
  OptReplay.advanceRup certDb 29774 [(7516,472), (2831,425), (2833,401), (7488,296), (7470,272), (29773,353), (22895,305), (25078,496), (21391,464), (117,512)] (by decide +kernel)
private theorem r29775 : OptReplay.Span certDb 29775 29776 :=
  OptReplay.advanceRup certDb 29775 [(21378,384), (242,393), (2831,425), (2832,417), (2833,401), (117,465), (2058,489), (29755,369), (25790,265), (14095,512)] (by decide +kernel)
private theorem r29776 : OptReplay.Span certDb 29776 29777 :=
  OptReplay.advanceRup certDb 29776 [(7328,86), (6755,7), (7077,71), (1114,23), (16543,512)] (by decide +kernel)
private theorem r29777 : OptReplay.Span certDb 29777 29778 :=
  OptReplay.advanceRup certDb 29777 [(21378,256), (241,409), (7488,296), (27481,481), (4165,305), (4091,361), (7528,504), (21391,464), (7503,320), (28573,512)] (by decide +kernel)
private theorem r29778 : OptReplay.Span certDb 29778 29779 :=
  OptReplay.advanceRup certDb 29778 [(22389,507), (7516,472), (29774,385), (242,393), (21378,256), (29701,337), (29705,497), (25748,353), (7522,368), (29777,424), (162,489), (2826,441), (2830,417), (21390,304), (25736,377), (4165,297), (14116,512)] (by decide +kernel)
private theorem r29779 : OptReplay.Span certDb 29779 29780 :=
  OptReplay.advanceRup certDb 29779 [(21378,384), (29502,305), (21391,464), (2950,417), (2954,393), (29755,512)] (by decide +kernel)
private theorem r29780 : OptReplay.Span certDb 29780 29781 :=
  OptReplay.advanceRup certDb 29780 [(7488,296), (21378,384), (22389,507), (21391,304), (25790,265), (29511,321), (23534,377), (4686,337), (24301,272), (4931,289), (21397,416), (16833,504), (2166,401), (27460,512)] (by decide +kernel)
private theorem r29781 : OptReplay.Span certDb 29781 29782 :=
  OptReplay.advanceRup certDb 29781 [(828,237), (838,181), (5683,157), (840,141), (779,253), (7434,232), (7359,136), (7442,248), (887,145), (800,185), (14030,512)] (by decide +kernel)
private theorem r29782 : OptReplay.Span certDb 29782 29783 :=
  OptReplay.advanceRup certDb 29782 [(883,193), (887,137), (7409,198), (7359,140), (930,205), (1249,206), (5323,255), (948,215), (7443,248), (7420,208), (5501,512)] (by decide +kernel)
private theorem r29783 : OptReplay.Span certDb 29783 29784 :=
  OptReplay.advanceRup certDb 29783 [(800,185), (5506,177), (5504,193), (14030,180), (7401,182), (7409,198), (1007,189), (5627,191), (1246,512)] (by decide +kernel)
private theorem r29784 : OptReplay.Span certDb 29784 29785 :=
  OptReplay.advanceRup certDb 29784 [(930,205), (935,165), (936,157), (1043,133), (1249,206), (7380,160), (21800,228), (29783,249), (7443,254), (7442,252), (5325,175), (8521,173), (1243,512)] (by decide +kernel)
private theorem r29785 : OptReplay.Span certDb 29785 29786 :=
  OptReplay.advanceRup certDb 29785 [(800,185), (29783,161), (14030,180), (7380,164), (6072,512)] (by decide +kernel)
private theorem r29786 : OptReplay.Span certDb 29786 29787 :=
  OptReplay.advanceRup certDb 29786 [(29781,245), (1264,246), (7434,232), (29782,145), (29784,141), (8883,238), (759,255), (7443,248), (29785,156), (1019,181), (6074,165), (7400,176), (7380,160), (5506,512)] (by decide +kernel)
private theorem r29787 : OptReplay.Span certDb 29787 29788 :=
  OptReplay.advanceRup certDb 29787 [(29781,245), (1264,246), (29786,236), (872,197), (874,189), (876,141), (1246,190), (8883,238), (5563,223), (5575,167), (8898,512)] (by decide +kernel)
private theorem r29788 : OptReplay.Span certDb 29788 29789 :=
  OptReplay.advanceRup certDb 29788 [(29781,245), (1264,246), (29787,150), (822,215), (814,239), (824,183), (7420,208), (7435,232), (7401,176), (5909,193), (29782,145), (7409,198), (14010,134), (989,512)] (by decide +kernel)
private theorem r29789 : OptReplay.Span certDb 29789 29790 :=
  OptReplay.advanceRup certDb 29789 [(1255,222), (7426,216), (29575,199), (7409,192), (938,209), (943,161), (7420,214), (7381,166), (7380,164), (818,247), (5929,231), (1264,244), (1258,228), (831,512)] (by decide +kernel)
private theorem r29790 : OptReplay.Span certDb 29790 29791 :=
  OptReplay.advanceRup certDb 29790 [(834,141), (779,253), (7359,136), (7442,248), (887,233), (5556,185), (7434,236), (14062,172), (5639,512)] (by decide +kernel)
private theorem r29791 : OptReplay.Span certDb 29791 29792 :=
  OptReplay.advanceRup certDb 29791 [(5833,229), (870,205), (875,173), (1258,230), (1249,206), (1243,174), (5588,512)] (by decide +kernel)
private theorem r29792 : OptReplay.Span certDb 29792 29793 :=
  OptReplay.advanceRup certDb 29792 [(29779,369), (7488,296), (21378,384), (29708,496), (29775,473), (29780,464), (66,505), (2430,489), (27381,401), (275,433), (2950,417), (2952,409), (7470,272), (14095,264), (22419,321), (4929,305), (3682,377), (736,289), (4739,281), (4432,361), (4906,337), (29789,220), (29788,149), (7369,144), (29790,245), (1264,246), (29782,233), (7435,238), (7434,236), (759,255), (7443,248), (29791,141), (7359,136), (1040,153), (7377,158), (5579,135), (5577,183), (14012,224), (7401,176), (5528,512)] (by decide +kernel)
private theorem r29793 : OptReplay.Span certDb 29793 29794 :=
  OptReplay.advanceRup certDb 29793 [(21378,384), (29708,496), (29779,369), (29792,392), (2954,465), (23271,264), (25790,512)] (by decide +kernel)
private theorem r29794 : OptReplay.Span certDb 29794 29795 :=
  OptReplay.advanceRup certDb 29794 [(832,213), (834,141), (779,253), (7419,208), (7359,136), (7442,248), (969,193), (804,217), (5518,225), (5544,185), (887,233), (7383,160), (7410,200), (8545,512)] (by decide +kernel)
private theorem r29795 : OptReplay.Span certDb 29795 29796 :=
  OptReplay.advanceRup certDb 29795 [(29788,149), (7369,144), (29794,245), (1264,246), (29782,233), (7435,238), (815,143), (759,255), (7360,136), (7443,248), (1040,153), (7377,158), (5579,135), (5577,183), (14012,224), (7401,176), (5528,512)] (by decide +kernel)
private theorem r29796 : OptReplay.Span certDb 29796 29797 :=
  OptReplay.advanceRup certDb 29796 [(828,237), (836,213), (838,181), (840,141), (7434,232), (7419,208), (7400,176), (7359,136), (5883,225), (804,249), (6080,153), (23764,129), (7350,512)] (by decide +kernel)
private theorem r29797 : OptReplay.Span certDb 29797 29798 :=
  OptReplay.advanceRup certDb 29797 [(29796,149), (7369,144), (29478,209), (7420,214), (7419,212), (916,199), (835,181), (7409,192), (7400,176), (6093,512)] (by decide +kernel)
private theorem r29798 : OptReplay.Span certDb 29798 29799 :=
  OptReplay.advanceRup certDb 29798 [(4095,321), (489,361), (494,337), (25215,289), (431,377), (496,265), (29502,305), (4097,281), (29795,221), (1255,222), (7426,216), (29797,245), (1264,246), (818,215), (761,255), (7420,208), (7443,248), (804,512)] (by decide +kernel)
private theorem r29799 : OptReplay.Span certDb 29799 29800 :=
  OptReplay.advanceRup certDb 29799 [(22389,507), (21378,384), (29708,496), (29759,481), (29775,473), (29793,424), (162,489), (276,465), (295,433), (3094,409), (357,417), (28461,505), (358,393), (3095,401), (7470,272), (29798,369), (14095,264), (4906,337), (3664,377), (16833,512)] (by decide +kernel)
private theorem r29800 : OptReplay.Span certDb 29800 29801 :=
  OptReplay.advanceRup certDb 29800 [(66,505), (2430,489), (27381,401), (14095,512)] (by decide +kernel)
private theorem r29801 : OptReplay.Span certDb 29801 29802 :=
  OptReplay.advanceRup certDb 29801 [(7488,296), (21391,304), (23895,512)] (by decide +kernel)
private theorem r29802 : OptReplay.Span certDb 29802 29803 :=
  OptReplay.advanceRup certDb 29802 [(4098,369), (24790,265), (29800,465), (29801,424), (162,489), (3095,401), (14095,512)] (by decide +kernel)
private theorem r29803 : OptReplay.Span certDb 29803 29804 :=
  OptReplay.advanceRup certDb 29803 [(29799,256), (24790,265), (4098,369), (7522,496), (29802,385), (23591,489), (14095,400), (2143,425), (121,465), (29801,512)] (by decide +kernel)
private theorem r29804 : OptReplay.Span certDb 29804 29805 :=
  OptReplay.advanceRup certDb 29804 [(22389,507), (21391,304), (659,337), (3691,377), (4125,369), (22895,273), (7522,496), (7470,400), (2109,473), (1643,505), (16833,512)] (by decide +kernel)
private theorem r29805 : OptReplay.Span certDb 29805 29806 :=
  OptReplay.advanceRup certDb 29805 [(7488,296), (29804,464), (66,505), (2430,489), (27381,401), (7470,272), (22365,281), (22419,321), (27572,369), (7503,360), (29800,264), (545,512)] (by decide +kernel)
private theorem r29806 : OptReplay.Span certDb 29806 29807 :=
  OptReplay.advanceRup certDb 29806 [(29805,424), (162,489), (3095,401), (7470,272), (22365,281), (27572,369), (14095,264), (25378,376), (3696,512)] (by decide +kernel)
private theorem r29807 : OptReplay.Span certDb 29807 29808 :=
  OptReplay.advanceRup certDb 29807 [(21378,256), (28468,321), (4127,369), (4504,273), (7522,496), (7470,400), (14087,464), (121,512)] (by decide +kernel)
private theorem r29808 : OptReplay.Span certDb 29808 29809 :=
  OptReplay.advanceRup certDb 29808 [(22389,507), (7508,456), (29778,344), (29803,353), (29806,385), (21378,256), (29701,337), (28468,321), (7503,360), (26665,377), (29807,297), (7488,424), (162,489), (276,465), (14116,440), (14087,272), (2826,473), (67,505), (4130,369), (16833,512)] (by decide +kernel)
private theorem r29809 : OptReplay.Span certDb 29809 29810 :=
  OptReplay.advanceRup certDb 29809 [(7516,472), (29729,297), (29736,257), (7488,424), (2855,409), (2118,497), (14096,264), (7522,368), (24065,512)] (by decide +kernel)
private theorem r29810 : OptReplay.Span certDb 29810 29811 :=
  OptReplay.advanceRup certDb 29810 [(2166,401), (2080,489), (14095,512)] (by decide +kernel)
private theorem r29811 : OptReplay.Span certDb 29811 29812 :=
  OptReplay.advanceRup certDb 29811 [(574,321), (29809,344), (616,337), (4692,257), (4691,289), (3661,377), (4094,369), (7448,272), (7522,496), (4718,265), (23271,393), (29810,417), (21397,424), (2118,473), (29732,409), (7539,512)] (by decide +kernel)
private theorem r29812 : OptReplay.Span certDb 29812 29813 :=
  OptReplay.advanceRup certDb 29812 [(24055,305), (677,265), (14096,408), (2857,417), (2120,497), (21390,512)] (by decide +kernel)
private theorem r29813 : OptReplay.Span certDb 29813 29814 :=
  OptReplay.advanceRup certDb 29813 [(7516,472), (29812,297), (7488,424), (357,417), (2118,497), (2855,409), (7522,368), (21390,304), (14096,264), (4146,321), (29571,512)] (by decide +kernel)
private theorem r29814 : OptReplay.Span certDb 29814 29815 :=
  OptReplay.advanceRup certDb 29814 [(618,321), (4912,289), (4913,257), (26472,512)] (by decide +kernel)
private theorem r29815 : OptReplay.Span certDb 29815 29816 :=
  OptReplay.advanceRup certDb 29815 [(29814,297), (618,321), (4118,305), (4120,273), (431,377), (21390,496), (7470,400), (20017,512)] (by decide +kernel)
private theorem r29816 : OptReplay.Span certDb 29816 29817 :=
  OptReplay.advanceRup certDb 29816 [(7451,322), (29811,353), (29813,344), (29814,297), (7488,424), (357,417), (29815,369), (7522,496), (2163,401), (2079,489), (7470,272), (24467,512)] (by decide +kernel)
private theorem r29817 : OptReplay.Span certDb 29817 29818 :=
  OptReplay.advanceRup certDb 29817 [(4692,345), (29736,473), (7516,512)] (by decide +kernel)
private theorem r29818 : OptReplay.Span certDb 29818 29819 :=
  OptReplay.advanceRup certDb 29818 [(21378,256), (29419,321), (677,265), (5195,273), (14096,408), (7470,400), (14087,464), (2821,512)] (by decide +kernel)
private theorem r29819 : OptReplay.Span certDb 29819 29820 :=
  OptReplay.advanceRup certDb 29819 [(21378,256), (29419,321), (7516,472), (29818,297), (7488,424), (29740,465), (14087,272), (4485,361), (24653,265), (14096,408), (24058,417), (246,441), (2427,489), (14116,376), (25760,305), (24059,496), (3638,369), (2119,401), (14095,512)] (by decide +kernel)
private theorem r29820 : OptReplay.Span certDb 29820 29821 :=
  OptReplay.advanceRup certDb 29820 [(29816,385), (21378,256), (29419,321), (29817,353), (29819,344), (29814,297), (3687,377), (4915,273), (7488,424), (7470,400), (14087,464), (2436,489), (2965,441), (14116,512)] (by decide +kernel)
private theorem r29821 : OptReplay.Span certDb 29821 29822 :=
  OptReplay.advanceRup certDb 29821 [(7516,472), (2831,425), (2832,417), (2833,401), (7488,296), (7470,272), (24055,305), (677,265), (29729,353), (5174,321), (4152,369), (26493,433), (21390,496), (25217,441), (19137,512)] (by decide +kernel)
private theorem r29822 : OptReplay.Span certDb 29822 29823 :=
  OptReplay.advanceRup certDb 29822 [(7488,296), (4912,289), (4913,257), (677,265), (4119,369), (7522,496), (23271,393), (29810,417), (21397,512)] (by decide +kernel)
private theorem r29823 : OptReplay.Span certDb 29823 29824 :=
  OptReplay.advanceRup certDb 29823 [(29821,344), (29822,424), (162,489), (3095,401), (7470,272), (24467,512)] (by decide +kernel)
private theorem r29824 : OptReplay.Span certDb 29824 29825 :=
  OptReplay.advanceRup certDb 29824 [(241,409), (21378,256), (29419,321), (7488,296), (27481,481), (5195,273), (7528,504), (14087,464), (62,512)] (by decide +kernel)
private theorem r29825 : OptReplay.Span certDb 29825 29826 :=
  OptReplay.advanceRup certDb 29825 [(21378,256), (29419,321), (7516,472), (242,393), (29748,353), (29705,497), (7522,368), (29824,424), (276,465), (29739,273), (14087,512)] (by decide +kernel)
private theorem r29826 : OptReplay.Span certDb 29826 29827 :=
  OptReplay.advanceRup certDb 29826 [(29820,456), (29823,385), (21378,256), (29419,321), (29825,344), (4915,273), (4913,297), (14087,464), (7488,424), (276,512)] (by decide +kernel)
private theorem r29827 : OptReplay.Span certDb 29827 29828 :=
  OptReplay.advanceRup certDb 29827 [(571,283), (7291,30), (22389,507), (29321,291), (478,371), (22839,315), (29826,329), (7451,322), (7328,86), (29664,79), (29772,47), (7305,302), (27535,367), (5101,279), (28384,295), (5080,327), (7339,110), (27612,15), (29776,63), (29082,22), (28352,119), (1170,71), (6981,95), (29808,512)] (by decide +kernel)
private theorem r29828 : OptReplay.Span certDb 29828 29829 :=
  OptReplay.advanceRup certDb 29828 [(478,371), (29321,291), (29691,103), (7451,322), (571,283), (7291,30), (29827,342), (4216,367), (24342,303), (29200,39), (7339,110), (7305,46), (13971,118), (6485,79), (6757,55), (6763,23), (23915,63), (26645,512)] (by decide +kernel)
private theorem r29829 : OptReplay.Span certDb 29829 29830 :=
  OptReplay.advanceRup certDb 29829 [(1260,490), (1245,442), (26730,459), (156,403), (23512,466), (26479,499), (27415,427), (21392,410), (2933,451), (20086,483), (2387,395), (29768,354), (4678,275), (4358,363), (4676,299), (4638,347), (4680,259), (571,283), (478,371), (29321,291), (22839,315), (29172,378), (7451,322), (3543,331), (29769,359), (29771,262), (29691,103), (29828,286), (5084,327), (5100,303), (25388,279), (4231,367), (4944,343), (7305,46), (7339,110), (7328,86), (1056,127), (26561,7), (22803,38), (6728,71), (7273,30), (7260,23), (16543,512)] (by decide +kernel)
private theorem r29830 : OptReplay.Span certDb 29830 29831 :=
  OptReplay.advanceRup certDb 29830 [(7488,296), (3080,393), (26481,401), (19275,440), (1727,505), (19059,496), (2138,417), (2072,489), (29755,369), (7524,376), (14095,264), (3695,512)] (by decide +kernel)
private theorem r29831 : OptReplay.Span certDb 29831 29832 :=
  OptReplay.advanceRup certDb 29831 [(7488,296), (26027,473), (7516,344), (22389,507), (29830,449), (7502,320), (29411,265), (622,289), (26028,377), (4095,369), (26031,393), (21397,416), (7524,504), (7522,496), (2166,401), (27460,512)] (by decide +kernel)
private theorem r29832 : OptReplay.Span certDb 29832 29833 :=
  OptReplay.advanceRup certDb 29832 [(28468,321), (445,377), (7502,448), (7524,504), (1727,512)] (by decide +kernel)
private theorem r29833 : OptReplay.Span certDb 29833 29834 :=
  OptReplay.advanceRup certDb 29833 [(7508,456), (26027,473), (7516,344), (22389,507), (7488,296), (29832,257), (29830,449), (29831,353), (7502,320), (14124,488), (29411,265), (622,289), (26031,393), (2443,417), (21397,512)] (by decide +kernel)
private theorem r29834 : OptReplay.Span certDb 29834 29835 :=
  OptReplay.advanceRup certDb 29834 [(7508,456), (22389,507), (26027,473), (7516,344), (29833,424), (3074,449), (26029,505), (7502,320), (7524,376), (26028,512)] (by decide +kernel)
private theorem r29835 : OptReplay.Span certDb 29835 29836 :=
  OptReplay.advanceRup certDb 29835 [(21378,256), (24979,449), (242,393), (7502,320), (29705,497), (29411,265), (578,353), (27315,305), (14124,488), (21390,416), (2422,512)] (by decide +kernel)
private theorem r29836 : OptReplay.Span certDb 29836 29837 :=
  OptReplay.advanceRup certDb 29836 [(22389,507), (7508,456), (29834,385), (21378,256), (29835,473), (7516,344), (28468,321), (7502,448), (26488,273), (7470,400), (3073,425), (2139,497), (7488,296), (7522,368), (4127,512)] (by decide +kernel)
private theorem r29837 : OptReplay.Span certDb 29837 29838 :=
  OptReplay.advanceRup certDb 29837 [(29823,457), (29420,321), (7502,448), (278,465), (29517,425), (29513,433), (7558,512)] (by decide +kernel)
private theorem r29838 : OptReplay.Span certDb 29838 29839 :=
  OptReplay.advanceRup certDb 29838 [(29837,385), (21378,256), (29419,321), (26033,345), (7502,448), (7516,472), (29422,265), (24979,457), (25636,489), (14096,408), (248,393), (2839,401), (23599,505), (7470,272), (14095,368), (7524,376), (3638,512)] (by decide +kernel)
private theorem r29839 : OptReplay.Span certDb 29839 29840 :=
  OptReplay.advanceRup certDb 29839 [(1245,442), (1260,490), (156,403), (21392,410), (2387,395), (20086,483), (23512,466), (2933,451), (27415,427), (26730,459), (26479,499), (22389,507), (29768,354), (29321,291), (478,371), (571,283), (4680,259), (4638,347), (4676,299), (4358,363), (4678,275), (29829,338), (646,331), (3538,379), (4644,323), (29836,328), (29838,512)] (by decide +kernel)
private theorem r29840 : OptReplay.Span certDb 29840 29841 :=
  OptReplay.advanceRup certDb 29840 [(7328,86), (25334,7), (7267,262), (547,327), (21488,295), (28689,367), (4539,279), (7339,110), (27738,23), (6729,71), (16543,512)] (by decide +kernel)
private theorem r29841 : OptReplay.Span certDb 29841 29842 :=
  OptReplay.advanceRup certDb 29841 [(6267,23), (6243,111), (7339,366), (13950,374), (23498,318), (27609,512)] (by decide +kernel)
private theorem r29842 : OptReplay.Span certDb 29842 29843 :=
  OptReplay.advanceRup certDb 29842 [(7328,86), (25334,7), (7267,262), (29840,359), (7336,102), (29841,127), (13946,286), (5084,327), (25388,279), (4231,367), (7339,110), (27738,23), (6729,71), (16543,512)] (by decide +kernel)
private theorem r29843 : OptReplay.Span certDb 29843 29844 :=
  OptReplay.advanceRup certDb 29843 [(583,351), (21488,295), (4523,263), (23495,303), (7457,512)] (by decide +kernel)
private theorem r29844 : OptReplay.Span certDb 29844 29845 :=
  OptReplay.advanceRup certDb 29844 [(29843,359), (7459,286), (7267,6), (3808,375), (25742,111), (24538,23), (13950,512)] (by decide +kernel)
private theorem r29845 : OptReplay.Span certDb 29845 29846 :=
  OptReplay.advanceRup certDb 29845 [(29842,342), (29843,359), (7336,102), (29844,262), (4216,367), (4944,287), (7339,110), (25742,7), (1107,71), (13946,126), (23564,512)] (by decide +kernel)
private theorem r29846 : OptReplay.Span certDb 29846 29847 :=
  OptReplay.advanceRup certDb 29846 [(671,331), (650,339), (7278,14), (23638,355), (7451,322), (4403,363), (4867,347), (7463,370), (7464,282), (3494,379), (29845,512)] (by decide +kernel)
private theorem r29847 : OptReplay.Span certDb 29847 29848 :=
  OptReplay.advanceRup certDb 29847 [(547,327), (21488,295), (29666,287), (28689,367), (7319,70), (7291,30), (7339,110), (6748,512)] (by decide +kernel)
private theorem r29848 : OptReplay.Span certDb 29848 29849 :=
  OptReplay.advanceRup certDb 29848 [(25334,7), (6729,71), (6243,127), (7319,326), (13946,286), (5084,512)] (by decide +kernel)
private theorem r29849 : OptReplay.Span certDb 29849 29850 :=
  OptReplay.advanceRup certDb 29849 [(7328,86), (25334,7), (7267,262), (29847,359), (29848,111), (7339,366), (505,327), (4231,287), (27611,31), (7291,512)] (by decide +kernel)
private theorem r29850 : OptReplay.Span certDb 29850 29851 :=
  OptReplay.advanceRup certDb 29850 [(25742,7), (1080,119), (7267,262), (24268,38), (4944,287), (6253,127), (13946,512)] (by decide +kernel)
private theorem r29851 : OptReplay.Span certDb 29851 29852 :=
  OptReplay.advanceRup certDb 29851 [(723,291), (650,339), (7278,14), (29846,274), (724,283), (4419,363), (5235,323), (3607,379), (24877,346), (29849,342), (29843,359), (29850,111), (7339,366), (505,327), (4216,263), (24548,7), (7267,512)] (by decide +kernel)
private theorem r29852 : OptReplay.Span certDb 29852 29853 :=
  OptReplay.advanceRup certDb 29852 [(547,327), (29666,287), (7319,70), (7291,30), (7083,512)] (by decide +kernel)
private theorem r29853 : OptReplay.Span certDb 29853 29854 :=
  OptReplay.advanceRup certDb 29853 [(6518,119), (6909,39), (24268,512)] (by decide +kernel)
private theorem r29854 : OptReplay.Span certDb 29854 29855 :=
  OptReplay.advanceRup certDb 29854 [(6875,39), (1087,119), (13971,512)] (by decide +kernel)
private theorem r29855 : OptReplay.Span certDb 29855 29856 :=
  OptReplay.advanceRup certDb 29855 [(707,315), (20477,319), (7315,62), (13939,70), (25983,119), (1193,39), (24268,512)] (by decide +kernel)
private theorem r29856 : OptReplay.Span certDb 29856 29857 :=
  OptReplay.advanceRup certDb 29856 [(723,291), (650,339), (7328,86), (29852,359), (7336,102), (29853,31), (7291,286), (29854,23), (29855,262), (5084,327), (7319,70), (25983,119), (7082,39), (24268,512)] (by decide +kernel)
private theorem r29857 : OptReplay.Span certDb 29857 29858 :=
  OptReplay.advanceRup certDb 29857 [(7278,14), (723,291), (671,331), (29851,258), (5305,283), (5236,323), (4062,371), (4677,355), (5307,275), (7464,346), (29856,342), (29843,359), (7336,102), (29853,31), (7291,286), (4944,263), (3808,375), (24088,327), (7486,294), (7342,118), (7319,70), (20443,303), (29006,512)] (by decide +kernel)
private theorem r29858 : OptReplay.Span certDb 29858 29859 :=
  OptReplay.advanceRup certDb 29858 [(7450,290), (708,315), (5018,339), (5238,275), (25702,512)] (by decide +kernel)
private theorem r29859 : OptReplay.Span certDb 29859 29860 :=
  OptReplay.advanceRup certDb 29859 [(7328,86), (29847,359), (25334,7), (7336,102), (7267,262), (29752,287), (7291,30), (6907,47), (6708,111), (7305,302), (7339,366), (27535,512)] (by decide +kernel)
private theorem r29860 : OptReplay.Span certDb 29860 29861 :=
  OptReplay.advanceRup certDb 29860 [(7291,30), (7459,262), (29698,512)] (by decide +kernel)
private theorem r29861 : OptReplay.Span certDb 29861 29862 :=
  OptReplay.advanceRup certDb 29861 [(29858,323), (7450,290), (29321,355), (708,315), (25702,274), (724,283), (4420,363), (29859,342), (29843,359), (7336,102), (29860,286), (4944,263), (3808,375), (7267,6), (24088,327), (24548,512)] (by decide +kernel)
private theorem r29862 : OptReplay.Span certDb 29862 29863 :=
  OptReplay.advanceRup certDb 29862 [(547,327), (21488,295), (28689,367), (7319,70), (29328,262), (22137,7), (4536,303), (7305,46), (6891,103), (24346,79), (20442,512)] (by decide +kernel)
private theorem r29863 : OptReplay.Span certDb 29863 29864 :=
  OptReplay.advanceRup certDb 29863 [(7267,6), (23483,118), (20463,87), (29161,512)] (by decide +kernel)
private theorem r29864 : OptReplay.Span certDb 29864 29865 :=
  OptReplay.advanceRup certDb 29864 [(25334,7), (13946,126), (1056,47), (6264,71), (7305,302), (7319,326), (5080,512)] (by decide +kernel)
private theorem r29865 : OptReplay.Span certDb 29865 29866 :=
  OptReplay.advanceRup certDb 29865 [(29864,87), (29161,119), (17282,7), (13946,126), (6280,47), (6270,79), (27465,55), (7308,512)] (by decide +kernel)
private theorem r29866 : OptReplay.Span certDb 29866 29867 :=
  OptReplay.advanceRup certDb 29866 [(29865,286), (5084,327), (5100,303), (7319,70), (7305,46), (6891,512)] (by decide +kernel)
private theorem r29867 : OptReplay.Span certDb 29867 29868 :=
  OptReplay.advanceRup certDb 29867 [(651,275), (29321,355), (708,315), (7336,102), (29863,262), (29866,512)] (by decide +kernel)
private theorem r29868 : OptReplay.Span certDb 29868 29869 :=
  OptReplay.advanceRup certDb 29868 [(7278,14), (7450,290), (29321,355), (29858,323), (29861,338), (26905,362), (3513,379), (7452,282), (29867,358), (29843,343), (29862,512)] (by decide +kernel)
private theorem r29869 : OptReplay.Span certDb 29869 29870 :=
  OptReplay.advanceRup certDb 29869 [(21488,295), (29666,287), (29843,343), (7291,30), (7328,86), (7097,47), (29686,262), (7305,302), (4536,512)] (by decide +kernel)
private theorem r29870 : OptReplay.Span certDb 29870 29871 :=
  OptReplay.advanceRup certDb 29870 [(1048,119), (6266,39), (13971,512)] (by decide +kernel)
private theorem r29871 : OptReplay.Span certDb 29871 29872 :=
  OptReplay.advanceRup certDb 29871 [(569,355), (7336,102), (4404,291), (4053,371), (5239,283), (29107,302), (24269,47), (27535,367), (29870,127), (20049,318), (5088,287), (5072,327), (7291,30), (6909,39), (29237,512)] (by decide +kernel)
private theorem r29872 : OptReplay.Span certDb 29872 29873 :=
  OptReplay.advanceRup certDb 29872 [(569,355), (5229,315), (5239,283), (4053,371), (649,339), (690,275), (7463,362), (4404,291), (29869,359), (7336,102), (29871,87), (7328,342), (29161,119), (7342,374), (13971,38), (3808,287), (6909,31), (7291,512)] (by decide +kernel)
private theorem r29873 : OptReplay.Span certDb 29873 29874 :=
  OptReplay.advanceRup certDb 29873 [(547,327), (29843,343), (7319,70), (7328,86), (7081,47), (6540,119), (29852,282), (7305,302), (4064,371), (3777,375), (7342,512)] (by decide +kernel)
private theorem r29874 : OptReplay.Span certDb 29874 29875 :=
  OptReplay.advanceRup certDb 29874 [(571,355), (7336,102), (4064,371), (20058,379), (5309,291), (724,275), (7328,86), (27588,302), (24269,47), (29854,23), (29870,127), (27535,367), (13983,318), (5088,287), (5072,327), (20457,62), (7319,70), (28667,119), (1193,39), (13971,512)] (by decide +kernel)
private theorem r29875 : OptReplay.Span certDb 29875 29876 :=
  OptReplay.advanceRup certDb 29875 [(18390,327), (7459,262), (7319,70), (24342,303), (6891,47), (7305,512)] (by decide +kernel)
private theorem r29876 : OptReplay.Span certDb 29876 29877 :=
  OptReplay.advanceRup certDb 29876 [(7278,14), (29857,299), (29868,258), (29872,323), (29873,359), (571,355), (25043,362), (5309,291), (4064,371), (7336,102), (29874,342), (29875,286), (4944,263), (3808,375), (24088,327), (7486,294), (7342,118), (7319,70), (20443,303), (29006,512)] (by decide +kernel)
private theorem r29877 : OptReplay.Span certDb 29877 29878 :=
  OptReplay.advanceRup certDb 29877 [(7459,262), (7291,30), (29697,512)] (by decide +kernel)
private theorem r29878 : OptReplay.Span certDb 29878 29879 :=
  OptReplay.advanceRup certDb 29878 [(7328,86), (7336,102), (7504,330), (5160,275), (29877,286), (586,351), (29752,263), (7515,374), (3754,367), (7339,110), (27738,23), (6729,71), (13939,512)] (by decide +kernel)
private theorem r29879 : OptReplay.Span certDb 29879 29880 :=
  OptReplay.advanceRup certDb 29879 [(29878,354), (478,371), (29402,512)] (by decide +kernel)
private theorem r29880 : OptReplay.Span certDb 29880 29881 :=
  OptReplay.advanceRup certDb 29880 [(7459,262), (7291,30), (7097,47), (7083,71), (7305,302), (7319,326), (5080,512)] (by decide +kernel)
private theorem r29881 : OptReplay.Span certDb 29881 29882 :=
  OptReplay.advanceRup certDb 29881 [(413,379), (3978,315), (27881,127), (7315,62), (13983,46), (23796,23), (6870,71), (13939,512)] (by decide +kernel)
private theorem r29882 : OptReplay.Span certDb 29882 29883 :=
  OptReplay.advanceRup certDb 29882 [(29854,23), (13939,70), (6511,119), (1131,39), (13971,512)] (by decide +kernel)
private theorem r29883 : OptReplay.Span certDb 29883 29884 :=
  OptReplay.advanceRup certDb 29883 [(6267,127), (7230,47), (13983,512)] (by decide +kernel)
private theorem r29884 : OptReplay.Span certDb 29884 29885 :=
  OptReplay.advanceRup certDb 29884 [(24267,346), (29881,371), (29882,290), (3609,379), (708,315), (7315,62), (29883,23), (13939,70), (6891,47), (6271,127), (13983,512)] (by decide +kernel)
private theorem r29885 : OptReplay.Span certDb 29885 29886 :=
  OptReplay.advanceRup certDb 29885 [(7328,86), (20477,319), (29884,274), (486,371), (5311,291), (24877,346), (3569,379), (24269,47), (29870,127), (13983,512)] (by decide +kernel)
private theorem r29886 : OptReplay.Span certDb 29886 29887 :=
  OptReplay.advanceRup certDb 29886 [(7328,86), (29885,262), (5100,303), (5084,327), (7305,46), (7319,70), (6870,512)] (by decide +kernel)
private theorem r29887 : OptReplay.Span certDb 29887 29888 :=
  OptReplay.advanceRup certDb 29887 [(7328,86), (29879,362), (29880,286), (586,351), (7515,374), (3754,367), (29886,103), (7336,354), (22384,119), (29321,291), (478,371), (24480,379), (13971,38), (1216,47), (6308,127), (7305,302), (13983,318), (5088,512)] (by decide +kernel)
private theorem r29888 : OptReplay.Span certDb 29888 29889 :=
  OptReplay.advanceRup certDb 29888 [(29875,286), (4944,263), (3808,375), (24088,327), (7486,294), (7319,70), (20443,303), (6891,47), (7305,512)] (by decide +kernel)
private theorem r29889 : OptReplay.Span certDb 29889 29890 :=
  OptReplay.advanceRup certDb 29889 [(7291,30), (1224,23), (18449,63), (13961,512)] (by decide +kernel)
private theorem r29890 : OptReplay.Span certDb 29890 29891 :=
  OptReplay.advanceRup certDb 29890 [(7278,14), (29857,299), (29868,258), (29872,323), (29873,359), (29876,283), (29887,342), (29888,103), (7336,354), (478,371), (23648,275), (4670,315), (29889,286), (4944,263), (4939,319), (3808,375), (7315,62), (24088,327), (7342,118), (7319,70), (6560,512)] (by decide +kernel)
private theorem r29891 : OptReplay.Span certDb 29891 29892 :=
  OptReplay.advanceRup certDb 29891 [(547,327), (29666,287), (7319,70), (7291,30), (29889,102), (6893,512)] (by decide +kernel)
private theorem r29892 : OptReplay.Span certDb 29892 29893 :=
  OptReplay.advanceRup certDb 29892 [(7291,30), (29880,87), (1224,23), (29335,7), (6893,71), (7272,512)] (by decide +kernel)
private theorem r29893 : OptReplay.Span certDb 29893 29894 :=
  OptReplay.advanceRup certDb 29893 [(20477,319), (29882,87), (7315,62), (29161,119), (28828,55), (28826,79), (13971,38), (7308,46), (1216,512)] (by decide +kernel)
private theorem r29894 : OptReplay.Span certDb 29894 29895 :=
  OptReplay.advanceRup certDb 29894 [(29839,267), (7278,14), (29857,299), (29868,258), (29872,323), (29890,338), (651,275), (483,371), (5024,315), (4647,355), (5033,283), (5031,291), (29891,359), (7336,102), (29888,343), (29892,286), (29893,262), (5100,303), (5084,327), (7305,46), (7319,70), (6891,512)] (by decide +kernel)
private theorem r29895 : OptReplay.Span certDb 29895 29896 :=
  OptReplay.advanceRup certDb 29895 [(27222,115), (25623,27), (1245,442), (1260,490), (156,403), (23512,466), (26730,459), (26479,499), (23244,18), (7041,3), (26579,122), (7037,51), (21392,410), (27421,418), (25327,11), (29356,383), (6389,99), (29137,271), (27883,83), (1158,67), (29662,306), (29894,512)] (by decide +kernel)
private theorem r29896 : OptReplay.Span certDb 29896 29897 :=
  OptReplay.advanceRup certDb 29896 [(628,343), (21488,295), (28698,366), (28689,512)] (by decide +kernel)
private theorem r29897 : OptReplay.Span certDb 29897 29898 :=
  OptReplay.advanceRup certDb 29897 [(673,331), (23548,275), (28708,379), (4666,355), (5021,339), (7452,282), (19551,363), (7336,102), (7328,86), (29845,15), (28362,39), (20463,7), (7271,46), (13946,126), (1056,512)] (by decide +kernel)
private theorem r29898 : OptReplay.Span certDb 29898 29899 :=
  OptReplay.advanceRup certDb 29898 [(1158,67), (7319,70), (673,331), (733,291), (663,303), (664,287), (628,343), (25623,27), (27883,83), (7451,274), (7328,86), (488,371), (3614,379), (25076,283), (1167,79), (7481,354), (29144,374), (7291,30), (13977,54), (29429,366), (3752,512)] (by decide +kernel)
private theorem r29899 : OptReplay.Span certDb 29899 29900 :=
  OptReplay.advanceRup certDb 29899 [(6302,127), (29145,512)] (by decide +kernel)
private theorem r29900 : OptReplay.Span certDb 29900 29901 :=
  OptReplay.advanceRup certDb 29900 [(29429,55), (7339,110), (13977,78), (1108,512)] (by decide +kernel)
private theorem r29901 : OptReplay.Span certDb 29901 29902 :=
  OptReplay.advanceRup certDb 29901 [(664,287), (29137,271), (29896,359), (7459,262), (5077,327), (5094,295), (663,303), (628,343), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (733,291), (673,331), (29897,323), (7319,70), (29898,338), (4037,371), (5037,283), (5038,275), (423,379), (7481,354), (7291,30), (4349,363), (29900,366), (3752,375), (29334,7), (7342,118), (13946,126), (28619,512)] (by decide +kernel)
private theorem r29902 : OptReplay.Span certDb 29902 29903 :=
  OptReplay.advanceRup certDb 29902 [(7278,14), (25334,7), (6267,127), (29141,379), (13946,512)] (by decide +kernel)
private theorem r29903 : OptReplay.Span certDb 29903 29904 :=
  OptReplay.advanceRup certDb 29903 [(1167,79), (6869,55), (6264,127), (13977,330), (13946,378), (3588,512)] (by decide +kernel)
private theorem r29904 : OptReplay.Span certDb 29904 29905 :=
  OptReplay.advanceRup certDb 29904 [(7278,14), (7328,86), (25334,7), (29902,23), (16543,512)] (by decide +kernel)
private theorem r29905 : OptReplay.Span certDb 29905 29906 :=
  OptReplay.advanceRup certDb 29905 [(7278,14), (7328,86), (25334,7), (7336,102), (22781,370), (29903,71), (29904,274), (3498,379), (29150,512)] (by decide +kernel)
private theorem r29906 : OptReplay.Span certDb 29906 29907 :=
  OptReplay.advanceRup certDb 29906 [(7278,14), (628,343), (7328,86), (25334,7), (663,303), (664,287), (29905,354), (29086,379), (4667,275), (13946,126), (29147,374), (28334,366), (3752,512)] (by decide +kernel)
private theorem r29907 : OptReplay.Span certDb 29907 29908 :=
  OptReplay.advanceRup certDb 29907 [(7278,14), (663,303), (664,287), (628,343), (7328,86), (25334,7), (29906,283), (7291,30), (27612,274), (6310,127), (29135,379), (13946,512)] (by decide +kernel)
private theorem r29908 : OptReplay.Span certDb 29908 29909 :=
  OptReplay.advanceRup certDb 29908 [(25334,7), (29841,127), (13946,512)] (by decide +kernel)
private theorem r29909 : OptReplay.Span certDb 29909 29910 :=
  OptReplay.advanceRup certDb 29909 [(7278,14), (663,303), (664,287), (628,343), (29907,338), (4645,355), (423,379), (647,331), (4387,363), (5020,291), (25684,282), (24629,275), (606,347), (7336,102), (29908,87), (29161,119), (17282,7), (13946,126), (6281,39), (6262,95), (6270,79), (13973,318), (13977,54), (4225,367), (28592,111), (7339,512)] (by decide +kernel)
private theorem r29910 : OptReplay.Span certDb 29910 29911 :=
  OptReplay.advanceRup certDb 29910 [(663,303), (664,287), (628,343), (7451,274), (7328,86), (29140,379), (7083,31), (6729,111), (29144,374), (7291,282), (3752,367), (4424,363), (7339,512)] (by decide +kernel)
private theorem r29911 : OptReplay.Span certDb 29911 29912 :=
  OptReplay.advanceRup certDb 29911 [(28490,315), (28504,371), (647,331), (423,379), (4850,347), (4649,355), (5036,275), (29650,320), (29652,265), (7460,392), (29653,328), (574,353), (618,345), (29419,257), (7518,480), (7516,472), (21378,384), (2638,512)] (by decide +kernel)
private theorem r29912 : OptReplay.Span certDb 29912 29913 :=
  OptReplay.advanceRup certDb 29912 [(664,287), (29137,271), (29896,359), (7459,262), (5077,327), (5096,279), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (29901,267), (7278,14), (29909,323), (7319,70), (29910,338), (28490,315), (423,379), (28504,371), (29911,283), (22783,354), (7291,30), (4349,363), (6748,111), (29158,119), (7339,366), (7342,374), (3752,512)] (by decide +kernel)
private theorem r29913 : OptReplay.Span certDb 29913 29914 :=
  OptReplay.advanceRup certDb 29913 [(29655,363), (28555,267), (628,343), (652,339), (7328,86), (663,303), (569,355), (4871,347), (5231,315), (5144,331), (690,275), (7336,102), (23914,370), (23562,291), (28362,39), (25683,95), (29149,111), (13973,318), (7339,366), (4225,512)] (by decide +kernel)
private theorem r29914 : OptReplay.Span certDb 29914 29915 :=
  OptReplay.advanceRup certDb 29914 [(664,287), (29137,271), (29896,359), (7459,262), (5077,327), (628,343), (27222,115), (25623,27), (27883,83), (1158,67), (29912,258), (652,339), (29655,363), (7328,86), (28555,267), (7278,14), (29913,323), (7319,70), (7083,31), (7291,282), (573,355), (5164,331), (7504,512)] (by decide +kernel)
private theorem r29915 : OptReplay.Span certDb 29915 29916 :=
  OptReplay.advanceRup certDb 29915 [(29429,55), (7339,110), (13977,78), (1109,512)] (by decide +kernel)
private theorem r29916 : OptReplay.Span certDb 29916 29917 :=
  OptReplay.advanceRup certDb 29916 [(663,303), (7305,46), (664,287), (628,343), (25623,27), (27883,83), (23548,275), (28708,379), (19551,363), (7492,314), (4052,371), (5232,283), (5138,331), (7291,30), (7452,354), (29915,366), (3752,375), (7342,118), (28619,127), (13946,6), (1225,23), (6764,111), (13950,512)] (by decide +kernel)
private theorem r29917 : OptReplay.Span certDb 29917 29918 :=
  OptReplay.advanceRup certDb 29917 [(29536,55), (1128,79), (13977,512)] (by decide +kernel)
private theorem r29918 : OptReplay.Span certDb 29918 29919 :=
  OptReplay.advanceRup certDb 29918 [(1056,127), (29145,512)] (by decide +kernel)
private theorem r29919 : OptReplay.Span certDb 29919 29920 :=
  OptReplay.advanceRup certDb 29919 [(27222,115), (25623,27), (27883,83), (628,343), (664,287), (663,303), (674,331), (29917,103), (7336,354), (4684,291), (4365,363), (25076,275), (29137,271), (1158,67), (29900,366), (3752,375), (4225,319), (7342,118), (20444,111), (28619,127), (13950,22), (29462,6), (1225,512)] (by decide +kernel)
private theorem r29920 : OptReplay.Span certDb 29920 29921 :=
  OptReplay.advanceRup certDb 29920 [(4365,363), (28335,127), (7339,110), (29462,6), (6746,512)] (by decide +kernel)
private theorem r29921 : OptReplay.Span certDb 29921 29922 :=
  OptReplay.advanceRup certDb 29921 [(1158,67), (27222,115), (29137,271), (29916,323), (7319,70), (663,303), (7305,46), (664,287), (628,343), (25623,27), (27883,83), (25707,379), (674,331), (25076,275), (23113,371), (25080,347), (29917,103), (7336,354), (4365,363), (4684,291), (29919,31), (29920,366), (3752,375), (4225,319), (7342,118), (20444,111), (13950,22), (1195,7), (25097,512)] (by decide +kernel)
private theorem r29922 : OptReplay.Span certDb 29922 29923 :=
  OptReplay.advanceRup certDb 29922 [(7336,102), (7452,378), (6870,87), (29917,330), (7328,338), (3573,512)] (by decide +kernel)
private theorem r29923 : OptReplay.Span certDb 29923 29924 :=
  OptReplay.advanceRup certDb 29923 [(7491,330), (7451,274), (4658,512)] (by decide +kernel)
private theorem r29924 : OptReplay.Span certDb 29924 29925 :=
  OptReplay.advanceRup certDb 29924 [(6329,55), (18292,118), (28619,512)] (by decide +kernel)
private theorem r29925 : OptReplay.Span certDb 29925 29926 :=
  OptReplay.advanceRup certDb 29925 [(29924,127), (13946,6), (1225,23), (6764,111), (13950,512)] (by decide +kernel)
private theorem r29926 : OptReplay.Span certDb 29926 29927 :=
  OptReplay.advanceRup certDb 29926 [(27883,83), (7339,110), (29900,330), (6749,7), (6248,127), (3992,371), (28811,512)] (by decide +kernel)
private theorem r29927 : OptReplay.Span certDb 29927 29928 :=
  OptReplay.advanceRup certDb 29927 [(27222,115), (29137,271), (29916,323), (25623,27), (27883,83), (628,343), (664,287), (663,303), (7305,46), (1158,67), (7319,70), (29921,283), (29922,354), (29923,338), (29455,363), (7291,30), (24936,314), (29926,366), (3752,375), (4225,319), (29925,274), (488,371), (29162,126), (7342,118), (6329,55), (28841,512)] (by decide +kernel)
private theorem r29928 : OptReplay.Span certDb 29928 29929 :=
  OptReplay.advanceRup certDb 29928 [(663,303), (7305,46), (664,287), (628,343), (29137,271), (27222,115), (25623,27), (27883,83), (1158,67), (29916,323), (7319,70), (29921,283), (7291,30), (29922,354), (29455,363), (29923,338), (29927,378), (412,371), (3555,275), (17732,347), (3539,291), (3543,331), (29900,366), (3752,375), (4225,319), (7342,118), (20444,111), (13950,22), (6556,79), (29166,512)] (by decide +kernel)
private theorem r29929 : OptReplay.Span certDb 29929 29930 :=
  OptReplay.advanceRup certDb 29929 [(568,355), (3598,379), (7336,102), (6280,127), (6515,119), (13946,6), (17282,512)] (by decide +kernel)
private theorem r29930 : OptReplay.Span certDb 29930 29931 :=
  OptReplay.advanceRup certDb 29930 [(7450,290), (7278,14), (7305,46), (22389,507), (29929,323), (7319,70), (7081,87), (6891,103), (7328,338), (7336,354), (29159,371), (28373,379), (4628,347), (4641,331), (4651,275), (29644,329), (29416,512)] (by decide +kernel)
private theorem r29931 : OptReplay.Span certDb 29931 29932 :=
  OptReplay.advanceRup certDb 29931 [(663,303), (7305,46), (664,287), (628,343), (29137,271), (27222,115), (25623,27), (27883,83), (1158,67), (29928,267), (7278,14), (29930,283), (7291,30), (29335,7), (7097,87), (6336,127), (7328,338), (13946,378), (28373,512)] (by decide +kernel)
private theorem r29932 : OptReplay.Span certDb 29932 29933 :=
  OptReplay.advanceRup certDb 29932 [(7336,102), (7481,370), (6870,87), (23618,339), (7328,512)] (by decide +kernel)
private theorem r29933 : OptReplay.Span certDb 29933 29934 :=
  OptReplay.advanceRup certDb 29933 [(7339,110), (28850,55), (1108,79), (13977,512)] (by decide +kernel)
private theorem r29934 : OptReplay.Span certDb 29934 29935 :=
  OptReplay.advanceRup certDb 29934 [(663,303), (664,287), (628,343), (29137,271), (27222,115), (25623,27), (27883,83), (1158,67), (751,283), (23636,347), (24540,275), (25125,291), (7291,30), (22674,363), (7472,314), (5234,323), (3605,379), (7319,70), (29932,354), (4660,331), (29933,366), (3752,375), (4225,319), (29364,55), (20444,111), (13977,78), (13950,22), (7144,512)] (by decide +kernel)
private theorem r29935 : OptReplay.Span certDb 29935 29936 :=
  OptReplay.advanceRup certDb 29935 [(573,355), (7336,102), (6891,71), (7319,322), (649,339), (5148,331), (7491,512)] (by decide +kernel)
private theorem r29936 : OptReplay.Span certDb 29936 29937 :=
  OptReplay.advanceRup certDb 29936 [(664,287), (29137,271), (29896,359), (7459,262), (5077,327), (5094,295), (663,303), (628,343), (27222,115), (25623,27), (27883,83), (1158,67), (29914,299), (7305,46), (29931,258), (29934,267), (7278,14), (29935,283), (7291,30), (27589,55), (29335,7), (7097,87), (6907,103), (24346,79), (7328,338), (7336,354), (13977,330), (4643,512)] (by decide +kernel)
private theorem r29937 : OptReplay.Span certDb 29937 29938 :=
  OptReplay.advanceRup certDb 29937 [(650,339), (4676,355), (5306,275), (26553,378), (5304,283), (7328,86), (7336,102), (427,259), (7291,30), (20463,7), (6876,23), (6871,71), (16543,512)] (by decide +kernel)
private theorem r29938 : OptReplay.Span certDb 29938 29939 :=
  OptReplay.advanceRup certDb 29938 [(663,303), (664,287), (628,343), (571,355), (5308,291), (709,315), (5032,339), (25079,378), (4422,363), (7336,102), (19513,322), (7328,86), (29156,374), (6695,111), (3752,367), (7339,512)] (by decide +kernel)
private theorem r29939 : OptReplay.Span certDb 29939 29940 :=
  OptReplay.advanceRup certDb 29939 [(628,343), (7336,102), (7452,378), (6874,87), (6896,63), (6704,111), (27312,322), (7328,338), (4391,363), (5015,315), (7339,366), (7315,318), (4225,512)] (by decide +kernel)
private theorem r29940 : OptReplay.Span certDb 29940 29941 :=
  OptReplay.advanceRup certDb 29940 [(4678,275), (4358,363), (664,287), (663,303), (628,343), (29937,299), (7305,46), (29938,283), (7291,30), (25619,378), (4644,339), (7328,86), (29297,7), (29156,374), (7096,23), (3752,367), (16543,70), (7339,110), (6728,512)] (by decide +kernel)
private theorem r29941 : OptReplay.Span certDb 29941 29942 :=
  OptReplay.advanceRup certDb 29941 [(664,287), (663,303), (628,343), (29937,299), (7305,46), (29938,283), (7291,30), (22389,507), (29939,354), (29321,291), (478,371), (4638,347), (4358,363), (4678,275), (29940,323), (27312,379), (22751,331), (29836,328), (29838,512)] (by decide +kernel)
private theorem r29942 : OptReplay.Span certDb 29942 29943 :=
  OptReplay.advanceRup certDb 29942 [(663,303), (664,287), (628,343), (29937,299), (7305,46), (29938,283), (7291,30), (29941,258), (4680,355), (5034,339), (7336,102), (7328,86), (6874,512)] (by decide +kernel)
private theorem r29943 : OptReplay.Span certDb 29943 29944 :=
  OptReplay.advanceRup certDb 29943 [(724,275), (29846,258), (5305,512)] (by decide +kernel)
private theorem r29944 : OptReplay.Span certDb 29944 29945 :=
  OptReplay.advanceRup certDb 29944 [(7278,14), (571,355), (7336,102), (29943,299), (7305,46), (25043,362), (6891,71), (4405,323), (7319,512)] (by decide +kernel)
private theorem r29945 : OptReplay.Span certDb 29945 29946 :=
  OptReplay.advanceRup certDb 29945 [(650,339), (671,331), (7328,86), (7464,346), (7083,71), (4867,323), (7319,512)] (by decide +kernel)
private theorem r29946 : OptReplay.Span certDb 29946 29947 :=
  OptReplay.advanceRup certDb 29946 [(29137,271), (29184,107), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (85,493), (89,421), (1260,490), (29185,445), (7555,452), (1245,442), (7563,428), (183,389), (18944,437), (23577,405), (2570,397), (26730,459), (156,403), (7548,412), (23512,466), (21392,410), (26479,499), (25094,469), (27415,427), (27421,418), (2933,451), (20086,483), (2387,395), (26579,122), (25327,11), (18532,43), (6389,99), (29356,383), (29895,310), (628,343), (664,287), (663,303), (29896,359), (7459,262), (5096,279), (5077,327), (29936,306), (29942,267), (7278,14), (29944,283), (7291,30), (29945,299), (7305,46), (6907,103), (7097,87), (7336,354), (7328,338), (4348,363), (26905,512)] (by decide +kernel)
private theorem r29947 : OptReplay.Span certDb 29947 29948 :=
  OptReplay.advanceRup certDb 29947 [(28685,294), (3267,343), (28678,512)] (by decide +kernel)
private theorem r29948 : OptReplay.Span certDb 29948 29949 :=
  OptReplay.advanceRup certDb 29948 [(23650,493), (24642,453), (7568,512)] (by decide +kernel)
private theorem r29949 : OptReplay.Span certDb 29949 29950 :=
  OptReplay.advanceRup certDb 29949 [(477,363), (7312,54), (7328,86), (29449,366), (27462,23), (26669,375), (3249,263), (20045,110), (28675,512)] (by decide +kernel)
private theorem r29950 : OptReplay.Span certDb 29950 29951 :=
  OptReplay.advanceRup certDb 29950 [(3301,319), (3242,367), (7315,62), (27464,94), (7339,110), (6714,79), (6862,103), (13985,512)] (by decide +kernel)
private theorem r29951 : OptReplay.Span certDb 29951 29952 :=
  OptReplay.advanceRup certDb 29951 [(477,363), (733,291), (7312,54), (29950,343), (29449,366), (29949,286), (3248,512)] (by decide +kernel)
private theorem r29952 : OptReplay.Span certDb 29952 29953 :=
  OptReplay.advanceRup certDb 29952 [(751,259), (25076,275), (674,331), (23106,370), (5037,339), (4682,355), (5272,315), (477,363), (7451,322), (4870,347), (29951,326), (3213,375), (3318,287), (23500,343), (505,367), (3319,263), (28676,512)] (by decide +kernel)
private theorem r29953 : OptReplay.Span certDb 29953 29954 :=
  OptReplay.advanceRup certDb 29953 [(1195,23), (7195,63), (13961,512)] (by decide +kernel)
private theorem r29954 : OptReplay.Span certDb 29954 29955 :=
  OptReplay.advanceRup certDb 29954 [(7319,70), (7312,54), (29450,103), (25218,315), (29953,7), (7267,262), (3249,367), (26623,23), (13985,78), (13961,62), (24962,512)] (by decide +kernel)
private theorem r29955 : OptReplay.Span certDb 29955 29956 :=
  OptReplay.advanceRup certDb 29955 [(7267,6), (7458,278), (19080,127), (7202,47), (6561,119), (7342,374), (26669,367), (3223,319), (13983,512)] (by decide +kernel)
private theorem r29956 : OptReplay.Span certDb 29956 29957 :=
  OptReplay.advanceRup certDb 29956 [(3249,367), (7339,110), (28662,374), (6727,87), (20440,39), (3232,295), (7296,512)] (by decide +kernel)
private theorem r29957 : OptReplay.Span certDb 29957 29958 :=
  OptReplay.advanceRup certDb 29957 [(7267,6), (29955,342), (19080,127), (7202,47), (3301,319), (3242,367), (13983,512)] (by decide +kernel)
private theorem r29958 : OptReplay.Span certDb 29958 29959 :=
  OptReplay.advanceRup certDb 29958 [(674,331), (7491,338), (5023,323), (23113,371), (751,259), (25076,275), (25707,379), (7312,54), (7319,70), (29957,262), (392,287), (29954,354), (4365,363), (4684,291), (29956,512)] (by decide +kernel)
private theorem r29959 : OptReplay.Span certDb 29959 29960 :=
  OptReplay.advanceRup certDb 29959 [(7312,54), (674,331), (25076,275), (751,259), (29952,299), (23113,371), (7491,338), (5023,323), (29958,326), (3213,375), (23500,343), (3319,263), (7342,118), (7267,6), (1089,23), (6561,71), (13939,512)] (by decide +kernel)
private theorem r29960 : OptReplay.Span certDb 29960 29961 :=
  OptReplay.advanceRup certDb 29960 [(24584,87), (6744,111), (7328,342), (7339,366), (3242,512)] (by decide +kernel)
private theorem r29961 : OptReplay.Span certDb 29961 29962 :=
  OptReplay.advanceRup certDb 29961 [(25126,346), (23039,363), (29960,31), (7291,286), (3216,375), (3302,343), (7342,118), (7328,86), (1086,512)] (by decide +kernel)
private theorem r29962 : OptReplay.Span certDb 29962 29963 :=
  OptReplay.advanceRup certDb 29962 [(6744,111), (7205,7), (7339,366), (7267,262), (3249,512)] (by decide +kernel)
private theorem r29963 : OptReplay.Span certDb 29963 29964 :=
  OptReplay.advanceRup certDb 29963 [(29533,259), (4666,323), (3553,379), (23660,371), (29961,338), (4349,363), (29962,31), (7291,286), (3216,375), (392,263), (7342,118), (7267,6), (6561,512)] (by decide +kernel)
private theorem r29964 : OptReplay.Span certDb 29964 29965 :=
  OptReplay.advanceRup certDb 29964 [(7312,54), (733,291), (23660,371), (7481,354), (4666,323), (29533,259), (29963,71), (7319,326), (3213,375), (3318,287), (3319,263), (7342,118), (7291,30), (7267,6), (6572,512)] (by decide +kernel)
private theorem r29965 : OptReplay.Span certDb 29965 29966 :=
  OptReplay.advanceRup certDb 29965 [(7291,30), (1133,103), (29962,71), (26633,79), (7321,110), (28661,119), (6251,127), (6757,47), (7342,374), (26669,367), (13983,318), (3222,295), (7296,38), (13942,6), (7249,512)] (by decide +kernel)
private theorem r29966 : OptReplay.Span certDb 29966 29967 :=
  OptReplay.advanceRup certDb 29966 [(29965,286), (3216,375), (392,263), (3248,367), (7342,118), (7267,6), (20477,319), (28140,127), (6570,47), (13983,512)] (by decide +kernel)
private theorem r29967 : OptReplay.Span certDb 29967 29968 :=
  OptReplay.advanceRup certDb 29967 [(7312,54), (23548,275), (28708,379), (23566,347), (19551,363), (7472,314), (7452,354), (25126,338), (4052,371), (568,291), (29966,512)] (by decide +kernel)
private theorem r29968 : OptReplay.Span certDb 29968 29969 :=
  OptReplay.advanceRup certDb 29968 [(7319,70), (7291,30), (29187,39), (6744,111), (29364,318), (7296,294), (7339,366), (20210,512)] (by decide +kernel)
private theorem r29969 : OptReplay.Span certDb 29969 29970 :=
  OptReplay.advanceRup certDb 29969 [(29962,362), (7205,7), (7203,39), (6994,95), (27313,379), (23039,347), (7267,262), (24936,314), (4413,291), (7296,294), (13973,318), (3332,512)] (by decide +kernel)
private theorem r29970 : OptReplay.Span certDb 29970 29971 :=
  OptReplay.advanceRup certDb 29970 [(7312,54), (29967,323), (7319,70), (29969,31), (7291,286), (3216,375), (392,263), (3248,367), (20477,319), (7267,6), (19080,127), (7202,47), (6561,119), (13983,378), (7342,370), (29138,512)] (by decide +kernel)
private theorem r29971 : OptReplay.Span certDb 29971 29972 :=
  OptReplay.advanceRup certDb 29971 [(7312,54), (29970,258), (23636,347), (24540,275), (25125,291), (22674,363), (7472,314), (5234,323), (3605,379), (7319,70), (29968,286), (392,263), (3248,367), (20477,319), (7339,110), (6742,47), (28168,127), (13983,512)] (by decide +kernel)
private theorem r29972 : OptReplay.Span certDb 29972 29973 :=
  OptReplay.advanceRup certDb 29972 [(7093,87), (6572,119), (1059,127), (7245,47), (7328,338), (7342,370), (13983,378), (412,355), (23618,512)] (by decide +kernel)
private theorem r29973 : OptReplay.Span certDb 29973 29974 :=
  OptReplay.advanceRup certDb 29973 [(7312,54), (29959,283), (29964,299), (29971,326), (3213,375), (3318,287), (3316,319), (23500,343), (505,367), (3319,263), (7291,30), (29972,7), (7267,258), (23636,347), (24540,275), (22674,363), (7472,314), (7339,110), (5234,323), (6744,71), (23555,23), (13939,512)] (by decide +kernel)
private theorem r29974 : OptReplay.Span certDb 29974 29975 :=
  OptReplay.advanceRup certDb 29974 [(25129,7), (28592,103), (6761,31), (6732,87), (7273,126), (29442,355), (7328,338), (23808,79), (13985,330), (647,512)] (by decide +kernel)
private theorem r29975 : OptReplay.Span certDb 29975 29976 :=
  OptReplay.advanceRup certDb 29975 [(25129,7), (7267,262), (392,287), (29974,111), (7339,362), (532,315), (4424,275), (29438,79), (4380,347), (25250,370), (4406,291), (4387,339), (7328,86), (26652,102), (6975,95), (29436,278), (27464,318), (3334,512)] (by decide +kernel)
private theorem r29976 : OptReplay.Span certDb 29976 29977 :=
  OptReplay.advanceRup certDb 29976 [(25129,7), (7267,262), (392,287), (3249,367), (29254,343), (29974,111), (7339,362), (528,331), (532,315), (4424,275), (29438,79), (29975,323), (4360,355), (13985,102), (7319,70), (1081,119), (6864,95), (6869,87), (27465,127), (7330,512)] (by decide +kernel)
private theorem r29977 : OptReplay.Span certDb 29977 29978 :=
  OptReplay.advanceRup certDb 29977 [(7312,54), (29976,258), (652,339), (29655,363), (4888,347), (573,355), (5273,315), (5164,331), (22781,370), (23561,291), (29950,343), (28096,294), (29444,366), (7328,86), (4226,319), (7090,39), (6975,95), (13973,512)] (by decide +kernel)
private theorem r29978 : OptReplay.Span certDb 29978 29979 :=
  OptReplay.advanceRup certDb 29978 [(7312,54), (25129,7), (29977,326), (23500,343), (505,367), (3319,263), (29444,259), (7267,512)] (by decide +kernel)
private theorem r29979 : OptReplay.Span certDb 29979 29980 :=
  OptReplay.advanceRup certDb 29979 [(25129,7), (7339,110), (28592,103), (1080,119), (24347,47), (6732,87), (13942,294), (7328,338), (3232,375), (19548,371), (7342,512)] (by decide +kernel)
private theorem r29980 : OptReplay.Span certDb 29980 29981 :=
  OptReplay.advanceRup certDb 29980 [(25129,7), (3598,379), (5242,275), (5017,315), (23137,371), (29438,79), (26652,102), (1081,119), (6901,47), (27465,127), (7342,374), (13942,294), (13983,318), (3222,512)] (by decide +kernel)
private theorem r29981 : OptReplay.Span certDb 29981 29982 :=
  OptReplay.advanceRup certDb 29981 [(3995,355), (4027,331), (4035,315), (24037,275), (26623,23), (29438,79), (13961,62), (26622,102), (6886,512)] (by decide +kernel)
private theorem r29982 : OptReplay.Span certDb 29982 29983 :=
  OptReplay.advanceRup certDb 29982 [(392,287), (7475,278), (3235,375), (7342,118), (1081,103), (6559,63), (6550,79), (7315,314), (13985,330), (4383,512)] (by decide +kernel)
private theorem r29983 : OptReplay.Span certDb 29983 29984 :=
  OptReplay.advanceRup certDb 29983 [(1158,67), (27222,115), (25623,27), (23244,18), (7037,51), (7041,3), (25129,7), (7267,262), (392,287), (29980,323), (7319,70), (29981,371), (29982,318), (3332,295), (3334,279), (13942,46), (6891,103), (1200,63), (1185,79), (7201,23), (13985,330), (29000,315), (5011,275), (13961,512)] (by decide +kernel)
private theorem r29984 : OptReplay.Span certDb 29984 29985 :=
  OptReplay.advanceRup certDb 29984 [(392,287), (7475,278), (7315,62), (3235,375), (6559,119), (7342,512)] (by decide +kernel)
private theorem r29985 : OptReplay.Span certDb 29985 29986 :=
  OptReplay.advanceRup certDb 29985 [(1158,67), (27222,115), (25623,27), (27883,83), (23244,18), (7037,51), (7041,3), (29137,271), (29973,267), (7278,14), (29978,299), (7312,54), (25129,7), (7450,290), (7267,262), (392,287), (3249,367), (29254,343), (29979,362), (28684,338), (29980,323), (7319,70), (29981,371), (29983,354), (4650,275), (4673,315), (29984,318), (3332,295), (13942,46), (1200,63), (7201,23), (13961,512)] (by decide +kernel)
private theorem r29986 : OptReplay.Span certDb 29986 29987 :=
  OptReplay.advanceRup certDb 29986 [(25129,7), (7339,110), (7492,314), (28592,103), (6761,31), (6760,39), (23555,23), (6732,87), (5277,291), (5029,339), (613,347), (7273,126), (7296,294), (7272,70), (7328,342), (28168,318), (4938,512)] (by decide +kernel)
private theorem r29987 : OptReplay.Span certDb 29987 29988 :=
  OptReplay.advanceRup certDb 29987 [(26623,23), (29438,79), (13961,62), (13985,102), (6886,512)] (by decide +kernel)
private theorem r29988 : OptReplay.Span certDb 29988 29989 :=
  OptReplay.advanceRup certDb 29988 [(573,355), (7312,54), (29986,362), (4416,315), (4410,323), (3986,371), (4401,331), (7319,70), (7481,290), (4427,275), (29987,286), (3216,375), (20477,319), (7342,118), (7315,62), (6559,512)] (by decide +kernel)
private theorem r29989 : OptReplay.Span certDb 29989 29990 :=
  OptReplay.advanceRup certDb 29989 [(28175,379), (573,355), (7312,54), (7492,314), (5277,291), (5233,323), (5029,339), (712,275), (7481,370), (7504,330), (7328,86), (28649,512)] (by decide +kernel)
private theorem r29990 : OptReplay.Span certDb 29990 29991 :=
  OptReplay.advanceRup certDb 29990 [(29973,267), (7278,14), (29978,299), (7312,54), (28175,379), (29988,366), (26669,375), (27535,303), (3248,287), (3242,343), (7486,294), (4226,319), (29989,362), (4416,315), (4410,323), (3986,371), (7315,62), (7319,70), (7342,118), (6559,512)] (by decide +kernel)
private theorem r29991 : OptReplay.Span certDb 29991 29992 :=
  OptReplay.advanceRup certDb 29991 [(7339,110), (29986,378), (6732,87), (424,339), (7328,512)] (by decide +kernel)
private theorem r29992 : OptReplay.Span certDb 29992 29993 :=
  OptReplay.advanceRup certDb 29992 [(1158,67), (27222,115), (25623,27), (27883,83), (23244,18), (7037,51), (7041,3), (29137,271), (29973,267), (7278,14), (29978,299), (7312,54), (29985,258), (573,355), (29990,262), (392,287), (3249,367), (29254,343), (29991,362), (4416,315), (4410,323), (4401,331), (28684,338), (7319,70), (653,275), (29987,512)] (by decide +kernel)
private theorem r29993 : OptReplay.Span certDb 29993 29994 :=
  OptReplay.advanceRup certDb 29993 [(7278,14), (25129,7), (7267,258), (7339,110), (7492,314), (28592,103), (6760,39), (24347,47), (5277,291), (16540,512)] (by decide +kernel)
private theorem r29994 : OptReplay.Span certDb 29994 29995 :=
  OptReplay.advanceRup certDb 29994 [(23244,18), (7037,51), (7312,54), (29137,271), (1158,67), (27222,115), (25623,27), (27883,83), (7041,3), (29973,267), (7278,14), (25129,7), (29978,299), (29992,326), (3213,375), (3317,303), (3316,319), (505,367), (3319,263), (28175,379), (7267,258), (29993,362), (4416,315), (3986,371), (7315,62), (7342,118), (6563,512)] (by decide +kernel)
private theorem r29995 : OptReplay.Span certDb 29995 29996 :=
  OptReplay.advanceRup certDb 29995 [(392,287), (3249,367), (29254,343), (7291,30), (7092,87), (6761,111), (7328,338), (7339,362), (22783,354), (4349,512)] (by decide +kernel)
private theorem r29996 : OptReplay.Span certDb 29996 29997 :=
  OptReplay.advanceRup certDb 29996 [(6761,31), (6732,87), (7291,286), (7328,342), (3302,512)] (by decide +kernel)
private theorem r29997 : OptReplay.Span certDb 29997 29998 :=
  OptReplay.advanceRup certDb 29997 [(25129,7), (29995,263), (7267,258), (652,339), (29655,363), (29996,111), (7339,366), (3248,287), (3242,343), (7291,30), (7328,86), (7092,512)] (by decide +kernel)
private theorem r29998 : OptReplay.Span certDb 29998 29999 :=
  OptReplay.advanceRup certDb 29998 [(7278,14), (29997,299), (25129,7), (7450,290), (7267,262), (3319,327), (392,287), (3249,367), (29254,343), (7291,30), (29979,362), (1133,103), (7244,47), (28684,338), (18449,63), (13942,294), (24259,315), (3332,319), (7315,512)] (by decide +kernel)
private theorem r29999 : OptReplay.Span certDb 29999 30000 :=
  OptReplay.advanceRup certDb 29999 [(7278,14), (25129,7), (28592,103), (6761,31), (6760,39), (24347,47), (29996,338), (7291,286), (22087,291), (392,263), (3323,303), (16540,512)] (by decide +kernel)
private theorem r30000 : OptReplay.Span certDb 30000 30001 :=
  OptReplay.advanceRup certDb 30000 [(29403,355), (27222,115), (25623,27), (27883,83), (23244,18), (7041,3), (7037,51), (7312,54), (29997,299), (25129,7), (29137,271), (1158,67), (7291,30), (1133,103), (6571,119), (7092,87), (26679,95), (1224,23), (18449,63), (7330,126), (7272,70), (6314,79), (26652,323), (29001,314), (13985,330), (4414,291), (4390,339), (416,379), (4372,347), (29364,318), (28684,342), (3301,512)] (by decide +kernel)
private theorem r30001 : OptReplay.Span certDb 30001 30002 :=
  OptReplay.advanceRup certDb 30001 [(7278,14), (25129,7), (7491,330), (7328,86), (4399,291), (1172,47), (7090,39), (16540,512)] (by decide +kernel)
private theorem r30002 : OptReplay.Span certDb 30002 30003 :=
  OptReplay.advanceRup certDb 30002 [(29403,355), (22087,291), (29629,512)] (by decide +kernel)
private theorem r30003 : OptReplay.Span certDb 30003 30004 :=
  OptReplay.advanceRup certDb 30003 [(23244,18), (7037,51), (7312,54), (27222,115), (25623,27), (27883,83), (7291,30), (30000,326), (7092,87), (23500,343), (7328,512)] (by decide +kernel)
private theorem r30004 : OptReplay.Span certDb 30004 30005 :=
  OptReplay.advanceRup certDb 30004 [(1158,67), (27222,115), (25623,27), (27883,83), (23244,18), (7037,51), (7041,3), (29137,271), (29973,267), (7312,54), (7278,14), (29997,299), (29998,258), (29999,111), (7339,362), (30002,339), (30003,286), (3302,343), (3323,303), (30001,512)] (by decide +kernel)
private theorem r30005 : OptReplay.Span certDb 30005 30006 :=
  OptReplay.advanceRup certDb 30005 [(27222,115), (25623,27), (27883,83), (23244,18), (7041,3), (29137,271), (7037,51), (7312,54), (1158,67), (29973,267), (7278,14), (29997,299), (29998,258), (29999,111), (7339,362), (30002,339), (30004,262), (3319,327), (392,287), (29254,343), (28684,512)] (by decide +kernel)
private theorem r30006 : OptReplay.Span certDb 30006 30007 :=
  OptReplay.advanceRup certDb 30006 [(29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (7312,54), (29973,267), (7278,14), (25129,7), (29994,283), (29997,299), (30005,366), (26669,375), (27535,303), (3249,263), (3248,287), (3242,343), (7486,294), (7291,30), (4226,319), (1133,103), (6571,119), (7092,87), (7244,47), (7248,39), (18449,63), (7342,370), (7328,338), (16540,290), (7315,314), (4034,512)] (by decide +kernel)
private theorem r30007 : OptReplay.Span certDb 30007 30008 :=
  OptReplay.advanceRup certDb 30007 [(26750,95), (27738,23), (25742,7), (7267,262), (3319,327), (392,287), (13961,62), (6752,39), (7296,294), (13973,318), (3332,512)] (by decide +kernel)
private theorem r30008 : OptReplay.Span certDb 30008 30009 :=
  OptReplay.advanceRup certDb 30008 [(709,315), (724,275), (650,339), (723,291), (5304,267), (5305,259), (4418,363), (4882,347), (7278,14), (30007,111), (7339,366), (26669,375), (3249,263), (3242,343), (13950,22), (7267,6), (7328,86), (1175,512)] (by decide +kernel)
private theorem r30009 : OptReplay.Span certDb 30009 30010 :=
  OptReplay.advanceRup certDb 30009 [(1175,23), (24609,512)] (by decide +kernel)
private theorem r30010 : OptReplay.Span certDb 30010 30011 :=
  OptReplay.advanceRup certDb 30010 [(3301,319), (23500,327), (24796,375), (28164,119), (7342,512)] (by decide +kernel)
private theorem r30011 : OptReplay.Span certDb 30011 30012 :=
  OptReplay.advanceRup certDb 30011 [(6482,119), (30009,286), (7342,374), (3216,512)] (by decide +kernel)
private theorem r30012 : OptReplay.Span certDb 30012 30013 :=
  OptReplay.advanceRup certDb 30012 [(392,287), (7475,278), (7315,62), (3235,375), (6480,119), (7342,512)] (by decide +kernel)
private theorem r30013 : OptReplay.Span certDb 30013 30014 :=
  OptReplay.advanceRup certDb 30013 [(30008,299), (709,315), (724,275), (5308,291), (4063,371), (5032,339), (25079,378), (4422,363), (7451,322), (7339,110), (30010,343), (7328,86), (30011,7), (7267,262), (3319,327), (392,287), (30012,318), (3332,295), (3334,279), (7296,38), (26618,71), (13942,46), (7095,23), (16543,512)] (by decide +kernel)
private theorem r30014 : OptReplay.Span certDb 30014 30015 :=
  OptReplay.advanceRup certDb 30014 [(29328,326), (7267,6), (23500,343), (22137,71), (24538,23), (28460,512)] (by decide +kernel)
private theorem r30015 : OptReplay.Span certDb 30015 30016 :=
  OptReplay.advanceRup certDb 30015 [(1080,119), (6747,39), (1107,103), (7299,512)] (by decide +kernel)
private theorem r30016 : OptReplay.Span certDb 30016 30017 :=
  OptReplay.advanceRup certDb 30016 [(392,287), (7475,278), (7315,62), (3235,375), (6560,119), (7342,512)] (by decide +kernel)
private theorem r30017 : OptReplay.Span certDb 30017 30018 :=
  OptReplay.advanceRup certDb 30017 [(30008,299), (709,315), (724,275), (30013,267), (7278,14), (25043,362), (29858,323), (7450,290), (3982,371), (7451,338), (30014,262), (3319,327), (7319,70), (22137,7), (30016,318), (3332,295), (13942,46), (6891,103), (24346,79), (20442,512)] (by decide +kernel)
private theorem r30018 : OptReplay.Span certDb 30018 30019 :=
  OptReplay.advanceRup certDb 30018 [(7278,14), (7319,70), (22137,7), (28667,119), (7082,39), (7081,47), (7342,374), (16540,302), (3215,512)] (by decide +kernel)
private theorem r30019 : OptReplay.Span certDb 30019 30020 :=
  OptReplay.advanceRup certDb 30019 [(3301,319), (24796,375), (7315,62), (7342,118), (6560,512)] (by decide +kernel)
private theorem r30020 : OptReplay.Span certDb 30020 30021 :=
  OptReplay.advanceRup certDb 30020 [(7278,14), (7319,70), (30019,343), (7328,86), (7458,278), (6540,119), (30018,286), (3233,375), (7342,512)] (by decide +kernel)
private theorem r30021 : OptReplay.Span certDb 30021 30022 :=
  OptReplay.advanceRup certDb 30021 [(29137,271), (7278,14), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (30020,326), (3213,375), (3317,303), (3316,319), (23500,343), (7342,118), (7315,62), (7328,86), (22384,102), (28742,512)] (by decide +kernel)
private theorem r30022 : OptReplay.Span certDb 30022 30023 :=
  OptReplay.advanceRup certDb 30022 [(1158,67), (27222,115), (25623,27), (27883,83), (23244,18), (7037,51), (7041,3), (29137,271), (30006,306), (30008,299), (709,315), (672,331), (571,355), (724,275), (30017,258), (751,267), (5309,291), (5239,323), (5033,339), (4064,371), (7278,14), (25043,362), (30021,262), (3319,327), (392,287), (29254,343), (7319,70), (7328,86), (30016,318), (29987,55), (6540,119), (1167,79), (3332,295), (28553,512)] (by decide +kernel)
private theorem r30023 : OptReplay.Span certDb 30023 30024 :=
  OptReplay.advanceRup certDb 30023 [(4063,371), (25079,378), (28164,119), (7342,512)] (by decide +kernel)
private theorem r30024 : OptReplay.Span certDb 30024 30025 :=
  OptReplay.advanceRup certDb 30024 [(30006,306), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (709,315), (30008,299), (30022,366), (505,327), (26669,375), (7486,294), (4226,319), (7315,62), (30023,267), (7278,14), (25043,362), (3982,371), (4405,323), (7342,118), (7319,70), (6560,512)] (by decide +kernel)
private theorem r30025 : OptReplay.Span certDb 30025 30026 :=
  OptReplay.advanceRup certDb 30025 [(20463,103), (6726,79), (13985,512)] (by decide +kernel)
private theorem r30026 : OptReplay.Span certDb 30026 30027 :=
  OptReplay.advanceRup certDb 30026 [(3302,287), (24796,375), (28673,512)] (by decide +kernel)
private theorem r30027 : OptReplay.Span certDb 30027 30028 :=
  OptReplay.advanceRup certDb 30027 [(7339,110), (7267,6), (30026,343), (7328,86), (6482,119), (30025,326), (7342,374), (3213,512)] (by decide +kernel)
private theorem r30028 : OptReplay.Span certDb 30028 30029 :=
  OptReplay.advanceRup certDb 30028 [(650,339), (707,315), (671,331), (4676,355), (5306,275), (23660,371), (28555,259), (30027,262), (3319,327), (392,287), (29254,343), (7291,30), (7328,86), (29669,103), (29664,79), (13985,512)] (by decide +kernel)
private theorem r30029 : OptReplay.Span certDb 30029 30030 :=
  OptReplay.advanceRup certDb 30029 [(478,355), (4046,331), (30025,512)] (by decide +kernel)
private theorem r30030 : OptReplay.Span certDb 30030 30031 :=
  OptReplay.advanceRup certDb 30030 [(7328,86), (7458,278), (1171,71), (1175,23), (6731,63), (6482,119), (7319,322), (25619,378), (30029,371), (7342,374), (3216,287), (3223,319), (29082,355), (7315,314), (30025,330), (4876,347), (25995,512)] (by decide +kernel)
private theorem r30031 : OptReplay.Span certDb 30031 30032 :=
  OptReplay.advanceRup certDb 30031 [(30030,342), (3302,287), (3301,319), (24796,375), (7291,30), (6496,119), (6755,63), (7342,370), (7315,314), (4056,512)] (by decide +kernel)
private theorem r30032 : OptReplay.Span certDb 30032 30033 :=
  OptReplay.advanceRup certDb 30032 [(7291,30), (29669,103), (29664,79), (13985,512)] (by decide +kernel)
private theorem r30033 : OptReplay.Span certDb 30033 30034 :=
  OptReplay.advanceRup certDb 30033 [(7504,322), (7339,110), (7328,86), (30032,286), (3216,375), (20477,319), (28728,512)] (by decide +kernel)
private theorem r30034 : OptReplay.Span certDb 30034 30035 :=
  OptReplay.advanceRup certDb 30034 [(7339,110), (30031,7), (7267,258), (24540,275), (4680,355), (5271,315), (5161,331), (30033,342), (3302,287), (3301,319), (7291,30), (30032,87), (7315,62), (25996,78), (20453,512)] (by decide +kernel)
private theorem r30035 : OptReplay.Span certDb 30035 30036 :=
  OptReplay.advanceRup certDb 30035 [(7339,110), (30034,326), (3213,375), (3318,287), (3316,319), (23500,343), (7291,30), (28729,323), (27312,379), (22751,331), (7492,314), (7504,354), (22839,512)] (by decide +kernel)
private theorem r30036 : OptReplay.Span certDb 30036 30037 :=
  OptReplay.advanceRup certDb 30036 [(651,275), (7291,30), (28660,374), (6749,71), (6755,63), (3223,319), (7319,322), (7315,314), (5015,512)] (by decide +kernel)
private theorem r30037 : OptReplay.Span certDb 30037 30038 :=
  OptReplay.advanceRup certDb 30037 [(483,371), (3216,375), (20477,319), (7342,118), (1045,127), (6495,39), (6494,47), (13973,94), (13983,378), (6475,63), (3577,315), (7315,512)] (by decide +kernel)
private theorem r30038 : OptReplay.Span certDb 30038 30039 :=
  OptReplay.advanceRup certDb 30038 [(651,275), (30037,287), (28660,374), (30036,279), (24796,343), (7458,512)] (by decide +kernel)
private theorem r30039 : OptReplay.Span certDb 30039 30040 :=
  OptReplay.advanceRup certDb 30039 [(30028,299), (7339,110), (30035,338), (5034,259), (483,371), (4848,347), (5030,291), (7267,6), (30038,326), (3213,375), (3318,287), (7342,118), (7291,30), (6496,512)] (by decide +kernel)
private theorem r30040 : OptReplay.Span certDb 30040 30041 :=
  OptReplay.advanceRup certDb 30040 [(7315,62), (30012,370), (6724,79), (6754,15), (23547,103), (478,355), (4046,331), (13985,512)] (by decide +kernel)
private theorem r30041 : OptReplay.Span certDb 30041 30042 :=
  OptReplay.advanceRup certDb 30041 [(3319,327), (23903,319), (30040,314), (22839,355), (4056,371), (5151,331), (7342,118), (6536,79), (6505,103), (13985,512)] (by decide +kernel)
private theorem r30042 : OptReplay.Span certDb 30042 30043 :=
  OptReplay.advanceRup certDb 30042 [(27312,322), (7328,86), (13942,46), (6874,103), (1109,79), (6763,23), (6728,71), (29772,355), (13985,330), (16543,274), (5159,512)] (by decide +kernel)
private theorem r30043 : OptReplay.Span certDb 30043 30044 :=
  OptReplay.advanceRup certDb 30043 [(7328,86), (7339,110), (7492,378), (27312,322), (30042,6), (30029,371), (1135,103), (6496,119), (1225,23), (6755,63), (7093,55), (26645,355), (13961,274), (16597,290), (5310,512)] (by decide +kernel)
private theorem r30044 : OptReplay.Span certDb 30044 30045 :=
  OptReplay.advanceRup certDb 30044 [(7328,86), (7291,30), (7339,110), (30043,314), (22839,355), (5151,331), (7452,378), (30025,7), (30042,512)] (by decide +kernel)
private theorem r30045 : OptReplay.Span certDb 30045 30046 :=
  OptReplay.advanceRup certDb 30045 [(30039,262), (392,287), (7291,30), (29254,343), (3319,327), (30028,299), (7339,110), (7328,86), (30041,374), (3232,295), (3235,279), (30044,258), (24540,275), (4680,355), (5271,315), (5161,331), (30032,512)] (by decide +kernel)
private theorem r30046 : OptReplay.Span certDb 30046 30047 :=
  OptReplay.advanceRup certDb 30046 [(483,371), (29254,343), (392,287), (3319,327), (23903,319), (7342,118), (6477,95), (13973,38), (6566,63), (6487,71), (28927,323), (7319,512)] (by decide +kernel)
private theorem r30047 : OptReplay.Span certDb 30047 30048 :=
  OptReplay.advanceRup certDb 30047 [(646,331), (651,275), (7492,378), (3538,355), (29669,103), (13985,512)] (by decide +kernel)
private theorem r30048 : OptReplay.Span certDb 30048 30049 :=
  OptReplay.advanceRup certDb 30048 [(7339,110), (30028,299), (30039,262), (3319,327), (392,287), (7291,30), (30045,338), (5034,259), (4848,347), (5030,291), (30046,374), (3232,295), (7296,38), (20119,79), (30047,314), (3577,379), (5015,323), (29186,7), (7319,70), (13942,46), (6745,512)] (by decide +kernel)
private theorem r30049 : OptReplay.Span certDb 30049 30050 :=
  OptReplay.advanceRup certDb 30049 [(7291,30), (4391,339), (4421,291), (4358,355), (7267,6), (23039,347), (7452,378), (30031,111), (1225,23), (26659,62), (25632,87), (26036,95), (7233,39), (7328,342), (13973,318), (3301,512)] (by decide +kernel)
private theorem r30050 : OptReplay.Span certDb 30050 30051 :=
  OptReplay.advanceRup certDb 30050 [(1108,79), (1107,103), (13985,512)] (by decide +kernel)
private theorem r30051 : OptReplay.Span certDb 30051 30052 :=
  OptReplay.advanceRup certDb 30051 [(7037,51), (25632,7), (7077,63), (29664,79), (1170,23), (6871,103), (29001,512)] (by decide +kernel)
private theorem r30052 : OptReplay.Span certDb 30052 30053 :=
  OptReplay.advanceRup certDb 30052 [(535,275), (4391,339), (477,371), (4412,315), (4358,355), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (7291,30), (30049,258), (5161,331), (28657,346), (4411,323), (3530,379), (7319,70), (30050,111), (30051,87), (7328,342), (583,351), (3301,319), (7475,278), (7487,294), (7315,62), (29239,103), (28385,78), (7199,7), (20453,512)] (by decide +kernel)
private theorem r30053 : OptReplay.Span certDb 30053 30054 :=
  OptReplay.advanceRup certDb 30053 [(535,275), (4391,339), (477,371), (4412,315), (26894,299), (29137,271), (23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (30052,286), (3216,375), (3302,343), (20477,319), (7342,118), (7328,86), (7315,62), (1048,127), (1087,23), (6480,111), (6541,47), (6542,39), (13983,378), (3530,259), (7267,6), (28156,94), (6972,512)] (by decide +kernel)
private theorem r30054 : OptReplay.Span certDb 30054 30055 :=
  OptReplay.advanceRup certDb 30054 [(3213,375), (3318,287), (3316,319), (23500,343), (7342,118), (7291,30), (7315,62), (7328,86), (6543,512)] (by decide +kernel)
private theorem r30055 : OptReplay.Span certDb 30055 30056 :=
  OptReplay.advanceRup certDb 30055 [(7451,322), (26652,102), (6874,47), (20463,7), (6505,119), (13942,294), (7342,374), (3232,512)] (by decide +kernel)
private theorem r30056 : OptReplay.Span certDb 30056 30057 :=
  OptReplay.advanceRup certDb 30056 [(30024,283), (30006,306), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (30048,362), (4358,355), (26894,299), (4412,315), (477,371), (4391,339), (535,275), (30054,327), (30053,262), (392,287), (29254,343), (7291,30), (7328,86), (29664,79), (30055,258), (5161,331), (4411,323), (13985,102), (7319,70), (6871,512)] (by decide +kernel)
private theorem r30057 : OptReplay.Span certDb 30057 30058 :=
  OptReplay.advanceRup certDb 30057 [(1171,71), (25632,110), (7319,322), (28729,512)] (by decide +kernel)
private theorem r30058 : OptReplay.Span certDb 30058 30059 :=
  OptReplay.advanceRup certDb 30058 [(30057,7), (7267,258), (4065,371), (5271,315), (7342,118), (7315,62), (6543,512)] (by decide +kernel)
private theorem r30059 : OptReplay.Span certDb 30059 30060 :=
  OptReplay.advanceRup certDb 30059 [(30024,283), (30006,306), (29137,271), (23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (30056,366), (505,327), (26669,375), (3249,263), (3248,287), (3242,343), (7486,294), (7291,30), (4226,319), (30058,87), (7328,338), (651,275), (5034,259), (483,371), (7267,6), (7342,118), (1225,23), (6496,111), (13950,362), (4391,512)] (by decide +kernel)
private theorem r30060 : OptReplay.Span certDb 30060 30061 :=
  OptReplay.advanceRup certDb 30060 [(7339,110), (25742,7), (29996,55), (7267,258), (30015,71), (7319,322), (5229,315), (5236,299), (690,275), (25399,379), (7492,512)] (by decide +kernel)
private theorem r30061 : OptReplay.Span certDb 30061 30062 :=
  OptReplay.advanceRup certDb 30061 [(7278,14), (7267,6), (24548,275), (28152,379), (29335,31), (25334,87), (25433,290), (29329,512)] (by decide +kernel)
private theorem r30062 : OptReplay.Span certDb 30062 30063 :=
  OptReplay.advanceRup certDb 30062 [(7458,278), (7328,86), (7083,71), (6547,119), (7097,47), (6310,127), (7319,322), (20049,318), (4053,371), (3223,375), (7342,512)] (by decide +kernel)
private theorem r30063 : OptReplay.Span certDb 30063 30064 :=
  OptReplay.advanceRup certDb 30063 [(7083,71), (7097,47), (6310,127), (7319,322), (20049,512)] (by decide +kernel)
private theorem r30064 : OptReplay.Span certDb 30064 30065 :=
  OptReplay.advanceRup certDb 30064 [(7291,30), (1224,23), (29335,7), (30062,342), (583,351), (3301,319), (24796,375), (7475,278), (7487,294), (30063,87), (7272,70), (7198,63), (6893,103), (7315,314), (3978,371), (22839,355), (4394,331), (7342,118), (28385,78), (6553,512)] (by decide +kernel)
private theorem r30065 : OptReplay.Span certDb 30065 30066 :=
  OptReplay.advanceRup certDb 30065 [(5236,299), (4053,371), (690,275), (25399,379), (7342,118), (1048,127), (6545,47), (13983,512)] (by decide +kernel)
private theorem r30066 : OptReplay.Span certDb 30066 30067 :=
  OptReplay.advanceRup certDb 30066 [(7278,14), (30060,362), (30064,286), (3216,375), (3302,343), (3323,303), (20477,319), (7328,86), (25334,7), (30065,323), (7319,70), (6540,119), (7081,47), (7082,39), (7342,370), (4062,299), (27422,291), (16540,512)] (by decide +kernel)
private theorem r30067 : OptReplay.Span certDb 30067 30068 :=
  OptReplay.advanceRup certDb 30067 [(7291,30), (29889,102), (29325,512)] (by decide +kernel)
private theorem r30068 : OptReplay.Span certDb 30068 30069 :=
  OptReplay.advanceRup certDb 30068 [(7278,14), (30061,258), (30066,338), (651,275), (483,371), (25684,323), (5024,315), (7319,70), (30067,286), (3216,375), (20477,319), (7342,118), (7315,62), (6560,512)] (by decide +kernel)
private theorem r30069 : OptReplay.Span certDb 30069 30070 :=
  OptReplay.advanceRup certDb 30069 [(7278,14), (392,287), (7291,30), (29945,299), (7328,86), (7083,71), (6547,119), (7319,322), (24878,355), (29858,258), (5141,331), (5229,315), (4053,371), (690,275), (30032,362), (29889,102), (7342,374), (25399,379), (20473,291), (29210,39), (3232,295), (7296,512)] (by decide +kernel)
private theorem r30070 : OptReplay.Span certDb 30070 30071 :=
  OptReplay.advanceRup certDb 30070 [(7278,14), (30068,262), (392,287), (29254,343), (30069,338), (651,275), (483,371), (26905,362), (25684,323), (4389,315), (30067,512)] (by decide +kernel)
private theorem r30071 : OptReplay.Span certDb 30071 30072 :=
  OptReplay.advanceRup certDb 30071 [(29335,7), (7267,258), (1224,23), (7083,71), (6547,119), (30065,323), (7342,370), (13939,274), (486,512)] (by decide +kernel)
private theorem r30072 : OptReplay.Span certDb 30072 30073 :=
  OptReplay.advanceRup certDb 30072 [(7278,14), (30070,326), (3213,375), (3318,287), (3316,319), (23500,343), (3319,263), (7291,30), (29335,7), (7267,258), (30071,87), (7328,338), (651,275), (483,371), (25684,323), (5024,315), (30067,512)] (by decide +kernel)
private theorem r30073 : OptReplay.Span certDb 30073 30074 :=
  OptReplay.advanceRup certDb 30073 [(7083,71), (6547,119), (7319,322), (7342,370), (4053,512)] (by decide +kernel)
private theorem r30074 : OptReplay.Span certDb 30074 30075 :=
  OptReplay.advanceRup certDb 30074 [(7038,35), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (29947,359), (30006,306), (30024,283), (30059,267), (7278,14), (30072,366), (505,327), (26669,375), (3249,263), (3248,287), (3242,343), (30061,258), (7291,30), (30073,87), (7328,338), (483,371), (26803,346), (29229,119), (7342,512)] (by decide +kernel)
private theorem r30075 : OptReplay.Span certDb 30075 30076 :=
  OptReplay.advanceRup certDb 30075 [(7312,54), (25076,275), (25707,379), (751,259), (7345,126), (28704,362), (4365,355), (477,371), (4409,323), (29449,299), (7451,338), (28683,512)] (by decide +kernel)
private theorem r30076 : OptReplay.Span certDb 30076 30077 :=
  OptReplay.advanceRup certDb 30076 [(7092,15), (1086,119), (27462,23), (28692,111), (7281,512)] (by decide +kernel)
private theorem r30077 : OptReplay.Span certDb 30077 30078 :=
  OptReplay.advanceRup certDb 30077 [(477,363), (28697,512)] (by decide +kernel)
private theorem r30078 : OptReplay.Span certDb 30078 30079 :=
  OptReplay.advanceRup certDb 30078 [(7291,30), (6744,71), (26650,512)] (by decide +kernel)
private theorem r30079 : OptReplay.Span certDb 30079 30080 :=
  OptReplay.advanceRup certDb 30079 [(7312,54), (21488,295), (29666,287), (29843,343), (28689,367), (30075,283), (7291,30), (30076,87), (7328,338), (30077,371), (30078,111), (7339,362), (27313,379), (28679,299), (7345,126), (28683,512)] (by decide +kernel)
private theorem r30080 : OptReplay.Span certDb 30080 30081 :=
  OptReplay.advanceRup certDb 30080 [(25707,379), (25076,275), (674,331), (7491,298), (29172,355), (29449,512)] (by decide +kernel)
private theorem r30081 : OptReplay.Span certDb 30081 30082 :=
  OptReplay.advanceRup certDb 30081 [(7345,126), (7339,110), (7492,314), (1045,119), (6236,95), (26621,512)] (by decide +kernel)
private theorem r30082 : OptReplay.Span certDb 30082 30083 :=
  OptReplay.advanceRup certDb 30082 [(25707,379), (7345,126), (25076,275), (674,331), (7312,54), (27883,83), (1158,67), (30080,338), (5037,299), (4039,371), (5023,323), (7319,70), (30081,362), (4365,355), (4415,315), (7481,290), (29450,103), (26623,23), (26609,119), (13961,62), (28906,512)] (by decide +kernel)
private theorem r30083 : OptReplay.Span certDb 30083 30084 :=
  OptReplay.advanceRup certDb 30083 [(751,259), (25076,275), (674,331), (7491,298), (7451,322), (733,291), (4409,363), (7296,38), (7339,110), (6250,512)] (by decide +kernel)
private theorem r30084 : OptReplay.Span certDb 30084 30085 :=
  OptReplay.advanceRup certDb 30084 [(1158,67), (27883,83), (7038,35), (6415,123), (30079,359), (7459,262), (7312,54), (25076,275), (25707,379), (751,259), (7345,126), (30082,342), (4942,295), (30083,338), (5037,299), (5023,323), (29164,23), (7319,70), (19080,7), (13942,46), (1200,63), (1212,39), (23493,111), (13961,314), (7296,290), (7339,362), (4413,512)] (by decide +kernel)
private theorem r30085 : OptReplay.Span certDb 30085 30086 :=
  OptReplay.advanceRup certDb 30085 [(7291,30), (7312,54), (30078,111), (7339,362), (27313,379), (477,371), (535,275), (7345,126), (7472,314), (1055,95), (6224,119), (23549,354), (4344,347), (13990,512)] (by decide +kernel)
private theorem r30086 : OptReplay.Span certDb 30086 30087 :=
  OptReplay.advanceRup certDb 30086 [(6744,71), (6251,127), (7319,322), (7345,378), (28708,512)] (by decide +kernel)
private theorem r30087 : OptReplay.Span certDb 30087 30088 :=
  OptReplay.advanceRup certDb 30087 [(27313,379), (19551,323), (535,275), (477,371), (7512,346), (7451,258), (23636,512)] (by decide +kernel)
private theorem r30088 : OptReplay.Span certDb 30088 30089 :=
  OptReplay.advanceRup certDb 30088 [(1158,67), (27883,83), (7038,35), (6415,123), (30079,359), (7312,54), (7459,262), (30084,283), (7291,30), (30085,342), (4942,295), (30086,111), (7339,362), (27313,379), (535,275), (7345,126), (7472,314), (1059,7), (6329,47), (4417,259), (532,299), (13942,512)] (by decide +kernel)
private theorem r30089 : OptReplay.Span certDb 30089 30090 :=
  OptReplay.advanceRup certDb 30089 [(25707,379), (7345,126), (751,259), (674,331), (586,351), (30080,338), (7515,374), (5037,299), (4039,371), (5023,323), (3829,295), (25080,347), (29175,39), (7319,70), (7296,290), (19080,7), (4684,355), (13942,46), (26609,119), (6993,95), (13990,512)] (by decide +kernel)
private theorem r30090 : OptReplay.Span certDb 30090 30091 :=
  OptReplay.advanceRup certDb 30090 [(586,351), (7312,54), (25707,379), (30089,342), (4944,263), (4939,319), (3808,375), (28170,512)] (by decide +kernel)
private theorem r30091 : OptReplay.Span certDb 30091 30092 :=
  OptReplay.advanceRup certDb 30091 [(7328,86), (30087,363), (7339,110), (6241,127), (6727,71), (7345,378), (7319,322), (28708,512)] (by decide +kernel)
private theorem r30092 : OptReplay.Span certDb 30092 30093 :=
  OptReplay.advanceRup certDb 30092 [(6250,39), (1051,47), (7296,290), (25125,259), (733,299), (5022,323), (13942,6), (7319,70), (19080,512)] (by decide +kernel)
private theorem r30093 : OptReplay.Span certDb 30093 30094 :=
  OptReplay.advanceRup certDb 30093 [(30092,127), (7345,378), (28708,323), (3582,291), (7319,70), (7296,38), (6743,512)] (by decide +kernel)
private theorem r30094 : OptReplay.Span certDb 30094 30095 :=
  OptReplay.advanceRup certDb 30094 [(586,351), (7515,374), (3829,295), (30091,338), (30093,111), (7339,362), (27313,379), (477,371), (535,275), (4371,347), (7345,126), (29175,39), (7472,314), (7296,290), (4413,512)] (by decide +kernel)
private theorem r30095 : OptReplay.Span certDb 30095 30096 :=
  OptReplay.advanceRup certDb 30095 [(23244,18), (7037,51), (7312,54), (30074,383), (6415,123), (7038,35), (29137,271), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (30088,286), (586,351), (30090,283), (30094,342), (4939,319), (4943,279), (7487,294), (27371,512)] (by decide +kernel)
private theorem r30096 : OptReplay.Span certDb 30096 30097 :=
  OptReplay.advanceRup certDb 30096 [(25076,275), (674,331), (7312,54), (7328,86), (7491,298), (26613,70), (5272,315), (27491,512)] (by decide +kernel)
private theorem r30097 : OptReplay.Span certDb 30097 30098 :=
  OptReplay.advanceRup certDb 30097 [(7312,54), (25707,379), (751,259), (7345,126), (30096,338), (5037,299), (4039,371), (5023,323), (25080,347), (7319,70), (19080,7), (13942,46), (6223,119), (6993,95), (13990,512)] (by decide +kernel)
private theorem r30098 : OptReplay.Span certDb 30098 30099 :=
  OptReplay.advanceRup certDb 30098 [(1086,119), (27462,23), (7092,15), (7281,512)] (by decide +kernel)
private theorem r30099 : OptReplay.Span certDb 30099 30100 :=
  OptReplay.advanceRup certDb 30099 [(1059,7), (6329,47), (6331,39), (7296,290), (25125,259), (733,299), (13942,512)] (by decide +kernel)
private theorem r30100 : OptReplay.Span certDb 30100 30101 :=
  OptReplay.advanceRup certDb 30100 [(16956,351), (7312,54), (7515,374), (3754,287), (3753,295), (30097,283), (7291,30), (30086,111), (30098,87), (7328,338), (30099,127), (7345,378), (28708,323), (3582,291), (7319,70), (7296,38), (7203,512)] (by decide +kernel)
private theorem r30101 : OptReplay.Span certDb 30101 30102 :=
  OptReplay.advanceRup certDb 30101 [(30074,383), (6415,123), (7038,35), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (30095,366), (27535,303), (16956,351), (30100,342), (4216,263), (4214,319), (3747,375), (28171,512)] (by decide +kernel)
private theorem r30102 : OptReplay.Span certDb 30102 30103 :=
  OptReplay.advanceRup certDb 30102 [(7339,110), (7492,314), (6250,39), (5276,291), (7296,512)] (by decide +kernel)
private theorem r30103 : OptReplay.Span certDb 30103 30104 :=
  OptReplay.advanceRup certDb 30103 [(6252,23), (1050,63), (13961,512)] (by decide +kernel)
private theorem r30104 : OptReplay.Span certDb 30104 30105 :=
  OptReplay.advanceRup certDb 30104 [(1089,119), (6290,95), (13990,512)] (by decide +kernel)
private theorem r30105 : OptReplay.Span certDb 30105 30106 :=
  OptReplay.advanceRup certDb 30105 [(7312,54), (25076,275), (25707,379), (751,259), (7345,126), (30083,338), (5037,299), (4039,371), (25080,347), (30102,362), (4415,315), (30104,23), (13961,62), (6323,7), (1200,47), (13942,512)] (by decide +kernel)
private theorem r30106 : OptReplay.Span certDb 30106 30107 :=
  OptReplay.advanceRup certDb 30106 [(7312,54), (7459,262), (681,295), (30105,283), (7291,30), (30099,127), (7345,378), (29138,371), (27313,363), (7339,110), (6744,71), (6761,15), (6492,119), (6757,47), (28103,7), (23555,23), (7271,38), (7272,86), (6973,95), (13990,346), (614,291), (3535,355), (7481,512)] (by decide +kernel)
private theorem r30107 : OptReplay.Span certDb 30107 30108 :=
  OptReplay.advanceRup certDb 30107 [(25076,275), (25707,379), (751,259), (7345,126), (7267,6), (27841,22), (6332,39), (24108,512)] (by decide +kernel)
private theorem r30108 : OptReplay.Span certDb 30108 30109 :=
  OptReplay.advanceRup certDb 30108 [(7328,86), (30087,363), (6241,111), (7339,512)] (by decide +kernel)
private theorem r30109 : OptReplay.Span certDb 30109 30110 :=
  OptReplay.advanceRup certDb 30109 [(7312,54), (30107,283), (6252,23), (1050,63), (27840,275), (16588,512)] (by decide +kernel)
private theorem r30110 : OptReplay.Span certDb 30110 30111 :=
  OptReplay.advanceRup certDb 30110 [(7312,54), (30107,283), (586,351), (7515,374), (30099,31), (30108,338), (30109,111), (7339,362), (477,371), (535,275), (4371,347), (29175,39), (7472,314), (7296,290), (4413,512)] (by decide +kernel)
private theorem r30111 : OptReplay.Span certDb 30111 30112 :=
  OptReplay.advanceRup certDb 30111 [(24938,94), (1151,512)] (by decide +kernel)
private theorem r30112 : OptReplay.Span certDb 30112 30113 :=
  OptReplay.advanceRup certDb 30112 [(29389,70), (30111,512)] (by decide +kernel)
private theorem r30113 : OptReplay.Span certDb 30113 30114 :=
  OptReplay.advanceRup certDb 30113 [(505,367), (547,359), (7312,54), (30106,286), (5081,295), (5083,279), (5073,319), (5084,263), (30107,283), (30110,127), (7345,378), (28708,323), (29138,371), (27839,275), (23461,338), (7472,314), (23460,291), (424,259), (423,299), (25218,354), (7296,38), (7267,6), (30112,512)] (by decide +kernel)
private theorem r30114 : OptReplay.Span certDb 30114 30115 :=
  OptReplay.advanceRup certDb 30114 [(30113,342), (18390,286), (631,263), (3808,375), (24088,512)] (by decide +kernel)
private theorem r30115 : OptReplay.Span certDb 30115 30116 :=
  OptReplay.advanceRup certDb 30115 [(30074,383), (6415,123), (7038,35), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (30101,326), (30114,512)] (by decide +kernel)
private theorem r30116 : OptReplay.Span certDb 30116 30117 :=
  OptReplay.advanceRup certDb 30116 [(7328,86), (1168,79), (6241,111), (6265,103), (7339,362), (28684,298), (26652,323), (28545,346), (4380,512)] (by decide +kernel)
private theorem r30117 : OptReplay.Span certDb 30117 30118 :=
  OptReplay.advanceRup certDb 30117 [(7345,126), (7339,110), (29974,299), (23564,70), (30081,512)] (by decide +kernel)
private theorem r30118 : OptReplay.Span certDb 30118 30119 :=
  OptReplay.advanceRup certDb 30118 [(28679,370), (3970,512)] (by decide +kernel)
private theorem r30119 : OptReplay.Span certDb 30119 30120 :=
  OptReplay.advanceRup certDb 30119 [(5017,315), (4646,355), (645,331), (27465,103), (29438,79), (13985,512)] (by decide +kernel)
private theorem r30120 : OptReplay.Span certDb 30120 30121 :=
  OptReplay.advanceRup certDb 30120 [(7210,23), (1201,63), (13961,512)] (by decide +kernel)
private theorem r30121 : OptReplay.Span certDb 30121 30122 :=
  OptReplay.advanceRup certDb 30121 [(1224,23), (7198,63), (13961,512)] (by decide +kernel)
private theorem r30122 : OptReplay.Span certDb 30122 30123 :=
  OptReplay.advanceRup certDb 30122 [(6563,119), (7002,95), (13990,346), (4628,355), (29629,290), (28905,512)] (by decide +kernel)
private theorem r30123 : OptReplay.Span certDb 30123 30124 :=
  OptReplay.advanceRup certDb 30123 [(7312,54), (30116,338), (27465,103), (29438,79), (26622,371), (30122,63), (13961,22), (30104,346), (4628,355), (29629,290), (13985,330), (4373,512)] (by decide +kernel)
private theorem r30124 : OptReplay.Span certDb 30124 30125 :=
  OptReplay.advanceRup certDb 30124 [(7345,126), (24629,323), (653,259), (23238,331), (4350,355), (4370,347), (26709,371), (26610,30), (7319,70), (26609,119), (1055,95), (13990,512)] (by decide +kernel)
private theorem r30125 : OptReplay.Span certDb 30125 30126 :=
  OptReplay.advanceRup certDb 30125 [(7278,14), (7312,54), (7345,126), (30116,338), (30117,362), (30118,299), (30124,275), (30119,323), (30123,314), (7319,70), (3980,371), (4396,331), (4354,355), (613,347), (26623,23), (26609,119), (26620,87), (28961,103), (13990,94), (13985,78), (1147,512)] (by decide +kernel)
private theorem r30126 : OptReplay.Span certDb 30126 30127 :=
  OptReplay.advanceRup certDb 30126 [(20058,363), (7328,86), (7339,110), (6732,512)] (by decide +kernel)
private theorem r30127 : OptReplay.Span certDb 30127 30128 :=
  OptReplay.advanceRup certDb 30127 [(7278,14), (7312,54), (30125,378), (418,355), (426,315), (30126,338), (3583,275), (3576,323), (3572,331), (7319,70), (29987,512)] (by decide +kernel)
private theorem r30128 : OptReplay.Span certDb 30128 30129 :=
  OptReplay.advanceRup certDb 30128 [(7278,14), (7312,54), (30127,283), (7291,30), (30078,111), (7092,87), (7339,362), (7328,338), (30118,299), (30002,259), (24259,315), (7472,274), (3514,379), (30124,512)] (by decide +kernel)
private theorem r30129 : OptReplay.Span certDb 30129 30130 :=
  OptReplay.advanceRup certDb 30129 [(25129,7), (7328,86), (1172,47), (6732,111), (7092,31), (7090,39), (26614,70), (7339,362), (7296,290), (26624,259), (20188,347), (20473,323), (13942,298), (28545,512)] (by decide +kernel)
private theorem r30130 : OptReplay.Span certDb 30130 30131 :=
  OptReplay.advanceRup certDb 30130 [(528,331), (4360,355), (4387,323), (3970,371), (4380,347), (7319,70), (26609,119), (13990,94), (1147,79), (6859,103), (13985,512)] (by decide +kernel)
private theorem r30131 : OptReplay.Span certDb 30131 30132 :=
  OptReplay.advanceRup certDb 30131 [(25129,7), (7319,322), (26613,87), (649,259), (7272,22), (29165,512)] (by decide +kernel)
private theorem r30132 : OptReplay.Span certDb 30132 30133 :=
  OptReplay.advanceRup certDb 30132 [(3986,259), (13942,46), (1185,79), (6889,103), (26622,512)] (by decide +kernel)
private theorem r30133 : OptReplay.Span certDb 30133 30134 :=
  OptReplay.advanceRup certDb 30133 [(7278,14), (25129,7), (30129,338), (30117,362), (7345,126), (30130,299), (30131,70), (30132,371), (7450,290), (13942,46), (1185,79), (6889,103), (6223,119), (6993,95), (13990,346), (4628,355), (4373,331), (13985,512)] (by decide +kernel)
private theorem r30134 : OptReplay.Span certDb 30134 30135 :=
  OptReplay.advanceRup certDb 30134 [(7278,14), (30129,338), (25129,7), (7345,126), (30117,362), (30130,299), (30131,70), (30132,371), (30133,258), (573,355), (4385,331), (4855,347), (26609,119), (13990,94), (1147,79), (6859,103), (13985,512)] (by decide +kernel)
private theorem r30135 : OptReplay.Span certDb 30135 30136 :=
  OptReplay.advanceRup certDb 30135 [(7278,14), (25129,7), (30129,338), (30134,378), (418,355), (424,259), (3572,331), (423,299), (3576,323), (13942,46), (7319,70), (1185,79), (6889,103), (13985,512)] (by decide +kernel)
private theorem r30136 : OptReplay.Span certDb 30136 30137 :=
  OptReplay.advanceRup certDb 30136 [(20473,323), (4359,355), (28546,512)] (by decide +kernel)
private theorem r30137 : OptReplay.Span certDb 30137 30138 :=
  OptReplay.advanceRup certDb 30137 [(25129,7), (7328,86), (1172,47), (6732,111), (7090,39), (7339,362), (7296,290), (30136,299), (7491,330), (13942,258), (4399,512)] (by decide +kernel)
private theorem r30138 : OptReplay.Span certDb 30138 30139 :=
  OptReplay.advanceRup certDb 30138 [(7278,14), (25129,7), (7339,110), (6250,39), (1051,47), (7296,290), (22087,259), (19548,371), (13942,298), (7463,274), (5035,512)] (by decide +kernel)
private theorem r30139 : OptReplay.Span certDb 30139 30140 :=
  OptReplay.advanceRup certDb 30139 [(22783,354), (4349,512)] (by decide +kernel)
private theorem r30140 : OptReplay.Span certDb 30140 30141 :=
  OptReplay.advanceRup certDb 30140 [(7345,126), (30138,362), (30139,299), (30002,259), (24259,315), (7450,290), (7452,354), (7472,274), (4650,512)] (by decide +kernel)
private theorem r30141 : OptReplay.Span certDb 30141 30142 :=
  OptReplay.advanceRup certDb 30141 [(7312,54), (7278,14), (25129,7), (30128,286), (586,351), (7515,374), (3829,295), (30135,283), (30137,338), (30140,378), (424,259), (25298,347), (423,299), (13942,46), (7464,330), (23493,111), (3511,363), (7339,512)] (by decide +kernel)
private theorem r30142 : OptReplay.Span certDb 30142 30143 :=
  OptReplay.advanceRup certDb 30142 [(25129,7), (7328,86), (1172,47), (7092,31), (7090,39), (7291,282), (7296,290), (23561,259), (20188,347), (24165,379), (13942,298), (7345,126), (711,315), (5321,275), (26613,70), (27491,512)] (by decide +kernel)
private theorem r30143 : OptReplay.Span certDb 30143 30144 :=
  OptReplay.advanceRup certDb 30143 [(28490,315), (4850,347), (5036,275), (30103,111), (29438,79), (27465,103), (7321,70), (30120,39), (7296,290), (23802,371), (30104,23), (13961,62), (6563,119), (7002,95), (13990,512)] (by decide +kernel)
private theorem r30144 : OptReplay.Span certDb 30144 30145 :=
  OptReplay.advanceRup certDb 30144 [(7492,314), (712,275), (4035,371), (7463,512)] (by decide +kernel)
private theorem r30145 : OptReplay.Span certDb 30145 30146 :=
  OptReplay.advanceRup certDb 30145 [(30142,338), (25129,7), (13942,46), (29165,23), (1200,63), (6993,95), (6569,119), (26621,315), (13961,274), (4370,347), (26709,371), (13990,512)] (by decide +kernel)
private theorem r30146 : OptReplay.Span certDb 30146 30147 :=
  OptReplay.advanceRup certDb 30146 [(7278,14), (30142,338), (7345,126), (30143,299), (30131,70), (30144,362), (30145,258), (653,275), (4390,315), (4855,347), (28096,371), (30104,23), (13961,62), (6563,119), (7002,95), (13990,512)] (by decide +kernel)
private theorem r30147 : OptReplay.Span certDb 30147 30148 :=
  OptReplay.advanceRup certDb 30147 [(7278,14), (30142,338), (25129,7), (30146,378), (426,315), (424,259), (3583,275), (423,299), (3576,323), (13942,46), (7319,70), (1200,63), (7201,23), (13961,512)] (by decide +kernel)
private theorem r30148 : OptReplay.Span certDb 30148 30149 :=
  OptReplay.advanceRup certDb 30148 [(7312,54), (7278,14), (25129,7), (30141,366), (16956,351), (7515,374), (3754,287), (3753,295), (30142,338), (30147,283), (7291,30), (7244,47), (7248,39), (7296,290), (22087,259), (13942,298), (22783,354), (4648,512)] (by decide +kernel)
private theorem r30149 : OptReplay.Span certDb 30149 30150 :=
  OptReplay.advanceRup certDb 30149 [(6250,39), (6252,23), (1050,63), (7296,290), (711,315), (5321,275), (13961,512)] (by decide +kernel)
private theorem r30150 : OptReplay.Span certDb 30150 30151 :=
  OptReplay.advanceRup certDb 30150 [(30149,111), (7339,362), (25700,331), (532,315), (4360,355), (4424,275), (29438,79), (13985,102), (27465,512)] (by decide +kernel)
private theorem r30151 : OptReplay.Span certDb 30151 30152 :=
  OptReplay.advanceRup certDb 30151 [(30150,127), (7345,378), (20058,363), (3611,291), (7339,110), (7296,38), (6760,512)] (by decide +kernel)
private theorem r30152 : OptReplay.Span certDb 30152 30153 :=
  OptReplay.advanceRup certDb 30152 [(7312,54), (25129,7), (30151,299), (7491,330), (25700,363), (7339,110), (6760,39), (23493,47), (7296,290), (13942,258), (23561,512)] (by decide +kernel)
private theorem r30153 : OptReplay.Span certDb 30153 30154 :=
  OptReplay.advanceRup certDb 30153 [(7312,54), (25129,7), (30152,283), (7291,30), (6761,111), (7244,47), (7248,39), (7339,362), (7296,290), (30136,299), (7491,330), (13942,258), (4399,512)] (by decide +kernel)
private theorem r30154 : OptReplay.Span certDb 30154 30155 :=
  OptReplay.advanceRup certDb 30154 [(28490,315), (423,379), (647,331), (4649,355), (5036,275), (29438,79), (7345,126), (27465,103), (13985,512)] (by decide +kernel)
private theorem r30155 : OptReplay.Span certDb 30155 30156 :=
  OptReplay.advanceRup certDb 30155 [(4354,355), (29000,512)] (by decide +kernel)
private theorem r30156 : OptReplay.Span certDb 30156 30157 :=
  OptReplay.advanceRup certDb 30156 [(1158,67), (7038,35), (7278,14), (6415,123), (30154,299), (7345,126), (30131,70), (30144,362), (25129,7), (7450,290), (13942,46), (29165,23), (1200,63), (1185,79), (6889,103), (30155,315), (13961,274), (28940,355), (5011,331), (13985,512)] (by decide +kernel)
private theorem r30157 : OptReplay.Span certDb 30157 30158 :=
  OptReplay.advanceRup certDb 30157 [(1158,67), (6415,123), (7278,14), (30154,299), (7038,35), (7345,126), (30144,362), (30131,70), (30156,258), (573,355), (653,275), (4390,315), (4385,331), (29987,512)] (by decide +kernel)
private theorem r30158 : OptReplay.Span certDb 30158 30159 :=
  OptReplay.advanceRup certDb 30158 [(7278,14), (1158,67), (30157,378), (418,355), (426,315), (3583,275), (3572,331), (3576,323), (29987,71), (7319,512)] (by decide +kernel)
private theorem r30159 : OptReplay.Span certDb 30159 30160 :=
  OptReplay.advanceRup certDb 30159 [(1158,67), (27883,83), (7038,35), (6415,123), (30148,342), (29843,359), (7312,54), (7278,14), (25129,7), (7459,262), (635,279), (4942,295), (30153,338), (30158,283), (7291,30), (30140,378), (7244,47), (424,259), (423,299), (13942,512)] (by decide +kernel)
private theorem r30160 : OptReplay.Span certDb 30160 30161 :=
  OptReplay.advanceRup certDb 30160 [(1158,67), (27883,83), (7038,35), (6415,123), (30148,342), (583,351), (30159,286), (4939,319), (4943,279), (7487,294), (27371,512)] (by decide +kernel)
private theorem r30161 : OptReplay.Span certDb 30161 30162 :=
  OptReplay.advanceRup certDb 30161 [(30115,267), (30074,383), (6415,123), (7038,35), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (30148,342), (583,351), (30160,366), (27535,303), (4216,263), (4214,319), (3747,375), (28171,512)] (by decide +kernel)
private theorem r30162 : OptReplay.Span certDb 30162 30163 :=
  OptReplay.advanceRup certDb 30162 [(423,379), (30143,127), (7345,512)] (by decide +kernel)
private theorem r30163 : OptReplay.Span certDb 30163 30164 :=
  OptReplay.advanceRup certDb 30163 [(25129,7), (13942,46), (30145,71), (1185,79), (23493,111), (6277,103), (7321,512)] (by decide +kernel)
private theorem r30164 : OptReplay.Span certDb 30164 30165 :=
  OptReplay.advanceRup certDb 30164 [(7278,14), (30162,299), (7345,126), (30144,362), (30163,258), (653,275), (4390,315), (4855,347), (28226,371), (30104,23), (13961,62), (6563,119), (7002,95), (13990,512)] (by decide +kernel)
private theorem r30165 : OptReplay.Span certDb 30165 30166 :=
  OptReplay.advanceRup certDb 30165 [(7278,14), (25129,7), (30162,299), (30164,378), (418,355), (424,259), (25298,347), (25297,290), (3572,331), (3576,323), (7504,362), (13942,46), (24165,87), (30163,127), (7009,95), (6569,119), (7330,512)] (by decide +kernel)
private theorem r30166 : OptReplay.Span certDb 30166 30167 :=
  OptReplay.advanceRup certDb 30166 [(7312,54), (7278,14), (25129,7), (7459,262), (681,295), (30137,338), (30165,283), (7291,30), (30140,378), (7244,47), (424,259), (423,299), (13942,512)] (by decide +kernel)
private theorem r30167 : OptReplay.Span certDb 30167 30168 :=
  OptReplay.advanceRup certDb 30167 [(505,367), (547,359), (7312,54), (7278,14), (25129,7), (30166,286), (5081,295), (5073,319), (5084,263), (30137,338), (7267,258), (424,379), (7345,126), (30140,282), (4855,347), (5029,315), (28226,371), (7315,62), (6563,119), (7002,95), (13990,512)] (by decide +kernel)
private theorem r30168 : OptReplay.Span certDb 30168 30169 :=
  OptReplay.advanceRup certDb 30168 [(30167,342), (18390,286), (631,263), (3808,375), (24088,512)] (by decide +kernel)
private theorem r30169 : OptReplay.Span certDb 30169 30170 :=
  OptReplay.advanceRup certDb 30169 [(30074,383), (6415,123), (7038,35), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (30115,267), (30161,326), (30168,512)] (by decide +kernel)
private theorem r30170 : OptReplay.Span certDb 30170 30171 :=
  OptReplay.advanceRup certDb 30170 [(724,275), (751,259), (4063,371), (5032,339), (25079,378), (4422,363), (7451,322), (7328,86), (7339,110), (4868,347), (26628,63), (28344,23), (20457,512)] (by decide +kernel)
private theorem r30171 : OptReplay.Span certDb 30171 30172 :=
  OptReplay.advanceRup certDb 30171 [(25631,110), (28703,512)] (by decide +kernel)
private theorem r30172 : OptReplay.Span certDb 30172 30173 :=
  OptReplay.advanceRup certDb 30172 [(30170,283), (7291,30), (30171,127), (7345,378), (27312,322), (28705,111), (26654,71), (26631,79), (7339,362), (26643,103), (26652,512)] (by decide +kernel)
private theorem r30173 : OptReplay.Span certDb 30173 30174 :=
  OptReplay.advanceRup certDb 30173 [(28705,379), (28703,127), (7345,512)] (by decide +kernel)
private theorem r30174 : OptReplay.Span certDb 30174 30175 :=
  OptReplay.advanceRup certDb 30174 [(30170,283), (7291,30), (30172,87), (7328,338), (4391,363), (7339,110), (30173,512)] (by decide +kernel)
private theorem r30175 : OptReplay.Span certDb 30175 30176 :=
  OptReplay.advanceRup certDb 30175 [(4868,347), (26628,63), (30009,7), (20457,22), (13942,46), (6762,512)] (by decide +kernel)
private theorem r30176 : OptReplay.Span certDb 30176 30177 :=
  OptReplay.advanceRup certDb 30176 [(7328,86), (13942,46), (16543,22), (7095,512)] (by decide +kernel)
private theorem r30177 : OptReplay.Span certDb 30177 30178 :=
  OptReplay.advanceRup certDb 30177 [(7328,86), (724,275), (5308,291), (751,259), (4063,371), (5304,299), (7451,322), (7296,38), (26618,71), (30175,111), (30176,6), (25329,62), (7088,512)] (by decide +kernel)
private theorem r30178 : OptReplay.Span certDb 30178 30179 :=
  OptReplay.advanceRup certDb 30178 [(7345,126), (25619,323), (6302,71), (7319,512)] (by decide +kernel)
private theorem r30179 : OptReplay.Span certDb 30179 30180 :=
  OptReplay.advanceRup certDb 30179 [(7328,86), (26628,63), (13961,22), (24628,95), (1087,119), (28714,512)] (by decide +kernel)
private theorem r30180 : OptReplay.Span certDb 30180 30181 :=
  OptReplay.advanceRup certDb 30180 [(7328,86), (25632,7), (7321,102), (16543,22), (6876,512)] (by decide +kernel)
private theorem r30181 : OptReplay.Span certDb 30181 30182 :=
  OptReplay.advanceRup certDb 30181 [(7328,86), (30174,366), (16956,351), (7515,374), (26668,279), (3753,295), (30177,283), (7291,30), (30178,378), (27312,322), (26631,79), (447,359), (707,315), (723,291), (671,331), (4676,355), (5306,275), (23660,371), (4883,347), (26894,363), (28555,259), (7296,38), (30179,111), (30098,55), (30180,70), (28553,118), (6539,512)] (by decide +kernel)
private theorem r30182 : OptReplay.Span certDb 30182 30183 :=
  OptReplay.advanceRup certDb 30182 [(1175,23), (6548,119), (6982,95), (28711,512)] (by decide +kernel)
private theorem r30183 : OptReplay.Span certDb 30183 30184 :=
  OptReplay.advanceRup certDb 30183 [(30182,7), (13942,46), (6763,23), (6721,95), (6481,119), (28711,512)] (by decide +kernel)
private theorem r30184 : OptReplay.Span certDb 30184 30185 :=
  OptReplay.advanceRup certDb 30184 [(30183,62), (6731,7), (28772,71), (23558,47), (13942,512)] (by decide +kernel)
private theorem r30185 : OptReplay.Span certDb 30185 30186 :=
  OptReplay.advanceRup certDb 30185 [(26631,79), (30184,111), (25632,7), (13942,46), (6977,95), (6874,103), (7085,63), (7096,23), (28711,118), (7321,70), (6544,39), (29139,275), (7296,290), (13961,314), (708,512)] (by decide +kernel)
private theorem r30186 : OptReplay.Span certDb 30186 30187 :=
  OptReplay.advanceRup certDb 30186 [(25631,127), (25242,15), (25632,7), (6874,47), (24309,63), (7309,512)] (by decide +kernel)
private theorem r30187 : OptReplay.Span certDb 30187 30188 :=
  OptReplay.advanceRup certDb 30187 [(30174,366), (16956,351), (7515,374), (3753,295), (26668,279), (447,359), (7328,86), (30177,283), (7291,30), (30178,378), (27312,322), (26631,79), (30181,299), (30185,258), (24540,275), (25125,291), (4065,371), (4680,355), (5271,315), (4875,347), (7296,38), (30179,111), (30098,55), (30186,103), (16597,118), (7321,70), (6539,512)] (by decide +kernel)
private theorem r30188 : OptReplay.Span certDb 30188 30189 :=
  OptReplay.advanceRup certDb 30188 [(7345,126), (25619,323), (6321,71), (7319,512)] (by decide +kernel)
private theorem r30189 : OptReplay.Span certDb 30189 30190 :=
  OptReplay.advanceRup certDb 30189 [(30174,366), (16956,351), (7515,374), (447,359), (3753,295), (30187,338), (651,275), (5034,259), (483,371), (650,299), (5032,283), (5030,291), (7291,30), (7296,38), (30188,378), (3538,355), (27312,322), (3577,315), (30185,87), (26806,7), (13942,46), (1212,55), (6906,103), (7260,23), (16597,118), (13961,62), (6566,512)] (by decide +kernel)
private theorem r30190 : OptReplay.Span certDb 30190 30191 :=
  OptReplay.advanceRup certDb 30190 [(7328,86), (724,275), (571,355), (672,331), (751,259), (25079,378), (4422,363), (7339,110), (28344,23), (30050,71), (30025,7), (16543,512)] (by decide +kernel)
private theorem r30191 : OptReplay.Span certDb 30191 30192 :=
  OptReplay.advanceRup certDb 30191 [(7345,126), (26553,299), (25619,323), (1056,47), (26813,7), (22751,331), (7319,70), (13942,258), (1167,79), (6264,103), (4680,355), (13985,512)] (by decide +kernel)
private theorem r30192 : OptReplay.Span certDb 30192 30193 :=
  OptReplay.advanceRup certDb 30192 [(7328,86), (671,331), (4676,355), (5306,275), (26894,363), (7339,110), (28344,23), (30050,71), (30025,7), (16543,512)] (by decide +kernel)
private theorem r30193 : OptReplay.Span certDb 30193 30194 :=
  OptReplay.advanceRup certDb 30193 [(30192,299), (27312,322), (7328,86), (28344,23), (16543,6), (26813,127), (6482,119), (26561,47), (6726,79), (6731,63), (20463,103), (26644,94), (26652,363), (6980,39), (16612,314), (7296,290), (708,512)] (by decide +kernel)
private theorem r30194 : OptReplay.Span certDb 30194 30195 :=
  OptReplay.advanceRup certDb 30194 [(7328,86), (30191,378), (30192,299), (30193,111), (7339,362), (4421,291), (7296,38), (30176,6), (25329,62), (7088,512)] (by decide +kernel)
private theorem r30195 : OptReplay.Span certDb 30195 30196 :=
  OptReplay.advanceRup certDb 30195 [(30191,378), (27312,322), (486,371), (5310,291), (5159,331), (535,363), (4669,355), (4886,347), (7296,38), (7339,110), (26024,79), (30025,7), (13985,102), (13942,46), (6703,512)] (by decide +kernel)
private theorem r30196 : OptReplay.Span certDb 30196 30197 :=
  OptReplay.advanceRup certDb 30196 [(7328,86), (30191,378), (27312,322), (30192,299), (30195,275), (30194,70), (1171,7), (26654,31), (1167,79), (24611,95), (13942,46), (7282,14), (7081,512)] (by decide +kernel)
private theorem r30197 : OptReplay.Span certDb 30197 30198 :=
  OptReplay.advanceRup certDb 30197 [(7328,86), (30191,378), (27312,322), (30196,258), (25125,291), (4065,371), (4680,355), (5271,315), (5161,331), (4411,363), (5236,299), (4875,347), (7296,38), (7339,110), (26024,79), (26628,63), (13985,102), (6703,47), (6266,127), (16612,512)] (by decide +kernel)
private theorem r30198 : OptReplay.Span certDb 30198 30199 :=
  OptReplay.advanceRup certDb 30198 [(7345,126), (25619,323), (6247,71), (7319,512)] (by decide +kernel)
private theorem r30199 : OptReplay.Span certDb 30199 30200 :=
  OptReplay.advanceRup certDb 30199 [(30197,338), (5034,259), (650,299), (646,331), (4391,363), (5030,291), (7339,110), (7296,38), (20119,79), (30198,378), (3538,355), (13985,102), (27225,7), (6703,47), (13942,512)] (by decide +kernel)
private theorem r30200 : OptReplay.Span certDb 30200 30201 :=
  OptReplay.advanceRup certDb 30200 [(30189,286), (586,351), (7515,374), (3754,367), (23540,279), (3829,295), (7458,262), (5100,303), (30199,512)] (by decide +kernel)
private theorem r30201 : OptReplay.Span certDb 30201 30202 :=
  OptReplay.advanceRup certDb 30201 [(7345,126), (25079,283), (25619,323), (7291,30), (22751,331), (7319,70), (1052,103), (6314,79), (30188,39), (13985,354), (7296,290), (29321,512)] (by decide +kernel)
private theorem r30202 : OptReplay.Span certDb 30202 30203 :=
  OptReplay.advanceRup certDb 30202 [(707,315), (723,291), (671,331), (4676,355), (5306,275), (5304,283), (23660,371), (26894,363), (7296,38), (30032,87), (7291,30), (7339,110), (25996,78), (29669,103), (6736,55), (6484,119), (16597,512)] (by decide +kernel)
private theorem r30203 : OptReplay.Span certDb 30203 30204 :=
  OptReplay.advanceRup certDb 30203 [(5308,291), (30009,7), (7296,38), (13942,46), (20119,79), (6873,103), (20442,512)] (by decide +kernel)
private theorem r30204 : OptReplay.Span certDb 30204 30205 :=
  OptReplay.advanceRup certDb 30204 [(27312,322), (1172,55), (6481,119), (29772,355), (6873,103), (13985,330), (16597,370), (4046,512)] (by decide +kernel)
private theorem r30205 : OptReplay.Span certDb 30205 30206 :=
  OptReplay.advanceRup certDb 30205 [(30202,299), (20119,79), (27312,322), (30204,47), (13942,6), (1175,23), (6482,119), (30029,371), (6731,63), (20463,103), (7091,55), (26645,355), (16597,512)] (by decide +kernel)
private theorem r30206 : OptReplay.Span certDb 30206 30207 :=
  OptReplay.advanceRup certDb 30206 [(4421,363), (708,315), (29321,355), (5310,275), (5157,331), (30032,512)] (by decide +kernel)
private theorem r30207 : OptReplay.Span certDb 30207 30208 :=
  OptReplay.advanceRup certDb 30207 [(30202,299), (27312,322), (30203,283), (30206,291), (7296,38), (30205,512)] (by decide +kernel)
private theorem r30208 : OptReplay.Span certDb 30208 30209 :=
  OptReplay.advanceRup certDb 30208 [(30207,111), (7339,362), (4358,355), (4421,291), (4422,283), (4412,315), (535,275), (3516,331), (7296,38), (7291,30), (29664,79), (13985,102), (30186,512)] (by decide +kernel)
private theorem r30209 : OptReplay.Span certDb 30209 30210 :=
  OptReplay.advanceRup certDb 30209 [(20119,79), (22804,47), (7308,54), (13942,6), (1132,103), (26806,31), (20442,283), (7291,512)] (by decide +kernel)
private theorem r30210 : OptReplay.Span certDb 30210 30211 :=
  OptReplay.advanceRup certDb 30210 [(30209,39), (7296,290), (5308,283), (4421,363), (708,315), (29321,355), (5310,275), (5157,331), (7291,30), (29669,103), (25996,78), (29889,15), (1109,47), (6740,7), (7271,512)] (by decide +kernel)
private theorem r30211 : OptReplay.Span certDb 30211 30212 :=
  OptReplay.advanceRup certDb 30211 [(30202,299), (27312,322), (30208,87), (30210,111), (7339,362), (4421,291), (4422,283), (29024,7), (7296,38), (7291,30), (13942,46), (7159,79), (6906,103), (26652,512)] (by decide +kernel)
private theorem r30212 : OptReplay.Span certDb 30212 30213 :=
  OptReplay.advanceRup certDb 30212 [(29843,359), (7459,262), (4216,367), (4942,295), (30201,378), (27312,322), (30211,258), (751,283), (24540,275), (25125,291), (4680,355), (5271,315), (5161,331), (4411,363), (7291,30), (29669,103), (7296,38), (30032,87), (7339,110), (26806,7), (13985,78), (20440,71), (6739,23), (7272,512)] (by decide +kernel)
private theorem r30213 : OptReplay.Span certDb 30213 30214 :=
  OptReplay.advanceRup certDb 30213 [(30200,342), (583,351), (30212,286), (4944,263), (4939,319), (3808,375), (7487,294), (28171,302), (20443,512)] (by decide +kernel)
private theorem r30214 : OptReplay.Span certDb 30214 30215 :=
  OptReplay.advanceRup certDb 30214 [(1059,7), (7452,354), (13942,46), (29321,291), (6334,39), (7296,512)] (by decide +kernel)
private theorem r30215 : OptReplay.Span certDb 30215 30216 :=
  OptReplay.advanceRup certDb 30215 [(7345,126), (26553,299), (25079,283), (7291,30), (1052,103), (30099,55), (30214,258), (25125,291), (4065,371), (4680,355), (28089,119), (16597,512)] (by decide +kernel)
private theorem r30216 : OptReplay.Span certDb 30216 30217 :=
  OptReplay.advanceRup certDb 30216 [(30215,378), (650,339), (707,315), (4676,355), (5306,275), (5304,283), (23660,371), (4883,347), (26894,363), (7291,30), (7339,110), (30179,512)] (by decide +kernel)
private theorem r30217 : OptReplay.Span certDb 30217 30218 :=
  OptReplay.advanceRup certDb 30217 [(5308,291), (4063,371), (5032,339), (4422,363), (7296,38), (7328,86), (7339,110), (30175,512)] (by decide +kernel)
private theorem r30218 : OptReplay.Span certDb 30218 30219 :=
  OptReplay.advanceRup certDb 30218 [(27312,322), (30217,283), (7291,30), (30185,87), (7328,338), (4391,363), (5030,291), (7339,110), (7296,38), (22804,47), (26806,7), (13942,512)] (by decide +kernel)
private theorem r30219 : OptReplay.Span certDb 30219 30220 :=
  OptReplay.advanceRup certDb 30219 [(18390,343), (7459,262), (681,295), (30215,378), (27312,322), (30216,299), (30218,258), (751,283), (24540,275), (4065,371), (4680,355), (5271,315), (5034,339), (4411,363), (4875,347), (7291,30), (30179,111), (7339,512)] (by decide +kernel)
private theorem r30220 : OptReplay.Span certDb 30220 30221 :=
  OptReplay.advanceRup certDb 30220 [(25079,283), (7452,354), (7267,6), (4358,363), (4678,275), (27841,22), (7339,110), (6257,512)] (by decide +kernel)
private theorem r30221 : OptReplay.Span certDb 30221 30222 :=
  OptReplay.advanceRup certDb 30221 [(7345,126), (25619,323), (22751,331), (30220,258), (25125,291), (4680,355), (7296,38), (7504,362), (27765,512)] (by decide +kernel)
private theorem r30222 : OptReplay.Span certDb 30222 30223 :=
  OptReplay.advanceRup certDb 30222 [(709,315), (5032,339), (4422,363), (7315,62), (29770,512)] (by decide +kernel)
private theorem r30223 : OptReplay.Span certDb 30223 30224 :=
  OptReplay.advanceRup certDb 30223 [(7296,38), (27225,103), (6753,63), (6495,119), (7315,314), (3577,339), (4876,347), (3547,355), (4056,371), (13940,30), (28715,512)] (by decide +kernel)
private theorem r30224 : OptReplay.Span certDb 30224 30225 :=
  OptReplay.advanceRup certDb 30224 [(30223,290), (708,315), (29321,355), (7315,62), (28155,512)] (by decide +kernel)
private theorem r30225 : OptReplay.Span certDb 30225 30226 :=
  OptReplay.advanceRup certDb 30225 [(30221,378), (30222,283), (30224,111), (7339,362), (4358,355), (4421,291), (4412,315), (7296,38), (7315,62), (28137,512)] (by decide +kernel)
private theorem r30226 : OptReplay.Span certDb 30226 30227 :=
  OptReplay.advanceRup certDb 30226 [(30213,326), (547,359), (505,367), (30219,286), (5081,295), (5073,319), (5084,263), (7486,374), (3808,343), (30221,378), (27312,322), (30225,7), (7267,258), (4065,371), (5271,315), (5034,339), (4411,363), (4875,347), (7315,62), (7328,86), (7339,110), (26628,512)] (by decide +kernel)
private theorem r30227 : OptReplay.Span certDb 30227 30228 :=
  OptReplay.advanceRup certDb 30227 [(30173,31), (27738,23), (1050,63), (7291,282), (20457,512)] (by decide +kernel)
private theorem r30228 : OptReplay.Span certDb 30228 30229 :=
  OptReplay.advanceRup certDb 30228 [(28687,71), (7319,322), (29858,298), (4403,512)] (by decide +kernel)
private theorem r30229 : OptReplay.Span certDb 30229 30230 :=
  OptReplay.advanceRup certDb 30229 [(7278,14), (30228,363), (26905,339), (7339,110), (7328,86), (30173,31), (25742,7), (27738,23), (6729,71), (7291,282), (16543,274), (724,512)] (by decide +kernel)
private theorem r30230 : OptReplay.Span certDb 30230 30231 :=
  OptReplay.advanceRup certDb 30230 [(7345,126), (30227,111), (7339,362), (28687,71), (7319,322), (25618,339), (4405,283), (7328,86), (7291,30), (25631,512)] (by decide +kernel)
private theorem r30231 : OptReplay.Span certDb 30231 30232 :=
  OptReplay.advanceRup certDb 30231 [(7278,14), (20443,303), (21488,359), (7459,262), (4229,367), (4942,343), (7497,318), (5261,279), (30229,258), (30230,378), (25648,283), (3600,315), (3610,275), (7291,30), (29889,102), (30121,71), (26643,512)] (by decide +kernel)
private theorem r30232 : OptReplay.Span certDb 30232 30233 :=
  OptReplay.advanceRup certDb 30232 [(6256,31), (27738,23), (1050,63), (7291,282), (20457,512)] (by decide +kernel)
private theorem r30233 : OptReplay.Span certDb 30233 30234 :=
  OptReplay.advanceRup certDb 30233 [(26905,339), (7492,298), (7328,86), (723,291), (6308,39), (7296,512)] (by decide +kernel)
private theorem r30234 : OptReplay.Span certDb 30234 30235 :=
  OptReplay.advanceRup certDb 30234 [(7345,126), (7278,14), (724,275), (709,315), (30147,55), (30233,362), (4405,323), (7319,70), (30121,31), (26619,512)] (by decide +kernel)
private theorem r30235 : OptReplay.Span certDb 30235 30236 :=
  OptReplay.advanceRup certDb 30235 [(7278,14), (7345,126), (30234,283), (7291,30), (29945,299), (30214,512)] (by decide +kernel)
private theorem r30236 : OptReplay.Span certDb 30236 30237 :=
  OptReplay.advanceRup certDb 30236 [(3606,299), (3523,363), (25043,512)] (by decide +kernel)
private theorem r30237 : OptReplay.Span certDb 30237 30238 :=
  OptReplay.advanceRup certDb 30237 [(7278,14), (30235,378), (30236,283), (7291,30), (29945,299), (28152,7), (29858,323), (13942,46), (24023,339), (7097,87), (7328,512)] (by decide +kernel)
private theorem r30238 : OptReplay.Span certDb 30238 30239 :=
  OptReplay.advanceRup certDb 30238 [(28096,371), (5239,323), (5033,339), (7319,70), (28680,512)] (by decide +kernel)
private theorem r30239 : OptReplay.Span certDb 30239 30240 :=
  OptReplay.advanceRup certDb 30239 [(7345,126), (30232,111), (30238,283), (7291,30), (25631,87), (6338,39), (7328,338), (7296,290), (5031,512)] (by decide +kernel)
private theorem r30240 : OptReplay.Span certDb 30240 30241 :=
  OptReplay.advanceRup certDb 30240 [(7278,14), (30237,258), (30239,378), (30236,283), (3600,315), (3610,275), (7291,30), (30121,71), (25399,323), (7319,512)] (by decide +kernel)
private theorem r30241 : OptReplay.Span certDb 30241 30242 :=
  OptReplay.advanceRup certDb 30241 [(30232,111), (7339,362), (724,275), (571,355), (672,331), (709,315), (4405,323), (7319,70), (29987,55), (23560,63), (20457,22), (1170,87), (7146,79), (6337,47), (7308,512)] (by decide +kernel)
private theorem r30242 : OptReplay.Span certDb 30242 30243 :=
  OptReplay.advanceRup certDb 30242 [(30232,111), (7339,362), (30241,283), (7291,30), (1059,7), (1224,23), (1052,103), (25631,87), (6338,39), (6232,119), (7272,70), (7296,290), (7299,54), (708,315), (29321,355), (4397,331), (4420,275), (29987,512)] (by decide +kernel)
private theorem r30243 : OptReplay.Span certDb 30243 30244 :=
  OptReplay.advanceRup certDb 30243 [(30236,283), (7291,30), (1224,23), (1080,119), (6761,55), (6748,71), (6754,63), (6708,103), (7330,86), (7299,38), (7319,322), (29082,355), (7070,79), (29858,298), (13985,330), (671,512)] (by decide +kernel)
private theorem r30244 : OptReplay.Span certDb 30244 30245 :=
  OptReplay.advanceRup certDb 30244 [(7339,362), (25242,39), (3522,291), (7296,512)] (by decide +kernel)
private theorem r30245 : OptReplay.Span certDb 30245 30246 :=
  OptReplay.advanceRup certDb 30245 [(7278,14), (30231,295), (30240,342), (583,351), (7487,318), (4214,367), (30242,127), (7345,378), (30236,283), (7291,30), (28152,7), (26679,95), (30244,110), (6748,71), (30243,258), (7319,322), (3610,275), (25399,512)] (by decide +kernel)
private theorem r30246 : OptReplay.Span certDb 30246 30247 :=
  OptReplay.advanceRup certDb 30246 [(586,351), (20443,303), (5090,319), (5102,263), (3829,375), (28171,512)] (by decide +kernel)
private theorem r30247 : OptReplay.Span certDb 30247 30248 :=
  OptReplay.advanceRup certDb 30247 [(7345,126), (7278,14), (709,315), (30135,55), (30233,362), (4405,323), (7319,70), (26641,102), (23560,63), (26655,31), (6894,23), (7288,512)] (by decide +kernel)
private theorem r30248 : OptReplay.Span certDb 30248 30249 :=
  OptReplay.advanceRup certDb 30248 [(7278,14), (7452,354), (29321,291), (7450,298), (25433,274), (650,339), (24877,346), (28357,512)] (by decide +kernel)
private theorem r30249 : OptReplay.Span certDb 30249 30250 :=
  OptReplay.advanceRup certDb 30249 [(6256,111), (25631,87), (6338,39), (7328,338), (7296,290), (5031,512)] (by decide +kernel)
private theorem r30250 : OptReplay.Span certDb 30250 30251 :=
  OptReplay.advanceRup certDb 30250 [(6253,39), (6243,87), (7296,290), (7328,338), (5031,512)] (by decide +kernel)
private theorem r30251 : OptReplay.Span certDb 30251 30252 :=
  OptReplay.advanceRup certDb 30251 [(6308,39), (6299,79), (7296,290), (29321,355), (5158,331), (4404,323), (13985,102), (7319,70), (6264,512)] (by decide +kernel)
private theorem r30252 : OptReplay.Span certDb 30252 30253 :=
  OptReplay.advanceRup certDb 30252 [(7278,14), (7345,126), (30247,283), (30248,258), (30250,111), (7339,362), (30251,87), (7328,338), (646,331), (25684,323), (4348,355), (5031,291), (7319,70), (7296,38), (6281,103), (7143,79), (13985,512)] (by decide +kernel)
private theorem r30253 : OptReplay.Span certDb 30253 30254 :=
  OptReplay.advanceRup certDb 30253 [(30236,283), (7464,346), (26663,322), (3562,299), (29858,512)] (by decide +kernel)
private theorem r30254 : OptReplay.Span certDb 30254 30255 :=
  OptReplay.advanceRup certDb 30254 [(30253,330), (646,339), (671,299), (3516,363), (7328,86), (29858,323), (7339,110), (6729,71), (7319,512)] (by decide +kernel)
private theorem r30255 : OptReplay.Span certDb 30255 30256 :=
  OptReplay.advanceRup certDb 30255 [(30226,267), (7278,14), (30245,286), (586,351), (29666,359), (30246,295), (7487,318), (7486,374), (4939,343), (3754,367), (30252,378), (30236,283), (30254,258), (424,339), (3610,275), (3609,291), (7328,86), (25399,323), (7296,38), (7319,70), (7082,512)] (by decide +kernel)
private theorem r30256 : OptReplay.Span certDb 30256 30257 :=
  OptReplay.advanceRup certDb 30256 [(3982,371), (4418,299), (4405,323), (724,275), (30163,55), (7451,338), (29165,23), (4847,347), (20457,62), (6324,39), (6222,119), (25131,95), (13990,512)] (by decide +kernel)
private theorem r30257 : OptReplay.Span certDb 30257 30258 :=
  OptReplay.advanceRup certDb 30257 [(30256,258), (5309,291), (5033,339), (7296,38), (7328,86), (6308,512)] (by decide +kernel)
private theorem r30258 : OptReplay.Span certDb 30258 30259 :=
  OptReplay.advanceRup certDb 30258 [(7278,14), (7345,126), (30232,111), (7339,362), (30257,283), (7291,30), (30248,258), (30249,512)] (by decide +kernel)
private theorem r30259 : OptReplay.Span certDb 30259 30260 :=
  OptReplay.advanceRup certDb 30259 [(7278,14), (18390,343), (7459,262), (681,295), (30258,378), (30236,283), (7291,30), (28712,111), (7339,362), (30244,126), (3513,339), (25631,87), (7328,512)] (by decide +kernel)
private theorem r30260 : OptReplay.Span certDb 30260 30261 :=
  OptReplay.advanceRup certDb 30260 [(7278,14), (709,315), (7315,62), (30233,362), (6316,79), (6324,39), (1057,47), (4418,299), (23486,7), (7296,290), (13942,258), (5309,512)] (by decide +kernel)
private theorem r30261 : OptReplay.Span certDb 30261 30262 :=
  OptReplay.advanceRup certDb 30261 [(6308,39), (6311,23), (7296,290), (708,315), (5311,275), (4404,323), (7315,62), (13939,70), (6300,512)] (by decide +kernel)
private theorem r30262 : OptReplay.Span certDb 30262 30263 :=
  OptReplay.advanceRup certDb 30262 [(7278,14), (7345,126), (30260,283), (30248,258), (30249,31), (30250,111), (7339,362), (30261,87), (7328,338), (4348,355), (4389,315), (5031,291), (13940,102), (7315,62), (7296,38), (6275,512)] (by decide +kernel)
private theorem r30263 : OptReplay.Span certDb 30263 30264 :=
  OptReplay.advanceRup certDb 30263 [(30226,267), (7278,14), (30255,326), (547,359), (505,367), (30259,286), (586,351), (5081,295), (5073,319), (5084,263), (7486,374), (3808,343), (30262,378), (27842,7), (7267,258), (424,339), (3600,315), (3610,275), (3496,371), (3609,291), (7328,86), (7315,62), (7463,362), (7296,38), (7087,23), (27755,512)] (by decide +kernel)
private theorem r30264 : OptReplay.Span certDb 30264 30265 :=
  OptReplay.advanceRup certDb 30264 [(6415,123), (7038,35), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (30074,383), (30169,306), (30263,512)] (by decide +kernel)
private theorem r30265 : OptReplay.Span certDb 30265 30266 :=
  OptReplay.advanceRup certDb 30265 [(7328,86), (29172,355), (30025,512)] (by decide +kernel)
private theorem r30266 : OptReplay.Span certDb 30266 30267 :=
  OptReplay.advanceRup certDb 30266 [(25076,275), (674,331), (30265,338), (4039,371), (5023,323), (7342,118), (7319,70), (6488,512)] (by decide +kernel)
private theorem r30267 : OptReplay.Span certDb 30267 30268 :=
  OptReplay.advanceRup certDb 30267 [(23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (25076,275), (751,259), (7267,6), (30266,111), (7339,362), (4365,355), (477,371), (4415,315), (19551,323), (23106,299), (7342,118), (7315,62), (7319,70), (28742,103), (19080,127), (7199,31), (16554,512)] (by decide +kernel)
private theorem r30268 : OptReplay.Span certDb 30268 30269 :=
  OptReplay.advanceRup certDb 30268 [(1059,127), (6749,71), (6764,47), (7319,322), (13983,298), (4666,512)] (by decide +kernel)
private theorem r30269 : OptReplay.Span certDb 30269 30270 :=
  OptReplay.advanceRup certDb 30269 [(7267,6), (7452,354), (30268,111), (7339,362), (25632,87), (26036,95), (23039,347), (4363,291), (26806,39), (13973,512)] (by decide +kernel)
private theorem r30270 : OptReplay.Span certDb 30270 30271 :=
  OptReplay.advanceRup certDb 30270 [(23244,18), (7041,3), (27222,115), (25623,27), (1158,67), (30267,283), (7291,30), (30269,258), (23636,347), (25125,291), (29148,323), (22674,363), (7319,70), (7339,110), (28555,299), (20444,47), (6248,127), (13983,512)] (by decide +kernel)
private theorem r30271 : OptReplay.Span certDb 30271 30272 :=
  OptReplay.advanceRup certDb 30271 [(23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (30270,378), (28708,323), (29138,371), (27313,363), (7319,70), (7342,118), (7339,110), (6479,87), (28699,339), (7328,512)] (by decide +kernel)
private theorem r30272 : OptReplay.Span certDb 30272 30273 :=
  OptReplay.advanceRup certDb 30272 [(7267,6), (29335,31), (22137,71), (25334,87), (23486,78), (17282,118), (7319,322), (7328,338), (29161,103), (6214,127), (4646,355), (16554,512)] (by decide +kernel)
private theorem r30273 : OptReplay.Span certDb 30273 30274 :=
  OptReplay.advanceRup certDb 30273 [(1080,119), (26750,95), (7342,370), (4040,339), (4025,347), (4069,291), (7328,86), (13973,38), (6729,71), (6752,63), (7319,322), (7315,314), (5233,512)] (by decide +kernel)
private theorem r30274 : OptReplay.Span certDb 30274 30275 :=
  OptReplay.advanceRup certDb 30274 [(30272,258), (30273,111), (7339,362), (3986,371), (4410,323), (4416,315), (7342,118), (7319,70), (7315,62), (6560,512)] (by decide +kernel)
private theorem r30275 : OptReplay.Span certDb 30275 30276 :=
  OptReplay.advanceRup certDb 30275 [(29335,7), (6256,127), (6748,71), (6754,63), (6708,103), (7319,322), (7315,314), (24347,47), (5231,299), (13983,512)] (by decide +kernel)
private theorem r30276 : OptReplay.Span certDb 30276 30277 :=
  OptReplay.advanceRup certDb 30276 [(30274,283), (7291,30), (29335,7), (7267,258), (30275,111), (7339,362), (29655,299), (30063,87), (30002,339), (7328,512)] (by decide +kernel)
private theorem r30277 : OptReplay.Span certDb 30277 30278 :=
  OptReplay.advanceRup certDb 30277 [(22137,71), (25742,111), (7319,322), (7339,362), (23496,512)] (by decide +kernel)
private theorem r30278 : OptReplay.Span certDb 30278 30279 :=
  OptReplay.advanceRup certDb 30278 [(424,339), (30273,111), (20058,363), (7339,512)] (by decide +kernel)
private theorem r30279 : OptReplay.Span certDb 30279 30280 :=
  OptReplay.advanceRup certDb 30279 [(30276,378), (30277,7), (7267,258), (424,339), (427,299), (7328,86), (7491,330), (30278,283), (3589,323), (7291,30), (7319,70), (7083,512)] (by decide +kernel)
private theorem r30280 : OptReplay.Span certDb 30280 30281 :=
  OptReplay.advanceRup certDb 30280 [(23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (30271,267), (7278,14), (30279,512)] (by decide +kernel)
private theorem r30281 : OptReplay.Span certDb 30281 30282 :=
  OptReplay.advanceRup certDb 30281 [(30023,283), (7291,30), (30058,87), (7328,338), (651,275), (4848,347), (28660,512)] (by decide +kernel)
private theorem r30282 : OptReplay.Span certDb 30282 30283 :=
  OptReplay.advanceRup certDb 30282 [(30071,87), (29335,7), (1224,23), (7328,338), (7272,70), (26905,362), (4389,315), (7198,63), (7315,512)] (by decide +kernel)
private theorem r30283 : OptReplay.Span certDb 30283 30284 :=
  OptReplay.advanceRup certDb 30283 [(7291,30), (30282,512)] (by decide +kernel)
private theorem r30284 : OptReplay.Span certDb 30284 30285 :=
  OptReplay.advanceRup certDb 30284 [(30264,310), (663,303), (664,287), (628,343), (6415,123), (7038,35), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (29947,359), (23625,375), (3247,367), (3322,263), (3320,319), (17729,327), (30280,306), (30281,267), (7278,14), (30283,282), (30236,379), (30274,512)] (by decide +kernel)
private theorem r30285 : OptReplay.Span certDb 30285 30286 :=
  OptReplay.advanceRup certDb 30285 [(751,259), (25076,275), (674,331), (25251,71), (7319,322), (5023,339), (7328,86), (30265,7), (6242,23), (16543,512)] (by decide +kernel)
private theorem r30286 : OptReplay.Span certDb 30286 30287 :=
  OptReplay.advanceRup certDb 30286 [(674,331), (30285,111), (7339,362), (4365,355), (19551,323), (30087,338), (7319,70), (29164,23), (7281,118), (1046,103), (6210,79), (13985,512)] (by decide +kernel)
private theorem r30287 : OptReplay.Span certDb 30287 30288 :=
  OptReplay.advanceRup certDb 30287 [(27738,23), (6256,31), (1050,63), (6243,87), (7288,54), (7328,338), (30093,512)] (by decide +kernel)
private theorem r30288 : OptReplay.Span certDb 30288 30289 :=
  OptReplay.advanceRup certDb 30288 [(7345,126), (751,259), (30286,14), (27758,7), (30287,111), (7339,362), (477,371), (19551,323), (23039,347), (23106,299), (7319,70), (13942,46), (6286,95), (6228,119), (13990,512)] (by decide +kernel)
private theorem r30289 : OptReplay.Span certDb 30289 30290 :=
  OptReplay.advanceRup certDb 30289 [(7345,126), (1045,119), (1051,47), (25251,71), (7319,322), (23548,275), (29148,259), (23566,347), (7472,314), (7452,354), (13942,298), (13990,370), (4003,512)] (by decide +kernel)
private theorem r30290 : OptReplay.Span certDb 30290 30291 :=
  OptReplay.advanceRup certDb 30290 [(535,275), (19551,323), (7472,314), (7319,70), (4413,291), (6321,39), (7296,512)] (by decide +kernel)
private theorem r30291 : OptReplay.Span certDb 30291 30292 :=
  OptReplay.advanceRup certDb 30291 [(7345,126), (30288,283), (7291,30), (1059,7), (1055,95), (30290,363), (7339,110), (6256,15), (30289,512)] (by decide +kernel)
private theorem r30292 : OptReplay.Span certDb 30292 30293 :=
  OptReplay.advanceRup certDb 30292 [(30291,378), (28708,323), (25707,283), (29138,371), (27313,363), (7319,70), (7291,30), (7339,110), (6749,7), (6718,95), (28709,338), (3582,291), (424,259), (25298,347), (423,299), (7296,38), (13942,46), (13990,118), (20440,86), (6544,512)] (by decide +kernel)
private theorem r30293 : OptReplay.Span certDb 30293 30294 :=
  OptReplay.advanceRup certDb 30293 [(5032,339), (30190,512)] (by decide +kernel)
private theorem r30294 : OptReplay.Span certDb 30294 30295 :=
  OptReplay.advanceRup certDb 30294 [(7328,86), (30192,299), (30194,274), (30195,512)] (by decide +kernel)
private theorem r30295 : OptReplay.Span certDb 30295 30296 :=
  OptReplay.advanceRup certDb 30295 [(7339,110), (27312,322), (650,299), (5030,291), (5015,315), (26648,102), (7296,38), (6698,63), (1052,127), (6704,47), (16612,512)] (by decide +kernel)
private theorem r30296 : OptReplay.Span certDb 30296 30297 :=
  OptReplay.advanceRup certDb 30296 [(7339,110), (28706,71), (30295,339), (7328,86), (28707,79), (30294,258), (25125,291), (4065,371), (4680,355), (5271,315), (5161,331), (427,299), (3570,347), (7296,38), (13985,102), (26628,63), (6906,47), (1052,127), (16612,512)] (by decide +kernel)
private theorem r30297 : OptReplay.Span certDb 30297 30298 :=
  OptReplay.advanceRup certDb 30297 [(30292,306), (30201,378), (27312,322), (30293,283), (7291,30), (30296,362), (4358,355), (4421,291), (4391,339), (3516,331), (3530,259), (26642,103), (7296,38), (30294,70), (13985,78), (7142,512)] (by decide +kernel)
private theorem r30298 : OptReplay.Span certDb 30298 30299 :=
  OptReplay.advanceRup certDb 30298 [(1050,63), (1045,119), (7315,314), (7342,370), (4060,512)] (by decide +kernel)
private theorem r30299 : OptReplay.Span certDb 30299 30300 :=
  OptReplay.advanceRup certDb 30299 [(25707,379), (25076,275), (29164,339), (7328,86), (29172,355), (1170,71), (26613,55), (6267,103), (13967,512)] (by decide +kernel)
private theorem r30300 : OptReplay.Span certDb 30300 30301 :=
  OptReplay.advanceRup certDb 30300 [(25076,275), (25707,379), (7345,126), (30298,111), (30299,23), (20045,371), (13950,362), (7342,118), (4365,355), (4415,315), (1046,103), (7315,62), (13967,54), (6219,512)] (by decide +kernel)
private theorem r30301 : OptReplay.Span certDb 30301 30302 :=
  OptReplay.advanceRup certDb 30301 [(7345,126), (30287,15), (30289,512)] (by decide +kernel)
private theorem r30302 : OptReplay.Span certDb 30302 30303 :=
  OptReplay.advanceRup certDb 30302 [(7291,30), (7345,126), (30290,363), (30099,55), (1055,95), (1059,7), (1052,103), (13967,354), (30301,111), (25631,87), (7328,338), (28940,275), (28619,119), (7342,370), (18292,71), (4032,323), (7319,512)] (by decide +kernel)
private theorem r30303 : OptReplay.Span certDb 30303 30304 :=
  OptReplay.advanceRup certDb 30303 [(29138,371), (7342,118), (6487,39), (28995,354), (7296,290), (3554,512)] (by decide +kernel)
private theorem r30304 : OptReplay.Span certDb 30304 30305 :=
  OptReplay.advanceRup certDb 30304 [(7328,86), (27314,274), (7077,63), (3603,315), (7315,512)] (by decide +kernel)
private theorem r30305 : OptReplay.Span certDb 30305 30306 :=
  OptReplay.advanceRup certDb 30305 [(30300,283), (7291,30), (30302,378), (28708,323), (27313,363), (7319,70), (30303,111), (30304,338), (3582,291), (3585,275), (7296,38), (13950,22), (7208,512)] (by decide +kernel)
private theorem r30306 : OptReplay.Span certDb 30306 30307 :=
  OptReplay.advanceRup certDb 30306 [(7345,126), (26553,299), (30188,39), (30214,258), (7296,290), (25125,512)] (by decide +kernel)
private theorem r30307 : OptReplay.Span certDb 30307 30308 :=
  OptReplay.advanceRup certDb 30307 [(29776,63), (7315,314), (708,291), (4056,371), (707,299), (7296,38), (7342,118), (6495,7), (30176,512)] (by decide +kernel)
private theorem r30308 : OptReplay.Span certDb 30308 30309 :=
  OptReplay.advanceRup certDb 30308 [(30023,283), (30306,378), (27312,322), (28728,259), (7328,86), (30307,274), (486,371), (4886,347), (3603,315), (26628,63), (7315,512)] (by decide +kernel)
private theorem r30309 : OptReplay.Span certDb 30309 30310 :=
  OptReplay.advanceRup certDb 30309 [(483,371), (5030,291), (5015,315), (7342,118), (7296,38), (7315,62), (6490,512)] (by decide +kernel)
private theorem r30310 : OptReplay.Span certDb 30310 30311 :=
  OptReplay.advanceRup certDb 30310 [(30023,283), (30306,378), (27312,322), (30309,339), (7328,86), (30308,70), (6728,47), (1171,7), (6479,119), (28713,371), (7342,512)] (by decide +kernel)
private theorem r30311 : OptReplay.Span certDb 30311 30312 :=
  OptReplay.advanceRup certDb 30311 [(27312,322), (486,275), (4061,299), (3487,291), (30176,39), (7296,512)] (by decide +kernel)
private theorem r30312 : OptReplay.Span certDb 30312 30313 :=
  OptReplay.advanceRup certDb 30312 [(6505,103), (6536,79), (7321,512)] (by decide +kernel)
private theorem r30313 : OptReplay.Span certDb 30313 30314 :=
  OptReplay.advanceRup certDb 30313 [(7328,86), (25632,7), (30312,119), (7342,370), (4065,259), (30311,512)] (by decide +kernel)
private theorem r30314 : OptReplay.Span certDb 30314 30315 :=
  OptReplay.advanceRup certDb 30314 [(483,371), (5030,291), (28206,22), (7342,118), (7296,38), (6576,512)] (by decide +kernel)
private theorem r30315 : OptReplay.Span certDb 30315 30316 :=
  OptReplay.advanceRup certDb 30315 [(664,287), (29896,359), (7459,262), (5077,327), (5096,279), (5094,295), (663,303), (628,343), (30297,366), (3752,375), (4225,319), (30305,306), (30023,283), (7291,30), (30306,378), (27312,322), (30310,111), (30314,339), (7328,86), (30313,70), (1170,23), (7077,63), (29139,275), (7315,314), (13950,362), (4412,512)] (by decide +kernel)
private theorem r30316 : OptReplay.Span certDb 30316 30317 :=
  OptReplay.advanceRup certDb 30316 [(30015,71), (23564,512)] (by decide +kernel)
private theorem r30317 : OptReplay.Span certDb 30317 30318 :=
  OptReplay.advanceRup certDb 30317 [(29335,7), (1224,23), (6310,87), (7272,512)] (by decide +kernel)
private theorem r30318 : OptReplay.Span certDb 30318 30319 :=
  OptReplay.advanceRup certDb 30318 [(7328,86), (20473,291), (6308,39), (7296,512)] (by decide +kernel)
private theorem r30319 : OptReplay.Span certDb 30319 30320 :=
  OptReplay.advanceRup certDb 30319 [(7319,322), (4410,259), (30317,31), (30318,338), (4387,299), (29165,23), (7288,62), (1057,47), (6222,119), (13942,6), (17282,512)] (by decide +kernel)
private theorem r30320 : OptReplay.Span certDb 30320 30321 :=
  OptReplay.advanceRup certDb 30320 [(6232,119), (18292,512)] (by decide +kernel)
private theorem r30321 : OptReplay.Span certDb 30321 30322 :=
  OptReplay.advanceRup certDb 30321 [(30319,70), (23560,63), (30320,31), (7288,22), (6894,103), (6217,119), (7210,39), (7299,512)] (by decide +kernel)
private theorem r30322 : OptReplay.Span certDb 30322 30323 :=
  OptReplay.advanceRup certDb 30322 [(7278,14), (30135,55), (30316,111), (7339,362), (30321,512)] (by decide +kernel)
private theorem r30323 : OptReplay.Span certDb 30323 30324 :=
  OptReplay.advanceRup certDb 30323 [(30273,259), (1080,119), (25742,7), (1051,47), (6243,87), (7342,370), (13942,298), (7328,338), (28693,512)] (by decide +kernel)
private theorem r30324 : OptReplay.Span certDb 30324 30325 :=
  OptReplay.advanceRup certDb 30324 [(7328,86), (30318,363), (6311,23), (6308,39), (1048,119), (13950,274), (7296,290), (7342,370), (23671,512)] (by decide +kernel)
private theorem r30325 : OptReplay.Span certDb 30325 30326 :=
  OptReplay.advanceRup certDb 30325 [(7319,322), (30324,338), (24629,275), (5017,315), (7315,62), (6326,23), (23622,55), (13950,362), (30321,512)] (by decide +kernel)
private theorem r30326 : OptReplay.Span certDb 30326 30327 :=
  OptReplay.advanceRup certDb 30326 [(5094,295), (664,287), (628,343), (7328,86), (28680,370), (27304,290), (6300,63), (4059,315), (7315,512)] (by decide +kernel)
private theorem r30327 : OptReplay.Span certDb 30327 30328 :=
  OptReplay.advanceRup certDb 30327 [(7278,14), (30144,298), (28490,315), (5036,275), (7315,62), (13950,22), (6326,512)] (by decide +kernel)
private theorem r30328 : OptReplay.Span certDb 30328 30329 :=
  OptReplay.advanceRup certDb 30328 [(4040,259), (4035,315), (3970,299), (7315,62), (13942,46), (1057,512)] (by decide +kernel)
private theorem r30329 : OptReplay.Span certDb 30329 30330 :=
  OptReplay.advanceRup certDb 30329 [(7278,14), (664,287), (29896,359), (7459,262), (5077,327), (5094,295), (628,343), (7345,126), (30322,366), (3752,375), (4225,319), (30323,111), (30325,70), (22137,7), (30326,338), (30327,362), (30328,371), (7342,118), (6560,63), (6228,47), (7315,314), (4390,259), (532,299), (13942,512)] (by decide +kernel)
private theorem r30330 : OptReplay.Span certDb 30330 30331 :=
  OptReplay.advanceRup certDb 30330 [(418,355), (27738,23), (30015,71), (7319,322), (3576,339), (3598,291), (3599,275), (7481,370), (16543,258), (3489,512)] (by decide +kernel)
private theorem r30331 : OptReplay.Span certDb 30331 30332 :=
  OptReplay.advanceRup certDb 30331 [(418,355), (7278,14), (30135,55), (30277,7), (30330,111), (7339,362), (20058,338), (23496,323), (417,299), (3517,331), (424,259), (7319,70), (13942,46), (6891,103), (24346,79), (13985,512)] (by decide +kernel)
private theorem r30332 : OptReplay.Span certDb 30332 30333 :=
  OptReplay.advanceRup certDb 30332 [(25742,7), (6751,55), (30330,512)] (by decide +kernel)
private theorem r30333 : OptReplay.Span certDb 30333 30334 :=
  OptReplay.advanceRup certDb 30333 [(7278,14), (23496,363), (3576,339), (3598,291), (3599,275), (7328,86), (7296,38), (13950,22), (7099,512)] (by decide +kernel)
private theorem r30334 : OptReplay.Span certDb 30334 30335 :=
  OptReplay.advanceRup certDb 30334 [(30315,267), (7278,14), (664,287), (29896,359), (7459,262), (5077,327), (5096,279), (5094,295), (628,343), (30329,378), (426,315), (30331,366), (3752,375), (4225,319), (7315,62), (30332,111), (30333,323), (7319,70), (1193,39), (6560,119), (7296,290), (7342,370), (3500,512)] (by decide +kernel)
private theorem r30335 : OptReplay.Span certDb 30335 30336 :=
  OptReplay.advanceRup certDb 30335 [(7278,14), (29335,7), (664,287), (29896,359), (7459,262), (5094,295), (628,343), (7345,126), (6256,111), (30317,70), (25631,87), (6336,47), (6338,39), (6232,119), (30320,54), (7328,338), (7296,290), (30140,366), (22087,259), (3752,375), (7452,354), (13942,298), (7342,370), (3994,512)] (by decide +kernel)
private theorem r30336 : OptReplay.Span certDb 30336 30337 :=
  OptReplay.advanceRup certDb 30336 [(29335,7), (26679,95), (1080,119), (6748,71), (7319,322), (25399,274), (28710,512)] (by decide +kernel)
private theorem r30337 : OptReplay.Span certDb 30337 30338 :=
  OptReplay.advanceRup certDb 30337 [(23496,323), (416,315), (7319,70), (7472,274), (7083,87), (3514,339), (7328,512)] (by decide +kernel)
private theorem r30338 : OptReplay.Span certDb 30338 30339 :=
  OptReplay.advanceRup certDb 30338 [(29335,7), (26679,95), (1224,23), (7319,322), (7272,86), (28710,118), (6547,512)] (by decide +kernel)
private theorem r30339 : OptReplay.Span certDb 30339 30340 :=
  OptReplay.advanceRup certDb 30339 [(30315,267), (7278,14), (664,287), (29896,359), (7459,262), (5077,327), (5094,295), (628,343), (30334,283), (7291,30), (1224,23), (30335,378), (30336,111), (30337,363), (7339,366), (3752,375), (4225,319), (13950,274), (30338,70), (7198,63), (7083,87), (7209,39), (7315,314), (7328,338), (7296,290), (3578,512)] (by decide +kernel)
private theorem r30340 : OptReplay.Span certDb 30340 30341 :=
  OptReplay.advanceRup certDb 30340 [(7278,14), (664,287), (29896,359), (7459,262), (5077,327), (5094,295), (628,343), (7345,126), (30329,283), (7291,30), (29945,299), (30249,259), (30214,512)] (by decide +kernel)
private theorem r30341 : OptReplay.Span certDb 30341 30342 :=
  OptReplay.advanceRup certDb 30341 [(30254,258), (30244,126), (30249,512)] (by decide +kernel)
private theorem r30342 : OptReplay.Span certDb 30342 30343 :=
  OptReplay.advanceRup certDb 30342 [(29137,271), (23244,18), (7041,3), (27222,115), (25623,27), (27883,83), (1158,67), (7038,35), (6415,123), (30264,310), (628,343), (664,287), (30284,383), (29896,359), (7459,262), (5094,295), (5077,327), (30315,267), (7278,14), (30339,306), (30340,378), (30236,283), (7291,30), (29335,7), (1224,23), (26679,95), (30336,111), (30341,366), (3752,375), (28206,339), (7328,86), (6547,119), (30073,259), (26626,331), (30253,512)] (by decide +kernel)
private theorem r30343 : OptReplay.Span certDb 30343 30344 :=
  OptReplay.advanceRup certDb 30343 [(7312,54), (674,331), (30080,338), (4039,371), (5023,323), (7319,70), (30050,354), (6743,39), (6486,119), (4684,291), (29441,302), (13971,358), (7342,374), (3777,512)] (by decide +kernel)
private theorem r30344 : OptReplay.Span certDb 30344 30345 :=
  OptReplay.advanceRup certDb 30344 [(7312,54), (30343,366), (27535,303), (16956,351), (4231,287), (4229,295), (28689,359), (7515,374), (7487,318), (29460,354), (4682,299), (4668,323), (7305,46), (7319,70), (6742,512)] (by decide +kernel)
private theorem r30345 : OptReplay.Span certDb 30345 30346 :=
  OptReplay.advanceRup certDb 30345 [(7339,362), (4365,355), (29451,358), (29666,287), (4536,303), (29433,512)] (by decide +kernel)
private theorem r30346 : OptReplay.Span certDb 30346 30347 :=
  OptReplay.advanceRup certDb 30346 [(25079,307), (7312,54), (25076,275), (30344,111), (30345,366), (27535,303), (16956,351), (4231,287), (4229,295), (28689,359), (7515,374), (7487,318), (29460,354), (4682,299), (4668,323), (29172,338), (7305,46), (7319,70), (7202,7), (28948,30), (29462,126), (6329,512)] (by decide +kernel)
private theorem r30347 : OptReplay.Span certDb 30347 30348 :=
  OptReplay.advanceRup certDb 30347 [(30342,43), (7307,122), (29356,383), (23543,99), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (25076,275), (25079,307), (7312,54), (29405,262), (30346,326), (547,359), (505,367), (5084,287), (5080,303), (681,295), (29535,299), (23113,371), (7305,46), (29536,103), (23654,23), (1212,39), (1185,79), (27607,15), (7336,354), (29537,31), (7282,94), (4684,291), (6529,119), (13971,512)] (by decide +kernel)
private theorem r30348 : OptReplay.Span certDb 30348 30349 :=
  OptReplay.advanceRup certDb 30348 [(7291,30), (7312,54), (6744,71), (6492,119), (6757,47), (7319,322), (23548,275), (29148,259), (7472,314), (7452,354), (4000,371), (5230,299), (568,291), (7342,374), (7305,302), (29534,358), (3777,512)] (by decide +kernel)
private theorem r30349 : OptReplay.Span certDb 30349 30350 :=
  OptReplay.advanceRup certDb 30349 [(2608,443), (25316,445), (1245,512)] (by decide +kernel)
private theorem r30350 : OptReplay.Span certDb 30350 30351 :=
  OptReplay.advanceRup certDb 30350 [(1257,482), (28486,451), (28559,411), (1236,412), (30349,459), (7541,394), (158,491), (2624,419), (1260,492), (8893,436), (1884,512)] (by decide +kernel)
private theorem r30351 : OptReplay.Span certDb 30351 30352 :=
  OptReplay.advanceRup certDb 30351 [(28486,451), (21381,466), (27415,427), (22399,507), (148,491), (27944,411), (24205,419), (18179,512)] (by decide +kernel)
private theorem r30352 : OptReplay.Span certDb 30352 30353 :=
  OptReplay.advanceRup certDb 30352 [(3074,425), (29830,256), (7488,296), (29832,512)] (by decide +kernel)
private theorem r30353 : OptReplay.Span certDb 30353 30354 :=
  OptReplay.advanceRup certDb 30353 [(828,237), (838,181), (5677,197), (7434,232), (7400,176), (881,201), (5887,225), (14071,512)] (by decide +kernel)
private theorem r30354 : OptReplay.Span certDb 30354 30355 :=
  OptReplay.advanceRup certDb 30354 [(832,213), (834,141), (779,253), (1252,214), (7419,208), (7359,136), (30353,149), (1234,150), (822,247), (954,183), (8904,222), (7401,176), (768,255), (5796,239), (7443,248), (7435,232), (5500,512)] (by decide +kernel)
private theorem r30355 : OptReplay.Span certDb 30355 30356 :=
  OptReplay.advanceRup certDb 30355 [(931,189), (19300,191), (1246,512)] (by decide +kernel)
private theorem r30356 : OptReplay.Span certDb 30356 30357 :=
  OptReplay.advanceRup certDb 30356 [(967,201), (5887,225), (14071,512)] (by decide +kernel)
private theorem r30357 : OptReplay.Span certDb 30357 30358 :=
  OptReplay.advanceRup certDb 30357 [(7401,182), (7400,180), (823,247), (6039,223), (19345,512)] (by decide +kernel)
private theorem r30358 : OptReplay.Span certDb 30358 30359 :=
  OptReplay.advanceRup certDb 30358 [(930,205), (935,165), (936,157), (876,237), (1043,133), (1249,206), (1240,166), (21800,228), (30355,197), (30357,176), (30356,209), (7420,214), (7419,212), (6101,191), (6053,189), (1246,512)] (by decide +kernel)
private theorem r30359 : OptReplay.Span certDb 30359 30360 :=
  OptReplay.advanceRup certDb 30359 [(5887,225), (7430,228), (19113,237), (30356,196), (900,165), (30355,167), (1240,512)] (by decide +kernel)
private theorem r30360 : OptReplay.Span certDb 30360 30361 :=
  OptReplay.advanceRup certDb 30360 [(7401,182), (7400,180), (954,215), (963,213), (1252,512)] (by decide +kernel)
private theorem r30361 : OptReplay.Span certDb 30361 30362 :=
  OptReplay.advanceRup certDb 30361 [(30358,141), (7359,136), (886,169), (887,145), (7370,150), (30360,176), (30359,209), (7420,214), (7419,212), (822,247), (954,183), (963,181), (6058,165), (6053,189), (16471,230), (14053,206), (1246,190), (5949,512)] (by decide +kernel)
private theorem r30362 : OptReplay.Span certDb 30362 30363 :=
  OptReplay.advanceRup certDb 30362 [(30361,233), (7434,236), (19113,229), (5859,165), (5854,205), (5851,213), (1258,230), (1240,166), (1249,206), (1252,214), (5939,512)] (by decide +kernel)
private theorem r30363 : OptReplay.Span certDb 30363 30364 :=
  OptReplay.advanceRup certDb 30363 [(7401,182), (7400,180), (954,215), (1001,191), (1252,212), (1246,188), (6051,512)] (by decide +kernel)
private theorem r30364 : OptReplay.Span certDb 30364 30365 :=
  OptReplay.advanceRup certDb 30364 [(1234,150), (7420,214), (7419,212), (786,253), (926,205), (1249,206), (5940,231), (6103,191), (6104,159), (1258,228), (1246,188), (8877,132), (19113,237), (8637,141), (7365,512)] (by decide +kernel)
private theorem r30365 : OptReplay.Span certDb 30365 30366 :=
  OptReplay.advanceRup certDb 30365 [(30354,245), (30362,149), (1234,150), (30363,176), (30364,208), (972,145), (30359,233), (14022,140), (7435,238), (7434,236), (935,165), (19113,229), (1240,166), (1258,230), (5792,512)] (by decide +kernel)
private theorem r30366 : OptReplay.Span certDb 30366 30367 :=
  OptReplay.advanceRup certDb 30366 [(804,249), (5900,145), (5899,169), (7443,254), (7370,150), (5341,239), (769,191), (14055,512)] (by decide +kernel)
private theorem r30367 : OptReplay.Span certDb 30367 30368 :=
  OptReplay.advanceRup certDb 30367 [(7419,212), (29796,245), (14075,248), (799,225), (7430,228), (5970,512)] (by decide +kernel)
private theorem r30368 : OptReplay.Span certDb 30368 30369 :=
  OptReplay.advanceRup certDb 30368 [(30366,209), (7420,214), (915,207), (768,255), (1249,204), (30367,149), (7443,248), (1234,150), (801,169), (954,183), (14053,512)] (by decide +kernel)
private theorem r30369 : OptReplay.Span certDb 30369 30370 :=
  OptReplay.advanceRup certDb 30369 [(7508,456), (21381,466), (27415,427), (22399,507), (26027,473), (7516,344), (30352,449), (7502,320), (29411,265), (621,313), (28574,337), (622,289), (26028,377), (29511,305), (28468,257), (7489,296), (7524,504), (25081,433), (4458,361), (26031,393), (28573,465), (61,481), (1657,489), (26029,425), (21397,416), (29831,353), (1640,497), (7449,280), (4921,273), (30365,221), (1255,222), (7426,216), (30368,233), (7435,238), (7434,236), (19113,229), (1258,230), (763,255), (5776,215), (7443,248), (7420,208), (804,512)] (by decide +kernel)
private theorem r30370 : OptReplay.Span certDb 30370 30371 :=
  OptReplay.advanceRup certDb 30370 [(29603,145), (7370,150), (30360,176), (971,169), (5500,249), (7443,254), (5341,239), (769,191), (14055,512)] (by decide +kernel)
private theorem r30371 : OptReplay.Span certDb 30371 30372 :=
  OptReplay.advanceRup certDb 30371 [(971,169), (5500,249), (7443,254), (5341,239), (769,191), (14055,512)] (by decide +kernel)
private theorem r30372 : OptReplay.Span certDb 30372 30373 :=
  OptReplay.advanceRup certDb 30372 [(30370,149), (1234,150), (30371,177), (7401,182), (7400,180), (954,215), (6040,207), (1252,212), (1249,204), (958,512)] (by decide +kernel)
private theorem r30373 : OptReplay.Span certDb 30373 30374 :=
  OptReplay.advanceRup certDb 30373 [(30372,209), (7420,214), (7419,212), (915,207), (768,255), (1249,204), (7443,248), (958,181), (801,169), (7400,176), (14053,182), (5508,145), (954,151), (7370,512)] (by decide +kernel)
private theorem r30374 : OptReplay.Span certDb 30374 30375 :=
  OptReplay.advanceRup certDb 30374 [(21378,256), (21381,466), (27415,427), (22399,507), (7516,472), (24979,449), (242,393), (7502,320), (29705,497), (29411,265), (578,353), (658,337), (27489,377), (693,289), (26490,273), (27315,305), (7522,368), (7462,280), (7489,296), (7524,504), (4091,361), (5245,313), (28573,465), (28495,433), (1670,481), (1645,489), (30365,221), (1255,222), (30373,233), (7435,238), (7434,236), (19113,229), (1258,230), (7430,224), (763,255), (5778,167), (5776,215), (7443,248), (7381,160), (7420,208), (5517,512)] (by decide +kernel)
private theorem r30375 : OptReplay.Span certDb 30375 30376 :=
  OptReplay.advanceRup certDb 30375 [(21381,466), (27415,427), (22399,507), (7508,456), (30369,385), (21378,256), (30374,344), (28468,321), (7502,448), (26488,273), (7470,400), (3073,425), (2139,497), (7488,296), (7522,368), (4127,512)] (by decide +kernel)
private theorem r30376 : OptReplay.Span certDb 30376 30377 :=
  OptReplay.advanceRup certDb 30376 [(21381,466), (27415,427), (22399,507), (29520,321), (7502,448), (26481,401), (29513,433), (2840,409), (243,441), (7546,512)] (by decide +kernel)
private theorem r30377 : OptReplay.Span certDb 30377 30378 :=
  OptReplay.advanceRup certDb 30377 [(21381,466), (27415,427), (22399,507), (30376,473), (7516,344), (618,321), (29822,424), (7502,448), (29517,512)] (by decide +kernel)
private theorem r30378 : OptReplay.Span certDb 30378 30379 :=
  OptReplay.advanceRup certDb 30378 [(1257,482), (28486,451), (21381,466), (27415,427), (22399,507), (27290,490), (20086,444), (25668,418), (2623,395), (2343,443), (23642,437), (23650,493), (17969,469), (1958,405), (25088,389), (1959,397), (30375,328), (30377,385), (21378,256), (29419,321), (26033,345), (7502,448), (7516,472), (29422,265), (24979,457), (25636,489), (14096,408), (248,393), (2839,401), (23599,505), (7470,272), (14095,368), (7524,376), (3638,512)] (by decide +kernel)
private theorem r30379 : OptReplay.Span certDb 30379 30380 :=
  OptReplay.advanceRup certDb 30379 [(25667,468), (23034,492), (28635,421), (23508,512)] (by decide +kernel)
private theorem r30380 : OptReplay.Span certDb 30380 30381 :=
  OptReplay.advanceRup certDb 30380 [(538,361), (29419,257), (22091,313), (24080,337), (22399,507), (7524,504), (7511,368), (7490,296), (1708,401), (4152,273), (7470,512)] (by decide +kernel)
private theorem r30381 : OptReplay.Span certDb 30381 30382 :=
  OptReplay.advanceRup certDb 30381 [(30380,376), (3616,369), (3715,297), (7522,496), (7488,424), (2118,512)] (by decide +kernel)
private theorem r30382 : OptReplay.Span certDb 30382 30383 :=
  OptReplay.advanceRup certDb 30382 [(21381,466), (27415,427), (7516,472), (26027,457), (7508,328), (30381,321), (7502,448), (26481,401), (29513,433), (2840,409), (243,441), (7546,512)] (by decide +kernel)
private theorem r30383 : OptReplay.Span certDb 30383 30384 :=
  OptReplay.advanceRup certDb 30383 [(954,151), (949,207), (7370,144), (1249,204), (887,137), (930,141), (7359,512)] (by decide +kernel)
private theorem r30384 : OptReplay.Span certDb 30384 30385 :=
  OptReplay.advanceRup certDb 30384 [(6058,165), (6053,189), (1240,166), (1246,190), (999,512)] (by decide +kernel)
private theorem r30385 : OptReplay.Span certDb 30385 30386 :=
  OptReplay.advanceRup certDb 30385 [(30383,215), (1252,212), (926,205), (1249,206), (30384,149), (889,231), (975,175), (1234,150), (1258,228), (8894,180), (824,247), (6040,223), (19345,512)] (by decide +kernel)
private theorem r30386 : OptReplay.Span certDb 30386 30387 :=
  OptReplay.advanceRup certDb 30386 [(7420,214), (7419,212), (832,245), (926,205), (30364,148), (1249,206), (6058,165), (6053,189), (1240,166), (1246,190), (6101,512)] (by decide +kernel)
private theorem r30387 : OptReplay.Span certDb 30387 30388 :=
  OptReplay.advanceRup certDb 30387 [(30385,183), (30359,177), (7401,512)] (by decide +kernel)
private theorem r30388 : OptReplay.Span certDb 30388 30389 :=
  OptReplay.advanceRup certDb 30388 [(30386,208), (30387,233), (7435,238), (7434,236), (19113,229), (1258,230), (7430,224), (763,255), (7443,248), (5516,177), (5518,145), (5517,161), (7401,182), (7370,150), (7381,166), (5825,512)] (by decide +kernel)
private theorem r30389 : OptReplay.Span certDb 30389 30390 :=
  OptReplay.advanceRup certDb 30389 [(30366,209), (7420,214), (915,207), (768,255), (7443,248), (801,169), (5497,161), (14053,182), (7381,166), (6030,512)] (by decide +kernel)
private theorem r30390 : OptReplay.Span certDb 30390 30391 :=
  OptReplay.advanceRup certDb 30390 [(21381,466), (27415,427), (22399,507), (7502,320), (618,329), (621,313), (28574,337), (622,289), (29511,305), (7508,456), (7489,296), (7478,416), (25786,377), (26027,473), (4458,361), (26031,393), (3096,409), (2443,489), (2950,465), (7524,504), (7476,280), (61,481), (4921,273), (30388,221), (1255,222), (7426,216), (30389,233), (7435,238), (7434,236), (19113,229), (1258,230), (763,255), (5776,215), (7443,248), (7420,208), (804,512)] (by decide +kernel)
private theorem r30391 : OptReplay.Span certDb 30391 30392 :=
  OptReplay.advanceRup certDb 30391 [(3078,409), (1727,505), (7476,280), (7524,376), (26664,512)] (by decide +kernel)
private theorem r30392 : OptReplay.Span certDb 30392 30393 :=
  OptReplay.advanceRup certDb 30392 [(5500,249), (5910,185), (7442,252), (7404,188), (787,512)] (by decide +kernel)
private theorem r30393 : OptReplay.Span certDb 30393 30394 :=
  OptReplay.advanceRup certDb 30393 [(954,151), (949,207), (953,175), (1234,148), (1249,204), (7391,168), (6062,189), (884,185), (7404,512)] (by decide +kernel)
private theorem r30394 : OptReplay.Span certDb 30394 30395 :=
  OptReplay.advanceRup certDb 30394 [(30392,177), (7401,182), (30393,215), (1252,212), (786,253), (30384,149), (7442,248), (7369,144), (5501,512)] (by decide +kernel)
private theorem r30395 : OptReplay.Span certDb 30395 30396 :=
  OptReplay.advanceRup certDb 30395 [(30386,208), (30394,233), (7435,238), (7434,236), (19113,229), (1258,230), (7430,224), (856,199), (7409,192), (969,145), (909,161), (7369,148), (7380,164), (5859,512)] (by decide +kernel)
private theorem r30396 : OptReplay.Span certDb 30396 30397 :=
  OptReplay.advanceRup certDb 30396 [(938,193), (5900,145), (7409,198), (7369,148), (29498,512)] (by decide +kernel)
private theorem r30397 : OptReplay.Span certDb 30397 30398 :=
  OptReplay.advanceRup certDb 30397 [(30396,209), (7420,214), (7419,212), (916,199), (7409,192), (943,161), (883,145), (878,225), (7380,164), (7369,148), (7430,228), (5976,512)] (by decide +kernel)
private theorem r30398 : OptReplay.Span certDb 30398 30399 :=
  OptReplay.advanceRup certDb 30398 [(26481,401), (7470,272), (4120,369), (7522,496), (2072,489), (2112,473), (4911,305), (4457,361), (616,337), (278,465), (200,481), (22399,507), (29513,433), (29649,393), (7558,424), (19060,505), (357,417), (3139,441), (7524,376), (3686,297), (30395,221), (1255,222), (7426,216), (30397,233), (7435,238), (7434,236), (19113,229), (1258,230), (856,199), (5776,215), (7409,192), (7420,208), (938,512)] (by decide +kernel)
private theorem r30399 : OptReplay.Span certDb 30399 30400 :=
  OptReplay.advanceRup certDb 30399 [(30398,320), (618,512)] (by decide +kernel)
private theorem r30400 : OptReplay.Span certDb 30400 30401 :=
  OptReplay.advanceRup certDb 30400 [(21381,466), (27415,427), (22399,507), (30382,344), (30390,448), (26481,401), (7470,272), (26488,257), (30391,457), (7508,328), (30399,512)] (by decide +kernel)
private theorem r30401 : OptReplay.Span certDb 30401 30402 :=
  OptReplay.advanceRup certDb 30401 [(768,255), (7443,248), (5501,145), (5500,177), (7370,150), (7401,182), (954,512)] (by decide +kernel)
private theorem r30402 : OptReplay.Span certDb 30402 30403 :=
  OptReplay.advanceRup certDb 30402 [(972,145), (30371,151), (7370,512)] (by decide +kernel)
private theorem r30403 : OptReplay.Span certDb 30403 30404 :=
  OptReplay.advanceRup certDb 30403 [(974,145), (808,249), (7370,150), (7443,254), (5371,512)] (by decide +kernel)
private theorem r30404 : OptReplay.Span certDb 30404 30405 :=
  OptReplay.advanceRup certDb 30404 [(30401,215), (1252,212), (30402,177), (7401,182), (30403,129), (7346,132), (965,149), (961,197), (1234,150), (1001,191), (6040,207), (5371,255), (1246,188), (1249,204), (7443,248), (5861,237), (799,225), (5498,201), (14071,512)] (by decide +kernel)
private theorem r30405 : OptReplay.Span certDb 30405 30406 :=
  OptReplay.advanceRup certDb 30405 [(30404,209), (7420,214), (7419,212), (915,207), (768,255), (1249,204), (7443,248), (801,169), (799,225), (14053,182), (7430,228), (954,151), (5970,149), (1234,512)] (by decide +kernel)
private theorem r30406 : OptReplay.Span certDb 30406 30407 :=
  OptReplay.advanceRup certDb 30406 [(21378,256), (7502,320), (29419,329), (28468,345), (578,353), (658,337), (27489,377), (693,289), (26490,273), (28492,265), (7508,456), (7516,472), (7524,504), (7511,368), (27449,305), (7462,280), (242,393), (28573,465), (1670,481), (1645,489), (5245,313), (4093,361), (30388,221), (1255,222), (30405,233), (7435,238), (7434,236), (19113,229), (1258,230), (7430,224), (763,255), (5778,167), (5776,215), (7443,248), (7381,160), (7420,208), (5517,512)] (by decide +kernel)
private theorem r30407 : OptReplay.Span certDb 30407 30408 :=
  OptReplay.advanceRup certDb 30407 [(22399,507), (24979,473), (7516,344), (26488,273), (7470,400), (3073,425), (2139,497), (7488,296), (7522,368), (4127,512)] (by decide +kernel)
private theorem r30408 : OptReplay.Span certDb 30408 30409 :=
  OptReplay.advanceRup certDb 30408 [(5499,249), (970,129), (878,225), (7442,252), (7346,132), (7430,228), (785,512)] (by decide +kernel)
private theorem r30409 : OptReplay.Span certDb 30409 30410 :=
  OptReplay.advanceRup certDb 30409 [(920,191), (917,207), (916,215), (921,167), (1246,188), (1249,204), (1252,212), (1240,164), (6117,512)] (by decide +kernel)
private theorem r30410 : OptReplay.Span certDb 30410 30411 :=
  OptReplay.advanceRup certDb 30410 [(883,145), (879,201), (878,225), (30408,209), (7369,148), (7415,204), (7430,228), (7419,212), (5970,512)] (by decide +kernel)
private theorem r30411 : OptReplay.Span certDb 30411 30412 :=
  OptReplay.advanceRup certDb 30411 [(23543,99), (1257,482), (28486,451), (29184,107), (23244,18), (7307,122), (27245,34), (7037,51), (27222,115), (25623,27), (27883,83), (30350,403), (22399,507), (21381,466), (27415,427), (1242,428), (30351,459), (30378,411), (21383,442), (1236,412), (7541,394), (30379,436), (323,445), (1965,397), (1966,389), (1884,493), (342,405), (341,421), (93,469), (1260,490), (2351,419), (30400,385), (21378,256), (30406,448), (30407,457), (7508,328), (26033,345), (29419,321), (7516,472), (243,441), (244,417), (25636,489), (7478,288), (737,297), (5044,337), (5189,305), (5196,281), (4482,361), (7488,424), (7476,408), (1698,505), (2817,465), (2839,401), (2632,481), (30395,221), (1255,222), (30409,199), (7409,192), (30410,233), (7435,238), (7434,236), (19113,229), (1258,230), (7430,224), (5779,159), (5776,215), (7377,152), (7420,208), (6006,512)] (by decide +kernel)
private theorem r30412 : OptReplay.Span certDb 30412 30413 :=
  OptReplay.advanceRup certDb 30412 [(28486,451), (25389,402), (26495,394), (111,512)] (by decide +kernel)
private theorem r30413 : OptReplay.Span certDb 30413 30414 :=
  OptReplay.advanceRup certDb 30413 [(26553,299), (25619,323), (7305,302), (7319,326), (27535,367), (5072,319), (13983,512)] (by decide +kernel)
private theorem r30414 : OptReplay.Span certDb 30414 30415 :=
  OptReplay.advanceRup certDb 30414 [(4676,355), (29675,512)] (by decide +kernel)
private theorem r30415 : OptReplay.Span certDb 30415 30416 :=
  OptReplay.advanceRup certDb 30415 [(27312,322), (7267,262), (4536,359), (5101,279), (7336,354), (4678,275), (3537,339), (16543,512)] (by decide +kernel)
private theorem r30416 : OptReplay.Span certDb 30416 30417 :=
  OptReplay.advanceRup certDb 30416 [(30414,299), (29687,359), (7336,512)] (by decide +kernel)
private theorem r30417 : OptReplay.Span certDb 30417 30418 :=
  OptReplay.advanceRup certDb 30417 [(1201,55), (7312,306), (7088,7), (7087,23), (1193,71), (6304,127), (21520,15), (7273,30), (7278,266), (7085,47), (30413,378), (30414,299), (7305,302), (30416,354), (4680,259), (7267,262), (30415,326), (5080,512)] (by decide +kernel)
private theorem r30418 : OptReplay.Span certDb 30418 30419 :=
  OptReplay.advanceRup certDb 30418 [(29857,266), (4676,355), (29675,512)] (by decide +kernel)
private theorem r30419 : OptReplay.Span certDb 30419 30420 :=
  OptReplay.advanceRup certDb 30419 [(30418,299), (30413,378), (4358,355), (3530,259), (29687,359), (29763,512)] (by decide +kernel)
private theorem r30420 : OptReplay.Span certDb 30420 30421 :=
  OptReplay.advanceRup certDb 30420 [(6304,127), (1201,55), (1193,71), (7087,23), (7312,306), (30417,102), (6698,111), (6873,47), (30418,299), (7305,302), (27535,367), (7339,362), (30419,267), (29890,338), (651,275), (4386,323), (13939,262), (7319,326), (5080,512)] (by decide +kernel)
private theorem r30421 : OptReplay.Span certDb 30421 30422 :=
  OptReplay.advanceRup certDb 30421 [(547,359), (505,367), (5084,287), (29535,512)] (by decide +kernel)
private theorem r30422 : OptReplay.Span certDb 30422 30423 :=
  OptReplay.advanceRup certDb 30422 [(1158,67), (27222,115), (25623,27), (27883,83), (23244,18), (7037,51), (7041,3), (29137,271), (30342,43), (23543,99), (7307,122), (29356,383), (30420,63), (30418,307), (7312,54), (29405,262), (1172,47), (6306,127), (7090,15), (7078,71), (7309,110), (7278,266), (30421,327), (7319,322), (30344,283), (23548,275), (5230,315), (7472,512)] (by decide +kernel)
private theorem r30423 : OptReplay.Span certDb 30423 30424 :=
  OptReplay.advanceRup certDb 30423 [(94,405), (93,437), (29948,445), (23041,512)] (by decide +kernel)
private theorem r30424 : OptReplay.Span certDb 30424 30425 :=
  OptReplay.advanceRup certDb 30424 [(29843,359), (4944,287), (4216,367), (29535,512)] (by decide +kernel)
private theorem r30425 : OptReplay.Span certDb 30425 30426 :=
  OptReplay.advanceRup certDb 30425 [(30342,43), (23543,99), (7307,122), (29356,383), (1158,67), (27222,115), (25623,27), (27883,83), (23244,18), (7037,51), (7041,3), (29137,271), (30418,307), (29405,262), (7312,54), (30421,327), (30424,343), (30422,87), (7328,338), (5037,283), (5021,323), (30139,363), (7319,70), (6743,111), (7203,31), (7339,366), (7291,286), (4231,512)] (by decide +kernel)
private theorem r30426 : OptReplay.Span certDb 30426 30427 :=
  OptReplay.advanceRup certDb 30426 [(7090,87), (7250,23), (25129,7), (7272,70), (6760,111), (4387,363), (24629,275), (7339,366), (30120,286), (4231,512)] (by decide +kernel)
private theorem r30427 : OptReplay.Span certDb 30427 30428 :=
  OptReplay.advanceRup certDb 30427 [(647,331), (7339,362), (13985,354), (30139,282), (4360,512)] (by decide +kernel)
private theorem r30428 : OptReplay.Span certDb 30428 30429 :=
  OptReplay.advanceRup certDb 30428 [(4231,287), (27609,283), (7291,512)] (by decide +kernel)
private theorem r30429 : OptReplay.Span certDb 30429 30430 :=
  OptReplay.advanceRup certDb 30429 [(7154,79), (7248,31), (6760,111), (1132,103), (1088,119), (1201,63), (652,259), (28490,315), (7315,318), (30426,323), (28504,371), (7342,374), (30428,367), (7339,362), (30427,326), (30139,282), (4360,355), (547,359), (7336,512)] (by decide +kernel)
private theorem r30430 : OptReplay.Span certDb 30430 30431 :=
  OptReplay.advanceRup certDb 30430 [(30342,43), (7307,122), (29356,383), (23543,99), (29137,271), (23244,18), (7041,3), (7037,51), (27222,115), (25623,27), (27883,83), (1158,67), (30418,307), (7312,54), (29405,262), (1132,103), (30425,267), (7278,14), (6760,111), (7248,31), (7090,87), (30429,339), (7328,342), (29843,359), (4944,287), (4216,367), (7336,354), (7291,282), (7339,362), (4360,512)] (by decide +kernel)
private theorem r30431 : OptReplay.Span certDb 30431 30432 :=
  OptReplay.advanceRup certDb 30431 [(7458,278), (7267,6), (25263,375), (6495,119), (7342,512)] (by decide +kernel)
private theorem r30432 : OptReplay.Span certDb 30432 30433 :=
  OptReplay.advanceRup certDb 30432 [(22399,507), (357,417), (3095,401), (26029,505), (14110,312), (7470,272), (25226,377), (4111,369), (4894,337), (16833,512)] (by decide +kernel)
private theorem r30433 : OptReplay.Span certDb 30433 30434 :=
  OptReplay.advanceRup certDb 30433 [(21381,466), (27415,427), (29774,344), (29806,352), (29802,257), (29708,496), (29775,473), (30432,425), (29779,369), (25790,265), (29780,392), (23271,512)] (by decide +kernel)
private theorem r30434 : OptReplay.Span certDb 30434 30435 :=
  OptReplay.advanceRup certDb 30434 [(21381,466), (27415,427), (29774,344), (29806,352), (29802,257), (29708,496), (29775,473), (30433,464), (66,505), (281,425), (27381,401), (2950,417), (29779,369), (7470,272), (14110,312), (29800,264), (4926,512)] (by decide +kernel)
private theorem r30435 : OptReplay.Span certDb 30435 30436 :=
  OptReplay.advanceRup certDb 30435 [(1257,482), (28486,451), (21381,466), (27415,427), (7508,456), (29774,344), (22399,507), (8893,418), (25667,410), (2616,443), (2623,395), (29806,352), (29802,257), (29708,496), (29775,473), (30434,320), (29725,393), (26028,377), (621,313), (28574,337), (622,289), (29511,305), (4095,369), (4694,281), (4695,265), (29732,409), (25077,433), (29810,417), (21408,400), (21397,424), (3095,512)] (by decide +kernel)
private theorem r30436 : OptReplay.Span certDb 30436 30437 :=
  OptReplay.advanceRup certDb 30436 [(241,409), (2831,425), (117,465), (7476,280), (7488,296), (21391,304), (4928,512)] (by decide +kernel)
private theorem r30437 : OptReplay.Span certDb 30437 30438 :=
  OptReplay.advanceRup certDb 30437 [(29774,344), (22399,507), (7488,296), (22779,313), (29804,352), (21391,304), (19864,337), (23534,377), (4928,281), (4125,369), (29732,409), (7476,512)] (by decide +kernel)
private theorem r30438 : OptReplay.Span certDb 30438 30439 :=
  OptReplay.advanceRup certDb 30438 [(3094,409), (357,417), (3095,401), (7476,280), (7478,288), (7470,272), (22365,352), (4711,337), (19162,512)] (by decide +kernel)
private theorem r30439 : OptReplay.Span certDb 30439 30440 :=
  OptReplay.advanceRup certDb 30439 [(241,409), (30436,497), (7476,280), (7522,368), (29708,256), (4129,512)] (by decide +kernel)
private theorem r30440 : OptReplay.Span certDb 30440 30441 :=
  OptReplay.advanceRup certDb 30440 [(2950,417), (2952,409), (7478,288), (7476,280), (4933,512)] (by decide +kernel)
private theorem r30441 : OptReplay.Span certDb 30441 30442 :=
  OptReplay.advanceRup certDb 30441 [(7508,456), (1257,482), (28486,451), (30350,403), (21381,466), (27415,427), (29774,344), (30435,436), (321,445), (1883,493), (1245,442), (20086,411), (1260,490), (2342,419), (30438,425), (7488,296), (30439,473), (30440,465), (30437,320), (21391,304), (29511,512)] (by decide +kernel)
private theorem r30442 : OptReplay.Span certDb 30442 30443 :=
  OptReplay.advanceRup certDb 30442 [(29410,377), (14116,296), (738,265), (5282,281), (7462,512)] (by decide +kernel)
private theorem r30443 : OptReplay.Span certDb 30443 30444 :=
  OptReplay.advanceRup certDb 30443 [(20086,444), (20094,512)] (by decide +kernel)
private theorem r30444 : OptReplay.Span certDb 30444 30445 :=
  OptReplay.advanceRup certDb 30444 [(21378,256), (7516,472), (25748,353), (242,393), (241,409), (29705,497), (7522,368), (29777,424), (2826,441), (2830,417), (162,489), (30442,313), (7500,442), (30443,411), (1236,412), (25667,436), (7476,280), (1884,493), (4172,289), (1260,490), (7478,418), (2342,512)] (by decide +kernel)
private theorem r30445 : OptReplay.Span certDb 30445 30446 :=
  OptReplay.advanceRup certDb 30445 [(21378,256), (28468,321), (21381,466), (27415,427), (242,393), (29705,497), (7522,368), (4098,353), (29777,424), (4130,273), (276,465), (14087,512)] (by decide +kernel)
private theorem r30446 : OptReplay.Span certDb 30446 30447 :=
  OptReplay.advanceRup certDb 30446 [(21378,256), (28468,321), (21381,466), (27415,427), (7488,296), (29807,361), (4925,313), (7503,352), (7500,440), (14110,416), (29801,464), (2947,512)] (by decide +kernel)
private theorem r30447 : OptReplay.Span certDb 30447 30448 :=
  OptReplay.advanceRup certDb 30447 [(21378,256), (28468,321), (22399,507), (276,465), (14087,272), (4130,369), (3697,377), (7522,496), (16833,504), (1622,512)] (by decide +kernel)
private theorem r30448 : OptReplay.Span certDb 30448 30449 :=
  OptReplay.advanceRup certDb 30448 [(1257,482), (28486,451), (30350,403), (21381,466), (27415,427), (22399,507), (7508,456), (30441,385), (21378,256), (29701,337), (30444,344), (28468,321), (30445,473), (30447,425), (7488,296), (30446,442), (29807,361), (4127,369), (4934,281), (30443,411), (7503,352), (7522,496), (7476,408), (29801,464), (2123,512)] (by decide +kernel)
private theorem r30449 : OptReplay.Span certDb 30449 30450 :=
  OptReplay.advanceRup certDb 30449 [(7488,296), (677,265), (14096,408), (246,441), (2857,417), (7500,312), (25698,512)] (by decide +kernel)
private theorem r30450 : OptReplay.Span certDb 30450 30451 :=
  OptReplay.advanceRup certDb 30450 [(22399,507), (30449,424), (2118,497), (2845,441), (2855,409), (7522,368), (7500,312), (14096,264), (3627,377), (677,297), (5187,273), (20013,401), (7470,512)] (by decide +kernel)
private theorem r30451 : OptReplay.Span certDb 30451 30452 :=
  OptReplay.advanceRup certDb 30451 [(28486,451), (21381,466), (27415,427), (25668,418), (2623,395), (30443,443), (30450,456), (241,409), (2831,425), (2833,401), (7488,296), (7470,272), (24055,305), (677,265), (26689,313), (5193,281), (7500,440), (21408,432), (2825,512)] (by decide +kernel)
private theorem r30452 : OptReplay.Span certDb 30452 30453 :=
  OptReplay.advanceRup certDb 30452 [(24982,281), (21885,369), (7476,408), (7522,496), (2120,512)] (by decide +kernel)
private theorem r30453 : OptReplay.Span certDb 30453 30454 :=
  OptReplay.advanceRup certDb 30453 [(5174,273), (5173,289), (7470,400), (7478,416), (2858,512)] (by decide +kernel)
private theorem r30454 : OptReplay.Span certDb 30454 30455 :=
  OptReplay.advanceRup certDb 30454 [(30453,321), (24982,281), (30452,256), (7476,408), (737,289), (2857,417), (7478,512)] (by decide +kernel)
private theorem r30455 : OptReplay.Span certDb 30455 30456 :=
  OptReplay.advanceRup certDb 30455 [(28486,451), (21381,466), (27415,427), (30451,411), (21383,442), (1236,412), (25667,436), (1884,493), (1260,490), (2342,419), (30454,297), (7488,424), (357,417), (2118,497), (2855,409), (7478,288), (7522,368), (7476,280), (4153,512)] (by decide +kernel)
private theorem r30456 : OptReplay.Span certDb 30456 30457 :=
  OptReplay.advanceRup certDb 30456 [(21381,466), (27415,427), (7488,296), (29824,457), (29818,512)] (by decide +kernel)
private theorem r30457 : OptReplay.Span certDb 30457 30458 :=
  OptReplay.advanceRup certDb 30457 [(21378,256), (29419,321), (21381,466), (27415,427), (22399,507), (29818,297), (29740,465), (14087,272), (24653,265), (14096,408), (246,441), (2427,489), (7500,312), (14116,376), (23674,368), (3626,512)] (by decide +kernel)
private theorem r30458 : OptReplay.Span certDb 30458 30459 :=
  OptReplay.advanceRup certDb 30458 [(21378,256), (29419,321), (28486,451), (21381,466), (27415,427), (22399,507), (25668,418), (2623,395), (30443,443), (30456,424), (30457,456), (2826,441), (2108,497), (162,489), (276,465), (7500,312), (7522,368), (14087,272), (3626,377), (4160,297), (14116,512)] (by decide +kernel)
private theorem r30459 : OptReplay.Span certDb 30459 30460 :=
  OptReplay.advanceRup certDb 30459 [(5194,281), (737,289), (5195,273), (7476,408), (7478,416), (7470,400), (2856,512)] (by decide +kernel)
private theorem r30460 : OptReplay.Span certDb 30460 30461 :=
  OptReplay.advanceRup certDb 30460 [(21378,256), (29419,321), (5196,289), (753,273), (7478,416), (14087,464), (2816,512)] (by decide +kernel)
private theorem r30461 : OptReplay.Span certDb 30461 30462 :=
  OptReplay.advanceRup certDb 30461 [(28486,451), (21381,466), (27415,427), (22399,507), (7516,472), (30455,385), (21378,256), (29419,321), (30458,411), (21383,442), (1236,412), (25667,436), (1884,493), (1260,490), (2342,419), (30459,297), (7488,424), (30460,281), (7476,408), (246,441), (2427,489), (2854,417), (2817,465), (14116,376), (7478,288), (14087,272), (3638,369), (3720,305), (5287,313), (7522,496), (21389,400), (16800,448), (2111,512)] (by decide +kernel)
private theorem r30462 : OptReplay.Span certDb 30462 30463 :=
  OptReplay.advanceRup certDb 30462 [(21381,466), (27415,427), (29822,424), (22399,507), (2831,457), (2118,497), (29811,353), (7522,368), (29814,297), (4120,273), (431,377), (7470,400), (20013,512)] (by decide +kernel)
private theorem r30463 : OptReplay.Span certDb 30463 30464 :=
  OptReplay.advanceRup certDb 30463 [(618,321), (28486,451), (21381,466), (27415,427), (22399,507), (25668,418), (2623,395), (30443,443), (29822,424), (357,417), (30462,473), (14110,312), (4908,297), (4909,273), (25226,377), (7470,400), (20013,512)] (by decide +kernel)
private theorem r30464 : OptReplay.Span certDb 30464 30465 :=
  OptReplay.advanceRup certDb 30464 [(30454,297), (7488,424), (357,417), (2118,497), (7478,288), (7522,368), (25215,512)] (by decide +kernel)
private theorem r30465 : OptReplay.Span certDb 30465 30466 :=
  OptReplay.advanceRup certDb 30465 [(616,337), (618,321), (4119,369), (3686,377), (24982,281), (29732,409), (7476,512)] (by decide +kernel)
private theorem r30466 : OptReplay.Span certDb 30466 30467 :=
  OptReplay.advanceRup certDb 30466 [(616,337), (28486,451), (21381,466), (27415,427), (22399,507), (30463,411), (21383,442), (1236,412), (25667,436), (1884,493), (1260,490), (2342,419), (30464,473), (30465,297), (7488,424), (357,417), (358,393), (30438,457), (7478,288), (7539,408), (4910,305), (19162,281), (370,401), (3178,441), (21389,512)] (by decide +kernel)
private theorem r30467 : OptReplay.Span certDb 30467 30468 :=
  OptReplay.advanceRup certDb 30467 [(571,283), (478,371), (29321,291), (1257,482), (28486,451), (30350,403), (21381,466), (27415,427), (22399,507), (4644,339), (565,331), (4661,315), (30448,328), (30461,344), (618,321), (30466,385), (21378,256), (3687,377), (4915,273), (4913,297), (7470,400), (14087,464), (7488,424), (2965,441), (2436,489), (14116,512)] (by decide +kernel)
private theorem r30468 : OptReplay.Span certDb 30468 30469 :=
  OptReplay.advanceRup certDb 30468 [(30431,262), (7319,70), (6728,47), (1171,7), (6247,127), (7305,302), (4536,359), (5100,287), (13946,512)] (by decide +kernel)
private theorem r30469 : OptReplay.Span certDb 30469 30470 :=
  OptReplay.advanceRup certDb 30469 [(23667,319), (7267,6), (28736,127), (26561,47), (13983,512)] (by decide +kernel)
private theorem r30470 : OptReplay.Span certDb 30470 30471 :=
  OptReplay.advanceRup certDb 30470 [(1257,482), (28486,451), (30412,499), (30350,403), (21381,466), (27415,427), (1242,428), (478,371), (4680,259), (4638,347), (4358,363), (4678,275), (7339,110), (30467,323), (27312,379), (30468,326), (547,359), (30469,262), (5080,303), (5084,287), (7305,46), (1051,127), (26561,7), (13946,512)] (by decide +kernel)
private theorem r30471 : OptReplay.Span certDb 30471 30472 :=
  OptReplay.advanceRup certDb 30471 [(7267,262), (5080,327), (5100,287), (16543,338), (30047,314), (3577,512)] (by decide +kernel)
private theorem r30472 : OptReplay.Span certDb 30472 30473 :=
  OptReplay.advanceRup certDb 30472 [(30471,258), (5271,315), (7315,318), (13961,286), (5088,512)] (by decide +kernel)
private theorem r30473 : OptReplay.Span certDb 30473 30474 :=
  OptReplay.advanceRup certDb 30473 [(22758,353), (435,361), (7503,512)] (by decide +kernel)
private theorem r30474 : OptReplay.Span certDb 30474 30475 :=
  OptReplay.advanceRup certDb 30474 [(30473,377), (21388,256), (738,265), (21890,281), (7462,512)] (by decide +kernel)
private theorem r30475 : OptReplay.Span certDb 30475 30476 :=
  OptReplay.advanceRup certDb 30475 [(915,207), (818,247), (1249,204), (1264,244), (29794,145), (5675,149), (7369,512)] (by decide +kernel)
private theorem r30476 : OptReplay.Span certDb 30476 30477 :=
  OptReplay.advanceRup certDb 30476 [(972,177), (5501,249), (7400,180), (7442,252), (5453,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 27597 30477 :=
  (OptReplay.join certDb 27597 29037 30477 (OptReplay.join certDb 27597 28317 29037 (OptReplay.join certDb 27597 27957 28317 (OptReplay.join certDb 27597 27777 27957 (OptReplay.join certDb 27597 27687 27777 (OptReplay.join certDb 27597 27642 27687 (OptReplay.join certDb 27597 27619 27642 (OptReplay.join certDb 27597 27608 27619 (OptReplay.join certDb 27597 27602 27608 (OptReplay.join certDb 27597 27599 27602 (OptReplay.join certDb 27597 27598 27599 r27597 r27598) (OptReplay.join certDb 27599 27600 27602 r27599 (OptReplay.join certDb 27600 27601 27602 r27600 r27601))) (OptReplay.join certDb 27602 27605 27608 (OptReplay.join certDb 27602 27603 27605 r27602 (OptReplay.join certDb 27603 27604 27605 r27603 r27604)) (OptReplay.join certDb 27605 27606 27608 r27605 (OptReplay.join certDb 27606 27607 27608 r27606 r27607)))) (OptReplay.join certDb 27608 27613 27619 (OptReplay.join certDb 27608 27610 27613 (OptReplay.join certDb 27608 27609 27610 r27608 r27609) (OptReplay.join certDb 27610 27611 27613 r27610 (OptReplay.join certDb 27611 27612 27613 r27611 r27612))) (OptReplay.join certDb 27613 27616 27619 (OptReplay.join certDb 27613 27614 27616 r27613 (OptReplay.join certDb 27614 27615 27616 r27614 r27615)) (OptReplay.join certDb 27616 27617 27619 r27616 (OptReplay.join certDb 27617 27618 27619 r27617 r27618))))) (OptReplay.join certDb 27619 27630 27642 (OptReplay.join certDb 27619 27624 27630 (OptReplay.join certDb 27619 27621 27624 (OptReplay.join certDb 27619 27620 27621 r27619 r27620) (OptReplay.join certDb 27621 27622 27624 r27621 (OptReplay.join certDb 27622 27623 27624 r27622 r27623))) (OptReplay.join certDb 27624 27627 27630 (OptReplay.join certDb 27624 27625 27627 r27624 (OptReplay.join certDb 27625 27626 27627 r27625 r27626)) (OptReplay.join certDb 27627 27628 27630 r27627 (OptReplay.join certDb 27628 27629 27630 r27628 r27629)))) (OptReplay.join certDb 27630 27636 27642 (OptReplay.join certDb 27630 27633 27636 (OptReplay.join certDb 27630 27631 27633 r27630 (OptReplay.join certDb 27631 27632 27633 r27631 r27632)) (OptReplay.join certDb 27633 27634 27636 r27633 (OptReplay.join certDb 27634 27635 27636 r27634 r27635))) (OptReplay.join certDb 27636 27639 27642 (OptReplay.join certDb 27636 27637 27639 r27636 (OptReplay.join certDb 27637 27638 27639 r27637 r27638)) (OptReplay.join certDb 27639 27640 27642 r27639 (OptReplay.join certDb 27640 27641 27642 r27640 r27641)))))) (OptReplay.join certDb 27642 27664 27687 (OptReplay.join certDb 27642 27653 27664 (OptReplay.join certDb 27642 27647 27653 (OptReplay.join certDb 27642 27644 27647 (OptReplay.join certDb 27642 27643 27644 r27642 r27643) (OptReplay.join certDb 27644 27645 27647 r27644 (OptReplay.join certDb 27645 27646 27647 r27645 r27646))) (OptReplay.join certDb 27647 27650 27653 (OptReplay.join certDb 27647 27648 27650 r27647 (OptReplay.join certDb 27648 27649 27650 r27648 r27649)) (OptReplay.join certDb 27650 27651 27653 r27650 (OptReplay.join certDb 27651 27652 27653 r27651 r27652)))) (OptReplay.join certDb 27653 27658 27664 (OptReplay.join certDb 27653 27655 27658 (OptReplay.join certDb 27653 27654 27655 r27653 r27654) (OptReplay.join certDb 27655 27656 27658 r27655 (OptReplay.join certDb 27656 27657 27658 r27656 r27657))) (OptReplay.join certDb 27658 27661 27664 (OptReplay.join certDb 27658 27659 27661 r27658 (OptReplay.join certDb 27659 27660 27661 r27659 r27660)) (OptReplay.join certDb 27661 27662 27664 r27661 (OptReplay.join certDb 27662 27663 27664 r27662 r27663))))) (OptReplay.join certDb 27664 27675 27687 (OptReplay.join certDb 27664 27669 27675 (OptReplay.join certDb 27664 27666 27669 (OptReplay.join certDb 27664 27665 27666 r27664 r27665) (OptReplay.join certDb 27666 27667 27669 r27666 (OptReplay.join certDb 27667 27668 27669 r27667 r27668))) (OptReplay.join certDb 27669 27672 27675 (OptReplay.join certDb 27669 27670 27672 r27669 (OptReplay.join certDb 27670 27671 27672 r27670 r27671)) (OptReplay.join certDb 27672 27673 27675 r27672 (OptReplay.join certDb 27673 27674 27675 r27673 r27674)))) (OptReplay.join certDb 27675 27681 27687 (OptReplay.join certDb 27675 27678 27681 (OptReplay.join certDb 27675 27676 27678 r27675 (OptReplay.join certDb 27676 27677 27678 r27676 r27677)) (OptReplay.join certDb 27678 27679 27681 r27678 (OptReplay.join certDb 27679 27680 27681 r27679 r27680))) (OptReplay.join certDb 27681 27684 27687 (OptReplay.join certDb 27681 27682 27684 r27681 (OptReplay.join certDb 27682 27683 27684 r27682 r27683)) (OptReplay.join certDb 27684 27685 27687 r27684 (OptReplay.join certDb 27685 27686 27687 r27685 r27686))))))) (OptReplay.join certDb 27687 27732 27777 (OptReplay.join certDb 27687 27709 27732 (OptReplay.join certDb 27687 27698 27709 (OptReplay.join certDb 27687 27692 27698 (OptReplay.join certDb 27687 27689 27692 (OptReplay.join certDb 27687 27688 27689 r27687 r27688) (OptReplay.join certDb 27689 27690 27692 r27689 (OptReplay.join certDb 27690 27691 27692 r27690 r27691))) (OptReplay.join certDb 27692 27695 27698 (OptReplay.join certDb 27692 27693 27695 r27692 (OptReplay.join certDb 27693 27694 27695 r27693 r27694)) (OptReplay.join certDb 27695 27696 27698 r27695 (OptReplay.join certDb 27696 27697 27698 r27696 r27697)))) (OptReplay.join certDb 27698 27703 27709 (OptReplay.join certDb 27698 27700 27703 (OptReplay.join certDb 27698 27699 27700 r27698 r27699) (OptReplay.join certDb 27700 27701 27703 r27700 (OptReplay.join certDb 27701 27702 27703 r27701 r27702))) (OptReplay.join certDb 27703 27706 27709 (OptReplay.join certDb 27703 27704 27706 r27703 (OptReplay.join certDb 27704 27705 27706 r27704 r27705)) (OptReplay.join certDb 27706 27707 27709 r27706 (OptReplay.join certDb 27707 27708 27709 r27707 r27708))))) (OptReplay.join certDb 27709 27720 27732 (OptReplay.join certDb 27709 27714 27720 (OptReplay.join certDb 27709 27711 27714 (OptReplay.join certDb 27709 27710 27711 r27709 r27710) (OptReplay.join certDb 27711 27712 27714 r27711 (OptReplay.join certDb 27712 27713 27714 r27712 r27713))) (OptReplay.join certDb 27714 27717 27720 (OptReplay.join certDb 27714 27715 27717 r27714 (OptReplay.join certDb 27715 27716 27717 r27715 r27716)) (OptReplay.join certDb 27717 27718 27720 r27717 (OptReplay.join certDb 27718 27719 27720 r27718 r27719)))) (OptReplay.join certDb 27720 27726 27732 (OptReplay.join certDb 27720 27723 27726 (OptReplay.join certDb 27720 27721 27723 r27720 (OptReplay.join certDb 27721 27722 27723 r27721 r27722)) (OptReplay.join certDb 27723 27724 27726 r27723 (OptReplay.join certDb 27724 27725 27726 r27724 r27725))) (OptReplay.join certDb 27726 27729 27732 (OptReplay.join certDb 27726 27727 27729 r27726 (OptReplay.join certDb 27727 27728 27729 r27727 r27728)) (OptReplay.join certDb 27729 27730 27732 r27729 (OptReplay.join certDb 27730 27731 27732 r27730 r27731)))))) (OptReplay.join certDb 27732 27754 27777 (OptReplay.join certDb 27732 27743 27754 (OptReplay.join certDb 27732 27737 27743 (OptReplay.join certDb 27732 27734 27737 (OptReplay.join certDb 27732 27733 27734 r27732 r27733) (OptReplay.join certDb 27734 27735 27737 r27734 (OptReplay.join certDb 27735 27736 27737 r27735 r27736))) (OptReplay.join certDb 27737 27740 27743 (OptReplay.join certDb 27737 27738 27740 r27737 (OptReplay.join certDb 27738 27739 27740 r27738 r27739)) (OptReplay.join certDb 27740 27741 27743 r27740 (OptReplay.join certDb 27741 27742 27743 r27741 r27742)))) (OptReplay.join certDb 27743 27748 27754 (OptReplay.join certDb 27743 27745 27748 (OptReplay.join certDb 27743 27744 27745 r27743 r27744) (OptReplay.join certDb 27745 27746 27748 r27745 (OptReplay.join certDb 27746 27747 27748 r27746 r27747))) (OptReplay.join certDb 27748 27751 27754 (OptReplay.join certDb 27748 27749 27751 r27748 (OptReplay.join certDb 27749 27750 27751 r27749 r27750)) (OptReplay.join certDb 27751 27752 27754 r27751 (OptReplay.join certDb 27752 27753 27754 r27752 r27753))))) (OptReplay.join certDb 27754 27765 27777 (OptReplay.join certDb 27754 27759 27765 (OptReplay.join certDb 27754 27756 27759 (OptReplay.join certDb 27754 27755 27756 r27754 r27755) (OptReplay.join certDb 27756 27757 27759 r27756 (OptReplay.join certDb 27757 27758 27759 r27757 r27758))) (OptReplay.join certDb 27759 27762 27765 (OptReplay.join certDb 27759 27760 27762 r27759 (OptReplay.join certDb 27760 27761 27762 r27760 r27761)) (OptReplay.join certDb 27762 27763 27765 r27762 (OptReplay.join certDb 27763 27764 27765 r27763 r27764)))) (OptReplay.join certDb 27765 27771 27777 (OptReplay.join certDb 27765 27768 27771 (OptReplay.join certDb 27765 27766 27768 r27765 (OptReplay.join certDb 27766 27767 27768 r27766 r27767)) (OptReplay.join certDb 27768 27769 27771 r27768 (OptReplay.join certDb 27769 27770 27771 r27769 r27770))) (OptReplay.join certDb 27771 27774 27777 (OptReplay.join certDb 27771 27772 27774 r27771 (OptReplay.join certDb 27772 27773 27774 r27772 r27773)) (OptReplay.join certDb 27774 27775 27777 r27774 (OptReplay.join certDb 27775 27776 27777 r27775 r27776)))))))) (OptReplay.join certDb 27777 27867 27957 (OptReplay.join certDb 27777 27822 27867 (OptReplay.join certDb 27777 27799 27822 (OptReplay.join certDb 27777 27788 27799 (OptReplay.join certDb 27777 27782 27788 (OptReplay.join certDb 27777 27779 27782 (OptReplay.join certDb 27777 27778 27779 r27777 r27778) (OptReplay.join certDb 27779 27780 27782 r27779 (OptReplay.join certDb 27780 27781 27782 r27780 r27781))) (OptReplay.join certDb 27782 27785 27788 (OptReplay.join certDb 27782 27783 27785 r27782 (OptReplay.join certDb 27783 27784 27785 r27783 r27784)) (OptReplay.join certDb 27785 27786 27788 r27785 (OptReplay.join certDb 27786 27787 27788 r27786 r27787)))) (OptReplay.join certDb 27788 27793 27799 (OptReplay.join certDb 27788 27790 27793 (OptReplay.join certDb 27788 27789 27790 r27788 r27789) (OptReplay.join certDb 27790 27791 27793 r27790 (OptReplay.join certDb 27791 27792 27793 r27791 r27792))) (OptReplay.join certDb 27793 27796 27799 (OptReplay.join certDb 27793 27794 27796 r27793 (OptReplay.join certDb 27794 27795 27796 r27794 r27795)) (OptReplay.join certDb 27796 27797 27799 r27796 (OptReplay.join certDb 27797 27798 27799 r27797 r27798))))) (OptReplay.join certDb 27799 27810 27822 (OptReplay.join certDb 27799 27804 27810 (OptReplay.join certDb 27799 27801 27804 (OptReplay.join certDb 27799 27800 27801 r27799 r27800) (OptReplay.join certDb 27801 27802 27804 r27801 (OptReplay.join certDb 27802 27803 27804 r27802 r27803))) (OptReplay.join certDb 27804 27807 27810 (OptReplay.join certDb 27804 27805 27807 r27804 (OptReplay.join certDb 27805 27806 27807 r27805 r27806)) (OptReplay.join certDb 27807 27808 27810 r27807 (OptReplay.join certDb 27808 27809 27810 r27808 r27809)))) (OptReplay.join certDb 27810 27816 27822 (OptReplay.join certDb 27810 27813 27816 (OptReplay.join certDb 27810 27811 27813 r27810 (OptReplay.join certDb 27811 27812 27813 r27811 r27812)) (OptReplay.join certDb 27813 27814 27816 r27813 (OptReplay.join certDb 27814 27815 27816 r27814 r27815))) (OptReplay.join certDb 27816 27819 27822 (OptReplay.join certDb 27816 27817 27819 r27816 (OptReplay.join certDb 27817 27818 27819 r27817 r27818)) (OptReplay.join certDb 27819 27820 27822 r27819 (OptReplay.join certDb 27820 27821 27822 r27820 r27821)))))) (OptReplay.join certDb 27822 27844 27867 (OptReplay.join certDb 27822 27833 27844 (OptReplay.join certDb 27822 27827 27833 (OptReplay.join certDb 27822 27824 27827 (OptReplay.join certDb 27822 27823 27824 r27822 r27823) (OptReplay.join certDb 27824 27825 27827 r27824 (OptReplay.join certDb 27825 27826 27827 r27825 r27826))) (OptReplay.join certDb 27827 27830 27833 (OptReplay.join certDb 27827 27828 27830 r27827 (OptReplay.join certDb 27828 27829 27830 r27828 r27829)) (OptReplay.join certDb 27830 27831 27833 r27830 (OptReplay.join certDb 27831 27832 27833 r27831 r27832)))) (OptReplay.join certDb 27833 27838 27844 (OptReplay.join certDb 27833 27835 27838 (OptReplay.join certDb 27833 27834 27835 r27833 r27834) (OptReplay.join certDb 27835 27836 27838 r27835 (OptReplay.join certDb 27836 27837 27838 r27836 r27837))) (OptReplay.join certDb 27838 27841 27844 (OptReplay.join certDb 27838 27839 27841 r27838 (OptReplay.join certDb 27839 27840 27841 r27839 r27840)) (OptReplay.join certDb 27841 27842 27844 r27841 (OptReplay.join certDb 27842 27843 27844 r27842 r27843))))) (OptReplay.join certDb 27844 27855 27867 (OptReplay.join certDb 27844 27849 27855 (OptReplay.join certDb 27844 27846 27849 (OptReplay.join certDb 27844 27845 27846 r27844 r27845) (OptReplay.join certDb 27846 27847 27849 r27846 (OptReplay.join certDb 27847 27848 27849 r27847 r27848))) (OptReplay.join certDb 27849 27852 27855 (OptReplay.join certDb 27849 27850 27852 r27849 (OptReplay.join certDb 27850 27851 27852 r27850 r27851)) (OptReplay.join certDb 27852 27853 27855 r27852 (OptReplay.join certDb 27853 27854 27855 r27853 r27854)))) (OptReplay.join certDb 27855 27861 27867 (OptReplay.join certDb 27855 27858 27861 (OptReplay.join certDb 27855 27856 27858 r27855 (OptReplay.join certDb 27856 27857 27858 r27856 r27857)) (OptReplay.join certDb 27858 27859 27861 r27858 (OptReplay.join certDb 27859 27860 27861 r27859 r27860))) (OptReplay.join certDb 27861 27864 27867 (OptReplay.join certDb 27861 27862 27864 r27861 (OptReplay.join certDb 27862 27863 27864 r27862 r27863)) (OptReplay.join certDb 27864 27865 27867 r27864 (OptReplay.join certDb 27865 27866 27867 r27865 r27866))))))) (OptReplay.join certDb 27867 27912 27957 (OptReplay.join certDb 27867 27889 27912 (OptReplay.join certDb 27867 27878 27889 (OptReplay.join certDb 27867 27872 27878 (OptReplay.join certDb 27867 27869 27872 (OptReplay.join certDb 27867 27868 27869 r27867 r27868) (OptReplay.join certDb 27869 27870 27872 r27869 (OptReplay.join certDb 27870 27871 27872 r27870 r27871))) (OptReplay.join certDb 27872 27875 27878 (OptReplay.join certDb 27872 27873 27875 r27872 (OptReplay.join certDb 27873 27874 27875 r27873 r27874)) (OptReplay.join certDb 27875 27876 27878 r27875 (OptReplay.join certDb 27876 27877 27878 r27876 r27877)))) (OptReplay.join certDb 27878 27883 27889 (OptReplay.join certDb 27878 27880 27883 (OptReplay.join certDb 27878 27879 27880 r27878 r27879) (OptReplay.join certDb 27880 27881 27883 r27880 (OptReplay.join certDb 27881 27882 27883 r27881 r27882))) (OptReplay.join certDb 27883 27886 27889 (OptReplay.join certDb 27883 27884 27886 r27883 (OptReplay.join certDb 27884 27885 27886 r27884 r27885)) (OptReplay.join certDb 27886 27887 27889 r27886 (OptReplay.join certDb 27887 27888 27889 r27887 r27888))))) (OptReplay.join certDb 27889 27900 27912 (OptReplay.join certDb 27889 27894 27900 (OptReplay.join certDb 27889 27891 27894 (OptReplay.join certDb 27889 27890 27891 r27889 r27890) (OptReplay.join certDb 27891 27892 27894 r27891 (OptReplay.join certDb 27892 27893 27894 r27892 r27893))) (OptReplay.join certDb 27894 27897 27900 (OptReplay.join certDb 27894 27895 27897 r27894 (OptReplay.join certDb 27895 27896 27897 r27895 r27896)) (OptReplay.join certDb 27897 27898 27900 r27897 (OptReplay.join certDb 27898 27899 27900 r27898 r27899)))) (OptReplay.join certDb 27900 27906 27912 (OptReplay.join certDb 27900 27903 27906 (OptReplay.join certDb 27900 27901 27903 r27900 (OptReplay.join certDb 27901 27902 27903 r27901 r27902)) (OptReplay.join certDb 27903 27904 27906 r27903 (OptReplay.join certDb 27904 27905 27906 r27904 r27905))) (OptReplay.join certDb 27906 27909 27912 (OptReplay.join certDb 27906 27907 27909 r27906 (OptReplay.join certDb 27907 27908 27909 r27907 r27908)) (OptReplay.join certDb 27909 27910 27912 r27909 (OptReplay.join certDb 27910 27911 27912 r27910 r27911)))))) (OptReplay.join certDb 27912 27934 27957 (OptReplay.join certDb 27912 27923 27934 (OptReplay.join certDb 27912 27917 27923 (OptReplay.join certDb 27912 27914 27917 (OptReplay.join certDb 27912 27913 27914 r27912 r27913) (OptReplay.join certDb 27914 27915 27917 r27914 (OptReplay.join certDb 27915 27916 27917 r27915 r27916))) (OptReplay.join certDb 27917 27920 27923 (OptReplay.join certDb 27917 27918 27920 r27917 (OptReplay.join certDb 27918 27919 27920 r27918 r27919)) (OptReplay.join certDb 27920 27921 27923 r27920 (OptReplay.join certDb 27921 27922 27923 r27921 r27922)))) (OptReplay.join certDb 27923 27928 27934 (OptReplay.join certDb 27923 27925 27928 (OptReplay.join certDb 27923 27924 27925 r27923 r27924) (OptReplay.join certDb 27925 27926 27928 r27925 (OptReplay.join certDb 27926 27927 27928 r27926 r27927))) (OptReplay.join certDb 27928 27931 27934 (OptReplay.join certDb 27928 27929 27931 r27928 (OptReplay.join certDb 27929 27930 27931 r27929 r27930)) (OptReplay.join certDb 27931 27932 27934 r27931 (OptReplay.join certDb 27932 27933 27934 r27932 r27933))))) (OptReplay.join certDb 27934 27945 27957 (OptReplay.join certDb 27934 27939 27945 (OptReplay.join certDb 27934 27936 27939 (OptReplay.join certDb 27934 27935 27936 r27934 r27935) (OptReplay.join certDb 27936 27937 27939 r27936 (OptReplay.join certDb 27937 27938 27939 r27937 r27938))) (OptReplay.join certDb 27939 27942 27945 (OptReplay.join certDb 27939 27940 27942 r27939 (OptReplay.join certDb 27940 27941 27942 r27940 r27941)) (OptReplay.join certDb 27942 27943 27945 r27942 (OptReplay.join certDb 27943 27944 27945 r27943 r27944)))) (OptReplay.join certDb 27945 27951 27957 (OptReplay.join certDb 27945 27948 27951 (OptReplay.join certDb 27945 27946 27948 r27945 (OptReplay.join certDb 27946 27947 27948 r27946 r27947)) (OptReplay.join certDb 27948 27949 27951 r27948 (OptReplay.join certDb 27949 27950 27951 r27949 r27950))) (OptReplay.join certDb 27951 27954 27957 (OptReplay.join certDb 27951 27952 27954 r27951 (OptReplay.join certDb 27952 27953 27954 r27952 r27953)) (OptReplay.join certDb 27954 27955 27957 r27954 (OptReplay.join certDb 27955 27956 27957 r27955 r27956))))))))) (OptReplay.join certDb 27957 28137 28317 (OptReplay.join certDb 27957 28047 28137 (OptReplay.join certDb 27957 28002 28047 (OptReplay.join certDb 27957 27979 28002 (OptReplay.join certDb 27957 27968 27979 (OptReplay.join certDb 27957 27962 27968 (OptReplay.join certDb 27957 27959 27962 (OptReplay.join certDb 27957 27958 27959 r27957 r27958) (OptReplay.join certDb 27959 27960 27962 r27959 (OptReplay.join certDb 27960 27961 27962 r27960 r27961))) (OptReplay.join certDb 27962 27965 27968 (OptReplay.join certDb 27962 27963 27965 r27962 (OptReplay.join certDb 27963 27964 27965 r27963 r27964)) (OptReplay.join certDb 27965 27966 27968 r27965 (OptReplay.join certDb 27966 27967 27968 r27966 r27967)))) (OptReplay.join certDb 27968 27973 27979 (OptReplay.join certDb 27968 27970 27973 (OptReplay.join certDb 27968 27969 27970 r27968 r27969) (OptReplay.join certDb 27970 27971 27973 r27970 (OptReplay.join certDb 27971 27972 27973 r27971 r27972))) (OptReplay.join certDb 27973 27976 27979 (OptReplay.join certDb 27973 27974 27976 r27973 (OptReplay.join certDb 27974 27975 27976 r27974 r27975)) (OptReplay.join certDb 27976 27977 27979 r27976 (OptReplay.join certDb 27977 27978 27979 r27977 r27978))))) (OptReplay.join certDb 27979 27990 28002 (OptReplay.join certDb 27979 27984 27990 (OptReplay.join certDb 27979 27981 27984 (OptReplay.join certDb 27979 27980 27981 r27979 r27980) (OptReplay.join certDb 27981 27982 27984 r27981 (OptReplay.join certDb 27982 27983 27984 r27982 r27983))) (OptReplay.join certDb 27984 27987 27990 (OptReplay.join certDb 27984 27985 27987 r27984 (OptReplay.join certDb 27985 27986 27987 r27985 r27986)) (OptReplay.join certDb 27987 27988 27990 r27987 (OptReplay.join certDb 27988 27989 27990 r27988 r27989)))) (OptReplay.join certDb 27990 27996 28002 (OptReplay.join certDb 27990 27993 27996 (OptReplay.join certDb 27990 27991 27993 r27990 (OptReplay.join certDb 27991 27992 27993 r27991 r27992)) (OptReplay.join certDb 27993 27994 27996 r27993 (OptReplay.join certDb 27994 27995 27996 r27994 r27995))) (OptReplay.join certDb 27996 27999 28002 (OptReplay.join certDb 27996 27997 27999 r27996 (OptReplay.join certDb 27997 27998 27999 r27997 r27998)) (OptReplay.join certDb 27999 28000 28002 r27999 (OptReplay.join certDb 28000 28001 28002 r28000 r28001)))))) (OptReplay.join certDb 28002 28024 28047 (OptReplay.join certDb 28002 28013 28024 (OptReplay.join certDb 28002 28007 28013 (OptReplay.join certDb 28002 28004 28007 (OptReplay.join certDb 28002 28003 28004 r28002 r28003) (OptReplay.join certDb 28004 28005 28007 r28004 (OptReplay.join certDb 28005 28006 28007 r28005 r28006))) (OptReplay.join certDb 28007 28010 28013 (OptReplay.join certDb 28007 28008 28010 r28007 (OptReplay.join certDb 28008 28009 28010 r28008 r28009)) (OptReplay.join certDb 28010 28011 28013 r28010 (OptReplay.join certDb 28011 28012 28013 r28011 r28012)))) (OptReplay.join certDb 28013 28018 28024 (OptReplay.join certDb 28013 28015 28018 (OptReplay.join certDb 28013 28014 28015 r28013 r28014) (OptReplay.join certDb 28015 28016 28018 r28015 (OptReplay.join certDb 28016 28017 28018 r28016 r28017))) (OptReplay.join certDb 28018 28021 28024 (OptReplay.join certDb 28018 28019 28021 r28018 (OptReplay.join certDb 28019 28020 28021 r28019 r28020)) (OptReplay.join certDb 28021 28022 28024 r28021 (OptReplay.join certDb 28022 28023 28024 r28022 r28023))))) (OptReplay.join certDb 28024 28035 28047 (OptReplay.join certDb 28024 28029 28035 (OptReplay.join certDb 28024 28026 28029 (OptReplay.join certDb 28024 28025 28026 r28024 r28025) (OptReplay.join certDb 28026 28027 28029 r28026 (OptReplay.join certDb 28027 28028 28029 r28027 r28028))) (OptReplay.join certDb 28029 28032 28035 (OptReplay.join certDb 28029 28030 28032 r28029 (OptReplay.join certDb 28030 28031 28032 r28030 r28031)) (OptReplay.join certDb 28032 28033 28035 r28032 (OptReplay.join certDb 28033 28034 28035 r28033 r28034)))) (OptReplay.join certDb 28035 28041 28047 (OptReplay.join certDb 28035 28038 28041 (OptReplay.join certDb 28035 28036 28038 r28035 (OptReplay.join certDb 28036 28037 28038 r28036 r28037)) (OptReplay.join certDb 28038 28039 28041 r28038 (OptReplay.join certDb 28039 28040 28041 r28039 r28040))) (OptReplay.join certDb 28041 28044 28047 (OptReplay.join certDb 28041 28042 28044 r28041 (OptReplay.join certDb 28042 28043 28044 r28042 r28043)) (OptReplay.join certDb 28044 28045 28047 r28044 (OptReplay.join certDb 28045 28046 28047 r28045 r28046))))))) (OptReplay.join certDb 28047 28092 28137 (OptReplay.join certDb 28047 28069 28092 (OptReplay.join certDb 28047 28058 28069 (OptReplay.join certDb 28047 28052 28058 (OptReplay.join certDb 28047 28049 28052 (OptReplay.join certDb 28047 28048 28049 r28047 r28048) (OptReplay.join certDb 28049 28050 28052 r28049 (OptReplay.join certDb 28050 28051 28052 r28050 r28051))) (OptReplay.join certDb 28052 28055 28058 (OptReplay.join certDb 28052 28053 28055 r28052 (OptReplay.join certDb 28053 28054 28055 r28053 r28054)) (OptReplay.join certDb 28055 28056 28058 r28055 (OptReplay.join certDb 28056 28057 28058 r28056 r28057)))) (OptReplay.join certDb 28058 28063 28069 (OptReplay.join certDb 28058 28060 28063 (OptReplay.join certDb 28058 28059 28060 r28058 r28059) (OptReplay.join certDb 28060 28061 28063 r28060 (OptReplay.join certDb 28061 28062 28063 r28061 r28062))) (OptReplay.join certDb 28063 28066 28069 (OptReplay.join certDb 28063 28064 28066 r28063 (OptReplay.join certDb 28064 28065 28066 r28064 r28065)) (OptReplay.join certDb 28066 28067 28069 r28066 (OptReplay.join certDb 28067 28068 28069 r28067 r28068))))) (OptReplay.join certDb 28069 28080 28092 (OptReplay.join certDb 28069 28074 28080 (OptReplay.join certDb 28069 28071 28074 (OptReplay.join certDb 28069 28070 28071 r28069 r28070) (OptReplay.join certDb 28071 28072 28074 r28071 (OptReplay.join certDb 28072 28073 28074 r28072 r28073))) (OptReplay.join certDb 28074 28077 28080 (OptReplay.join certDb 28074 28075 28077 r28074 (OptReplay.join certDb 28075 28076 28077 r28075 r28076)) (OptReplay.join certDb 28077 28078 28080 r28077 (OptReplay.join certDb 28078 28079 28080 r28078 r28079)))) (OptReplay.join certDb 28080 28086 28092 (OptReplay.join certDb 28080 28083 28086 (OptReplay.join certDb 28080 28081 28083 r28080 (OptReplay.join certDb 28081 28082 28083 r28081 r28082)) (OptReplay.join certDb 28083 28084 28086 r28083 (OptReplay.join certDb 28084 28085 28086 r28084 r28085))) (OptReplay.join certDb 28086 28089 28092 (OptReplay.join certDb 28086 28087 28089 r28086 (OptReplay.join certDb 28087 28088 28089 r28087 r28088)) (OptReplay.join certDb 28089 28090 28092 r28089 (OptReplay.join certDb 28090 28091 28092 r28090 r28091)))))) (OptReplay.join certDb 28092 28114 28137 (OptReplay.join certDb 28092 28103 28114 (OptReplay.join certDb 28092 28097 28103 (OptReplay.join certDb 28092 28094 28097 (OptReplay.join certDb 28092 28093 28094 r28092 r28093) (OptReplay.join certDb 28094 28095 28097 r28094 (OptReplay.join certDb 28095 28096 28097 r28095 r28096))) (OptReplay.join certDb 28097 28100 28103 (OptReplay.join certDb 28097 28098 28100 r28097 (OptReplay.join certDb 28098 28099 28100 r28098 r28099)) (OptReplay.join certDb 28100 28101 28103 r28100 (OptReplay.join certDb 28101 28102 28103 r28101 r28102)))) (OptReplay.join certDb 28103 28108 28114 (OptReplay.join certDb 28103 28105 28108 (OptReplay.join certDb 28103 28104 28105 r28103 r28104) (OptReplay.join certDb 28105 28106 28108 r28105 (OptReplay.join certDb 28106 28107 28108 r28106 r28107))) (OptReplay.join certDb 28108 28111 28114 (OptReplay.join certDb 28108 28109 28111 r28108 (OptReplay.join certDb 28109 28110 28111 r28109 r28110)) (OptReplay.join certDb 28111 28112 28114 r28111 (OptReplay.join certDb 28112 28113 28114 r28112 r28113))))) (OptReplay.join certDb 28114 28125 28137 (OptReplay.join certDb 28114 28119 28125 (OptReplay.join certDb 28114 28116 28119 (OptReplay.join certDb 28114 28115 28116 r28114 r28115) (OptReplay.join certDb 28116 28117 28119 r28116 (OptReplay.join certDb 28117 28118 28119 r28117 r28118))) (OptReplay.join certDb 28119 28122 28125 (OptReplay.join certDb 28119 28120 28122 r28119 (OptReplay.join certDb 28120 28121 28122 r28120 r28121)) (OptReplay.join certDb 28122 28123 28125 r28122 (OptReplay.join certDb 28123 28124 28125 r28123 r28124)))) (OptReplay.join certDb 28125 28131 28137 (OptReplay.join certDb 28125 28128 28131 (OptReplay.join certDb 28125 28126 28128 r28125 (OptReplay.join certDb 28126 28127 28128 r28126 r28127)) (OptReplay.join certDb 28128 28129 28131 r28128 (OptReplay.join certDb 28129 28130 28131 r28129 r28130))) (OptReplay.join certDb 28131 28134 28137 (OptReplay.join certDb 28131 28132 28134 r28131 (OptReplay.join certDb 28132 28133 28134 r28132 r28133)) (OptReplay.join certDb 28134 28135 28137 r28134 (OptReplay.join certDb 28135 28136 28137 r28135 r28136)))))))) (OptReplay.join certDb 28137 28227 28317 (OptReplay.join certDb 28137 28182 28227 (OptReplay.join certDb 28137 28159 28182 (OptReplay.join certDb 28137 28148 28159 (OptReplay.join certDb 28137 28142 28148 (OptReplay.join certDb 28137 28139 28142 (OptReplay.join certDb 28137 28138 28139 r28137 r28138) (OptReplay.join certDb 28139 28140 28142 r28139 (OptReplay.join certDb 28140 28141 28142 r28140 r28141))) (OptReplay.join certDb 28142 28145 28148 (OptReplay.join certDb 28142 28143 28145 r28142 (OptReplay.join certDb 28143 28144 28145 r28143 r28144)) (OptReplay.join certDb 28145 28146 28148 r28145 (OptReplay.join certDb 28146 28147 28148 r28146 r28147)))) (OptReplay.join certDb 28148 28153 28159 (OptReplay.join certDb 28148 28150 28153 (OptReplay.join certDb 28148 28149 28150 r28148 r28149) (OptReplay.join certDb 28150 28151 28153 r28150 (OptReplay.join certDb 28151 28152 28153 r28151 r28152))) (OptReplay.join certDb 28153 28156 28159 (OptReplay.join certDb 28153 28154 28156 r28153 (OptReplay.join certDb 28154 28155 28156 r28154 r28155)) (OptReplay.join certDb 28156 28157 28159 r28156 (OptReplay.join certDb 28157 28158 28159 r28157 r28158))))) (OptReplay.join certDb 28159 28170 28182 (OptReplay.join certDb 28159 28164 28170 (OptReplay.join certDb 28159 28161 28164 (OptReplay.join certDb 28159 28160 28161 r28159 r28160) (OptReplay.join certDb 28161 28162 28164 r28161 (OptReplay.join certDb 28162 28163 28164 r28162 r28163))) (OptReplay.join certDb 28164 28167 28170 (OptReplay.join certDb 28164 28165 28167 r28164 (OptReplay.join certDb 28165 28166 28167 r28165 r28166)) (OptReplay.join certDb 28167 28168 28170 r28167 (OptReplay.join certDb 28168 28169 28170 r28168 r28169)))) (OptReplay.join certDb 28170 28176 28182 (OptReplay.join certDb 28170 28173 28176 (OptReplay.join certDb 28170 28171 28173 r28170 (OptReplay.join certDb 28171 28172 28173 r28171 r28172)) (OptReplay.join certDb 28173 28174 28176 r28173 (OptReplay.join certDb 28174 28175 28176 r28174 r28175))) (OptReplay.join certDb 28176 28179 28182 (OptReplay.join certDb 28176 28177 28179 r28176 (OptReplay.join certDb 28177 28178 28179 r28177 r28178)) (OptReplay.join certDb 28179 28180 28182 r28179 (OptReplay.join certDb 28180 28181 28182 r28180 r28181)))))) (OptReplay.join certDb 28182 28204 28227 (OptReplay.join certDb 28182 28193 28204 (OptReplay.join certDb 28182 28187 28193 (OptReplay.join certDb 28182 28184 28187 (OptReplay.join certDb 28182 28183 28184 r28182 r28183) (OptReplay.join certDb 28184 28185 28187 r28184 (OptReplay.join certDb 28185 28186 28187 r28185 r28186))) (OptReplay.join certDb 28187 28190 28193 (OptReplay.join certDb 28187 28188 28190 r28187 (OptReplay.join certDb 28188 28189 28190 r28188 r28189)) (OptReplay.join certDb 28190 28191 28193 r28190 (OptReplay.join certDb 28191 28192 28193 r28191 r28192)))) (OptReplay.join certDb 28193 28198 28204 (OptReplay.join certDb 28193 28195 28198 (OptReplay.join certDb 28193 28194 28195 r28193 r28194) (OptReplay.join certDb 28195 28196 28198 r28195 (OptReplay.join certDb 28196 28197 28198 r28196 r28197))) (OptReplay.join certDb 28198 28201 28204 (OptReplay.join certDb 28198 28199 28201 r28198 (OptReplay.join certDb 28199 28200 28201 r28199 r28200)) (OptReplay.join certDb 28201 28202 28204 r28201 (OptReplay.join certDb 28202 28203 28204 r28202 r28203))))) (OptReplay.join certDb 28204 28215 28227 (OptReplay.join certDb 28204 28209 28215 (OptReplay.join certDb 28204 28206 28209 (OptReplay.join certDb 28204 28205 28206 r28204 r28205) (OptReplay.join certDb 28206 28207 28209 r28206 (OptReplay.join certDb 28207 28208 28209 r28207 r28208))) (OptReplay.join certDb 28209 28212 28215 (OptReplay.join certDb 28209 28210 28212 r28209 (OptReplay.join certDb 28210 28211 28212 r28210 r28211)) (OptReplay.join certDb 28212 28213 28215 r28212 (OptReplay.join certDb 28213 28214 28215 r28213 r28214)))) (OptReplay.join certDb 28215 28221 28227 (OptReplay.join certDb 28215 28218 28221 (OptReplay.join certDb 28215 28216 28218 r28215 (OptReplay.join certDb 28216 28217 28218 r28216 r28217)) (OptReplay.join certDb 28218 28219 28221 r28218 (OptReplay.join certDb 28219 28220 28221 r28219 r28220))) (OptReplay.join certDb 28221 28224 28227 (OptReplay.join certDb 28221 28222 28224 r28221 (OptReplay.join certDb 28222 28223 28224 r28222 r28223)) (OptReplay.join certDb 28224 28225 28227 r28224 (OptReplay.join certDb 28225 28226 28227 r28225 r28226))))))) (OptReplay.join certDb 28227 28272 28317 (OptReplay.join certDb 28227 28249 28272 (OptReplay.join certDb 28227 28238 28249 (OptReplay.join certDb 28227 28232 28238 (OptReplay.join certDb 28227 28229 28232 (OptReplay.join certDb 28227 28228 28229 r28227 r28228) (OptReplay.join certDb 28229 28230 28232 r28229 (OptReplay.join certDb 28230 28231 28232 r28230 r28231))) (OptReplay.join certDb 28232 28235 28238 (OptReplay.join certDb 28232 28233 28235 r28232 (OptReplay.join certDb 28233 28234 28235 r28233 r28234)) (OptReplay.join certDb 28235 28236 28238 r28235 (OptReplay.join certDb 28236 28237 28238 r28236 r28237)))) (OptReplay.join certDb 28238 28243 28249 (OptReplay.join certDb 28238 28240 28243 (OptReplay.join certDb 28238 28239 28240 r28238 r28239) (OptReplay.join certDb 28240 28241 28243 r28240 (OptReplay.join certDb 28241 28242 28243 r28241 r28242))) (OptReplay.join certDb 28243 28246 28249 (OptReplay.join certDb 28243 28244 28246 r28243 (OptReplay.join certDb 28244 28245 28246 r28244 r28245)) (OptReplay.join certDb 28246 28247 28249 r28246 (OptReplay.join certDb 28247 28248 28249 r28247 r28248))))) (OptReplay.join certDb 28249 28260 28272 (OptReplay.join certDb 28249 28254 28260 (OptReplay.join certDb 28249 28251 28254 (OptReplay.join certDb 28249 28250 28251 r28249 r28250) (OptReplay.join certDb 28251 28252 28254 r28251 (OptReplay.join certDb 28252 28253 28254 r28252 r28253))) (OptReplay.join certDb 28254 28257 28260 (OptReplay.join certDb 28254 28255 28257 r28254 (OptReplay.join certDb 28255 28256 28257 r28255 r28256)) (OptReplay.join certDb 28257 28258 28260 r28257 (OptReplay.join certDb 28258 28259 28260 r28258 r28259)))) (OptReplay.join certDb 28260 28266 28272 (OptReplay.join certDb 28260 28263 28266 (OptReplay.join certDb 28260 28261 28263 r28260 (OptReplay.join certDb 28261 28262 28263 r28261 r28262)) (OptReplay.join certDb 28263 28264 28266 r28263 (OptReplay.join certDb 28264 28265 28266 r28264 r28265))) (OptReplay.join certDb 28266 28269 28272 (OptReplay.join certDb 28266 28267 28269 r28266 (OptReplay.join certDb 28267 28268 28269 r28267 r28268)) (OptReplay.join certDb 28269 28270 28272 r28269 (OptReplay.join certDb 28270 28271 28272 r28270 r28271)))))) (OptReplay.join certDb 28272 28294 28317 (OptReplay.join certDb 28272 28283 28294 (OptReplay.join certDb 28272 28277 28283 (OptReplay.join certDb 28272 28274 28277 (OptReplay.join certDb 28272 28273 28274 r28272 r28273) (OptReplay.join certDb 28274 28275 28277 r28274 (OptReplay.join certDb 28275 28276 28277 r28275 r28276))) (OptReplay.join certDb 28277 28280 28283 (OptReplay.join certDb 28277 28278 28280 r28277 (OptReplay.join certDb 28278 28279 28280 r28278 r28279)) (OptReplay.join certDb 28280 28281 28283 r28280 (OptReplay.join certDb 28281 28282 28283 r28281 r28282)))) (OptReplay.join certDb 28283 28288 28294 (OptReplay.join certDb 28283 28285 28288 (OptReplay.join certDb 28283 28284 28285 r28283 r28284) (OptReplay.join certDb 28285 28286 28288 r28285 (OptReplay.join certDb 28286 28287 28288 r28286 r28287))) (OptReplay.join certDb 28288 28291 28294 (OptReplay.join certDb 28288 28289 28291 r28288 (OptReplay.join certDb 28289 28290 28291 r28289 r28290)) (OptReplay.join certDb 28291 28292 28294 r28291 (OptReplay.join certDb 28292 28293 28294 r28292 r28293))))) (OptReplay.join certDb 28294 28305 28317 (OptReplay.join certDb 28294 28299 28305 (OptReplay.join certDb 28294 28296 28299 (OptReplay.join certDb 28294 28295 28296 r28294 r28295) (OptReplay.join certDb 28296 28297 28299 r28296 (OptReplay.join certDb 28297 28298 28299 r28297 r28298))) (OptReplay.join certDb 28299 28302 28305 (OptReplay.join certDb 28299 28300 28302 r28299 (OptReplay.join certDb 28300 28301 28302 r28300 r28301)) (OptReplay.join certDb 28302 28303 28305 r28302 (OptReplay.join certDb 28303 28304 28305 r28303 r28304)))) (OptReplay.join certDb 28305 28311 28317 (OptReplay.join certDb 28305 28308 28311 (OptReplay.join certDb 28305 28306 28308 r28305 (OptReplay.join certDb 28306 28307 28308 r28306 r28307)) (OptReplay.join certDb 28308 28309 28311 r28308 (OptReplay.join certDb 28309 28310 28311 r28309 r28310))) (OptReplay.join certDb 28311 28314 28317 (OptReplay.join certDb 28311 28312 28314 r28311 (OptReplay.join certDb 28312 28313 28314 r28312 r28313)) (OptReplay.join certDb 28314 28315 28317 r28314 (OptReplay.join certDb 28315 28316 28317 r28315 r28316)))))))))) (OptReplay.join certDb 28317 28677 29037 (OptReplay.join certDb 28317 28497 28677 (OptReplay.join certDb 28317 28407 28497 (OptReplay.join certDb 28317 28362 28407 (OptReplay.join certDb 28317 28339 28362 (OptReplay.join certDb 28317 28328 28339 (OptReplay.join certDb 28317 28322 28328 (OptReplay.join certDb 28317 28319 28322 (OptReplay.join certDb 28317 28318 28319 r28317 r28318) (OptReplay.join certDb 28319 28320 28322 r28319 (OptReplay.join certDb 28320 28321 28322 r28320 r28321))) (OptReplay.join certDb 28322 28325 28328 (OptReplay.join certDb 28322 28323 28325 r28322 (OptReplay.join certDb 28323 28324 28325 r28323 r28324)) (OptReplay.join certDb 28325 28326 28328 r28325 (OptReplay.join certDb 28326 28327 28328 r28326 r28327)))) (OptReplay.join certDb 28328 28333 28339 (OptReplay.join certDb 28328 28330 28333 (OptReplay.join certDb 28328 28329 28330 r28328 r28329) (OptReplay.join certDb 28330 28331 28333 r28330 (OptReplay.join certDb 28331 28332 28333 r28331 r28332))) (OptReplay.join certDb 28333 28336 28339 (OptReplay.join certDb 28333 28334 28336 r28333 (OptReplay.join certDb 28334 28335 28336 r28334 r28335)) (OptReplay.join certDb 28336 28337 28339 r28336 (OptReplay.join certDb 28337 28338 28339 r28337 r28338))))) (OptReplay.join certDb 28339 28350 28362 (OptReplay.join certDb 28339 28344 28350 (OptReplay.join certDb 28339 28341 28344 (OptReplay.join certDb 28339 28340 28341 r28339 r28340) (OptReplay.join certDb 28341 28342 28344 r28341 (OptReplay.join certDb 28342 28343 28344 r28342 r28343))) (OptReplay.join certDb 28344 28347 28350 (OptReplay.join certDb 28344 28345 28347 r28344 (OptReplay.join certDb 28345 28346 28347 r28345 r28346)) (OptReplay.join certDb 28347 28348 28350 r28347 (OptReplay.join certDb 28348 28349 28350 r28348 r28349)))) (OptReplay.join certDb 28350 28356 28362 (OptReplay.join certDb 28350 28353 28356 (OptReplay.join certDb 28350 28351 28353 r28350 (OptReplay.join certDb 28351 28352 28353 r28351 r28352)) (OptReplay.join certDb 28353 28354 28356 r28353 (OptReplay.join certDb 28354 28355 28356 r28354 r28355))) (OptReplay.join certDb 28356 28359 28362 (OptReplay.join certDb 28356 28357 28359 r28356 (OptReplay.join certDb 28357 28358 28359 r28357 r28358)) (OptReplay.join certDb 28359 28360 28362 r28359 (OptReplay.join certDb 28360 28361 28362 r28360 r28361)))))) (OptReplay.join certDb 28362 28384 28407 (OptReplay.join certDb 28362 28373 28384 (OptReplay.join certDb 28362 28367 28373 (OptReplay.join certDb 28362 28364 28367 (OptReplay.join certDb 28362 28363 28364 r28362 r28363) (OptReplay.join certDb 28364 28365 28367 r28364 (OptReplay.join certDb 28365 28366 28367 r28365 r28366))) (OptReplay.join certDb 28367 28370 28373 (OptReplay.join certDb 28367 28368 28370 r28367 (OptReplay.join certDb 28368 28369 28370 r28368 r28369)) (OptReplay.join certDb 28370 28371 28373 r28370 (OptReplay.join certDb 28371 28372 28373 r28371 r28372)))) (OptReplay.join certDb 28373 28378 28384 (OptReplay.join certDb 28373 28375 28378 (OptReplay.join certDb 28373 28374 28375 r28373 r28374) (OptReplay.join certDb 28375 28376 28378 r28375 (OptReplay.join certDb 28376 28377 28378 r28376 r28377))) (OptReplay.join certDb 28378 28381 28384 (OptReplay.join certDb 28378 28379 28381 r28378 (OptReplay.join certDb 28379 28380 28381 r28379 r28380)) (OptReplay.join certDb 28381 28382 28384 r28381 (OptReplay.join certDb 28382 28383 28384 r28382 r28383))))) (OptReplay.join certDb 28384 28395 28407 (OptReplay.join certDb 28384 28389 28395 (OptReplay.join certDb 28384 28386 28389 (OptReplay.join certDb 28384 28385 28386 r28384 r28385) (OptReplay.join certDb 28386 28387 28389 r28386 (OptReplay.join certDb 28387 28388 28389 r28387 r28388))) (OptReplay.join certDb 28389 28392 28395 (OptReplay.join certDb 28389 28390 28392 r28389 (OptReplay.join certDb 28390 28391 28392 r28390 r28391)) (OptReplay.join certDb 28392 28393 28395 r28392 (OptReplay.join certDb 28393 28394 28395 r28393 r28394)))) (OptReplay.join certDb 28395 28401 28407 (OptReplay.join certDb 28395 28398 28401 (OptReplay.join certDb 28395 28396 28398 r28395 (OptReplay.join certDb 28396 28397 28398 r28396 r28397)) (OptReplay.join certDb 28398 28399 28401 r28398 (OptReplay.join certDb 28399 28400 28401 r28399 r28400))) (OptReplay.join certDb 28401 28404 28407 (OptReplay.join certDb 28401 28402 28404 r28401 (OptReplay.join certDb 28402 28403 28404 r28402 r28403)) (OptReplay.join certDb 28404 28405 28407 r28404 (OptReplay.join certDb 28405 28406 28407 r28405 r28406))))))) (OptReplay.join certDb 28407 28452 28497 (OptReplay.join certDb 28407 28429 28452 (OptReplay.join certDb 28407 28418 28429 (OptReplay.join certDb 28407 28412 28418 (OptReplay.join certDb 28407 28409 28412 (OptReplay.join certDb 28407 28408 28409 r28407 r28408) (OptReplay.join certDb 28409 28410 28412 r28409 (OptReplay.join certDb 28410 28411 28412 r28410 r28411))) (OptReplay.join certDb 28412 28415 28418 (OptReplay.join certDb 28412 28413 28415 r28412 (OptReplay.join certDb 28413 28414 28415 r28413 r28414)) (OptReplay.join certDb 28415 28416 28418 r28415 (OptReplay.join certDb 28416 28417 28418 r28416 r28417)))) (OptReplay.join certDb 28418 28423 28429 (OptReplay.join certDb 28418 28420 28423 (OptReplay.join certDb 28418 28419 28420 r28418 r28419) (OptReplay.join certDb 28420 28421 28423 r28420 (OptReplay.join certDb 28421 28422 28423 r28421 r28422))) (OptReplay.join certDb 28423 28426 28429 (OptReplay.join certDb 28423 28424 28426 r28423 (OptReplay.join certDb 28424 28425 28426 r28424 r28425)) (OptReplay.join certDb 28426 28427 28429 r28426 (OptReplay.join certDb 28427 28428 28429 r28427 r28428))))) (OptReplay.join certDb 28429 28440 28452 (OptReplay.join certDb 28429 28434 28440 (OptReplay.join certDb 28429 28431 28434 (OptReplay.join certDb 28429 28430 28431 r28429 r28430) (OptReplay.join certDb 28431 28432 28434 r28431 (OptReplay.join certDb 28432 28433 28434 r28432 r28433))) (OptReplay.join certDb 28434 28437 28440 (OptReplay.join certDb 28434 28435 28437 r28434 (OptReplay.join certDb 28435 28436 28437 r28435 r28436)) (OptReplay.join certDb 28437 28438 28440 r28437 (OptReplay.join certDb 28438 28439 28440 r28438 r28439)))) (OptReplay.join certDb 28440 28446 28452 (OptReplay.join certDb 28440 28443 28446 (OptReplay.join certDb 28440 28441 28443 r28440 (OptReplay.join certDb 28441 28442 28443 r28441 r28442)) (OptReplay.join certDb 28443 28444 28446 r28443 (OptReplay.join certDb 28444 28445 28446 r28444 r28445))) (OptReplay.join certDb 28446 28449 28452 (OptReplay.join certDb 28446 28447 28449 r28446 (OptReplay.join certDb 28447 28448 28449 r28447 r28448)) (OptReplay.join certDb 28449 28450 28452 r28449 (OptReplay.join certDb 28450 28451 28452 r28450 r28451)))))) (OptReplay.join certDb 28452 28474 28497 (OptReplay.join certDb 28452 28463 28474 (OptReplay.join certDb 28452 28457 28463 (OptReplay.join certDb 28452 28454 28457 (OptReplay.join certDb 28452 28453 28454 r28452 r28453) (OptReplay.join certDb 28454 28455 28457 r28454 (OptReplay.join certDb 28455 28456 28457 r28455 r28456))) (OptReplay.join certDb 28457 28460 28463 (OptReplay.join certDb 28457 28458 28460 r28457 (OptReplay.join certDb 28458 28459 28460 r28458 r28459)) (OptReplay.join certDb 28460 28461 28463 r28460 (OptReplay.join certDb 28461 28462 28463 r28461 r28462)))) (OptReplay.join certDb 28463 28468 28474 (OptReplay.join certDb 28463 28465 28468 (OptReplay.join certDb 28463 28464 28465 r28463 r28464) (OptReplay.join certDb 28465 28466 28468 r28465 (OptReplay.join certDb 28466 28467 28468 r28466 r28467))) (OptReplay.join certDb 28468 28471 28474 (OptReplay.join certDb 28468 28469 28471 r28468 (OptReplay.join certDb 28469 28470 28471 r28469 r28470)) (OptReplay.join certDb 28471 28472 28474 r28471 (OptReplay.join certDb 28472 28473 28474 r28472 r28473))))) (OptReplay.join certDb 28474 28485 28497 (OptReplay.join certDb 28474 28479 28485 (OptReplay.join certDb 28474 28476 28479 (OptReplay.join certDb 28474 28475 28476 r28474 r28475) (OptReplay.join certDb 28476 28477 28479 r28476 (OptReplay.join certDb 28477 28478 28479 r28477 r28478))) (OptReplay.join certDb 28479 28482 28485 (OptReplay.join certDb 28479 28480 28482 r28479 (OptReplay.join certDb 28480 28481 28482 r28480 r28481)) (OptReplay.join certDb 28482 28483 28485 r28482 (OptReplay.join certDb 28483 28484 28485 r28483 r28484)))) (OptReplay.join certDb 28485 28491 28497 (OptReplay.join certDb 28485 28488 28491 (OptReplay.join certDb 28485 28486 28488 r28485 (OptReplay.join certDb 28486 28487 28488 r28486 r28487)) (OptReplay.join certDb 28488 28489 28491 r28488 (OptReplay.join certDb 28489 28490 28491 r28489 r28490))) (OptReplay.join certDb 28491 28494 28497 (OptReplay.join certDb 28491 28492 28494 r28491 (OptReplay.join certDb 28492 28493 28494 r28492 r28493)) (OptReplay.join certDb 28494 28495 28497 r28494 (OptReplay.join certDb 28495 28496 28497 r28495 r28496)))))))) (OptReplay.join certDb 28497 28587 28677 (OptReplay.join certDb 28497 28542 28587 (OptReplay.join certDb 28497 28519 28542 (OptReplay.join certDb 28497 28508 28519 (OptReplay.join certDb 28497 28502 28508 (OptReplay.join certDb 28497 28499 28502 (OptReplay.join certDb 28497 28498 28499 r28497 r28498) (OptReplay.join certDb 28499 28500 28502 r28499 (OptReplay.join certDb 28500 28501 28502 r28500 r28501))) (OptReplay.join certDb 28502 28505 28508 (OptReplay.join certDb 28502 28503 28505 r28502 (OptReplay.join certDb 28503 28504 28505 r28503 r28504)) (OptReplay.join certDb 28505 28506 28508 r28505 (OptReplay.join certDb 28506 28507 28508 r28506 r28507)))) (OptReplay.join certDb 28508 28513 28519 (OptReplay.join certDb 28508 28510 28513 (OptReplay.join certDb 28508 28509 28510 r28508 r28509) (OptReplay.join certDb 28510 28511 28513 r28510 (OptReplay.join certDb 28511 28512 28513 r28511 r28512))) (OptReplay.join certDb 28513 28516 28519 (OptReplay.join certDb 28513 28514 28516 r28513 (OptReplay.join certDb 28514 28515 28516 r28514 r28515)) (OptReplay.join certDb 28516 28517 28519 r28516 (OptReplay.join certDb 28517 28518 28519 r28517 r28518))))) (OptReplay.join certDb 28519 28530 28542 (OptReplay.join certDb 28519 28524 28530 (OptReplay.join certDb 28519 28521 28524 (OptReplay.join certDb 28519 28520 28521 r28519 r28520) (OptReplay.join certDb 28521 28522 28524 r28521 (OptReplay.join certDb 28522 28523 28524 r28522 r28523))) (OptReplay.join certDb 28524 28527 28530 (OptReplay.join certDb 28524 28525 28527 r28524 (OptReplay.join certDb 28525 28526 28527 r28525 r28526)) (OptReplay.join certDb 28527 28528 28530 r28527 (OptReplay.join certDb 28528 28529 28530 r28528 r28529)))) (OptReplay.join certDb 28530 28536 28542 (OptReplay.join certDb 28530 28533 28536 (OptReplay.join certDb 28530 28531 28533 r28530 (OptReplay.join certDb 28531 28532 28533 r28531 r28532)) (OptReplay.join certDb 28533 28534 28536 r28533 (OptReplay.join certDb 28534 28535 28536 r28534 r28535))) (OptReplay.join certDb 28536 28539 28542 (OptReplay.join certDb 28536 28537 28539 r28536 (OptReplay.join certDb 28537 28538 28539 r28537 r28538)) (OptReplay.join certDb 28539 28540 28542 r28539 (OptReplay.join certDb 28540 28541 28542 r28540 r28541)))))) (OptReplay.join certDb 28542 28564 28587 (OptReplay.join certDb 28542 28553 28564 (OptReplay.join certDb 28542 28547 28553 (OptReplay.join certDb 28542 28544 28547 (OptReplay.join certDb 28542 28543 28544 r28542 r28543) (OptReplay.join certDb 28544 28545 28547 r28544 (OptReplay.join certDb 28545 28546 28547 r28545 r28546))) (OptReplay.join certDb 28547 28550 28553 (OptReplay.join certDb 28547 28548 28550 r28547 (OptReplay.join certDb 28548 28549 28550 r28548 r28549)) (OptReplay.join certDb 28550 28551 28553 r28550 (OptReplay.join certDb 28551 28552 28553 r28551 r28552)))) (OptReplay.join certDb 28553 28558 28564 (OptReplay.join certDb 28553 28555 28558 (OptReplay.join certDb 28553 28554 28555 r28553 r28554) (OptReplay.join certDb 28555 28556 28558 r28555 (OptReplay.join certDb 28556 28557 28558 r28556 r28557))) (OptReplay.join certDb 28558 28561 28564 (OptReplay.join certDb 28558 28559 28561 r28558 (OptReplay.join certDb 28559 28560 28561 r28559 r28560)) (OptReplay.join certDb 28561 28562 28564 r28561 (OptReplay.join certDb 28562 28563 28564 r28562 r28563))))) (OptReplay.join certDb 28564 28575 28587 (OptReplay.join certDb 28564 28569 28575 (OptReplay.join certDb 28564 28566 28569 (OptReplay.join certDb 28564 28565 28566 r28564 r28565) (OptReplay.join certDb 28566 28567 28569 r28566 (OptReplay.join certDb 28567 28568 28569 r28567 r28568))) (OptReplay.join certDb 28569 28572 28575 (OptReplay.join certDb 28569 28570 28572 r28569 (OptReplay.join certDb 28570 28571 28572 r28570 r28571)) (OptReplay.join certDb 28572 28573 28575 r28572 (OptReplay.join certDb 28573 28574 28575 r28573 r28574)))) (OptReplay.join certDb 28575 28581 28587 (OptReplay.join certDb 28575 28578 28581 (OptReplay.join certDb 28575 28576 28578 r28575 (OptReplay.join certDb 28576 28577 28578 r28576 r28577)) (OptReplay.join certDb 28578 28579 28581 r28578 (OptReplay.join certDb 28579 28580 28581 r28579 r28580))) (OptReplay.join certDb 28581 28584 28587 (OptReplay.join certDb 28581 28582 28584 r28581 (OptReplay.join certDb 28582 28583 28584 r28582 r28583)) (OptReplay.join certDb 28584 28585 28587 r28584 (OptReplay.join certDb 28585 28586 28587 r28585 r28586))))))) (OptReplay.join certDb 28587 28632 28677 (OptReplay.join certDb 28587 28609 28632 (OptReplay.join certDb 28587 28598 28609 (OptReplay.join certDb 28587 28592 28598 (OptReplay.join certDb 28587 28589 28592 (OptReplay.join certDb 28587 28588 28589 r28587 r28588) (OptReplay.join certDb 28589 28590 28592 r28589 (OptReplay.join certDb 28590 28591 28592 r28590 r28591))) (OptReplay.join certDb 28592 28595 28598 (OptReplay.join certDb 28592 28593 28595 r28592 (OptReplay.join certDb 28593 28594 28595 r28593 r28594)) (OptReplay.join certDb 28595 28596 28598 r28595 (OptReplay.join certDb 28596 28597 28598 r28596 r28597)))) (OptReplay.join certDb 28598 28603 28609 (OptReplay.join certDb 28598 28600 28603 (OptReplay.join certDb 28598 28599 28600 r28598 r28599) (OptReplay.join certDb 28600 28601 28603 r28600 (OptReplay.join certDb 28601 28602 28603 r28601 r28602))) (OptReplay.join certDb 28603 28606 28609 (OptReplay.join certDb 28603 28604 28606 r28603 (OptReplay.join certDb 28604 28605 28606 r28604 r28605)) (OptReplay.join certDb 28606 28607 28609 r28606 (OptReplay.join certDb 28607 28608 28609 r28607 r28608))))) (OptReplay.join certDb 28609 28620 28632 (OptReplay.join certDb 28609 28614 28620 (OptReplay.join certDb 28609 28611 28614 (OptReplay.join certDb 28609 28610 28611 r28609 r28610) (OptReplay.join certDb 28611 28612 28614 r28611 (OptReplay.join certDb 28612 28613 28614 r28612 r28613))) (OptReplay.join certDb 28614 28617 28620 (OptReplay.join certDb 28614 28615 28617 r28614 (OptReplay.join certDb 28615 28616 28617 r28615 r28616)) (OptReplay.join certDb 28617 28618 28620 r28617 (OptReplay.join certDb 28618 28619 28620 r28618 r28619)))) (OptReplay.join certDb 28620 28626 28632 (OptReplay.join certDb 28620 28623 28626 (OptReplay.join certDb 28620 28621 28623 r28620 (OptReplay.join certDb 28621 28622 28623 r28621 r28622)) (OptReplay.join certDb 28623 28624 28626 r28623 (OptReplay.join certDb 28624 28625 28626 r28624 r28625))) (OptReplay.join certDb 28626 28629 28632 (OptReplay.join certDb 28626 28627 28629 r28626 (OptReplay.join certDb 28627 28628 28629 r28627 r28628)) (OptReplay.join certDb 28629 28630 28632 r28629 (OptReplay.join certDb 28630 28631 28632 r28630 r28631)))))) (OptReplay.join certDb 28632 28654 28677 (OptReplay.join certDb 28632 28643 28654 (OptReplay.join certDb 28632 28637 28643 (OptReplay.join certDb 28632 28634 28637 (OptReplay.join certDb 28632 28633 28634 r28632 r28633) (OptReplay.join certDb 28634 28635 28637 r28634 (OptReplay.join certDb 28635 28636 28637 r28635 r28636))) (OptReplay.join certDb 28637 28640 28643 (OptReplay.join certDb 28637 28638 28640 r28637 (OptReplay.join certDb 28638 28639 28640 r28638 r28639)) (OptReplay.join certDb 28640 28641 28643 r28640 (OptReplay.join certDb 28641 28642 28643 r28641 r28642)))) (OptReplay.join certDb 28643 28648 28654 (OptReplay.join certDb 28643 28645 28648 (OptReplay.join certDb 28643 28644 28645 r28643 r28644) (OptReplay.join certDb 28645 28646 28648 r28645 (OptReplay.join certDb 28646 28647 28648 r28646 r28647))) (OptReplay.join certDb 28648 28651 28654 (OptReplay.join certDb 28648 28649 28651 r28648 (OptReplay.join certDb 28649 28650 28651 r28649 r28650)) (OptReplay.join certDb 28651 28652 28654 r28651 (OptReplay.join certDb 28652 28653 28654 r28652 r28653))))) (OptReplay.join certDb 28654 28665 28677 (OptReplay.join certDb 28654 28659 28665 (OptReplay.join certDb 28654 28656 28659 (OptReplay.join certDb 28654 28655 28656 r28654 r28655) (OptReplay.join certDb 28656 28657 28659 r28656 (OptReplay.join certDb 28657 28658 28659 r28657 r28658))) (OptReplay.join certDb 28659 28662 28665 (OptReplay.join certDb 28659 28660 28662 r28659 (OptReplay.join certDb 28660 28661 28662 r28660 r28661)) (OptReplay.join certDb 28662 28663 28665 r28662 (OptReplay.join certDb 28663 28664 28665 r28663 r28664)))) (OptReplay.join certDb 28665 28671 28677 (OptReplay.join certDb 28665 28668 28671 (OptReplay.join certDb 28665 28666 28668 r28665 (OptReplay.join certDb 28666 28667 28668 r28666 r28667)) (OptReplay.join certDb 28668 28669 28671 r28668 (OptReplay.join certDb 28669 28670 28671 r28669 r28670))) (OptReplay.join certDb 28671 28674 28677 (OptReplay.join certDb 28671 28672 28674 r28671 (OptReplay.join certDb 28672 28673 28674 r28672 r28673)) (OptReplay.join certDb 28674 28675 28677 r28674 (OptReplay.join certDb 28675 28676 28677 r28675 r28676))))))))) (OptReplay.join certDb 28677 28857 29037 (OptReplay.join certDb 28677 28767 28857 (OptReplay.join certDb 28677 28722 28767 (OptReplay.join certDb 28677 28699 28722 (OptReplay.join certDb 28677 28688 28699 (OptReplay.join certDb 28677 28682 28688 (OptReplay.join certDb 28677 28679 28682 (OptReplay.join certDb 28677 28678 28679 r28677 r28678) (OptReplay.join certDb 28679 28680 28682 r28679 (OptReplay.join certDb 28680 28681 28682 r28680 r28681))) (OptReplay.join certDb 28682 28685 28688 (OptReplay.join certDb 28682 28683 28685 r28682 (OptReplay.join certDb 28683 28684 28685 r28683 r28684)) (OptReplay.join certDb 28685 28686 28688 r28685 (OptReplay.join certDb 28686 28687 28688 r28686 r28687)))) (OptReplay.join certDb 28688 28693 28699 (OptReplay.join certDb 28688 28690 28693 (OptReplay.join certDb 28688 28689 28690 r28688 r28689) (OptReplay.join certDb 28690 28691 28693 r28690 (OptReplay.join certDb 28691 28692 28693 r28691 r28692))) (OptReplay.join certDb 28693 28696 28699 (OptReplay.join certDb 28693 28694 28696 r28693 (OptReplay.join certDb 28694 28695 28696 r28694 r28695)) (OptReplay.join certDb 28696 28697 28699 r28696 (OptReplay.join certDb 28697 28698 28699 r28697 r28698))))) (OptReplay.join certDb 28699 28710 28722 (OptReplay.join certDb 28699 28704 28710 (OptReplay.join certDb 28699 28701 28704 (OptReplay.join certDb 28699 28700 28701 r28699 r28700) (OptReplay.join certDb 28701 28702 28704 r28701 (OptReplay.join certDb 28702 28703 28704 r28702 r28703))) (OptReplay.join certDb 28704 28707 28710 (OptReplay.join certDb 28704 28705 28707 r28704 (OptReplay.join certDb 28705 28706 28707 r28705 r28706)) (OptReplay.join certDb 28707 28708 28710 r28707 (OptReplay.join certDb 28708 28709 28710 r28708 r28709)))) (OptReplay.join certDb 28710 28716 28722 (OptReplay.join certDb 28710 28713 28716 (OptReplay.join certDb 28710 28711 28713 r28710 (OptReplay.join certDb 28711 28712 28713 r28711 r28712)) (OptReplay.join certDb 28713 28714 28716 r28713 (OptReplay.join certDb 28714 28715 28716 r28714 r28715))) (OptReplay.join certDb 28716 28719 28722 (OptReplay.join certDb 28716 28717 28719 r28716 (OptReplay.join certDb 28717 28718 28719 r28717 r28718)) (OptReplay.join certDb 28719 28720 28722 r28719 (OptReplay.join certDb 28720 28721 28722 r28720 r28721)))))) (OptReplay.join certDb 28722 28744 28767 (OptReplay.join certDb 28722 28733 28744 (OptReplay.join certDb 28722 28727 28733 (OptReplay.join certDb 28722 28724 28727 (OptReplay.join certDb 28722 28723 28724 r28722 r28723) (OptReplay.join certDb 28724 28725 28727 r28724 (OptReplay.join certDb 28725 28726 28727 r28725 r28726))) (OptReplay.join certDb 28727 28730 28733 (OptReplay.join certDb 28727 28728 28730 r28727 (OptReplay.join certDb 28728 28729 28730 r28728 r28729)) (OptReplay.join certDb 28730 28731 28733 r28730 (OptReplay.join certDb 28731 28732 28733 r28731 r28732)))) (OptReplay.join certDb 28733 28738 28744 (OptReplay.join certDb 28733 28735 28738 (OptReplay.join certDb 28733 28734 28735 r28733 r28734) (OptReplay.join certDb 28735 28736 28738 r28735 (OptReplay.join certDb 28736 28737 28738 r28736 r28737))) (OptReplay.join certDb 28738 28741 28744 (OptReplay.join certDb 28738 28739 28741 r28738 (OptReplay.join certDb 28739 28740 28741 r28739 r28740)) (OptReplay.join certDb 28741 28742 28744 r28741 (OptReplay.join certDb 28742 28743 28744 r28742 r28743))))) (OptReplay.join certDb 28744 28755 28767 (OptReplay.join certDb 28744 28749 28755 (OptReplay.join certDb 28744 28746 28749 (OptReplay.join certDb 28744 28745 28746 r28744 r28745) (OptReplay.join certDb 28746 28747 28749 r28746 (OptReplay.join certDb 28747 28748 28749 r28747 r28748))) (OptReplay.join certDb 28749 28752 28755 (OptReplay.join certDb 28749 28750 28752 r28749 (OptReplay.join certDb 28750 28751 28752 r28750 r28751)) (OptReplay.join certDb 28752 28753 28755 r28752 (OptReplay.join certDb 28753 28754 28755 r28753 r28754)))) (OptReplay.join certDb 28755 28761 28767 (OptReplay.join certDb 28755 28758 28761 (OptReplay.join certDb 28755 28756 28758 r28755 (OptReplay.join certDb 28756 28757 28758 r28756 r28757)) (OptReplay.join certDb 28758 28759 28761 r28758 (OptReplay.join certDb 28759 28760 28761 r28759 r28760))) (OptReplay.join certDb 28761 28764 28767 (OptReplay.join certDb 28761 28762 28764 r28761 (OptReplay.join certDb 28762 28763 28764 r28762 r28763)) (OptReplay.join certDb 28764 28765 28767 r28764 (OptReplay.join certDb 28765 28766 28767 r28765 r28766))))))) (OptReplay.join certDb 28767 28812 28857 (OptReplay.join certDb 28767 28789 28812 (OptReplay.join certDb 28767 28778 28789 (OptReplay.join certDb 28767 28772 28778 (OptReplay.join certDb 28767 28769 28772 (OptReplay.join certDb 28767 28768 28769 r28767 r28768) (OptReplay.join certDb 28769 28770 28772 r28769 (OptReplay.join certDb 28770 28771 28772 r28770 r28771))) (OptReplay.join certDb 28772 28775 28778 (OptReplay.join certDb 28772 28773 28775 r28772 (OptReplay.join certDb 28773 28774 28775 r28773 r28774)) (OptReplay.join certDb 28775 28776 28778 r28775 (OptReplay.join certDb 28776 28777 28778 r28776 r28777)))) (OptReplay.join certDb 28778 28783 28789 (OptReplay.join certDb 28778 28780 28783 (OptReplay.join certDb 28778 28779 28780 r28778 r28779) (OptReplay.join certDb 28780 28781 28783 r28780 (OptReplay.join certDb 28781 28782 28783 r28781 r28782))) (OptReplay.join certDb 28783 28786 28789 (OptReplay.join certDb 28783 28784 28786 r28783 (OptReplay.join certDb 28784 28785 28786 r28784 r28785)) (OptReplay.join certDb 28786 28787 28789 r28786 (OptReplay.join certDb 28787 28788 28789 r28787 r28788))))) (OptReplay.join certDb 28789 28800 28812 (OptReplay.join certDb 28789 28794 28800 (OptReplay.join certDb 28789 28791 28794 (OptReplay.join certDb 28789 28790 28791 r28789 r28790) (OptReplay.join certDb 28791 28792 28794 r28791 (OptReplay.join certDb 28792 28793 28794 r28792 r28793))) (OptReplay.join certDb 28794 28797 28800 (OptReplay.join certDb 28794 28795 28797 r28794 (OptReplay.join certDb 28795 28796 28797 r28795 r28796)) (OptReplay.join certDb 28797 28798 28800 r28797 (OptReplay.join certDb 28798 28799 28800 r28798 r28799)))) (OptReplay.join certDb 28800 28806 28812 (OptReplay.join certDb 28800 28803 28806 (OptReplay.join certDb 28800 28801 28803 r28800 (OptReplay.join certDb 28801 28802 28803 r28801 r28802)) (OptReplay.join certDb 28803 28804 28806 r28803 (OptReplay.join certDb 28804 28805 28806 r28804 r28805))) (OptReplay.join certDb 28806 28809 28812 (OptReplay.join certDb 28806 28807 28809 r28806 (OptReplay.join certDb 28807 28808 28809 r28807 r28808)) (OptReplay.join certDb 28809 28810 28812 r28809 (OptReplay.join certDb 28810 28811 28812 r28810 r28811)))))) (OptReplay.join certDb 28812 28834 28857 (OptReplay.join certDb 28812 28823 28834 (OptReplay.join certDb 28812 28817 28823 (OptReplay.join certDb 28812 28814 28817 (OptReplay.join certDb 28812 28813 28814 r28812 r28813) (OptReplay.join certDb 28814 28815 28817 r28814 (OptReplay.join certDb 28815 28816 28817 r28815 r28816))) (OptReplay.join certDb 28817 28820 28823 (OptReplay.join certDb 28817 28818 28820 r28817 (OptReplay.join certDb 28818 28819 28820 r28818 r28819)) (OptReplay.join certDb 28820 28821 28823 r28820 (OptReplay.join certDb 28821 28822 28823 r28821 r28822)))) (OptReplay.join certDb 28823 28828 28834 (OptReplay.join certDb 28823 28825 28828 (OptReplay.join certDb 28823 28824 28825 r28823 r28824) (OptReplay.join certDb 28825 28826 28828 r28825 (OptReplay.join certDb 28826 28827 28828 r28826 r28827))) (OptReplay.join certDb 28828 28831 28834 (OptReplay.join certDb 28828 28829 28831 r28828 (OptReplay.join certDb 28829 28830 28831 r28829 r28830)) (OptReplay.join certDb 28831 28832 28834 r28831 (OptReplay.join certDb 28832 28833 28834 r28832 r28833))))) (OptReplay.join certDb 28834 28845 28857 (OptReplay.join certDb 28834 28839 28845 (OptReplay.join certDb 28834 28836 28839 (OptReplay.join certDb 28834 28835 28836 r28834 r28835) (OptReplay.join certDb 28836 28837 28839 r28836 (OptReplay.join certDb 28837 28838 28839 r28837 r28838))) (OptReplay.join certDb 28839 28842 28845 (OptReplay.join certDb 28839 28840 28842 r28839 (OptReplay.join certDb 28840 28841 28842 r28840 r28841)) (OptReplay.join certDb 28842 28843 28845 r28842 (OptReplay.join certDb 28843 28844 28845 r28843 r28844)))) (OptReplay.join certDb 28845 28851 28857 (OptReplay.join certDb 28845 28848 28851 (OptReplay.join certDb 28845 28846 28848 r28845 (OptReplay.join certDb 28846 28847 28848 r28846 r28847)) (OptReplay.join certDb 28848 28849 28851 r28848 (OptReplay.join certDb 28849 28850 28851 r28849 r28850))) (OptReplay.join certDb 28851 28854 28857 (OptReplay.join certDb 28851 28852 28854 r28851 (OptReplay.join certDb 28852 28853 28854 r28852 r28853)) (OptReplay.join certDb 28854 28855 28857 r28854 (OptReplay.join certDb 28855 28856 28857 r28855 r28856)))))))) (OptReplay.join certDb 28857 28947 29037 (OptReplay.join certDb 28857 28902 28947 (OptReplay.join certDb 28857 28879 28902 (OptReplay.join certDb 28857 28868 28879 (OptReplay.join certDb 28857 28862 28868 (OptReplay.join certDb 28857 28859 28862 (OptReplay.join certDb 28857 28858 28859 r28857 r28858) (OptReplay.join certDb 28859 28860 28862 r28859 (OptReplay.join certDb 28860 28861 28862 r28860 r28861))) (OptReplay.join certDb 28862 28865 28868 (OptReplay.join certDb 28862 28863 28865 r28862 (OptReplay.join certDb 28863 28864 28865 r28863 r28864)) (OptReplay.join certDb 28865 28866 28868 r28865 (OptReplay.join certDb 28866 28867 28868 r28866 r28867)))) (OptReplay.join certDb 28868 28873 28879 (OptReplay.join certDb 28868 28870 28873 (OptReplay.join certDb 28868 28869 28870 r28868 r28869) (OptReplay.join certDb 28870 28871 28873 r28870 (OptReplay.join certDb 28871 28872 28873 r28871 r28872))) (OptReplay.join certDb 28873 28876 28879 (OptReplay.join certDb 28873 28874 28876 r28873 (OptReplay.join certDb 28874 28875 28876 r28874 r28875)) (OptReplay.join certDb 28876 28877 28879 r28876 (OptReplay.join certDb 28877 28878 28879 r28877 r28878))))) (OptReplay.join certDb 28879 28890 28902 (OptReplay.join certDb 28879 28884 28890 (OptReplay.join certDb 28879 28881 28884 (OptReplay.join certDb 28879 28880 28881 r28879 r28880) (OptReplay.join certDb 28881 28882 28884 r28881 (OptReplay.join certDb 28882 28883 28884 r28882 r28883))) (OptReplay.join certDb 28884 28887 28890 (OptReplay.join certDb 28884 28885 28887 r28884 (OptReplay.join certDb 28885 28886 28887 r28885 r28886)) (OptReplay.join certDb 28887 28888 28890 r28887 (OptReplay.join certDb 28888 28889 28890 r28888 r28889)))) (OptReplay.join certDb 28890 28896 28902 (OptReplay.join certDb 28890 28893 28896 (OptReplay.join certDb 28890 28891 28893 r28890 (OptReplay.join certDb 28891 28892 28893 r28891 r28892)) (OptReplay.join certDb 28893 28894 28896 r28893 (OptReplay.join certDb 28894 28895 28896 r28894 r28895))) (OptReplay.join certDb 28896 28899 28902 (OptReplay.join certDb 28896 28897 28899 r28896 (OptReplay.join certDb 28897 28898 28899 r28897 r28898)) (OptReplay.join certDb 28899 28900 28902 r28899 (OptReplay.join certDb 28900 28901 28902 r28900 r28901)))))) (OptReplay.join certDb 28902 28924 28947 (OptReplay.join certDb 28902 28913 28924 (OptReplay.join certDb 28902 28907 28913 (OptReplay.join certDb 28902 28904 28907 (OptReplay.join certDb 28902 28903 28904 r28902 r28903) (OptReplay.join certDb 28904 28905 28907 r28904 (OptReplay.join certDb 28905 28906 28907 r28905 r28906))) (OptReplay.join certDb 28907 28910 28913 (OptReplay.join certDb 28907 28908 28910 r28907 (OptReplay.join certDb 28908 28909 28910 r28908 r28909)) (OptReplay.join certDb 28910 28911 28913 r28910 (OptReplay.join certDb 28911 28912 28913 r28911 r28912)))) (OptReplay.join certDb 28913 28918 28924 (OptReplay.join certDb 28913 28915 28918 (OptReplay.join certDb 28913 28914 28915 r28913 r28914) (OptReplay.join certDb 28915 28916 28918 r28915 (OptReplay.join certDb 28916 28917 28918 r28916 r28917))) (OptReplay.join certDb 28918 28921 28924 (OptReplay.join certDb 28918 28919 28921 r28918 (OptReplay.join certDb 28919 28920 28921 r28919 r28920)) (OptReplay.join certDb 28921 28922 28924 r28921 (OptReplay.join certDb 28922 28923 28924 r28922 r28923))))) (OptReplay.join certDb 28924 28935 28947 (OptReplay.join certDb 28924 28929 28935 (OptReplay.join certDb 28924 28926 28929 (OptReplay.join certDb 28924 28925 28926 r28924 r28925) (OptReplay.join certDb 28926 28927 28929 r28926 (OptReplay.join certDb 28927 28928 28929 r28927 r28928))) (OptReplay.join certDb 28929 28932 28935 (OptReplay.join certDb 28929 28930 28932 r28929 (OptReplay.join certDb 28930 28931 28932 r28930 r28931)) (OptReplay.join certDb 28932 28933 28935 r28932 (OptReplay.join certDb 28933 28934 28935 r28933 r28934)))) (OptReplay.join certDb 28935 28941 28947 (OptReplay.join certDb 28935 28938 28941 (OptReplay.join certDb 28935 28936 28938 r28935 (OptReplay.join certDb 28936 28937 28938 r28936 r28937)) (OptReplay.join certDb 28938 28939 28941 r28938 (OptReplay.join certDb 28939 28940 28941 r28939 r28940))) (OptReplay.join certDb 28941 28944 28947 (OptReplay.join certDb 28941 28942 28944 r28941 (OptReplay.join certDb 28942 28943 28944 r28942 r28943)) (OptReplay.join certDb 28944 28945 28947 r28944 (OptReplay.join certDb 28945 28946 28947 r28945 r28946))))))) (OptReplay.join certDb 28947 28992 29037 (OptReplay.join certDb 28947 28969 28992 (OptReplay.join certDb 28947 28958 28969 (OptReplay.join certDb 28947 28952 28958 (OptReplay.join certDb 28947 28949 28952 (OptReplay.join certDb 28947 28948 28949 r28947 r28948) (OptReplay.join certDb 28949 28950 28952 r28949 (OptReplay.join certDb 28950 28951 28952 r28950 r28951))) (OptReplay.join certDb 28952 28955 28958 (OptReplay.join certDb 28952 28953 28955 r28952 (OptReplay.join certDb 28953 28954 28955 r28953 r28954)) (OptReplay.join certDb 28955 28956 28958 r28955 (OptReplay.join certDb 28956 28957 28958 r28956 r28957)))) (OptReplay.join certDb 28958 28963 28969 (OptReplay.join certDb 28958 28960 28963 (OptReplay.join certDb 28958 28959 28960 r28958 r28959) (OptReplay.join certDb 28960 28961 28963 r28960 (OptReplay.join certDb 28961 28962 28963 r28961 r28962))) (OptReplay.join certDb 28963 28966 28969 (OptReplay.join certDb 28963 28964 28966 r28963 (OptReplay.join certDb 28964 28965 28966 r28964 r28965)) (OptReplay.join certDb 28966 28967 28969 r28966 (OptReplay.join certDb 28967 28968 28969 r28967 r28968))))) (OptReplay.join certDb 28969 28980 28992 (OptReplay.join certDb 28969 28974 28980 (OptReplay.join certDb 28969 28971 28974 (OptReplay.join certDb 28969 28970 28971 r28969 r28970) (OptReplay.join certDb 28971 28972 28974 r28971 (OptReplay.join certDb 28972 28973 28974 r28972 r28973))) (OptReplay.join certDb 28974 28977 28980 (OptReplay.join certDb 28974 28975 28977 r28974 (OptReplay.join certDb 28975 28976 28977 r28975 r28976)) (OptReplay.join certDb 28977 28978 28980 r28977 (OptReplay.join certDb 28978 28979 28980 r28978 r28979)))) (OptReplay.join certDb 28980 28986 28992 (OptReplay.join certDb 28980 28983 28986 (OptReplay.join certDb 28980 28981 28983 r28980 (OptReplay.join certDb 28981 28982 28983 r28981 r28982)) (OptReplay.join certDb 28983 28984 28986 r28983 (OptReplay.join certDb 28984 28985 28986 r28984 r28985))) (OptReplay.join certDb 28986 28989 28992 (OptReplay.join certDb 28986 28987 28989 r28986 (OptReplay.join certDb 28987 28988 28989 r28987 r28988)) (OptReplay.join certDb 28989 28990 28992 r28989 (OptReplay.join certDb 28990 28991 28992 r28990 r28991)))))) (OptReplay.join certDb 28992 29014 29037 (OptReplay.join certDb 28992 29003 29014 (OptReplay.join certDb 28992 28997 29003 (OptReplay.join certDb 28992 28994 28997 (OptReplay.join certDb 28992 28993 28994 r28992 r28993) (OptReplay.join certDb 28994 28995 28997 r28994 (OptReplay.join certDb 28995 28996 28997 r28995 r28996))) (OptReplay.join certDb 28997 29000 29003 (OptReplay.join certDb 28997 28998 29000 r28997 (OptReplay.join certDb 28998 28999 29000 r28998 r28999)) (OptReplay.join certDb 29000 29001 29003 r29000 (OptReplay.join certDb 29001 29002 29003 r29001 r29002)))) (OptReplay.join certDb 29003 29008 29014 (OptReplay.join certDb 29003 29005 29008 (OptReplay.join certDb 29003 29004 29005 r29003 r29004) (OptReplay.join certDb 29005 29006 29008 r29005 (OptReplay.join certDb 29006 29007 29008 r29006 r29007))) (OptReplay.join certDb 29008 29011 29014 (OptReplay.join certDb 29008 29009 29011 r29008 (OptReplay.join certDb 29009 29010 29011 r29009 r29010)) (OptReplay.join certDb 29011 29012 29014 r29011 (OptReplay.join certDb 29012 29013 29014 r29012 r29013))))) (OptReplay.join certDb 29014 29025 29037 (OptReplay.join certDb 29014 29019 29025 (OptReplay.join certDb 29014 29016 29019 (OptReplay.join certDb 29014 29015 29016 r29014 r29015) (OptReplay.join certDb 29016 29017 29019 r29016 (OptReplay.join certDb 29017 29018 29019 r29017 r29018))) (OptReplay.join certDb 29019 29022 29025 (OptReplay.join certDb 29019 29020 29022 r29019 (OptReplay.join certDb 29020 29021 29022 r29020 r29021)) (OptReplay.join certDb 29022 29023 29025 r29022 (OptReplay.join certDb 29023 29024 29025 r29023 r29024)))) (OptReplay.join certDb 29025 29031 29037 (OptReplay.join certDb 29025 29028 29031 (OptReplay.join certDb 29025 29026 29028 r29025 (OptReplay.join certDb 29026 29027 29028 r29026 r29027)) (OptReplay.join certDb 29028 29029 29031 r29028 (OptReplay.join certDb 29029 29030 29031 r29029 r29030))) (OptReplay.join certDb 29031 29034 29037 (OptReplay.join certDb 29031 29032 29034 r29031 (OptReplay.join certDb 29032 29033 29034 r29032 r29033)) (OptReplay.join certDb 29034 29035 29037 r29034 (OptReplay.join certDb 29035 29036 29037 r29035 r29036))))))))))) (OptReplay.join certDb 29037 29757 30477 (OptReplay.join certDb 29037 29397 29757 (OptReplay.join certDb 29037 29217 29397 (OptReplay.join certDb 29037 29127 29217 (OptReplay.join certDb 29037 29082 29127 (OptReplay.join certDb 29037 29059 29082 (OptReplay.join certDb 29037 29048 29059 (OptReplay.join certDb 29037 29042 29048 (OptReplay.join certDb 29037 29039 29042 (OptReplay.join certDb 29037 29038 29039 r29037 r29038) (OptReplay.join certDb 29039 29040 29042 r29039 (OptReplay.join certDb 29040 29041 29042 r29040 r29041))) (OptReplay.join certDb 29042 29045 29048 (OptReplay.join certDb 29042 29043 29045 r29042 (OptReplay.join certDb 29043 29044 29045 r29043 r29044)) (OptReplay.join certDb 29045 29046 29048 r29045 (OptReplay.join certDb 29046 29047 29048 r29046 r29047)))) (OptReplay.join certDb 29048 29053 29059 (OptReplay.join certDb 29048 29050 29053 (OptReplay.join certDb 29048 29049 29050 r29048 r29049) (OptReplay.join certDb 29050 29051 29053 r29050 (OptReplay.join certDb 29051 29052 29053 r29051 r29052))) (OptReplay.join certDb 29053 29056 29059 (OptReplay.join certDb 29053 29054 29056 r29053 (OptReplay.join certDb 29054 29055 29056 r29054 r29055)) (OptReplay.join certDb 29056 29057 29059 r29056 (OptReplay.join certDb 29057 29058 29059 r29057 r29058))))) (OptReplay.join certDb 29059 29070 29082 (OptReplay.join certDb 29059 29064 29070 (OptReplay.join certDb 29059 29061 29064 (OptReplay.join certDb 29059 29060 29061 r29059 r29060) (OptReplay.join certDb 29061 29062 29064 r29061 (OptReplay.join certDb 29062 29063 29064 r29062 r29063))) (OptReplay.join certDb 29064 29067 29070 (OptReplay.join certDb 29064 29065 29067 r29064 (OptReplay.join certDb 29065 29066 29067 r29065 r29066)) (OptReplay.join certDb 29067 29068 29070 r29067 (OptReplay.join certDb 29068 29069 29070 r29068 r29069)))) (OptReplay.join certDb 29070 29076 29082 (OptReplay.join certDb 29070 29073 29076 (OptReplay.join certDb 29070 29071 29073 r29070 (OptReplay.join certDb 29071 29072 29073 r29071 r29072)) (OptReplay.join certDb 29073 29074 29076 r29073 (OptReplay.join certDb 29074 29075 29076 r29074 r29075))) (OptReplay.join certDb 29076 29079 29082 (OptReplay.join certDb 29076 29077 29079 r29076 (OptReplay.join certDb 29077 29078 29079 r29077 r29078)) (OptReplay.join certDb 29079 29080 29082 r29079 (OptReplay.join certDb 29080 29081 29082 r29080 r29081)))))) (OptReplay.join certDb 29082 29104 29127 (OptReplay.join certDb 29082 29093 29104 (OptReplay.join certDb 29082 29087 29093 (OptReplay.join certDb 29082 29084 29087 (OptReplay.join certDb 29082 29083 29084 r29082 r29083) (OptReplay.join certDb 29084 29085 29087 r29084 (OptReplay.join certDb 29085 29086 29087 r29085 r29086))) (OptReplay.join certDb 29087 29090 29093 (OptReplay.join certDb 29087 29088 29090 r29087 (OptReplay.join certDb 29088 29089 29090 r29088 r29089)) (OptReplay.join certDb 29090 29091 29093 r29090 (OptReplay.join certDb 29091 29092 29093 r29091 r29092)))) (OptReplay.join certDb 29093 29098 29104 (OptReplay.join certDb 29093 29095 29098 (OptReplay.join certDb 29093 29094 29095 r29093 r29094) (OptReplay.join certDb 29095 29096 29098 r29095 (OptReplay.join certDb 29096 29097 29098 r29096 r29097))) (OptReplay.join certDb 29098 29101 29104 (OptReplay.join certDb 29098 29099 29101 r29098 (OptReplay.join certDb 29099 29100 29101 r29099 r29100)) (OptReplay.join certDb 29101 29102 29104 r29101 (OptReplay.join certDb 29102 29103 29104 r29102 r29103))))) (OptReplay.join certDb 29104 29115 29127 (OptReplay.join certDb 29104 29109 29115 (OptReplay.join certDb 29104 29106 29109 (OptReplay.join certDb 29104 29105 29106 r29104 r29105) (OptReplay.join certDb 29106 29107 29109 r29106 (OptReplay.join certDb 29107 29108 29109 r29107 r29108))) (OptReplay.join certDb 29109 29112 29115 (OptReplay.join certDb 29109 29110 29112 r29109 (OptReplay.join certDb 29110 29111 29112 r29110 r29111)) (OptReplay.join certDb 29112 29113 29115 r29112 (OptReplay.join certDb 29113 29114 29115 r29113 r29114)))) (OptReplay.join certDb 29115 29121 29127 (OptReplay.join certDb 29115 29118 29121 (OptReplay.join certDb 29115 29116 29118 r29115 (OptReplay.join certDb 29116 29117 29118 r29116 r29117)) (OptReplay.join certDb 29118 29119 29121 r29118 (OptReplay.join certDb 29119 29120 29121 r29119 r29120))) (OptReplay.join certDb 29121 29124 29127 (OptReplay.join certDb 29121 29122 29124 r29121 (OptReplay.join certDb 29122 29123 29124 r29122 r29123)) (OptReplay.join certDb 29124 29125 29127 r29124 (OptReplay.join certDb 29125 29126 29127 r29125 r29126))))))) (OptReplay.join certDb 29127 29172 29217 (OptReplay.join certDb 29127 29149 29172 (OptReplay.join certDb 29127 29138 29149 (OptReplay.join certDb 29127 29132 29138 (OptReplay.join certDb 29127 29129 29132 (OptReplay.join certDb 29127 29128 29129 r29127 r29128) (OptReplay.join certDb 29129 29130 29132 r29129 (OptReplay.join certDb 29130 29131 29132 r29130 r29131))) (OptReplay.join certDb 29132 29135 29138 (OptReplay.join certDb 29132 29133 29135 r29132 (OptReplay.join certDb 29133 29134 29135 r29133 r29134)) (OptReplay.join certDb 29135 29136 29138 r29135 (OptReplay.join certDb 29136 29137 29138 r29136 r29137)))) (OptReplay.join certDb 29138 29143 29149 (OptReplay.join certDb 29138 29140 29143 (OptReplay.join certDb 29138 29139 29140 r29138 r29139) (OptReplay.join certDb 29140 29141 29143 r29140 (OptReplay.join certDb 29141 29142 29143 r29141 r29142))) (OptReplay.join certDb 29143 29146 29149 (OptReplay.join certDb 29143 29144 29146 r29143 (OptReplay.join certDb 29144 29145 29146 r29144 r29145)) (OptReplay.join certDb 29146 29147 29149 r29146 (OptReplay.join certDb 29147 29148 29149 r29147 r29148))))) (OptReplay.join certDb 29149 29160 29172 (OptReplay.join certDb 29149 29154 29160 (OptReplay.join certDb 29149 29151 29154 (OptReplay.join certDb 29149 29150 29151 r29149 r29150) (OptReplay.join certDb 29151 29152 29154 r29151 (OptReplay.join certDb 29152 29153 29154 r29152 r29153))) (OptReplay.join certDb 29154 29157 29160 (OptReplay.join certDb 29154 29155 29157 r29154 (OptReplay.join certDb 29155 29156 29157 r29155 r29156)) (OptReplay.join certDb 29157 29158 29160 r29157 (OptReplay.join certDb 29158 29159 29160 r29158 r29159)))) (OptReplay.join certDb 29160 29166 29172 (OptReplay.join certDb 29160 29163 29166 (OptReplay.join certDb 29160 29161 29163 r29160 (OptReplay.join certDb 29161 29162 29163 r29161 r29162)) (OptReplay.join certDb 29163 29164 29166 r29163 (OptReplay.join certDb 29164 29165 29166 r29164 r29165))) (OptReplay.join certDb 29166 29169 29172 (OptReplay.join certDb 29166 29167 29169 r29166 (OptReplay.join certDb 29167 29168 29169 r29167 r29168)) (OptReplay.join certDb 29169 29170 29172 r29169 (OptReplay.join certDb 29170 29171 29172 r29170 r29171)))))) (OptReplay.join certDb 29172 29194 29217 (OptReplay.join certDb 29172 29183 29194 (OptReplay.join certDb 29172 29177 29183 (OptReplay.join certDb 29172 29174 29177 (OptReplay.join certDb 29172 29173 29174 r29172 r29173) (OptReplay.join certDb 29174 29175 29177 r29174 (OptReplay.join certDb 29175 29176 29177 r29175 r29176))) (OptReplay.join certDb 29177 29180 29183 (OptReplay.join certDb 29177 29178 29180 r29177 (OptReplay.join certDb 29178 29179 29180 r29178 r29179)) (OptReplay.join certDb 29180 29181 29183 r29180 (OptReplay.join certDb 29181 29182 29183 r29181 r29182)))) (OptReplay.join certDb 29183 29188 29194 (OptReplay.join certDb 29183 29185 29188 (OptReplay.join certDb 29183 29184 29185 r29183 r29184) (OptReplay.join certDb 29185 29186 29188 r29185 (OptReplay.join certDb 29186 29187 29188 r29186 r29187))) (OptReplay.join certDb 29188 29191 29194 (OptReplay.join certDb 29188 29189 29191 r29188 (OptReplay.join certDb 29189 29190 29191 r29189 r29190)) (OptReplay.join certDb 29191 29192 29194 r29191 (OptReplay.join certDb 29192 29193 29194 r29192 r29193))))) (OptReplay.join certDb 29194 29205 29217 (OptReplay.join certDb 29194 29199 29205 (OptReplay.join certDb 29194 29196 29199 (OptReplay.join certDb 29194 29195 29196 r29194 r29195) (OptReplay.join certDb 29196 29197 29199 r29196 (OptReplay.join certDb 29197 29198 29199 r29197 r29198))) (OptReplay.join certDb 29199 29202 29205 (OptReplay.join certDb 29199 29200 29202 r29199 (OptReplay.join certDb 29200 29201 29202 r29200 r29201)) (OptReplay.join certDb 29202 29203 29205 r29202 (OptReplay.join certDb 29203 29204 29205 r29203 r29204)))) (OptReplay.join certDb 29205 29211 29217 (OptReplay.join certDb 29205 29208 29211 (OptReplay.join certDb 29205 29206 29208 r29205 (OptReplay.join certDb 29206 29207 29208 r29206 r29207)) (OptReplay.join certDb 29208 29209 29211 r29208 (OptReplay.join certDb 29209 29210 29211 r29209 r29210))) (OptReplay.join certDb 29211 29214 29217 (OptReplay.join certDb 29211 29212 29214 r29211 (OptReplay.join certDb 29212 29213 29214 r29212 r29213)) (OptReplay.join certDb 29214 29215 29217 r29214 (OptReplay.join certDb 29215 29216 29217 r29215 r29216)))))))) (OptReplay.join certDb 29217 29307 29397 (OptReplay.join certDb 29217 29262 29307 (OptReplay.join certDb 29217 29239 29262 (OptReplay.join certDb 29217 29228 29239 (OptReplay.join certDb 29217 29222 29228 (OptReplay.join certDb 29217 29219 29222 (OptReplay.join certDb 29217 29218 29219 r29217 r29218) (OptReplay.join certDb 29219 29220 29222 r29219 (OptReplay.join certDb 29220 29221 29222 r29220 r29221))) (OptReplay.join certDb 29222 29225 29228 (OptReplay.join certDb 29222 29223 29225 r29222 (OptReplay.join certDb 29223 29224 29225 r29223 r29224)) (OptReplay.join certDb 29225 29226 29228 r29225 (OptReplay.join certDb 29226 29227 29228 r29226 r29227)))) (OptReplay.join certDb 29228 29233 29239 (OptReplay.join certDb 29228 29230 29233 (OptReplay.join certDb 29228 29229 29230 r29228 r29229) (OptReplay.join certDb 29230 29231 29233 r29230 (OptReplay.join certDb 29231 29232 29233 r29231 r29232))) (OptReplay.join certDb 29233 29236 29239 (OptReplay.join certDb 29233 29234 29236 r29233 (OptReplay.join certDb 29234 29235 29236 r29234 r29235)) (OptReplay.join certDb 29236 29237 29239 r29236 (OptReplay.join certDb 29237 29238 29239 r29237 r29238))))) (OptReplay.join certDb 29239 29250 29262 (OptReplay.join certDb 29239 29244 29250 (OptReplay.join certDb 29239 29241 29244 (OptReplay.join certDb 29239 29240 29241 r29239 r29240) (OptReplay.join certDb 29241 29242 29244 r29241 (OptReplay.join certDb 29242 29243 29244 r29242 r29243))) (OptReplay.join certDb 29244 29247 29250 (OptReplay.join certDb 29244 29245 29247 r29244 (OptReplay.join certDb 29245 29246 29247 r29245 r29246)) (OptReplay.join certDb 29247 29248 29250 r29247 (OptReplay.join certDb 29248 29249 29250 r29248 r29249)))) (OptReplay.join certDb 29250 29256 29262 (OptReplay.join certDb 29250 29253 29256 (OptReplay.join certDb 29250 29251 29253 r29250 (OptReplay.join certDb 29251 29252 29253 r29251 r29252)) (OptReplay.join certDb 29253 29254 29256 r29253 (OptReplay.join certDb 29254 29255 29256 r29254 r29255))) (OptReplay.join certDb 29256 29259 29262 (OptReplay.join certDb 29256 29257 29259 r29256 (OptReplay.join certDb 29257 29258 29259 r29257 r29258)) (OptReplay.join certDb 29259 29260 29262 r29259 (OptReplay.join certDb 29260 29261 29262 r29260 r29261)))))) (OptReplay.join certDb 29262 29284 29307 (OptReplay.join certDb 29262 29273 29284 (OptReplay.join certDb 29262 29267 29273 (OptReplay.join certDb 29262 29264 29267 (OptReplay.join certDb 29262 29263 29264 r29262 r29263) (OptReplay.join certDb 29264 29265 29267 r29264 (OptReplay.join certDb 29265 29266 29267 r29265 r29266))) (OptReplay.join certDb 29267 29270 29273 (OptReplay.join certDb 29267 29268 29270 r29267 (OptReplay.join certDb 29268 29269 29270 r29268 r29269)) (OptReplay.join certDb 29270 29271 29273 r29270 (OptReplay.join certDb 29271 29272 29273 r29271 r29272)))) (OptReplay.join certDb 29273 29278 29284 (OptReplay.join certDb 29273 29275 29278 (OptReplay.join certDb 29273 29274 29275 r29273 r29274) (OptReplay.join certDb 29275 29276 29278 r29275 (OptReplay.join certDb 29276 29277 29278 r29276 r29277))) (OptReplay.join certDb 29278 29281 29284 (OptReplay.join certDb 29278 29279 29281 r29278 (OptReplay.join certDb 29279 29280 29281 r29279 r29280)) (OptReplay.join certDb 29281 29282 29284 r29281 (OptReplay.join certDb 29282 29283 29284 r29282 r29283))))) (OptReplay.join certDb 29284 29295 29307 (OptReplay.join certDb 29284 29289 29295 (OptReplay.join certDb 29284 29286 29289 (OptReplay.join certDb 29284 29285 29286 r29284 r29285) (OptReplay.join certDb 29286 29287 29289 r29286 (OptReplay.join certDb 29287 29288 29289 r29287 r29288))) (OptReplay.join certDb 29289 29292 29295 (OptReplay.join certDb 29289 29290 29292 r29289 (OptReplay.join certDb 29290 29291 29292 r29290 r29291)) (OptReplay.join certDb 29292 29293 29295 r29292 (OptReplay.join certDb 29293 29294 29295 r29293 r29294)))) (OptReplay.join certDb 29295 29301 29307 (OptReplay.join certDb 29295 29298 29301 (OptReplay.join certDb 29295 29296 29298 r29295 (OptReplay.join certDb 29296 29297 29298 r29296 r29297)) (OptReplay.join certDb 29298 29299 29301 r29298 (OptReplay.join certDb 29299 29300 29301 r29299 r29300))) (OptReplay.join certDb 29301 29304 29307 (OptReplay.join certDb 29301 29302 29304 r29301 (OptReplay.join certDb 29302 29303 29304 r29302 r29303)) (OptReplay.join certDb 29304 29305 29307 r29304 (OptReplay.join certDb 29305 29306 29307 r29305 r29306))))))) (OptReplay.join certDb 29307 29352 29397 (OptReplay.join certDb 29307 29329 29352 (OptReplay.join certDb 29307 29318 29329 (OptReplay.join certDb 29307 29312 29318 (OptReplay.join certDb 29307 29309 29312 (OptReplay.join certDb 29307 29308 29309 r29307 r29308) (OptReplay.join certDb 29309 29310 29312 r29309 (OptReplay.join certDb 29310 29311 29312 r29310 r29311))) (OptReplay.join certDb 29312 29315 29318 (OptReplay.join certDb 29312 29313 29315 r29312 (OptReplay.join certDb 29313 29314 29315 r29313 r29314)) (OptReplay.join certDb 29315 29316 29318 r29315 (OptReplay.join certDb 29316 29317 29318 r29316 r29317)))) (OptReplay.join certDb 29318 29323 29329 (OptReplay.join certDb 29318 29320 29323 (OptReplay.join certDb 29318 29319 29320 r29318 r29319) (OptReplay.join certDb 29320 29321 29323 r29320 (OptReplay.join certDb 29321 29322 29323 r29321 r29322))) (OptReplay.join certDb 29323 29326 29329 (OptReplay.join certDb 29323 29324 29326 r29323 (OptReplay.join certDb 29324 29325 29326 r29324 r29325)) (OptReplay.join certDb 29326 29327 29329 r29326 (OptReplay.join certDb 29327 29328 29329 r29327 r29328))))) (OptReplay.join certDb 29329 29340 29352 (OptReplay.join certDb 29329 29334 29340 (OptReplay.join certDb 29329 29331 29334 (OptReplay.join certDb 29329 29330 29331 r29329 r29330) (OptReplay.join certDb 29331 29332 29334 r29331 (OptReplay.join certDb 29332 29333 29334 r29332 r29333))) (OptReplay.join certDb 29334 29337 29340 (OptReplay.join certDb 29334 29335 29337 r29334 (OptReplay.join certDb 29335 29336 29337 r29335 r29336)) (OptReplay.join certDb 29337 29338 29340 r29337 (OptReplay.join certDb 29338 29339 29340 r29338 r29339)))) (OptReplay.join certDb 29340 29346 29352 (OptReplay.join certDb 29340 29343 29346 (OptReplay.join certDb 29340 29341 29343 r29340 (OptReplay.join certDb 29341 29342 29343 r29341 r29342)) (OptReplay.join certDb 29343 29344 29346 r29343 (OptReplay.join certDb 29344 29345 29346 r29344 r29345))) (OptReplay.join certDb 29346 29349 29352 (OptReplay.join certDb 29346 29347 29349 r29346 (OptReplay.join certDb 29347 29348 29349 r29347 r29348)) (OptReplay.join certDb 29349 29350 29352 r29349 (OptReplay.join certDb 29350 29351 29352 r29350 r29351)))))) (OptReplay.join certDb 29352 29374 29397 (OptReplay.join certDb 29352 29363 29374 (OptReplay.join certDb 29352 29357 29363 (OptReplay.join certDb 29352 29354 29357 (OptReplay.join certDb 29352 29353 29354 r29352 r29353) (OptReplay.join certDb 29354 29355 29357 r29354 (OptReplay.join certDb 29355 29356 29357 r29355 r29356))) (OptReplay.join certDb 29357 29360 29363 (OptReplay.join certDb 29357 29358 29360 r29357 (OptReplay.join certDb 29358 29359 29360 r29358 r29359)) (OptReplay.join certDb 29360 29361 29363 r29360 (OptReplay.join certDb 29361 29362 29363 r29361 r29362)))) (OptReplay.join certDb 29363 29368 29374 (OptReplay.join certDb 29363 29365 29368 (OptReplay.join certDb 29363 29364 29365 r29363 r29364) (OptReplay.join certDb 29365 29366 29368 r29365 (OptReplay.join certDb 29366 29367 29368 r29366 r29367))) (OptReplay.join certDb 29368 29371 29374 (OptReplay.join certDb 29368 29369 29371 r29368 (OptReplay.join certDb 29369 29370 29371 r29369 r29370)) (OptReplay.join certDb 29371 29372 29374 r29371 (OptReplay.join certDb 29372 29373 29374 r29372 r29373))))) (OptReplay.join certDb 29374 29385 29397 (OptReplay.join certDb 29374 29379 29385 (OptReplay.join certDb 29374 29376 29379 (OptReplay.join certDb 29374 29375 29376 r29374 r29375) (OptReplay.join certDb 29376 29377 29379 r29376 (OptReplay.join certDb 29377 29378 29379 r29377 r29378))) (OptReplay.join certDb 29379 29382 29385 (OptReplay.join certDb 29379 29380 29382 r29379 (OptReplay.join certDb 29380 29381 29382 r29380 r29381)) (OptReplay.join certDb 29382 29383 29385 r29382 (OptReplay.join certDb 29383 29384 29385 r29383 r29384)))) (OptReplay.join certDb 29385 29391 29397 (OptReplay.join certDb 29385 29388 29391 (OptReplay.join certDb 29385 29386 29388 r29385 (OptReplay.join certDb 29386 29387 29388 r29386 r29387)) (OptReplay.join certDb 29388 29389 29391 r29388 (OptReplay.join certDb 29389 29390 29391 r29389 r29390))) (OptReplay.join certDb 29391 29394 29397 (OptReplay.join certDb 29391 29392 29394 r29391 (OptReplay.join certDb 29392 29393 29394 r29392 r29393)) (OptReplay.join certDb 29394 29395 29397 r29394 (OptReplay.join certDb 29395 29396 29397 r29395 r29396))))))))) (OptReplay.join certDb 29397 29577 29757 (OptReplay.join certDb 29397 29487 29577 (OptReplay.join certDb 29397 29442 29487 (OptReplay.join certDb 29397 29419 29442 (OptReplay.join certDb 29397 29408 29419 (OptReplay.join certDb 29397 29402 29408 (OptReplay.join certDb 29397 29399 29402 (OptReplay.join certDb 29397 29398 29399 r29397 r29398) (OptReplay.join certDb 29399 29400 29402 r29399 (OptReplay.join certDb 29400 29401 29402 r29400 r29401))) (OptReplay.join certDb 29402 29405 29408 (OptReplay.join certDb 29402 29403 29405 r29402 (OptReplay.join certDb 29403 29404 29405 r29403 r29404)) (OptReplay.join certDb 29405 29406 29408 r29405 (OptReplay.join certDb 29406 29407 29408 r29406 r29407)))) (OptReplay.join certDb 29408 29413 29419 (OptReplay.join certDb 29408 29410 29413 (OptReplay.join certDb 29408 29409 29410 r29408 r29409) (OptReplay.join certDb 29410 29411 29413 r29410 (OptReplay.join certDb 29411 29412 29413 r29411 r29412))) (OptReplay.join certDb 29413 29416 29419 (OptReplay.join certDb 29413 29414 29416 r29413 (OptReplay.join certDb 29414 29415 29416 r29414 r29415)) (OptReplay.join certDb 29416 29417 29419 r29416 (OptReplay.join certDb 29417 29418 29419 r29417 r29418))))) (OptReplay.join certDb 29419 29430 29442 (OptReplay.join certDb 29419 29424 29430 (OptReplay.join certDb 29419 29421 29424 (OptReplay.join certDb 29419 29420 29421 r29419 r29420) (OptReplay.join certDb 29421 29422 29424 r29421 (OptReplay.join certDb 29422 29423 29424 r29422 r29423))) (OptReplay.join certDb 29424 29427 29430 (OptReplay.join certDb 29424 29425 29427 r29424 (OptReplay.join certDb 29425 29426 29427 r29425 r29426)) (OptReplay.join certDb 29427 29428 29430 r29427 (OptReplay.join certDb 29428 29429 29430 r29428 r29429)))) (OptReplay.join certDb 29430 29436 29442 (OptReplay.join certDb 29430 29433 29436 (OptReplay.join certDb 29430 29431 29433 r29430 (OptReplay.join certDb 29431 29432 29433 r29431 r29432)) (OptReplay.join certDb 29433 29434 29436 r29433 (OptReplay.join certDb 29434 29435 29436 r29434 r29435))) (OptReplay.join certDb 29436 29439 29442 (OptReplay.join certDb 29436 29437 29439 r29436 (OptReplay.join certDb 29437 29438 29439 r29437 r29438)) (OptReplay.join certDb 29439 29440 29442 r29439 (OptReplay.join certDb 29440 29441 29442 r29440 r29441)))))) (OptReplay.join certDb 29442 29464 29487 (OptReplay.join certDb 29442 29453 29464 (OptReplay.join certDb 29442 29447 29453 (OptReplay.join certDb 29442 29444 29447 (OptReplay.join certDb 29442 29443 29444 r29442 r29443) (OptReplay.join certDb 29444 29445 29447 r29444 (OptReplay.join certDb 29445 29446 29447 r29445 r29446))) (OptReplay.join certDb 29447 29450 29453 (OptReplay.join certDb 29447 29448 29450 r29447 (OptReplay.join certDb 29448 29449 29450 r29448 r29449)) (OptReplay.join certDb 29450 29451 29453 r29450 (OptReplay.join certDb 29451 29452 29453 r29451 r29452)))) (OptReplay.join certDb 29453 29458 29464 (OptReplay.join certDb 29453 29455 29458 (OptReplay.join certDb 29453 29454 29455 r29453 r29454) (OptReplay.join certDb 29455 29456 29458 r29455 (OptReplay.join certDb 29456 29457 29458 r29456 r29457))) (OptReplay.join certDb 29458 29461 29464 (OptReplay.join certDb 29458 29459 29461 r29458 (OptReplay.join certDb 29459 29460 29461 r29459 r29460)) (OptReplay.join certDb 29461 29462 29464 r29461 (OptReplay.join certDb 29462 29463 29464 r29462 r29463))))) (OptReplay.join certDb 29464 29475 29487 (OptReplay.join certDb 29464 29469 29475 (OptReplay.join certDb 29464 29466 29469 (OptReplay.join certDb 29464 29465 29466 r29464 r29465) (OptReplay.join certDb 29466 29467 29469 r29466 (OptReplay.join certDb 29467 29468 29469 r29467 r29468))) (OptReplay.join certDb 29469 29472 29475 (OptReplay.join certDb 29469 29470 29472 r29469 (OptReplay.join certDb 29470 29471 29472 r29470 r29471)) (OptReplay.join certDb 29472 29473 29475 r29472 (OptReplay.join certDb 29473 29474 29475 r29473 r29474)))) (OptReplay.join certDb 29475 29481 29487 (OptReplay.join certDb 29475 29478 29481 (OptReplay.join certDb 29475 29476 29478 r29475 (OptReplay.join certDb 29476 29477 29478 r29476 r29477)) (OptReplay.join certDb 29478 29479 29481 r29478 (OptReplay.join certDb 29479 29480 29481 r29479 r29480))) (OptReplay.join certDb 29481 29484 29487 (OptReplay.join certDb 29481 29482 29484 r29481 (OptReplay.join certDb 29482 29483 29484 r29482 r29483)) (OptReplay.join certDb 29484 29485 29487 r29484 (OptReplay.join certDb 29485 29486 29487 r29485 r29486))))))) (OptReplay.join certDb 29487 29532 29577 (OptReplay.join certDb 29487 29509 29532 (OptReplay.join certDb 29487 29498 29509 (OptReplay.join certDb 29487 29492 29498 (OptReplay.join certDb 29487 29489 29492 (OptReplay.join certDb 29487 29488 29489 r29487 r29488) (OptReplay.join certDb 29489 29490 29492 r29489 (OptReplay.join certDb 29490 29491 29492 r29490 r29491))) (OptReplay.join certDb 29492 29495 29498 (OptReplay.join certDb 29492 29493 29495 r29492 (OptReplay.join certDb 29493 29494 29495 r29493 r29494)) (OptReplay.join certDb 29495 29496 29498 r29495 (OptReplay.join certDb 29496 29497 29498 r29496 r29497)))) (OptReplay.join certDb 29498 29503 29509 (OptReplay.join certDb 29498 29500 29503 (OptReplay.join certDb 29498 29499 29500 r29498 r29499) (OptReplay.join certDb 29500 29501 29503 r29500 (OptReplay.join certDb 29501 29502 29503 r29501 r29502))) (OptReplay.join certDb 29503 29506 29509 (OptReplay.join certDb 29503 29504 29506 r29503 (OptReplay.join certDb 29504 29505 29506 r29504 r29505)) (OptReplay.join certDb 29506 29507 29509 r29506 (OptReplay.join certDb 29507 29508 29509 r29507 r29508))))) (OptReplay.join certDb 29509 29520 29532 (OptReplay.join certDb 29509 29514 29520 (OptReplay.join certDb 29509 29511 29514 (OptReplay.join certDb 29509 29510 29511 r29509 r29510) (OptReplay.join certDb 29511 29512 29514 r29511 (OptReplay.join certDb 29512 29513 29514 r29512 r29513))) (OptReplay.join certDb 29514 29517 29520 (OptReplay.join certDb 29514 29515 29517 r29514 (OptReplay.join certDb 29515 29516 29517 r29515 r29516)) (OptReplay.join certDb 29517 29518 29520 r29517 (OptReplay.join certDb 29518 29519 29520 r29518 r29519)))) (OptReplay.join certDb 29520 29526 29532 (OptReplay.join certDb 29520 29523 29526 (OptReplay.join certDb 29520 29521 29523 r29520 (OptReplay.join certDb 29521 29522 29523 r29521 r29522)) (OptReplay.join certDb 29523 29524 29526 r29523 (OptReplay.join certDb 29524 29525 29526 r29524 r29525))) (OptReplay.join certDb 29526 29529 29532 (OptReplay.join certDb 29526 29527 29529 r29526 (OptReplay.join certDb 29527 29528 29529 r29527 r29528)) (OptReplay.join certDb 29529 29530 29532 r29529 (OptReplay.join certDb 29530 29531 29532 r29530 r29531)))))) (OptReplay.join certDb 29532 29554 29577 (OptReplay.join certDb 29532 29543 29554 (OptReplay.join certDb 29532 29537 29543 (OptReplay.join certDb 29532 29534 29537 (OptReplay.join certDb 29532 29533 29534 r29532 r29533) (OptReplay.join certDb 29534 29535 29537 r29534 (OptReplay.join certDb 29535 29536 29537 r29535 r29536))) (OptReplay.join certDb 29537 29540 29543 (OptReplay.join certDb 29537 29538 29540 r29537 (OptReplay.join certDb 29538 29539 29540 r29538 r29539)) (OptReplay.join certDb 29540 29541 29543 r29540 (OptReplay.join certDb 29541 29542 29543 r29541 r29542)))) (OptReplay.join certDb 29543 29548 29554 (OptReplay.join certDb 29543 29545 29548 (OptReplay.join certDb 29543 29544 29545 r29543 r29544) (OptReplay.join certDb 29545 29546 29548 r29545 (OptReplay.join certDb 29546 29547 29548 r29546 r29547))) (OptReplay.join certDb 29548 29551 29554 (OptReplay.join certDb 29548 29549 29551 r29548 (OptReplay.join certDb 29549 29550 29551 r29549 r29550)) (OptReplay.join certDb 29551 29552 29554 r29551 (OptReplay.join certDb 29552 29553 29554 r29552 r29553))))) (OptReplay.join certDb 29554 29565 29577 (OptReplay.join certDb 29554 29559 29565 (OptReplay.join certDb 29554 29556 29559 (OptReplay.join certDb 29554 29555 29556 r29554 r29555) (OptReplay.join certDb 29556 29557 29559 r29556 (OptReplay.join certDb 29557 29558 29559 r29557 r29558))) (OptReplay.join certDb 29559 29562 29565 (OptReplay.join certDb 29559 29560 29562 r29559 (OptReplay.join certDb 29560 29561 29562 r29560 r29561)) (OptReplay.join certDb 29562 29563 29565 r29562 (OptReplay.join certDb 29563 29564 29565 r29563 r29564)))) (OptReplay.join certDb 29565 29571 29577 (OptReplay.join certDb 29565 29568 29571 (OptReplay.join certDb 29565 29566 29568 r29565 (OptReplay.join certDb 29566 29567 29568 r29566 r29567)) (OptReplay.join certDb 29568 29569 29571 r29568 (OptReplay.join certDb 29569 29570 29571 r29569 r29570))) (OptReplay.join certDb 29571 29574 29577 (OptReplay.join certDb 29571 29572 29574 r29571 (OptReplay.join certDb 29572 29573 29574 r29572 r29573)) (OptReplay.join certDb 29574 29575 29577 r29574 (OptReplay.join certDb 29575 29576 29577 r29575 r29576)))))))) (OptReplay.join certDb 29577 29667 29757 (OptReplay.join certDb 29577 29622 29667 (OptReplay.join certDb 29577 29599 29622 (OptReplay.join certDb 29577 29588 29599 (OptReplay.join certDb 29577 29582 29588 (OptReplay.join certDb 29577 29579 29582 (OptReplay.join certDb 29577 29578 29579 r29577 r29578) (OptReplay.join certDb 29579 29580 29582 r29579 (OptReplay.join certDb 29580 29581 29582 r29580 r29581))) (OptReplay.join certDb 29582 29585 29588 (OptReplay.join certDb 29582 29583 29585 r29582 (OptReplay.join certDb 29583 29584 29585 r29583 r29584)) (OptReplay.join certDb 29585 29586 29588 r29585 (OptReplay.join certDb 29586 29587 29588 r29586 r29587)))) (OptReplay.join certDb 29588 29593 29599 (OptReplay.join certDb 29588 29590 29593 (OptReplay.join certDb 29588 29589 29590 r29588 r29589) (OptReplay.join certDb 29590 29591 29593 r29590 (OptReplay.join certDb 29591 29592 29593 r29591 r29592))) (OptReplay.join certDb 29593 29596 29599 (OptReplay.join certDb 29593 29594 29596 r29593 (OptReplay.join certDb 29594 29595 29596 r29594 r29595)) (OptReplay.join certDb 29596 29597 29599 r29596 (OptReplay.join certDb 29597 29598 29599 r29597 r29598))))) (OptReplay.join certDb 29599 29610 29622 (OptReplay.join certDb 29599 29604 29610 (OptReplay.join certDb 29599 29601 29604 (OptReplay.join certDb 29599 29600 29601 r29599 r29600) (OptReplay.join certDb 29601 29602 29604 r29601 (OptReplay.join certDb 29602 29603 29604 r29602 r29603))) (OptReplay.join certDb 29604 29607 29610 (OptReplay.join certDb 29604 29605 29607 r29604 (OptReplay.join certDb 29605 29606 29607 r29605 r29606)) (OptReplay.join certDb 29607 29608 29610 r29607 (OptReplay.join certDb 29608 29609 29610 r29608 r29609)))) (OptReplay.join certDb 29610 29616 29622 (OptReplay.join certDb 29610 29613 29616 (OptReplay.join certDb 29610 29611 29613 r29610 (OptReplay.join certDb 29611 29612 29613 r29611 r29612)) (OptReplay.join certDb 29613 29614 29616 r29613 (OptReplay.join certDb 29614 29615 29616 r29614 r29615))) (OptReplay.join certDb 29616 29619 29622 (OptReplay.join certDb 29616 29617 29619 r29616 (OptReplay.join certDb 29617 29618 29619 r29617 r29618)) (OptReplay.join certDb 29619 29620 29622 r29619 (OptReplay.join certDb 29620 29621 29622 r29620 r29621)))))) (OptReplay.join certDb 29622 29644 29667 (OptReplay.join certDb 29622 29633 29644 (OptReplay.join certDb 29622 29627 29633 (OptReplay.join certDb 29622 29624 29627 (OptReplay.join certDb 29622 29623 29624 r29622 r29623) (OptReplay.join certDb 29624 29625 29627 r29624 (OptReplay.join certDb 29625 29626 29627 r29625 r29626))) (OptReplay.join certDb 29627 29630 29633 (OptReplay.join certDb 29627 29628 29630 r29627 (OptReplay.join certDb 29628 29629 29630 r29628 r29629)) (OptReplay.join certDb 29630 29631 29633 r29630 (OptReplay.join certDb 29631 29632 29633 r29631 r29632)))) (OptReplay.join certDb 29633 29638 29644 (OptReplay.join certDb 29633 29635 29638 (OptReplay.join certDb 29633 29634 29635 r29633 r29634) (OptReplay.join certDb 29635 29636 29638 r29635 (OptReplay.join certDb 29636 29637 29638 r29636 r29637))) (OptReplay.join certDb 29638 29641 29644 (OptReplay.join certDb 29638 29639 29641 r29638 (OptReplay.join certDb 29639 29640 29641 r29639 r29640)) (OptReplay.join certDb 29641 29642 29644 r29641 (OptReplay.join certDb 29642 29643 29644 r29642 r29643))))) (OptReplay.join certDb 29644 29655 29667 (OptReplay.join certDb 29644 29649 29655 (OptReplay.join certDb 29644 29646 29649 (OptReplay.join certDb 29644 29645 29646 r29644 r29645) (OptReplay.join certDb 29646 29647 29649 r29646 (OptReplay.join certDb 29647 29648 29649 r29647 r29648))) (OptReplay.join certDb 29649 29652 29655 (OptReplay.join certDb 29649 29650 29652 r29649 (OptReplay.join certDb 29650 29651 29652 r29650 r29651)) (OptReplay.join certDb 29652 29653 29655 r29652 (OptReplay.join certDb 29653 29654 29655 r29653 r29654)))) (OptReplay.join certDb 29655 29661 29667 (OptReplay.join certDb 29655 29658 29661 (OptReplay.join certDb 29655 29656 29658 r29655 (OptReplay.join certDb 29656 29657 29658 r29656 r29657)) (OptReplay.join certDb 29658 29659 29661 r29658 (OptReplay.join certDb 29659 29660 29661 r29659 r29660))) (OptReplay.join certDb 29661 29664 29667 (OptReplay.join certDb 29661 29662 29664 r29661 (OptReplay.join certDb 29662 29663 29664 r29662 r29663)) (OptReplay.join certDb 29664 29665 29667 r29664 (OptReplay.join certDb 29665 29666 29667 r29665 r29666))))))) (OptReplay.join certDb 29667 29712 29757 (OptReplay.join certDb 29667 29689 29712 (OptReplay.join certDb 29667 29678 29689 (OptReplay.join certDb 29667 29672 29678 (OptReplay.join certDb 29667 29669 29672 (OptReplay.join certDb 29667 29668 29669 r29667 r29668) (OptReplay.join certDb 29669 29670 29672 r29669 (OptReplay.join certDb 29670 29671 29672 r29670 r29671))) (OptReplay.join certDb 29672 29675 29678 (OptReplay.join certDb 29672 29673 29675 r29672 (OptReplay.join certDb 29673 29674 29675 r29673 r29674)) (OptReplay.join certDb 29675 29676 29678 r29675 (OptReplay.join certDb 29676 29677 29678 r29676 r29677)))) (OptReplay.join certDb 29678 29683 29689 (OptReplay.join certDb 29678 29680 29683 (OptReplay.join certDb 29678 29679 29680 r29678 r29679) (OptReplay.join certDb 29680 29681 29683 r29680 (OptReplay.join certDb 29681 29682 29683 r29681 r29682))) (OptReplay.join certDb 29683 29686 29689 (OptReplay.join certDb 29683 29684 29686 r29683 (OptReplay.join certDb 29684 29685 29686 r29684 r29685)) (OptReplay.join certDb 29686 29687 29689 r29686 (OptReplay.join certDb 29687 29688 29689 r29687 r29688))))) (OptReplay.join certDb 29689 29700 29712 (OptReplay.join certDb 29689 29694 29700 (OptReplay.join certDb 29689 29691 29694 (OptReplay.join certDb 29689 29690 29691 r29689 r29690) (OptReplay.join certDb 29691 29692 29694 r29691 (OptReplay.join certDb 29692 29693 29694 r29692 r29693))) (OptReplay.join certDb 29694 29697 29700 (OptReplay.join certDb 29694 29695 29697 r29694 (OptReplay.join certDb 29695 29696 29697 r29695 r29696)) (OptReplay.join certDb 29697 29698 29700 r29697 (OptReplay.join certDb 29698 29699 29700 r29698 r29699)))) (OptReplay.join certDb 29700 29706 29712 (OptReplay.join certDb 29700 29703 29706 (OptReplay.join certDb 29700 29701 29703 r29700 (OptReplay.join certDb 29701 29702 29703 r29701 r29702)) (OptReplay.join certDb 29703 29704 29706 r29703 (OptReplay.join certDb 29704 29705 29706 r29704 r29705))) (OptReplay.join certDb 29706 29709 29712 (OptReplay.join certDb 29706 29707 29709 r29706 (OptReplay.join certDb 29707 29708 29709 r29707 r29708)) (OptReplay.join certDb 29709 29710 29712 r29709 (OptReplay.join certDb 29710 29711 29712 r29710 r29711)))))) (OptReplay.join certDb 29712 29734 29757 (OptReplay.join certDb 29712 29723 29734 (OptReplay.join certDb 29712 29717 29723 (OptReplay.join certDb 29712 29714 29717 (OptReplay.join certDb 29712 29713 29714 r29712 r29713) (OptReplay.join certDb 29714 29715 29717 r29714 (OptReplay.join certDb 29715 29716 29717 r29715 r29716))) (OptReplay.join certDb 29717 29720 29723 (OptReplay.join certDb 29717 29718 29720 r29717 (OptReplay.join certDb 29718 29719 29720 r29718 r29719)) (OptReplay.join certDb 29720 29721 29723 r29720 (OptReplay.join certDb 29721 29722 29723 r29721 r29722)))) (OptReplay.join certDb 29723 29728 29734 (OptReplay.join certDb 29723 29725 29728 (OptReplay.join certDb 29723 29724 29725 r29723 r29724) (OptReplay.join certDb 29725 29726 29728 r29725 (OptReplay.join certDb 29726 29727 29728 r29726 r29727))) (OptReplay.join certDb 29728 29731 29734 (OptReplay.join certDb 29728 29729 29731 r29728 (OptReplay.join certDb 29729 29730 29731 r29729 r29730)) (OptReplay.join certDb 29731 29732 29734 r29731 (OptReplay.join certDb 29732 29733 29734 r29732 r29733))))) (OptReplay.join certDb 29734 29745 29757 (OptReplay.join certDb 29734 29739 29745 (OptReplay.join certDb 29734 29736 29739 (OptReplay.join certDb 29734 29735 29736 r29734 r29735) (OptReplay.join certDb 29736 29737 29739 r29736 (OptReplay.join certDb 29737 29738 29739 r29737 r29738))) (OptReplay.join certDb 29739 29742 29745 (OptReplay.join certDb 29739 29740 29742 r29739 (OptReplay.join certDb 29740 29741 29742 r29740 r29741)) (OptReplay.join certDb 29742 29743 29745 r29742 (OptReplay.join certDb 29743 29744 29745 r29743 r29744)))) (OptReplay.join certDb 29745 29751 29757 (OptReplay.join certDb 29745 29748 29751 (OptReplay.join certDb 29745 29746 29748 r29745 (OptReplay.join certDb 29746 29747 29748 r29746 r29747)) (OptReplay.join certDb 29748 29749 29751 r29748 (OptReplay.join certDb 29749 29750 29751 r29749 r29750))) (OptReplay.join certDb 29751 29754 29757 (OptReplay.join certDb 29751 29752 29754 r29751 (OptReplay.join certDb 29752 29753 29754 r29752 r29753)) (OptReplay.join certDb 29754 29755 29757 r29754 (OptReplay.join certDb 29755 29756 29757 r29755 r29756)))))))))) (OptReplay.join certDb 29757 30117 30477 (OptReplay.join certDb 29757 29937 30117 (OptReplay.join certDb 29757 29847 29937 (OptReplay.join certDb 29757 29802 29847 (OptReplay.join certDb 29757 29779 29802 (OptReplay.join certDb 29757 29768 29779 (OptReplay.join certDb 29757 29762 29768 (OptReplay.join certDb 29757 29759 29762 (OptReplay.join certDb 29757 29758 29759 r29757 r29758) (OptReplay.join certDb 29759 29760 29762 r29759 (OptReplay.join certDb 29760 29761 29762 r29760 r29761))) (OptReplay.join certDb 29762 29765 29768 (OptReplay.join certDb 29762 29763 29765 r29762 (OptReplay.join certDb 29763 29764 29765 r29763 r29764)) (OptReplay.join certDb 29765 29766 29768 r29765 (OptReplay.join certDb 29766 29767 29768 r29766 r29767)))) (OptReplay.join certDb 29768 29773 29779 (OptReplay.join certDb 29768 29770 29773 (OptReplay.join certDb 29768 29769 29770 r29768 r29769) (OptReplay.join certDb 29770 29771 29773 r29770 (OptReplay.join certDb 29771 29772 29773 r29771 r29772))) (OptReplay.join certDb 29773 29776 29779 (OptReplay.join certDb 29773 29774 29776 r29773 (OptReplay.join certDb 29774 29775 29776 r29774 r29775)) (OptReplay.join certDb 29776 29777 29779 r29776 (OptReplay.join certDb 29777 29778 29779 r29777 r29778))))) (OptReplay.join certDb 29779 29790 29802 (OptReplay.join certDb 29779 29784 29790 (OptReplay.join certDb 29779 29781 29784 (OptReplay.join certDb 29779 29780 29781 r29779 r29780) (OptReplay.join certDb 29781 29782 29784 r29781 (OptReplay.join certDb 29782 29783 29784 r29782 r29783))) (OptReplay.join certDb 29784 29787 29790 (OptReplay.join certDb 29784 29785 29787 r29784 (OptReplay.join certDb 29785 29786 29787 r29785 r29786)) (OptReplay.join certDb 29787 29788 29790 r29787 (OptReplay.join certDb 29788 29789 29790 r29788 r29789)))) (OptReplay.join certDb 29790 29796 29802 (OptReplay.join certDb 29790 29793 29796 (OptReplay.join certDb 29790 29791 29793 r29790 (OptReplay.join certDb 29791 29792 29793 r29791 r29792)) (OptReplay.join certDb 29793 29794 29796 r29793 (OptReplay.join certDb 29794 29795 29796 r29794 r29795))) (OptReplay.join certDb 29796 29799 29802 (OptReplay.join certDb 29796 29797 29799 r29796 (OptReplay.join certDb 29797 29798 29799 r29797 r29798)) (OptReplay.join certDb 29799 29800 29802 r29799 (OptReplay.join certDb 29800 29801 29802 r29800 r29801)))))) (OptReplay.join certDb 29802 29824 29847 (OptReplay.join certDb 29802 29813 29824 (OptReplay.join certDb 29802 29807 29813 (OptReplay.join certDb 29802 29804 29807 (OptReplay.join certDb 29802 29803 29804 r29802 r29803) (OptReplay.join certDb 29804 29805 29807 r29804 (OptReplay.join certDb 29805 29806 29807 r29805 r29806))) (OptReplay.join certDb 29807 29810 29813 (OptReplay.join certDb 29807 29808 29810 r29807 (OptReplay.join certDb 29808 29809 29810 r29808 r29809)) (OptReplay.join certDb 29810 29811 29813 r29810 (OptReplay.join certDb 29811 29812 29813 r29811 r29812)))) (OptReplay.join certDb 29813 29818 29824 (OptReplay.join certDb 29813 29815 29818 (OptReplay.join certDb 29813 29814 29815 r29813 r29814) (OptReplay.join certDb 29815 29816 29818 r29815 (OptReplay.join certDb 29816 29817 29818 r29816 r29817))) (OptReplay.join certDb 29818 29821 29824 (OptReplay.join certDb 29818 29819 29821 r29818 (OptReplay.join certDb 29819 29820 29821 r29819 r29820)) (OptReplay.join certDb 29821 29822 29824 r29821 (OptReplay.join certDb 29822 29823 29824 r29822 r29823))))) (OptReplay.join certDb 29824 29835 29847 (OptReplay.join certDb 29824 29829 29835 (OptReplay.join certDb 29824 29826 29829 (OptReplay.join certDb 29824 29825 29826 r29824 r29825) (OptReplay.join certDb 29826 29827 29829 r29826 (OptReplay.join certDb 29827 29828 29829 r29827 r29828))) (OptReplay.join certDb 29829 29832 29835 (OptReplay.join certDb 29829 29830 29832 r29829 (OptReplay.join certDb 29830 29831 29832 r29830 r29831)) (OptReplay.join certDb 29832 29833 29835 r29832 (OptReplay.join certDb 29833 29834 29835 r29833 r29834)))) (OptReplay.join certDb 29835 29841 29847 (OptReplay.join certDb 29835 29838 29841 (OptReplay.join certDb 29835 29836 29838 r29835 (OptReplay.join certDb 29836 29837 29838 r29836 r29837)) (OptReplay.join certDb 29838 29839 29841 r29838 (OptReplay.join certDb 29839 29840 29841 r29839 r29840))) (OptReplay.join certDb 29841 29844 29847 (OptReplay.join certDb 29841 29842 29844 r29841 (OptReplay.join certDb 29842 29843 29844 r29842 r29843)) (OptReplay.join certDb 29844 29845 29847 r29844 (OptReplay.join certDb 29845 29846 29847 r29845 r29846))))))) (OptReplay.join certDb 29847 29892 29937 (OptReplay.join certDb 29847 29869 29892 (OptReplay.join certDb 29847 29858 29869 (OptReplay.join certDb 29847 29852 29858 (OptReplay.join certDb 29847 29849 29852 (OptReplay.join certDb 29847 29848 29849 r29847 r29848) (OptReplay.join certDb 29849 29850 29852 r29849 (OptReplay.join certDb 29850 29851 29852 r29850 r29851))) (OptReplay.join certDb 29852 29855 29858 (OptReplay.join certDb 29852 29853 29855 r29852 (OptReplay.join certDb 29853 29854 29855 r29853 r29854)) (OptReplay.join certDb 29855 29856 29858 r29855 (OptReplay.join certDb 29856 29857 29858 r29856 r29857)))) (OptReplay.join certDb 29858 29863 29869 (OptReplay.join certDb 29858 29860 29863 (OptReplay.join certDb 29858 29859 29860 r29858 r29859) (OptReplay.join certDb 29860 29861 29863 r29860 (OptReplay.join certDb 29861 29862 29863 r29861 r29862))) (OptReplay.join certDb 29863 29866 29869 (OptReplay.join certDb 29863 29864 29866 r29863 (OptReplay.join certDb 29864 29865 29866 r29864 r29865)) (OptReplay.join certDb 29866 29867 29869 r29866 (OptReplay.join certDb 29867 29868 29869 r29867 r29868))))) (OptReplay.join certDb 29869 29880 29892 (OptReplay.join certDb 29869 29874 29880 (OptReplay.join certDb 29869 29871 29874 (OptReplay.join certDb 29869 29870 29871 r29869 r29870) (OptReplay.join certDb 29871 29872 29874 r29871 (OptReplay.join certDb 29872 29873 29874 r29872 r29873))) (OptReplay.join certDb 29874 29877 29880 (OptReplay.join certDb 29874 29875 29877 r29874 (OptReplay.join certDb 29875 29876 29877 r29875 r29876)) (OptReplay.join certDb 29877 29878 29880 r29877 (OptReplay.join certDb 29878 29879 29880 r29878 r29879)))) (OptReplay.join certDb 29880 29886 29892 (OptReplay.join certDb 29880 29883 29886 (OptReplay.join certDb 29880 29881 29883 r29880 (OptReplay.join certDb 29881 29882 29883 r29881 r29882)) (OptReplay.join certDb 29883 29884 29886 r29883 (OptReplay.join certDb 29884 29885 29886 r29884 r29885))) (OptReplay.join certDb 29886 29889 29892 (OptReplay.join certDb 29886 29887 29889 r29886 (OptReplay.join certDb 29887 29888 29889 r29887 r29888)) (OptReplay.join certDb 29889 29890 29892 r29889 (OptReplay.join certDb 29890 29891 29892 r29890 r29891)))))) (OptReplay.join certDb 29892 29914 29937 (OptReplay.join certDb 29892 29903 29914 (OptReplay.join certDb 29892 29897 29903 (OptReplay.join certDb 29892 29894 29897 (OptReplay.join certDb 29892 29893 29894 r29892 r29893) (OptReplay.join certDb 29894 29895 29897 r29894 (OptReplay.join certDb 29895 29896 29897 r29895 r29896))) (OptReplay.join certDb 29897 29900 29903 (OptReplay.join certDb 29897 29898 29900 r29897 (OptReplay.join certDb 29898 29899 29900 r29898 r29899)) (OptReplay.join certDb 29900 29901 29903 r29900 (OptReplay.join certDb 29901 29902 29903 r29901 r29902)))) (OptReplay.join certDb 29903 29908 29914 (OptReplay.join certDb 29903 29905 29908 (OptReplay.join certDb 29903 29904 29905 r29903 r29904) (OptReplay.join certDb 29905 29906 29908 r29905 (OptReplay.join certDb 29906 29907 29908 r29906 r29907))) (OptReplay.join certDb 29908 29911 29914 (OptReplay.join certDb 29908 29909 29911 r29908 (OptReplay.join certDb 29909 29910 29911 r29909 r29910)) (OptReplay.join certDb 29911 29912 29914 r29911 (OptReplay.join certDb 29912 29913 29914 r29912 r29913))))) (OptReplay.join certDb 29914 29925 29937 (OptReplay.join certDb 29914 29919 29925 (OptReplay.join certDb 29914 29916 29919 (OptReplay.join certDb 29914 29915 29916 r29914 r29915) (OptReplay.join certDb 29916 29917 29919 r29916 (OptReplay.join certDb 29917 29918 29919 r29917 r29918))) (OptReplay.join certDb 29919 29922 29925 (OptReplay.join certDb 29919 29920 29922 r29919 (OptReplay.join certDb 29920 29921 29922 r29920 r29921)) (OptReplay.join certDb 29922 29923 29925 r29922 (OptReplay.join certDb 29923 29924 29925 r29923 r29924)))) (OptReplay.join certDb 29925 29931 29937 (OptReplay.join certDb 29925 29928 29931 (OptReplay.join certDb 29925 29926 29928 r29925 (OptReplay.join certDb 29926 29927 29928 r29926 r29927)) (OptReplay.join certDb 29928 29929 29931 r29928 (OptReplay.join certDb 29929 29930 29931 r29929 r29930))) (OptReplay.join certDb 29931 29934 29937 (OptReplay.join certDb 29931 29932 29934 r29931 (OptReplay.join certDb 29932 29933 29934 r29932 r29933)) (OptReplay.join certDb 29934 29935 29937 r29934 (OptReplay.join certDb 29935 29936 29937 r29935 r29936)))))))) (OptReplay.join certDb 29937 30027 30117 (OptReplay.join certDb 29937 29982 30027 (OptReplay.join certDb 29937 29959 29982 (OptReplay.join certDb 29937 29948 29959 (OptReplay.join certDb 29937 29942 29948 (OptReplay.join certDb 29937 29939 29942 (OptReplay.join certDb 29937 29938 29939 r29937 r29938) (OptReplay.join certDb 29939 29940 29942 r29939 (OptReplay.join certDb 29940 29941 29942 r29940 r29941))) (OptReplay.join certDb 29942 29945 29948 (OptReplay.join certDb 29942 29943 29945 r29942 (OptReplay.join certDb 29943 29944 29945 r29943 r29944)) (OptReplay.join certDb 29945 29946 29948 r29945 (OptReplay.join certDb 29946 29947 29948 r29946 r29947)))) (OptReplay.join certDb 29948 29953 29959 (OptReplay.join certDb 29948 29950 29953 (OptReplay.join certDb 29948 29949 29950 r29948 r29949) (OptReplay.join certDb 29950 29951 29953 r29950 (OptReplay.join certDb 29951 29952 29953 r29951 r29952))) (OptReplay.join certDb 29953 29956 29959 (OptReplay.join certDb 29953 29954 29956 r29953 (OptReplay.join certDb 29954 29955 29956 r29954 r29955)) (OptReplay.join certDb 29956 29957 29959 r29956 (OptReplay.join certDb 29957 29958 29959 r29957 r29958))))) (OptReplay.join certDb 29959 29970 29982 (OptReplay.join certDb 29959 29964 29970 (OptReplay.join certDb 29959 29961 29964 (OptReplay.join certDb 29959 29960 29961 r29959 r29960) (OptReplay.join certDb 29961 29962 29964 r29961 (OptReplay.join certDb 29962 29963 29964 r29962 r29963))) (OptReplay.join certDb 29964 29967 29970 (OptReplay.join certDb 29964 29965 29967 r29964 (OptReplay.join certDb 29965 29966 29967 r29965 r29966)) (OptReplay.join certDb 29967 29968 29970 r29967 (OptReplay.join certDb 29968 29969 29970 r29968 r29969)))) (OptReplay.join certDb 29970 29976 29982 (OptReplay.join certDb 29970 29973 29976 (OptReplay.join certDb 29970 29971 29973 r29970 (OptReplay.join certDb 29971 29972 29973 r29971 r29972)) (OptReplay.join certDb 29973 29974 29976 r29973 (OptReplay.join certDb 29974 29975 29976 r29974 r29975))) (OptReplay.join certDb 29976 29979 29982 (OptReplay.join certDb 29976 29977 29979 r29976 (OptReplay.join certDb 29977 29978 29979 r29977 r29978)) (OptReplay.join certDb 29979 29980 29982 r29979 (OptReplay.join certDb 29980 29981 29982 r29980 r29981)))))) (OptReplay.join certDb 29982 30004 30027 (OptReplay.join certDb 29982 29993 30004 (OptReplay.join certDb 29982 29987 29993 (OptReplay.join certDb 29982 29984 29987 (OptReplay.join certDb 29982 29983 29984 r29982 r29983) (OptReplay.join certDb 29984 29985 29987 r29984 (OptReplay.join certDb 29985 29986 29987 r29985 r29986))) (OptReplay.join certDb 29987 29990 29993 (OptReplay.join certDb 29987 29988 29990 r29987 (OptReplay.join certDb 29988 29989 29990 r29988 r29989)) (OptReplay.join certDb 29990 29991 29993 r29990 (OptReplay.join certDb 29991 29992 29993 r29991 r29992)))) (OptReplay.join certDb 29993 29998 30004 (OptReplay.join certDb 29993 29995 29998 (OptReplay.join certDb 29993 29994 29995 r29993 r29994) (OptReplay.join certDb 29995 29996 29998 r29995 (OptReplay.join certDb 29996 29997 29998 r29996 r29997))) (OptReplay.join certDb 29998 30001 30004 (OptReplay.join certDb 29998 29999 30001 r29998 (OptReplay.join certDb 29999 30000 30001 r29999 r30000)) (OptReplay.join certDb 30001 30002 30004 r30001 (OptReplay.join certDb 30002 30003 30004 r30002 r30003))))) (OptReplay.join certDb 30004 30015 30027 (OptReplay.join certDb 30004 30009 30015 (OptReplay.join certDb 30004 30006 30009 (OptReplay.join certDb 30004 30005 30006 r30004 r30005) (OptReplay.join certDb 30006 30007 30009 r30006 (OptReplay.join certDb 30007 30008 30009 r30007 r30008))) (OptReplay.join certDb 30009 30012 30015 (OptReplay.join certDb 30009 30010 30012 r30009 (OptReplay.join certDb 30010 30011 30012 r30010 r30011)) (OptReplay.join certDb 30012 30013 30015 r30012 (OptReplay.join certDb 30013 30014 30015 r30013 r30014)))) (OptReplay.join certDb 30015 30021 30027 (OptReplay.join certDb 30015 30018 30021 (OptReplay.join certDb 30015 30016 30018 r30015 (OptReplay.join certDb 30016 30017 30018 r30016 r30017)) (OptReplay.join certDb 30018 30019 30021 r30018 (OptReplay.join certDb 30019 30020 30021 r30019 r30020))) (OptReplay.join certDb 30021 30024 30027 (OptReplay.join certDb 30021 30022 30024 r30021 (OptReplay.join certDb 30022 30023 30024 r30022 r30023)) (OptReplay.join certDb 30024 30025 30027 r30024 (OptReplay.join certDb 30025 30026 30027 r30025 r30026))))))) (OptReplay.join certDb 30027 30072 30117 (OptReplay.join certDb 30027 30049 30072 (OptReplay.join certDb 30027 30038 30049 (OptReplay.join certDb 30027 30032 30038 (OptReplay.join certDb 30027 30029 30032 (OptReplay.join certDb 30027 30028 30029 r30027 r30028) (OptReplay.join certDb 30029 30030 30032 r30029 (OptReplay.join certDb 30030 30031 30032 r30030 r30031))) (OptReplay.join certDb 30032 30035 30038 (OptReplay.join certDb 30032 30033 30035 r30032 (OptReplay.join certDb 30033 30034 30035 r30033 r30034)) (OptReplay.join certDb 30035 30036 30038 r30035 (OptReplay.join certDb 30036 30037 30038 r30036 r30037)))) (OptReplay.join certDb 30038 30043 30049 (OptReplay.join certDb 30038 30040 30043 (OptReplay.join certDb 30038 30039 30040 r30038 r30039) (OptReplay.join certDb 30040 30041 30043 r30040 (OptReplay.join certDb 30041 30042 30043 r30041 r30042))) (OptReplay.join certDb 30043 30046 30049 (OptReplay.join certDb 30043 30044 30046 r30043 (OptReplay.join certDb 30044 30045 30046 r30044 r30045)) (OptReplay.join certDb 30046 30047 30049 r30046 (OptReplay.join certDb 30047 30048 30049 r30047 r30048))))) (OptReplay.join certDb 30049 30060 30072 (OptReplay.join certDb 30049 30054 30060 (OptReplay.join certDb 30049 30051 30054 (OptReplay.join certDb 30049 30050 30051 r30049 r30050) (OptReplay.join certDb 30051 30052 30054 r30051 (OptReplay.join certDb 30052 30053 30054 r30052 r30053))) (OptReplay.join certDb 30054 30057 30060 (OptReplay.join certDb 30054 30055 30057 r30054 (OptReplay.join certDb 30055 30056 30057 r30055 r30056)) (OptReplay.join certDb 30057 30058 30060 r30057 (OptReplay.join certDb 30058 30059 30060 r30058 r30059)))) (OptReplay.join certDb 30060 30066 30072 (OptReplay.join certDb 30060 30063 30066 (OptReplay.join certDb 30060 30061 30063 r30060 (OptReplay.join certDb 30061 30062 30063 r30061 r30062)) (OptReplay.join certDb 30063 30064 30066 r30063 (OptReplay.join certDb 30064 30065 30066 r30064 r30065))) (OptReplay.join certDb 30066 30069 30072 (OptReplay.join certDb 30066 30067 30069 r30066 (OptReplay.join certDb 30067 30068 30069 r30067 r30068)) (OptReplay.join certDb 30069 30070 30072 r30069 (OptReplay.join certDb 30070 30071 30072 r30070 r30071)))))) (OptReplay.join certDb 30072 30094 30117 (OptReplay.join certDb 30072 30083 30094 (OptReplay.join certDb 30072 30077 30083 (OptReplay.join certDb 30072 30074 30077 (OptReplay.join certDb 30072 30073 30074 r30072 r30073) (OptReplay.join certDb 30074 30075 30077 r30074 (OptReplay.join certDb 30075 30076 30077 r30075 r30076))) (OptReplay.join certDb 30077 30080 30083 (OptReplay.join certDb 30077 30078 30080 r30077 (OptReplay.join certDb 30078 30079 30080 r30078 r30079)) (OptReplay.join certDb 30080 30081 30083 r30080 (OptReplay.join certDb 30081 30082 30083 r30081 r30082)))) (OptReplay.join certDb 30083 30088 30094 (OptReplay.join certDb 30083 30085 30088 (OptReplay.join certDb 30083 30084 30085 r30083 r30084) (OptReplay.join certDb 30085 30086 30088 r30085 (OptReplay.join certDb 30086 30087 30088 r30086 r30087))) (OptReplay.join certDb 30088 30091 30094 (OptReplay.join certDb 30088 30089 30091 r30088 (OptReplay.join certDb 30089 30090 30091 r30089 r30090)) (OptReplay.join certDb 30091 30092 30094 r30091 (OptReplay.join certDb 30092 30093 30094 r30092 r30093))))) (OptReplay.join certDb 30094 30105 30117 (OptReplay.join certDb 30094 30099 30105 (OptReplay.join certDb 30094 30096 30099 (OptReplay.join certDb 30094 30095 30096 r30094 r30095) (OptReplay.join certDb 30096 30097 30099 r30096 (OptReplay.join certDb 30097 30098 30099 r30097 r30098))) (OptReplay.join certDb 30099 30102 30105 (OptReplay.join certDb 30099 30100 30102 r30099 (OptReplay.join certDb 30100 30101 30102 r30100 r30101)) (OptReplay.join certDb 30102 30103 30105 r30102 (OptReplay.join certDb 30103 30104 30105 r30103 r30104)))) (OptReplay.join certDb 30105 30111 30117 (OptReplay.join certDb 30105 30108 30111 (OptReplay.join certDb 30105 30106 30108 r30105 (OptReplay.join certDb 30106 30107 30108 r30106 r30107)) (OptReplay.join certDb 30108 30109 30111 r30108 (OptReplay.join certDb 30109 30110 30111 r30109 r30110))) (OptReplay.join certDb 30111 30114 30117 (OptReplay.join certDb 30111 30112 30114 r30111 (OptReplay.join certDb 30112 30113 30114 r30112 r30113)) (OptReplay.join certDb 30114 30115 30117 r30114 (OptReplay.join certDb 30115 30116 30117 r30115 r30116))))))))) (OptReplay.join certDb 30117 30297 30477 (OptReplay.join certDb 30117 30207 30297 (OptReplay.join certDb 30117 30162 30207 (OptReplay.join certDb 30117 30139 30162 (OptReplay.join certDb 30117 30128 30139 (OptReplay.join certDb 30117 30122 30128 (OptReplay.join certDb 30117 30119 30122 (OptReplay.join certDb 30117 30118 30119 r30117 r30118) (OptReplay.join certDb 30119 30120 30122 r30119 (OptReplay.join certDb 30120 30121 30122 r30120 r30121))) (OptReplay.join certDb 30122 30125 30128 (OptReplay.join certDb 30122 30123 30125 r30122 (OptReplay.join certDb 30123 30124 30125 r30123 r30124)) (OptReplay.join certDb 30125 30126 30128 r30125 (OptReplay.join certDb 30126 30127 30128 r30126 r30127)))) (OptReplay.join certDb 30128 30133 30139 (OptReplay.join certDb 30128 30130 30133 (OptReplay.join certDb 30128 30129 30130 r30128 r30129) (OptReplay.join certDb 30130 30131 30133 r30130 (OptReplay.join certDb 30131 30132 30133 r30131 r30132))) (OptReplay.join certDb 30133 30136 30139 (OptReplay.join certDb 30133 30134 30136 r30133 (OptReplay.join certDb 30134 30135 30136 r30134 r30135)) (OptReplay.join certDb 30136 30137 30139 r30136 (OptReplay.join certDb 30137 30138 30139 r30137 r30138))))) (OptReplay.join certDb 30139 30150 30162 (OptReplay.join certDb 30139 30144 30150 (OptReplay.join certDb 30139 30141 30144 (OptReplay.join certDb 30139 30140 30141 r30139 r30140) (OptReplay.join certDb 30141 30142 30144 r30141 (OptReplay.join certDb 30142 30143 30144 r30142 r30143))) (OptReplay.join certDb 30144 30147 30150 (OptReplay.join certDb 30144 30145 30147 r30144 (OptReplay.join certDb 30145 30146 30147 r30145 r30146)) (OptReplay.join certDb 30147 30148 30150 r30147 (OptReplay.join certDb 30148 30149 30150 r30148 r30149)))) (OptReplay.join certDb 30150 30156 30162 (OptReplay.join certDb 30150 30153 30156 (OptReplay.join certDb 30150 30151 30153 r30150 (OptReplay.join certDb 30151 30152 30153 r30151 r30152)) (OptReplay.join certDb 30153 30154 30156 r30153 (OptReplay.join certDb 30154 30155 30156 r30154 r30155))) (OptReplay.join certDb 30156 30159 30162 (OptReplay.join certDb 30156 30157 30159 r30156 (OptReplay.join certDb 30157 30158 30159 r30157 r30158)) (OptReplay.join certDb 30159 30160 30162 r30159 (OptReplay.join certDb 30160 30161 30162 r30160 r30161)))))) (OptReplay.join certDb 30162 30184 30207 (OptReplay.join certDb 30162 30173 30184 (OptReplay.join certDb 30162 30167 30173 (OptReplay.join certDb 30162 30164 30167 (OptReplay.join certDb 30162 30163 30164 r30162 r30163) (OptReplay.join certDb 30164 30165 30167 r30164 (OptReplay.join certDb 30165 30166 30167 r30165 r30166))) (OptReplay.join certDb 30167 30170 30173 (OptReplay.join certDb 30167 30168 30170 r30167 (OptReplay.join certDb 30168 30169 30170 r30168 r30169)) (OptReplay.join certDb 30170 30171 30173 r30170 (OptReplay.join certDb 30171 30172 30173 r30171 r30172)))) (OptReplay.join certDb 30173 30178 30184 (OptReplay.join certDb 30173 30175 30178 (OptReplay.join certDb 30173 30174 30175 r30173 r30174) (OptReplay.join certDb 30175 30176 30178 r30175 (OptReplay.join certDb 30176 30177 30178 r30176 r30177))) (OptReplay.join certDb 30178 30181 30184 (OptReplay.join certDb 30178 30179 30181 r30178 (OptReplay.join certDb 30179 30180 30181 r30179 r30180)) (OptReplay.join certDb 30181 30182 30184 r30181 (OptReplay.join certDb 30182 30183 30184 r30182 r30183))))) (OptReplay.join certDb 30184 30195 30207 (OptReplay.join certDb 30184 30189 30195 (OptReplay.join certDb 30184 30186 30189 (OptReplay.join certDb 30184 30185 30186 r30184 r30185) (OptReplay.join certDb 30186 30187 30189 r30186 (OptReplay.join certDb 30187 30188 30189 r30187 r30188))) (OptReplay.join certDb 30189 30192 30195 (OptReplay.join certDb 30189 30190 30192 r30189 (OptReplay.join certDb 30190 30191 30192 r30190 r30191)) (OptReplay.join certDb 30192 30193 30195 r30192 (OptReplay.join certDb 30193 30194 30195 r30193 r30194)))) (OptReplay.join certDb 30195 30201 30207 (OptReplay.join certDb 30195 30198 30201 (OptReplay.join certDb 30195 30196 30198 r30195 (OptReplay.join certDb 30196 30197 30198 r30196 r30197)) (OptReplay.join certDb 30198 30199 30201 r30198 (OptReplay.join certDb 30199 30200 30201 r30199 r30200))) (OptReplay.join certDb 30201 30204 30207 (OptReplay.join certDb 30201 30202 30204 r30201 (OptReplay.join certDb 30202 30203 30204 r30202 r30203)) (OptReplay.join certDb 30204 30205 30207 r30204 (OptReplay.join certDb 30205 30206 30207 r30205 r30206))))))) (OptReplay.join certDb 30207 30252 30297 (OptReplay.join certDb 30207 30229 30252 (OptReplay.join certDb 30207 30218 30229 (OptReplay.join certDb 30207 30212 30218 (OptReplay.join certDb 30207 30209 30212 (OptReplay.join certDb 30207 30208 30209 r30207 r30208) (OptReplay.join certDb 30209 30210 30212 r30209 (OptReplay.join certDb 30210 30211 30212 r30210 r30211))) (OptReplay.join certDb 30212 30215 30218 (OptReplay.join certDb 30212 30213 30215 r30212 (OptReplay.join certDb 30213 30214 30215 r30213 r30214)) (OptReplay.join certDb 30215 30216 30218 r30215 (OptReplay.join certDb 30216 30217 30218 r30216 r30217)))) (OptReplay.join certDb 30218 30223 30229 (OptReplay.join certDb 30218 30220 30223 (OptReplay.join certDb 30218 30219 30220 r30218 r30219) (OptReplay.join certDb 30220 30221 30223 r30220 (OptReplay.join certDb 30221 30222 30223 r30221 r30222))) (OptReplay.join certDb 30223 30226 30229 (OptReplay.join certDb 30223 30224 30226 r30223 (OptReplay.join certDb 30224 30225 30226 r30224 r30225)) (OptReplay.join certDb 30226 30227 30229 r30226 (OptReplay.join certDb 30227 30228 30229 r30227 r30228))))) (OptReplay.join certDb 30229 30240 30252 (OptReplay.join certDb 30229 30234 30240 (OptReplay.join certDb 30229 30231 30234 (OptReplay.join certDb 30229 30230 30231 r30229 r30230) (OptReplay.join certDb 30231 30232 30234 r30231 (OptReplay.join certDb 30232 30233 30234 r30232 r30233))) (OptReplay.join certDb 30234 30237 30240 (OptReplay.join certDb 30234 30235 30237 r30234 (OptReplay.join certDb 30235 30236 30237 r30235 r30236)) (OptReplay.join certDb 30237 30238 30240 r30237 (OptReplay.join certDb 30238 30239 30240 r30238 r30239)))) (OptReplay.join certDb 30240 30246 30252 (OptReplay.join certDb 30240 30243 30246 (OptReplay.join certDb 30240 30241 30243 r30240 (OptReplay.join certDb 30241 30242 30243 r30241 r30242)) (OptReplay.join certDb 30243 30244 30246 r30243 (OptReplay.join certDb 30244 30245 30246 r30244 r30245))) (OptReplay.join certDb 30246 30249 30252 (OptReplay.join certDb 30246 30247 30249 r30246 (OptReplay.join certDb 30247 30248 30249 r30247 r30248)) (OptReplay.join certDb 30249 30250 30252 r30249 (OptReplay.join certDb 30250 30251 30252 r30250 r30251)))))) (OptReplay.join certDb 30252 30274 30297 (OptReplay.join certDb 30252 30263 30274 (OptReplay.join certDb 30252 30257 30263 (OptReplay.join certDb 30252 30254 30257 (OptReplay.join certDb 30252 30253 30254 r30252 r30253) (OptReplay.join certDb 30254 30255 30257 r30254 (OptReplay.join certDb 30255 30256 30257 r30255 r30256))) (OptReplay.join certDb 30257 30260 30263 (OptReplay.join certDb 30257 30258 30260 r30257 (OptReplay.join certDb 30258 30259 30260 r30258 r30259)) (OptReplay.join certDb 30260 30261 30263 r30260 (OptReplay.join certDb 30261 30262 30263 r30261 r30262)))) (OptReplay.join certDb 30263 30268 30274 (OptReplay.join certDb 30263 30265 30268 (OptReplay.join certDb 30263 30264 30265 r30263 r30264) (OptReplay.join certDb 30265 30266 30268 r30265 (OptReplay.join certDb 30266 30267 30268 r30266 r30267))) (OptReplay.join certDb 30268 30271 30274 (OptReplay.join certDb 30268 30269 30271 r30268 (OptReplay.join certDb 30269 30270 30271 r30269 r30270)) (OptReplay.join certDb 30271 30272 30274 r30271 (OptReplay.join certDb 30272 30273 30274 r30272 r30273))))) (OptReplay.join certDb 30274 30285 30297 (OptReplay.join certDb 30274 30279 30285 (OptReplay.join certDb 30274 30276 30279 (OptReplay.join certDb 30274 30275 30276 r30274 r30275) (OptReplay.join certDb 30276 30277 30279 r30276 (OptReplay.join certDb 30277 30278 30279 r30277 r30278))) (OptReplay.join certDb 30279 30282 30285 (OptReplay.join certDb 30279 30280 30282 r30279 (OptReplay.join certDb 30280 30281 30282 r30280 r30281)) (OptReplay.join certDb 30282 30283 30285 r30282 (OptReplay.join certDb 30283 30284 30285 r30283 r30284)))) (OptReplay.join certDb 30285 30291 30297 (OptReplay.join certDb 30285 30288 30291 (OptReplay.join certDb 30285 30286 30288 r30285 (OptReplay.join certDb 30286 30287 30288 r30286 r30287)) (OptReplay.join certDb 30288 30289 30291 r30288 (OptReplay.join certDb 30289 30290 30291 r30289 r30290))) (OptReplay.join certDb 30291 30294 30297 (OptReplay.join certDb 30291 30292 30294 r30291 (OptReplay.join certDb 30292 30293 30294 r30292 r30293)) (OptReplay.join certDb 30294 30295 30297 r30294 (OptReplay.join certDb 30295 30296 30297 r30295 r30296)))))))) (OptReplay.join certDb 30297 30387 30477 (OptReplay.join certDb 30297 30342 30387 (OptReplay.join certDb 30297 30319 30342 (OptReplay.join certDb 30297 30308 30319 (OptReplay.join certDb 30297 30302 30308 (OptReplay.join certDb 30297 30299 30302 (OptReplay.join certDb 30297 30298 30299 r30297 r30298) (OptReplay.join certDb 30299 30300 30302 r30299 (OptReplay.join certDb 30300 30301 30302 r30300 r30301))) (OptReplay.join certDb 30302 30305 30308 (OptReplay.join certDb 30302 30303 30305 r30302 (OptReplay.join certDb 30303 30304 30305 r30303 r30304)) (OptReplay.join certDb 30305 30306 30308 r30305 (OptReplay.join certDb 30306 30307 30308 r30306 r30307)))) (OptReplay.join certDb 30308 30313 30319 (OptReplay.join certDb 30308 30310 30313 (OptReplay.join certDb 30308 30309 30310 r30308 r30309) (OptReplay.join certDb 30310 30311 30313 r30310 (OptReplay.join certDb 30311 30312 30313 r30311 r30312))) (OptReplay.join certDb 30313 30316 30319 (OptReplay.join certDb 30313 30314 30316 r30313 (OptReplay.join certDb 30314 30315 30316 r30314 r30315)) (OptReplay.join certDb 30316 30317 30319 r30316 (OptReplay.join certDb 30317 30318 30319 r30317 r30318))))) (OptReplay.join certDb 30319 30330 30342 (OptReplay.join certDb 30319 30324 30330 (OptReplay.join certDb 30319 30321 30324 (OptReplay.join certDb 30319 30320 30321 r30319 r30320) (OptReplay.join certDb 30321 30322 30324 r30321 (OptReplay.join certDb 30322 30323 30324 r30322 r30323))) (OptReplay.join certDb 30324 30327 30330 (OptReplay.join certDb 30324 30325 30327 r30324 (OptReplay.join certDb 30325 30326 30327 r30325 r30326)) (OptReplay.join certDb 30327 30328 30330 r30327 (OptReplay.join certDb 30328 30329 30330 r30328 r30329)))) (OptReplay.join certDb 30330 30336 30342 (OptReplay.join certDb 30330 30333 30336 (OptReplay.join certDb 30330 30331 30333 r30330 (OptReplay.join certDb 30331 30332 30333 r30331 r30332)) (OptReplay.join certDb 30333 30334 30336 r30333 (OptReplay.join certDb 30334 30335 30336 r30334 r30335))) (OptReplay.join certDb 30336 30339 30342 (OptReplay.join certDb 30336 30337 30339 r30336 (OptReplay.join certDb 30337 30338 30339 r30337 r30338)) (OptReplay.join certDb 30339 30340 30342 r30339 (OptReplay.join certDb 30340 30341 30342 r30340 r30341)))))) (OptReplay.join certDb 30342 30364 30387 (OptReplay.join certDb 30342 30353 30364 (OptReplay.join certDb 30342 30347 30353 (OptReplay.join certDb 30342 30344 30347 (OptReplay.join certDb 30342 30343 30344 r30342 r30343) (OptReplay.join certDb 30344 30345 30347 r30344 (OptReplay.join certDb 30345 30346 30347 r30345 r30346))) (OptReplay.join certDb 30347 30350 30353 (OptReplay.join certDb 30347 30348 30350 r30347 (OptReplay.join certDb 30348 30349 30350 r30348 r30349)) (OptReplay.join certDb 30350 30351 30353 r30350 (OptReplay.join certDb 30351 30352 30353 r30351 r30352)))) (OptReplay.join certDb 30353 30358 30364 (OptReplay.join certDb 30353 30355 30358 (OptReplay.join certDb 30353 30354 30355 r30353 r30354) (OptReplay.join certDb 30355 30356 30358 r30355 (OptReplay.join certDb 30356 30357 30358 r30356 r30357))) (OptReplay.join certDb 30358 30361 30364 (OptReplay.join certDb 30358 30359 30361 r30358 (OptReplay.join certDb 30359 30360 30361 r30359 r30360)) (OptReplay.join certDb 30361 30362 30364 r30361 (OptReplay.join certDb 30362 30363 30364 r30362 r30363))))) (OptReplay.join certDb 30364 30375 30387 (OptReplay.join certDb 30364 30369 30375 (OptReplay.join certDb 30364 30366 30369 (OptReplay.join certDb 30364 30365 30366 r30364 r30365) (OptReplay.join certDb 30366 30367 30369 r30366 (OptReplay.join certDb 30367 30368 30369 r30367 r30368))) (OptReplay.join certDb 30369 30372 30375 (OptReplay.join certDb 30369 30370 30372 r30369 (OptReplay.join certDb 30370 30371 30372 r30370 r30371)) (OptReplay.join certDb 30372 30373 30375 r30372 (OptReplay.join certDb 30373 30374 30375 r30373 r30374)))) (OptReplay.join certDb 30375 30381 30387 (OptReplay.join certDb 30375 30378 30381 (OptReplay.join certDb 30375 30376 30378 r30375 (OptReplay.join certDb 30376 30377 30378 r30376 r30377)) (OptReplay.join certDb 30378 30379 30381 r30378 (OptReplay.join certDb 30379 30380 30381 r30379 r30380))) (OptReplay.join certDb 30381 30384 30387 (OptReplay.join certDb 30381 30382 30384 r30381 (OptReplay.join certDb 30382 30383 30384 r30382 r30383)) (OptReplay.join certDb 30384 30385 30387 r30384 (OptReplay.join certDb 30385 30386 30387 r30385 r30386))))))) (OptReplay.join certDb 30387 30432 30477 (OptReplay.join certDb 30387 30409 30432 (OptReplay.join certDb 30387 30398 30409 (OptReplay.join certDb 30387 30392 30398 (OptReplay.join certDb 30387 30389 30392 (OptReplay.join certDb 30387 30388 30389 r30387 r30388) (OptReplay.join certDb 30389 30390 30392 r30389 (OptReplay.join certDb 30390 30391 30392 r30390 r30391))) (OptReplay.join certDb 30392 30395 30398 (OptReplay.join certDb 30392 30393 30395 r30392 (OptReplay.join certDb 30393 30394 30395 r30393 r30394)) (OptReplay.join certDb 30395 30396 30398 r30395 (OptReplay.join certDb 30396 30397 30398 r30396 r30397)))) (OptReplay.join certDb 30398 30403 30409 (OptReplay.join certDb 30398 30400 30403 (OptReplay.join certDb 30398 30399 30400 r30398 r30399) (OptReplay.join certDb 30400 30401 30403 r30400 (OptReplay.join certDb 30401 30402 30403 r30401 r30402))) (OptReplay.join certDb 30403 30406 30409 (OptReplay.join certDb 30403 30404 30406 r30403 (OptReplay.join certDb 30404 30405 30406 r30404 r30405)) (OptReplay.join certDb 30406 30407 30409 r30406 (OptReplay.join certDb 30407 30408 30409 r30407 r30408))))) (OptReplay.join certDb 30409 30420 30432 (OptReplay.join certDb 30409 30414 30420 (OptReplay.join certDb 30409 30411 30414 (OptReplay.join certDb 30409 30410 30411 r30409 r30410) (OptReplay.join certDb 30411 30412 30414 r30411 (OptReplay.join certDb 30412 30413 30414 r30412 r30413))) (OptReplay.join certDb 30414 30417 30420 (OptReplay.join certDb 30414 30415 30417 r30414 (OptReplay.join certDb 30415 30416 30417 r30415 r30416)) (OptReplay.join certDb 30417 30418 30420 r30417 (OptReplay.join certDb 30418 30419 30420 r30418 r30419)))) (OptReplay.join certDb 30420 30426 30432 (OptReplay.join certDb 30420 30423 30426 (OptReplay.join certDb 30420 30421 30423 r30420 (OptReplay.join certDb 30421 30422 30423 r30421 r30422)) (OptReplay.join certDb 30423 30424 30426 r30423 (OptReplay.join certDb 30424 30425 30426 r30424 r30425))) (OptReplay.join certDb 30426 30429 30432 (OptReplay.join certDb 30426 30427 30429 r30426 (OptReplay.join certDb 30427 30428 30429 r30427 r30428)) (OptReplay.join certDb 30429 30430 30432 r30429 (OptReplay.join certDb 30430 30431 30432 r30430 r30431)))))) (OptReplay.join certDb 30432 30454 30477 (OptReplay.join certDb 30432 30443 30454 (OptReplay.join certDb 30432 30437 30443 (OptReplay.join certDb 30432 30434 30437 (OptReplay.join certDb 30432 30433 30434 r30432 r30433) (OptReplay.join certDb 30434 30435 30437 r30434 (OptReplay.join certDb 30435 30436 30437 r30435 r30436))) (OptReplay.join certDb 30437 30440 30443 (OptReplay.join certDb 30437 30438 30440 r30437 (OptReplay.join certDb 30438 30439 30440 r30438 r30439)) (OptReplay.join certDb 30440 30441 30443 r30440 (OptReplay.join certDb 30441 30442 30443 r30441 r30442)))) (OptReplay.join certDb 30443 30448 30454 (OptReplay.join certDb 30443 30445 30448 (OptReplay.join certDb 30443 30444 30445 r30443 r30444) (OptReplay.join certDb 30445 30446 30448 r30445 (OptReplay.join certDb 30446 30447 30448 r30446 r30447))) (OptReplay.join certDb 30448 30451 30454 (OptReplay.join certDb 30448 30449 30451 r30448 (OptReplay.join certDb 30449 30450 30451 r30449 r30450)) (OptReplay.join certDb 30451 30452 30454 r30451 (OptReplay.join certDb 30452 30453 30454 r30452 r30453))))) (OptReplay.join certDb 30454 30465 30477 (OptReplay.join certDb 30454 30459 30465 (OptReplay.join certDb 30454 30456 30459 (OptReplay.join certDb 30454 30455 30456 r30454 r30455) (OptReplay.join certDb 30456 30457 30459 r30456 (OptReplay.join certDb 30457 30458 30459 r30457 r30458))) (OptReplay.join certDb 30459 30462 30465 (OptReplay.join certDb 30459 30460 30462 r30459 (OptReplay.join certDb 30460 30461 30462 r30460 r30461)) (OptReplay.join certDb 30462 30463 30465 r30462 (OptReplay.join certDb 30463 30464 30465 r30463 r30464)))) (OptReplay.join certDb 30465 30471 30477 (OptReplay.join certDb 30465 30468 30471 (OptReplay.join certDb 30465 30466 30468 r30465 (OptReplay.join certDb 30466 30467 30468 r30466 r30467)) (OptReplay.join certDb 30468 30469 30471 r30468 (OptReplay.join certDb 30469 30470 30471 r30469 r30470))) (OptReplay.join certDb 30471 30474 30477 (OptReplay.join certDb 30471 30472 30474 r30471 (OptReplay.join certDb 30472 30473 30474 r30472 r30473)) (OptReplay.join certDb 30474 30475 30477 r30474 (OptReplay.join certDb 30475 30476 30477 r30475 r30476))))))))))))

example : OptReplay.Span certDb 27597 30477 := @solution

#print axioms solution
