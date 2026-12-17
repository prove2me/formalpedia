-- Prove2me | solution 1 for ResidualReplay.chunk006
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:05:05.558695+00:00
-- url     : https://prove2.me/submissions/5b9906b3-50ea-4940-8980-d4efdd4e46ea

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r40077 : OptReplay.Span certDb 40077 40078 :=
  OptReplay.advanceRup certDb 40077 [(1006,181), (5839,229), (1258,230), (8895,166), (5958,512)] (by decide +kernel)
private theorem r40078 : OptReplay.Span certDb 40078 40079 :=
  OptReplay.advanceRup certDb 40078 [(36434,212), (39628,165), (5643,245), (5866,181), (7386,512)] (by decide +kernel)
private theorem r40079 : OptReplay.Span certDb 40079 40080 :=
  OptReplay.advanceRup certDb 40079 [(39382,183), (1090,15), (40074,188), (871,197), (40075,191), (40076,158), (40077,157), (40078,228), (19228,150), (5838,165), (5830,221), (6207,167), (1255,222), (16480,198), (7388,230), (5934,512)] (by decide +kernel)
private theorem r40080 : OptReplay.Span certDb 40080 40081 :=
  OptReplay.advanceRup certDb 40080 [(40065,103), (40063,95), (6558,31), (39872,71), (6556,47), (1087,87), (1079,111), (1089,55), (32408,38), (7273,126), (23788,63), (40066,207), (40072,173), (1243,174), (40079,237), (1261,238), (40055,151), (862,191), (38558,214), (38785,223), (1246,188), (5782,231), (1255,220), (8901,196), (931,512)] (by decide +kernel)
private theorem r40081 : OptReplay.Span certDb 40081 40082 :=
  OptReplay.advanceRup certDb 40081 [(39382,183), (6556,47), (6558,31), (40065,103), (1089,55), (40063,95), (39872,71), (1079,111), (1087,87), (40080,6), (34843,39), (40003,127), (21724,255), (38785,223), (7425,214), (5782,231), (1258,228), (35295,512)] (by decide +kernel)
private theorem r40082 : OptReplay.Span certDb 40082 40083 :=
  OptReplay.advanceRup certDb 40082 [(39382,183), (7414,198), (7388,166), (1258,228), (19058,512)] (by decide +kernel)
private theorem r40083 : OptReplay.Span certDb 40083 40084 :=
  OptReplay.advanceRup certDb 40083 [(33685,220), (5832,512)] (by decide +kernel)
private theorem r40084 : OptReplay.Span certDb 40084 40085 :=
  OptReplay.advanceRup certDb 40084 [(40080,6), (24538,15), (34843,39), (40003,127), (40065,103), (40063,95), (6558,31), (6556,47), (1087,87), (1079,111), (1089,55), (1243,174), (40081,239), (1261,236), (40082,230), (37616,159), (1237,156), (33626,245), (40076,189), (40083,229), (33623,151), (7367,142), (35965,220), (31546,167), (40073,512)] (by decide +kernel)
private theorem r40085 : OptReplay.Span certDb 40085 40086 :=
  OptReplay.advanceRup certDb 40085 [(1087,87), (40084,172), (869,205), (40059,181), (875,141), (873,189), (40080,6), (24538,15), (34843,39), (40003,127), (40065,103), (40063,95), (6558,31), (6556,47), (1079,111), (1089,55), (40081,239), (40082,230), (33642,149), (37616,159), (7374,156), (8882,220), (5858,512)] (by decide +kernel)
private theorem r40086 : OptReplay.Span certDb 40086 40087 :=
  OptReplay.advanceRup certDb 40086 [(875,141), (1237,156), (8882,220), (5858,512)] (by decide +kernel)
private theorem r40087 : OptReplay.Span certDb 40087 40088 :=
  OptReplay.advanceRup certDb 40087 [(39382,183), (40084,172), (40080,6), (24538,15), (34843,39), (40003,127), (40065,103), (40063,95), (6558,31), (39872,71), (6556,47), (1087,87), (1079,111), (1089,55), (869,205), (40059,181), (40085,175), (7398,214), (40086,158), (33641,231), (34878,151), (1258,228), (33704,213), (39515,222), (827,245), (867,197), (39812,148), (34890,512)] (by decide +kernel)
private theorem r40088 : OptReplay.Span certDb 40088 40089 :=
  OptReplay.advanceRup certDb 40088 [(39382,183), (1261,238), (7388,166), (1258,228), (37696,191), (17540,512)] (by decide +kernel)
private theorem r40089 : OptReplay.Span certDb 40089 40090 :=
  OptReplay.advanceRup certDb 40089 [(39757,135), (1261,238), (34054,223), (1255,220), (33701,213), (33967,252), (788,157), (5429,205), (5432,165), (36411,141), (34891,167), (1240,512)] (by decide +kernel)
private theorem r40090 : OptReplay.Span certDb 40090 40091 :=
  OptReplay.advanceRup certDb 40090 [(39757,135), (39382,183), (6556,47), (6558,31), (40065,103), (1089,55), (40063,95), (39872,71), (1079,111), (1087,87), (40080,6), (34843,39), (40003,127), (21724,255), (24538,15), (40084,172), (40087,237), (1261,238), (40081,175), (7398,214), (40088,230), (34054,223), (5783,151), (1255,220), (40089,229), (17266,165), (1240,166), (36563,189), (37696,191), (7375,158), (16477,252), (34884,143), (789,213), (788,157), (5448,205), (36410,141), (16465,512)] (by decide +kernel)
private theorem r40091 : OptReplay.Span certDb 40091 40092 :=
  OptReplay.advanceRup certDb 40091 [(39382,183), (39757,135), (33742,231), (857,199), (35889,151), (7388,166), (1258,228), (7357,214), (34014,252), (37365,512)] (by decide +kernel)
private theorem r40092 : OptReplay.Span certDb 40092 40093 :=
  OptReplay.advanceRup certDb 40092 [(39382,183), (39757,135), (40065,103), (40063,95), (6558,31), (39872,71), (6556,47), (1087,87), (1079,111), (1089,55), (40080,6), (40003,127), (34843,39), (21724,255), (40090,206), (40091,239), (1261,236), (40064,173), (1243,174), (36048,150), (6162,159), (33636,231), (7358,512)] (by decide +kernel)
private theorem r40093 : OptReplay.Span certDb 40093 40094 :=
  OptReplay.advanceRup certDb 40093 [(39757,135), (40065,103), (1258,228), (6556,47), (40092,246), (6558,31), (1079,111), (33293,167), (40063,95), (39872,71), (1087,87), (1089,55), (33212,39), (17514,255), (1240,164), (7358,158), (33964,221), (918,223), (1255,512)] (by decide +kernel)
private theorem r40094 : OptReplay.Span certDb 40094 40095 :=
  OptReplay.advanceRup certDb 40094 [(39757,135), (5612,215), (5626,151), (7357,512)] (by decide +kernel)
private theorem r40095 : OptReplay.Span certDb 40095 40096 :=
  OptReplay.advanceRup certDb 40095 [(40092,246), (40065,103), (40063,95), (6558,31), (39872,71), (1087,87), (1089,55), (1258,228), (867,197), (19053,199), (40093,126), (19068,38), (23788,63), (40094,159), (1237,156), (39585,150), (5839,189), (23989,512)] (by decide +kernel)
private theorem r40096 : OptReplay.Span certDb 40096 40097 :=
  OptReplay.advanceRup certDb 40096 [(39757,135), (5588,175), (5590,143), (7356,512)] (by decide +kernel)
private theorem r40097 : OptReplay.Span certDb 40097 40098 :=
  OptReplay.advanceRup certDb 40097 [(39757,135), (40092,246), (40065,103), (6558,31), (6556,47), (1079,111), (33293,167), (40096,231), (40095,237), (1261,238), (814,151), (857,199), (5566,215), (7357,512)] (by decide +kernel)
private theorem r40098 : OptReplay.Span certDb 40098 40099 :=
  OptReplay.advanceRup certDb 40098 [(40065,103), (1258,228), (40097,207), (40092,246), (40063,95), (6558,31), (39872,71), (6556,47), (1087,87), (1079,111), (1261,238), (759,255), (38784,175), (33357,191), (39516,127), (17540,512)] (by decide +kernel)
private theorem r40099 : OptReplay.Span certDb 40099 40100 :=
  OptReplay.advanceRup certDb 40099 [(39757,135), (40097,207), (40092,246), (40065,103), (40063,95), (6558,31), (39872,71), (6556,47), (1087,87), (1079,111), (1089,55), (815,143), (38784,175), (33357,191), (7356,166), (39516,127), (17505,512)] (by decide +kernel)
private theorem r40100 : OptReplay.Span certDb 40100 40101 :=
  OptReplay.advanceRup certDb 40100 [(40097,207), (40092,246), (40065,103), (40063,95), (6558,31), (39872,71), (6556,47), (1087,87), (1089,55), (1258,228), (40098,236), (40099,239), (7414,198), (40053,62), (7153,15), (25086,6), (19058,167), (40003,127), (34843,39), (19032,165), (1240,512)] (by decide +kernel)
private theorem r40101 : OptReplay.Span certDb 40101 40102 :=
  OptReplay.advanceRup certDb 40101 [(1079,111), (40092,246), (40100,230), (34017,239), (1261,236), (817,167), (40097,207), (40065,103), (40063,95), (6558,31), (6556,47), (1087,87), (7309,62), (33212,39), (7153,15), (1240,164), (17523,221), (1255,222), (818,215), (5583,159), (33310,191), (1252,212), (1237,156), (33626,245), (34101,512)] (by decide +kernel)
private theorem r40102 : OptReplay.Span certDb 40102 40103 :=
  OptReplay.advanceRup certDb 40102 [(1087,87), (1079,111), (1089,55), (6556,47), (6558,31), (40063,95), (40092,246), (40097,207), (40100,230), (34017,239), (1261,236), (40101,126), (19068,38), (31328,15), (38981,63), (40054,159), (40086,173), (1243,174), (40076,189), (5594,191), (1246,512)] (by decide +kernel)
private theorem r40103 : OptReplay.Span certDb 40103 40104 :=
  OptReplay.advanceRup certDb 40103 [(1079,111), (34017,239), (1261,236), (40102,79), (26753,46), (37872,7), (35810,39), (1087,87), (1089,55), (32408,70), (37900,15), (23557,63), (35935,151), (6510,103), (39871,512)] (by decide +kernel)
private theorem r40104 : OptReplay.Span certDb 40104 40105 :=
  OptReplay.advanceRup certDb 40104 [(40102,79), (1249,204), (35810,39), (1087,87), (1079,111), (817,167), (34017,239), (1240,164), (1261,236), (5853,221), (5869,189), (5646,245), (870,141), (868,197), (40103,94), (23559,63), (17227,175), (33359,70), (23605,151), (36051,512)] (by decide +kernel)
private theorem r40105 : OptReplay.Span certDb 40105 40106 :=
  OptReplay.advanceRup certDb 40105 [(40104,231), (40102,79), (1249,204), (26753,46), (37872,7), (35810,39), (19068,127), (1087,87), (1079,111), (1261,236), (866,229), (868,197), (1258,102), (6510,71), (29161,15), (25084,63), (33786,245), (33359,188), (34610,512)] (by decide +kernel)
private theorem r40106 : OptReplay.Span certDb 40106 40107 :=
  OptReplay.advanceRup certDb 40106 [(39757,135), (40102,79), (1249,204), (26753,46), (37872,7), (35810,39), (1087,87), (40105,238), (815,143), (38784,175), (33357,191), (7356,166), (39198,30), (39588,63), (33494,70), (39253,103), (1246,188), (6998,95), (33290,512)] (by decide +kernel)
private theorem r40107 : OptReplay.Span certDb 40107 40108 :=
  OptReplay.advanceRup certDb 40107 [(19786,468), (17098,512)] (by decide +kernel)
private theorem r40108 : OptReplay.Span certDb 40108 40109 :=
  OptReplay.advanceRup certDb 40108 [(27583,413), (184,421), (40107,477), (1465,445), (19,501), (38838,512)] (by decide +kernel)
private theorem r40109 : OptReplay.Span certDb 40109 40110 :=
  OptReplay.advanceRup certDb 40109 [(218,453), (27224,501), (31992,445), (38366,512)] (by decide +kernel)
private theorem r40110 : OptReplay.Span certDb 40110 40111 :=
  OptReplay.advanceRup certDb 40110 [(280,401), (7562,428), (34383,421), (39036,389), (7380,416), (13995,448), (34685,392), (2961,512)] (by decide +kernel)
private theorem r40111 : OptReplay.Span certDb 40111 40112 :=
  OptReplay.advanceRup certDb 40111 [(729,271), (391,383), (7360,264), (7443,376), (3684,353), (3730,313), (7431,358), (7405,318), (4552,512)] (by decide +kernel)
private theorem r40112 : OptReplay.Span certDb 40112 40113 :=
  OptReplay.advanceRup certDb 40112 [(39757,135), (33714,287), (24430,359), (14012,512)] (by decide +kernel)
private theorem r40113 : OptReplay.Span certDb 40113 40114 :=
  OptReplay.advanceRup certDb 40113 [(502,369), (32241,336), (5058,512)] (by decide +kernel)
private theorem r40114 : OptReplay.Span certDb 40114 40115 :=
  OptReplay.advanceRup certDb 40114 [(39382,183), (502,369), (25753,305), (34256,321), (7401,310), (7409,326), (38708,512)] (by decide +kernel)
private theorem r40115 : OptReplay.Span certDb 40115 40116 :=
  OptReplay.advanceRup certDb 40115 [(677,329), (3696,345), (32294,512)] (by decide +kernel)
private theorem r40116 : OptReplay.Span certDb 40116 40117 :=
  OptReplay.advanceRup certDb 40116 [(7562,428), (25871,512)] (by decide +kernel)
private theorem r40117 : OptReplay.Span certDb 40117 40118 :=
  OptReplay.advanceRup certDb 40117 [(23237,457), (38515,497), (31110,393), (23350,401), (7538,512)] (by decide +kernel)
private theorem r40118 : OptReplay.Span certDb 40118 40119 :=
  OptReplay.advanceRup certDb 40118 [(39870,469), (36358,397), (7419,464), (7359,392), (2976,512)] (by decide +kernel)
private theorem r40119 : OptReplay.Span certDb 40119 40120 :=
  OptReplay.advanceRup certDb 40119 [(23696,469), (18030,512)] (by decide +kernel)
private theorem r40120 : OptReplay.Span certDb 40120 40121 :=
  OptReplay.advanceRup certDb 40120 [(38172,509), (367,389), (35907,477), (24097,512)] (by decide +kernel)
private theorem r40121 : OptReplay.Span certDb 40121 40122 :=
  OptReplay.advanceRup certDb 40121 [(28038,429), (7390,424), (40118,512)] (by decide +kernel)
private theorem r40122 : OptReplay.Span certDb 40122 40123 :=
  OptReplay.advanceRup certDb 40122 [(7362,216), (5747,185), (5749,177), (7371,512)] (by decide +kernel)
private theorem r40123 : OptReplay.Span certDb 40123 40124 :=
  OptReplay.advanceRup certDb 40123 [(7057,91), (21525,512)] (by decide +kernel)
private theorem r40124 : OptReplay.Span certDb 40124 40125 :=
  OptReplay.advanceRup certDb 40124 [(5732,153), (846,217), (7362,512)] (by decide +kernel)
private theorem r40125 : OptReplay.Span certDb 40125 40126 :=
  OptReplay.advanceRup certDb 40125 [(27357,437), (7442,504), (7400,432), (1662,512)] (by decide +kernel)
private theorem r40126 : OptReplay.Span certDb 40126 40127 :=
  OptReplay.advanceRup certDb 40126 [(7532,420), (36913,412), (23696,469), (18030,512)] (by decide +kernel)
private theorem r40127 : OptReplay.Span certDb 40127 40128 :=
  OptReplay.advanceRup certDb 40127 [(35687,421), (98,501), (31434,413), (1520,445), (27632,477), (38838,512)] (by decide +kernel)
private theorem r40128 : OptReplay.Span certDb 40128 40129 :=
  OptReplay.advanceRup certDb 40128 [(7563,444), (32745,500), (31282,512)] (by decide +kernel)
private theorem r40129 : OptReplay.Span certDb 40129 40130 :=
  OptReplay.advanceRup certDb 40129 [(37763,437), (366,413), (3125,453), (7400,432), (7376,408), (7408,448), (32086,512)] (by decide +kernel)
private theorem r40130 : OptReplay.Span certDb 40130 40131 :=
  OptReplay.advanceRup certDb 40130 [(33818,449), (35658,465), (7408,452), (7419,468), (261,512)] (by decide +kernel)
private theorem r40131 : OptReplay.Span certDb 40131 40132 :=
  OptReplay.advanceRup certDb 40131 [(168,425), (163,457), (7400,436), (7558,464), (3119,453), (2432,449), (7408,512)] (by decide +kernel)
private theorem r40132 : OptReplay.Span certDb 40132 40133 :=
  OptReplay.advanceRup certDb 40132 [(5482,153), (5479,193), (40129,397), (7359,392), (40131,432), (35658,465), (35094,409), (7419,468), (7376,412), (2923,512)] (by decide +kernel)
private theorem r40133 : OptReplay.Span certDb 40133 40134 :=
  OptReplay.advanceRup certDb 40133 [(40131,432), (35658,465), (35094,409), (40130,504), (7419,468), (36810,417), (2923,413), (7380,160), (7376,152), (5766,512)] (by decide +kernel)
private theorem r40134 : OptReplay.Span certDb 40134 40135 :=
  OptReplay.advanceRup certDb 40134 [(168,425), (40133,192), (5761,161), (939,217), (7380,416), (1664,505), (2457,441), (37920,473), (7442,508), (35096,408), (7426,476), (1514,453), (27948,484), (35674,512)] (by decide +kernel)
private theorem r40135 : OptReplay.Span certDb 40135 40136 :=
  OptReplay.advanceRup certDb 40135 [(40132,249), (40134,393), (7359,396), (37763,437), (28004,509), (2925,469), (7400,432), (7442,504), (7419,464), (34728,449), (24844,512)] (by decide +kernel)
private theorem r40136 : OptReplay.Span certDb 40136 40137 :=
  OptReplay.advanceRup certDb 40136 [(366,413), (28004,509), (3125,453), (7376,408), (7442,504), (7408,448), (1659,512)] (by decide +kernel)
private theorem r40137 : OptReplay.Span certDb 40137 40138 :=
  OptReplay.advanceRup certDb 40137 [(40135,176), (5480,249), (851,161), (984,153), (5760,193), (7380,416), (40136,397), (7359,392), (1664,505), (2452,449), (7442,508), (7408,452), (1514,512)] (by decide +kernel)
private theorem r40138 : OptReplay.Span certDb 40138 40139 :=
  OptReplay.advanceRup certDb 40138 [(34418,421), (40137,512)] (by decide +kernel)
private theorem r40139 : OptReplay.Span certDb 40139 40140 :=
  OptReplay.advanceRup certDb 40139 [(40126,396), (40128,508), (40127,512)] (by decide +kernel)
private theorem r40140 : OptReplay.Span certDb 40140 40141 :=
  OptReplay.advanceRup certDb 40140 [(36510,389), (40139,512)] (by decide +kernel)
private theorem r40141 : OptReplay.Span certDb 40141 40142 :=
  OptReplay.advanceRup certDb 40141 [(34418,421), (40138,208), (5752,161), (967,177), (968,169), (5753,153), (5711,233), (798,249), (7380,416), (7393,184), (5754,193), (40129,397), (7359,392), (40131,432), (1664,505), (37920,473), (35658,465), (34794,512)] (by decide +kernel)
private theorem r40142 : OptReplay.Span certDb 40142 40143 :=
  OptReplay.advanceRup certDb 40142 [(59,425), (7400,432), (14060,464), (1654,393), (31369,512)] (by decide +kernel)
private theorem r40143 : OptReplay.Span certDb 40143 40144 :=
  OptReplay.advanceRup certDb 40143 [(352,389), (7408,452), (13995,468), (2908,512)] (by decide +kernel)
private theorem r40144 : OptReplay.Span certDb 40144 40145 :=
  OptReplay.advanceRup certDb 40144 [(7419,464), (852,177), (163,457), (168,425), (35658,433), (7390,168), (16711,200), (5765,512)] (by decide +kernel)
private theorem r40145 : OptReplay.Span certDb 40145 40146 :=
  OptReplay.advanceRup certDb 40145 [(24190,508), (20273,444), (23601,512)] (by decide +kernel)
private theorem r40146 : OptReplay.Span certDb 40146 40147 :=
  OptReplay.advanceRup certDb 40146 [(31434,509), (7442,504), (27576,437), (40142,512)] (by decide +kernel)
private theorem r40147 : OptReplay.Span certDb 40147 40148 :=
  OptReplay.advanceRup certDb 40147 [(14060,464), (7400,432), (35658,512)] (by decide +kernel)
private theorem r40148 : OptReplay.Span certDb 40148 40149 :=
  OptReplay.advanceRup certDb 40148 [(93,501), (1494,445), (38838,512)] (by decide +kernel)
private theorem r40149 : OptReplay.Span certDb 40149 40150 :=
  OptReplay.advanceRup certDb 40149 [(18955,389), (39768,453), (19002,512)] (by decide +kernel)
private theorem r40150 : OptReplay.Span certDb 40150 40151 :=
  OptReplay.advanceRup certDb 40150 [(1648,505), (2428,417), (7442,248), (7380,160), (5484,512)] (by decide +kernel)
private theorem r40151 : OptReplay.Span certDb 40151 40152 :=
  OptReplay.advanceRup certDb 40151 [(1950,413), (23601,509), (38745,512)] (by decide +kernel)
private theorem r40152 : OptReplay.Span certDb 40152 40153 :=
  OptReplay.advanceRup certDb 40152 [(7568,484), (25154,437), (22433,413), (7548,512)] (by decide +kernel)
private theorem r40153 : OptReplay.Span certDb 40153 40154 :=
  OptReplay.advanceRup certDb 40153 [(261,453), (94,501), (17098,437), (38366,512)] (by decide +kernel)
private theorem r40154 : OptReplay.Span certDb 40154 40155 :=
  OptReplay.advanceRup certDb 40154 [(39870,461), (17124,429), (40140,512)] (by decide +kernel)
private theorem r40155 : OptReplay.Span certDb 40155 40156 :=
  OptReplay.advanceRup certDb 40155 [(848,217), (854,145), (853,161), (7383,192), (34583,512)] (by decide +kernel)
private theorem r40156 : OptReplay.Span certDb 40156 40157 :=
  OptReplay.advanceRup certDb 40156 [(39035,389), (7390,424), (13993,392), (168,512)] (by decide +kernel)
private theorem r40157 : OptReplay.Span certDb 40157 40158 :=
  OptReplay.advanceRup certDb 40157 [(34418,460), (31435,512)] (by decide +kernel)
private theorem r40158 : OptReplay.Span certDb 40158 40159 :=
  OptReplay.advanceRup certDb 40158 [(853,161), (7380,420), (40157,429), (21791,129), (40155,184), (40156,168), (35474,512)] (by decide +kernel)
private theorem r40159 : OptReplay.Span certDb 40159 40160 :=
  OptReplay.advanceRup certDb 40159 [(21787,153), (35474,169), (7376,408), (7390,424), (2647,481), (279,433), (2065,497), (7550,512)] (by decide +kernel)
private theorem r40160 : OptReplay.Span certDb 40160 40161 :=
  OptReplay.advanceRup certDb 40160 [(40120,413), (848,217), (798,249), (849,177), (40155,184), (21787,153), (35474,169), (7376,408), (7390,424), (2854,473), (40125,508), (345,433), (7426,476), (1482,437), (7400,512)] (by decide +kernel)
private theorem r40161 : OptReplay.Span certDb 40161 40162 :=
  OptReplay.advanceRup certDb 40161 [(35159,477), (27675,508), (36358,512)] (by decide +kernel)
private theorem r40162 : OptReplay.Span certDb 40162 40163 :=
  OptReplay.advanceRup certDb 40162 [(39036,436), (3196,512)] (by decide +kernel)
private theorem r40163 : OptReplay.Span certDb 40163 40164 :=
  OptReplay.advanceRup certDb 40163 [(848,217), (853,161), (7383,184), (39029,177), (7408,448), (35474,169), (1658,505), (7392,200), (7442,248), (5551,512)] (by decide +kernel)
private theorem r40164 : OptReplay.Span certDb 40164 40165 :=
  OptReplay.advanceRup certDb 40164 [(31773,464), (32710,408), (32086,512)] (by decide +kernel)
private theorem r40165 : OptReplay.Span certDb 40165 40166 :=
  OptReplay.advanceRup certDb 40165 [(40157,421), (798,249), (849,177), (21791,129), (40155,184), (7400,432), (23899,201), (21807,193), (40164,449), (7408,452), (26557,461), (1514,509), (40142,505), (7442,512)] (by decide +kernel)
private theorem r40166 : OptReplay.Span certDb 40166 40167 :=
  OptReplay.advanceRup certDb 40166 [(19571,412), (39870,461), (2273,485), (36815,512)] (by decide +kernel)
private theorem r40167 : OptReplay.Span certDb 40167 40168 :=
  OptReplay.advanceRup certDb 40167 [(244,473), (1658,505), (2452,393), (7442,248), (14024,152), (5490,512)] (by decide +kernel)
private theorem r40168 : OptReplay.Span certDb 40168 40169 :=
  OptReplay.advanceRup certDb 40168 [(40166,469), (143,453), (86,501), (853,161), (23630,509), (36815,484), (7572,476), (31661,421), (36408,428), (2275,389), (2255,413), (2266,437), (7380,416), (40165,209), (40163,192), (7419,464), (5763,201), (21689,129), (40110,433), (7400,176), (40167,449), (13995,400), (169,393), (40150,473), (1653,505), (14024,152), (7442,248), (5490,512)] (by decide +kernel)
private theorem r40169 : OptReplay.Span certDb 40169 40170 :=
  OptReplay.advanceRup certDb 40169 [(2428,417), (2420,465), (40158,209), (7419,512)] (by decide +kernel)
private theorem r40170 : OptReplay.Span certDb 40170 40171 :=
  OptReplay.advanceRup certDb 40170 [(40169,401), (848,217), (853,161), (40158,209), (7419,464), (40159,185), (2421,393), (2419,425), (7383,192), (7526,384), (21689,129), (278,449), (13995,512)] (by decide +kernel)
private theorem r40171 : OptReplay.Span certDb 40171 40172 :=
  OptReplay.advanceRup certDb 40171 [(848,217), (86,501), (40166,469), (40168,460), (40120,413), (27298,477), (23575,445), (7426,472), (39811,429), (39780,389), (40169,401), (40170,416), (2426,425), (244,449), (40160,209), (7390,168), (13995,128), (1030,512)] (by decide +kernel)
private theorem r40172 : OptReplay.Span certDb 40172 40173 :=
  OptReplay.advanceRup certDb 40172 [(39031,389), (20274,501), (31661,508), (26549,396), (35383,512)] (by decide +kernel)
private theorem r40173 : OptReplay.Span certDb 40173 40174 :=
  OptReplay.advanceRup certDb 40173 [(7533,452), (25671,512)] (by decide +kernel)
private theorem r40174 : OptReplay.Span certDb 40174 40175 :=
  OptReplay.advanceRup certDb 40174 [(169,393), (39251,449), (848,217), (854,145), (853,161), (40172,421), (7380,416), (2428,473), (2467,425), (7426,476), (34305,509), (40173,388), (38501,453), (25139,429), (7408,192), (7390,168), (21807,185), (34583,209), (7419,464), (1653,505), (7442,248), (21818,176), (5489,512)] (by decide +kernel)
private theorem r40175 : OptReplay.Span certDb 40175 40176 :=
  OptReplay.advanceRup certDb 40175 [(169,393), (39251,449), (854,145), (853,161), (26100,509), (262,453), (1873,501), (39031,421), (39030,436), (23507,461), (7408,192), (23508,429), (7380,416), (34786,445), (2920,413), (5763,201), (21807,185), (40150,473), (2467,425), (36879,152), (7390,168), (8536,249), (7442,504), (36812,456), (1666,409), (33563,433), (14030,512)] (by decide +kernel)
private theorem r40176 : OptReplay.Span certDb 40176 40177 :=
  OptReplay.advanceRup certDb 40176 [(169,393), (36812,456), (1666,409), (33563,433), (14030,512)] (by decide +kernel)
private theorem r40177 : OptReplay.Span certDb 40177 40178 :=
  OptReplay.advanceRup certDb 40177 [(169,393), (39251,449), (27702,441), (848,217), (854,145), (7426,476), (7551,416), (34305,509), (19930,429), (36330,453), (24597,445), (2467,425), (7408,192), (7390,168), (21807,185), (40176,505), (7442,248), (21818,176), (5489,512)] (by decide +kernel)
private theorem r40178 : OptReplay.Span certDb 40178 40179 :=
  OptReplay.advanceRup certDb 40178 [(853,161), (7380,420), (848,217), (5763,201), (21689,129), (21818,176), (5489,169), (5490,153), (13993,428), (39024,461), (19930,477), (350,397), (16675,512)] (by decide +kernel)
private theorem r40179 : OptReplay.Span certDb 40179 40180 :=
  OptReplay.advanceRup certDb 40179 [(848,217), (843,233), (853,161), (7442,248), (796,225), (40178,193), (7383,184), (7410,200), (5551,512)] (by decide +kernel)
private theorem r40180 : OptReplay.Span certDb 40180 40181 :=
  OptReplay.advanceRup certDb 40180 [(853,161), (854,145), (848,217), (40171,405), (7369,400), (169,393), (39251,449), (40174,468), (40175,389), (40177,472), (2428,417), (2420,465), (1648,505), (2423,457), (7380,420), (22898,409), (40179,508), (24358,445), (33885,397), (1497,437), (38173,461), (27,477), (24,429), (31448,453), (7408,192), (5763,201), (21807,185), (21689,129), (16675,152), (14030,432), (13993,168), (8592,177), (23749,425), (14060,512)] (by decide +kernel)
private theorem r40181 : OptReplay.Span certDb 40181 40182 :=
  OptReplay.advanceRup certDb 40181 [(24358,445), (38173,461), (27,477), (24,429), (35383,397), (31448,453), (7555,420), (7359,392), (1497,437), (168,425), (169,401), (7390,168), (7369,144), (5765,201), (852,177), (40147,512)] (by decide +kernel)
private theorem r40182 : OptReplay.Span certDb 40182 40183 :=
  OptReplay.advanceRup certDb 40182 [(168,425), (1649,505), (19286,384), (7442,248), (21822,452), (5492,169), (31450,397), (262,389), (7390,428), (24325,420), (2314,512)] (by decide +kernel)
private theorem r40183 : OptReplay.Span certDb 40183 40184 :=
  OptReplay.advanceRup certDb 40183 [(23508,420), (350,512)] (by decide +kernel)
private theorem r40184 : OptReplay.Span certDb 40184 40185 :=
  OptReplay.advanceRup certDb 40184 [(852,177), (850,209), (7392,200), (7390,424), (5762,193), (2424,449), (7408,512)] (by decide +kernel)
private theorem r40185 : OptReplay.Span certDb 40185 40186 :=
  OptReplay.advanceRup certDb 40185 [(87,501), (34571,412), (31451,461), (40146,512)] (by decide +kernel)
private theorem r40186 : OptReplay.Span certDb 40186 40187 :=
  OptReplay.advanceRup certDb 40186 [(852,177), (40182,393), (7359,396), (21712,453), (40183,429), (40184,168), (5765,201), (5492,249), (5774,161), (40185,421), (7380,512)] (by decide +kernel)
private theorem r40187 : OptReplay.Span certDb 40187 40188 :=
  OptReplay.advanceRup certDb 40187 [(7369,400), (169,393), (39251,449), (2420,465), (1648,505), (7359,396), (7442,248), (21712,453), (798,209), (797,217), (7408,192), (5479,201), (23607,129), (40150,420), (7362,152), (39031,389), (2327,437), (31451,461), (5490,177), (16644,384), (7400,432), (14060,424), (23747,481), (26702,512)] (by decide +kernel)
private theorem r40188 : OptReplay.Span certDb 40188 40189 :=
  OptReplay.advanceRup certDb 40188 [(40181,509), (40187,144), (40182,393), (40186,416), (7359,396), (2428,401), (2426,425), (23596,505), (40183,429), (7390,168), (7442,248), (5492,512)] (by decide +kernel)
private theorem r40189 : OptReplay.Span certDb 40189 40190 :=
  OptReplay.advanceRup certDb 40189 [(27629,388), (23643,436), (2921,512)] (by decide +kernel)
private theorem r40190 : OptReplay.Span certDb 40190 40191 :=
  OptReplay.advanceRup certDb 40190 [(87,501), (21712,453), (40183,429), (40189,477), (7426,216), (797,249), (7442,504), (59,425), (7390,168), (5742,201), (5749,177), (40185,421), (27529,413), (7555,444), (39861,437), (23575,461), (40142,512)] (by decide +kernel)
private theorem r40191 : OptReplay.Span certDb 40191 40192 :=
  OptReplay.advanceRup certDb 40191 [(1950,501), (35115,512)] (by decide +kernel)
private theorem r40192 : OptReplay.Span certDb 40192 40193 :=
  OptReplay.advanceRup certDb 40192 [(852,177), (168,425), (847,161), (797,249), (5745,193), (5743,201), (5751,153), (5748,185), (7442,504), (1664,417), (1667,409), (7380,420), (7376,412), (40191,461), (40147,436), (34786,445), (2312,453), (14047,512)] (by decide +kernel)
private theorem r40193 : OptReplay.Span certDb 40193 40194 :=
  OptReplay.advanceRup certDb 40193 [(40180,137), (40181,509), (40188,473), (40190,397), (7359,392), (168,425), (169,401), (7369,144), (852,177), (40192,217), (7426,476), (19930,429), (27224,501), (26429,461), (7390,168), (5492,249), (5774,161), (5765,201), (7442,504), (40147,436), (1664,417), (28560,413), (7380,420), (34571,512)] (by decide +kernel)
private theorem r40194 : OptReplay.Span certDb 40194 40195 :=
  OptReplay.advanceRup certDb 40194 [(59,425), (850,209), (40144,393), (7419,464), (31369,433), (1650,457), (16711,512)] (by decide +kernel)
private theorem r40195 : OptReplay.Span certDb 40195 40196 :=
  OptReplay.advanceRup certDb 40195 [(58,441), (38501,453), (7369,400), (169,393), (39251,449), (36812,456), (1666,409), (1653,465), (7359,396), (7551,416), (7408,192), (33563,433), (7419,208), (2770,445), (5754,185), (14030,512)] (by decide +kernel)
private theorem r40196 : OptReplay.Span certDb 40196 40197 :=
  OptReplay.advanceRup certDb 40196 [(25139,429), (59,425), (7390,168), (40195,144), (850,209), (852,177), (7419,464), (1654,393), (7359,396), (5765,201), (40194,460), (3037,512)] (by decide +kernel)
private theorem r40197 : OptReplay.Span certDb 40197 40198 :=
  OptReplay.advanceRup certDb 40197 [(798,209), (7419,464), (7362,152), (5494,145), (5490,177), (7369,400), (169,393), (280,433), (2436,425), (2429,457), (7359,396), (16711,460), (3037,512)] (by decide +kernel)
private theorem r40198 : OptReplay.Span certDb 40198 40199 :=
  OptReplay.advanceRup certDb 40198 [(25139,429), (38501,453), (40196,505), (7442,248), (798,209), (7419,464), (40197,200), (5479,193), (5481,169), (7408,448), (7390,424), (18582,496), (2063,512)] (by decide +kernel)
private theorem r40199 : OptReplay.Span certDb 40199 40200 :=
  OptReplay.advanceRup certDb 40199 [(7426,476), (34305,509), (40173,388), (25139,429), (40198,437), (7562,460), (17093,512)] (by decide +kernel)
private theorem r40200 : OptReplay.Span certDb 40200 40201 :=
  OptReplay.advanceRup certDb 40200 [(34305,509), (40173,388), (25139,429), (7442,504), (40196,437), (7562,460), (17093,512)] (by decide +kernel)
private theorem r40201 : OptReplay.Span certDb 40201 40202 :=
  OptReplay.advanceRup certDb 40201 [(7442,504), (7572,500), (1654,393), (87,397), (7359,512)] (by decide +kernel)
private theorem r40202 : OptReplay.Span certDb 40202 40203 :=
  OptReplay.advanceRup certDb 40202 [(40172,421), (40199,216), (846,209), (797,249), (7419,464), (40200,477), (40201,508), (24358,445), (31448,453), (7555,512)] (by decide +kernel)
private theorem r40203 : OptReplay.Span certDb 40203 40204 :=
  OptReplay.advanceRup certDb 40203 [(24358,445), (31448,453), (7555,512)] (by decide +kernel)
private theorem r40204 : OptReplay.Span certDb 40204 40205 :=
  OptReplay.advanceRup certDb 40204 [(40172,421), (40203,509), (7572,500), (40187,144), (32654,437), (87,397), (850,209), (852,177), (7400,432), (7359,392), (7419,464), (35658,512)] (by decide +kernel)
private theorem r40205 : OptReplay.Span certDb 40205 40206 :=
  OptReplay.advanceRup certDb 40205 [(40204,476), (34305,509), (40173,388), (38501,453), (25139,429), (40187,144), (40184,168), (850,209), (5492,249), (7419,464), (7442,504), (62,512)] (by decide +kernel)
private theorem r40206 : OptReplay.Span certDb 40206 40207 :=
  OptReplay.advanceRup certDb 40206 [(40180,137), (40193,469), (40202,472), (40205,512)] (by decide +kernel)
private theorem r40207 : OptReplay.Span certDb 40207 40208 :=
  OptReplay.advanceRup certDb 40207 [(143,453), (86,501), (34305,509), (25673,421), (36408,428), (34462,413), (35385,437), (23643,397), (7359,392), (1649,505), (19286,384), (2425,449), (7442,248), (33986,193), (7408,512)] (by decide +kernel)
private theorem r40208 : OptReplay.Span certDb 40208 40209 :=
  OptReplay.advanceRup certDb 40208 [(40166,469), (143,453), (40207,477), (36550,508), (26043,397), (24358,445), (24,429), (1446,413), (1443,437), (7359,392), (168,425), (169,401), (2421,465), (19286,384), (248,409), (7390,168), (7419,208), (36696,441), (850,145), (849,177), (5756,185), (16679,512)] (by decide +kernel)
private theorem r40209 : OptReplay.Span certDb 40209 40210 :=
  OptReplay.advanceRup certDb 40209 [(40166,469), (143,453), (36550,508), (7426,216), (26043,397), (24,429), (1443,437), (846,209), (7359,392), (7419,464), (168,425), (35658,433), (7390,168), (7400,176), (5749,512)] (by decide +kernel)
private theorem r40210 : OptReplay.Span certDb 40210 40211 :=
  OptReplay.advanceRup certDb 40210 [(40180,137), (40206,404), (143,453), (40166,469), (40208,473), (40209,476), (34305,509), (27298,461), (25673,421), (36408,428), (40141,201), (35385,437), (40162,389), (23643,397), (7359,392), (168,425), (169,401), (40147,176), (851,161), (849,209), (7380,416), (2452,449), (13995,128), (7408,192), (5769,512)] (by decide +kernel)
private theorem r40211 : OptReplay.Span certDb 40211 40212 :=
  OptReplay.advanceRup certDb 40211 [(851,161), (7380,416), (2961,449), (2978,401), (13995,128), (7408,192), (5769,512)] (by decide +kernel)
private theorem r40212 : OptReplay.Span certDb 40212 40213 :=
  OptReplay.advanceRup certDb 40212 [(13995,128), (38893,505), (812,249), (7442,512)] (by decide +kernel)
private theorem r40213 : OptReplay.Span certDb 40213 40214 :=
  OptReplay.advanceRup certDb 40213 [(7419,464), (40211,177), (7400,432), (280,401), (2971,409), (7376,152), (40212,448), (2961,417), (33818,504), (7380,160), (23869,441), (5775,145), (16679,184), (5772,512)] (by decide +kernel)
private theorem r40214 : OptReplay.Span certDb 40214 40215 :=
  OptReplay.advanceRup certDb 40214 [(849,177), (7400,432), (850,145), (23415,409), (23869,441), (7376,152), (16679,184), (5758,512)] (by decide +kernel)
private theorem r40215 : OptReplay.Span certDb 40215 40216 :=
  OptReplay.advanceRup certDb 40215 [(849,177), (850,145), (7376,152), (5753,201), (5758,185), (14060,424), (16679,440), (67,512)] (by decide +kernel)
private theorem r40216 : OptReplay.Span certDb 40216 40217 :=
  OptReplay.advanceRup certDb 40216 [(849,177), (7400,432), (38893,448), (40214,465), (40215,408), (1736,417), (1751,425), (7380,160), (14060,200), (5752,512)] (by decide +kernel)
private theorem r40217 : OptReplay.Span certDb 40217 40218 :=
  OptReplay.advanceRup certDb 40217 [(40166,469), (143,453), (86,501), (34305,509), (27298,461), (25673,421), (36408,428), (34462,413), (35385,437), (25396,445), (40162,389), (23643,397), (7359,392), (40213,208), (798,249), (849,177), (7442,504), (7400,432), (38893,448), (40216,400), (369,409), (3149,425), (1724,465), (7376,152), (14060,200), (5753,512)] (by decide +kernel)
private theorem r40218 : OptReplay.Span certDb 40218 40219 :=
  OptReplay.advanceRup certDb 40218 [(846,209), (7400,432), (280,401), (2971,409), (7376,152), (5751,145), (5729,225), (35183,185), (5710,233), (940,201), (16679,440), (7410,192), (23869,505), (21815,129), (33818,449), (13995,512)] (by decide +kernel)
private theorem r40219 : OptReplay.Span certDb 40219 40220 :=
  OptReplay.advanceRup certDb 40219 [(846,209), (7419,464), (40218,176), (5749,169), (5750,153), (40121,409), (7376,512)] (by decide +kernel)
private theorem r40220 : OptReplay.Span certDb 40220 40221 :=
  OptReplay.advanceRup certDb 40220 [(7419,464), (62,505), (37919,433), (2823,401), (28467,449), (7400,176), (13995,128), (7408,192), (38537,512)] (by decide +kernel)
private theorem r40221 : OptReplay.Span certDb 40221 40222 :=
  OptReplay.advanceRup certDb 40221 [(40166,469), (143,453), (40210,489), (40217,477), (36550,508), (26043,397), (24358,445), (1446,413), (35093,389), (1443,437), (23630,460), (7359,392), (40219,217), (7426,472), (248,409), (7376,152), (40220,208), (850,145), (849,177), (5758,185), (7400,432), (37918,401), (22557,441), (16679,512)] (by decide +kernel)
private theorem r40222 : OptReplay.Span certDb 40222 40223 :=
  OptReplay.advanceRup certDb 40222 [(24,429), (34305,477), (1443,437), (7390,424), (7426,472), (7400,432), (36798,512)] (by decide +kernel)
private theorem r40223 : OptReplay.Span certDb 40223 40224 :=
  OptReplay.advanceRup certDb 40223 [(848,217), (853,161), (40166,469), (86,501), (798,249), (849,177), (40155,184), (21787,153), (35474,169), (40222,509), (31661,421), (36408,428), (7442,504), (34462,413), (7380,416), (7376,408), (1753,512)] (by decide +kernel)
private theorem r40224 : OptReplay.Span certDb 40224 40225 :=
  OptReplay.advanceRup certDb 40224 [(40166,469), (143,453), (86,501), (31661,421), (36408,428), (34462,413), (35385,437), (25396,445), (40162,389), (40213,512)] (by decide +kernel)
private theorem r40225 : OptReplay.Span certDb 40225 40226 :=
  OptReplay.advanceRup certDb 40225 [(848,217), (40166,469), (143,453), (40223,209), (40224,508), (1446,413), (34305,477), (35093,389), (1443,437), (7426,472), (248,409), (40220,153), (7376,512)] (by decide +kernel)
private theorem r40226 : OptReplay.Span certDb 40226 40227 :=
  OptReplay.advanceRup certDb 40226 [(8592,169), (39049,512)] (by decide +kernel)
private theorem r40227 : OptReplay.Span certDb 40227 40228 :=
  OptReplay.advanceRup certDb 40227 [(848,217), (1446,413), (34305,477), (1443,437), (7426,472), (117,497), (38517,433), (7538,400), (7400,176), (2821,409), (39029,192), (7376,152), (40226,512)] (by decide +kernel)
private theorem r40228 : OptReplay.Span certDb 40228 40229 :=
  OptReplay.advanceRup certDb 40228 [(854,145), (853,161), (1042,129), (7349,192), (40110,433), (40226,177), (7400,512)] (by decide +kernel)
private theorem r40229 : OptReplay.Span certDb 40229 40230 :=
  OptReplay.advanceRup certDb 40229 [(7400,432), (21818,193), (34685,449), (7408,512)] (by decide +kernel)
private theorem r40230 : OptReplay.Span certDb 40230 40231 :=
  OptReplay.advanceRup certDb 40230 [(853,161), (40166,469), (143,453), (86,501), (7419,464), (40227,509), (31661,421), (36408,428), (36550,476), (34462,413), (7380,416), (35385,437), (39024,461), (40228,153), (7376,408), (23415,505), (7442,248), (40229,176), (21798,201), (14024,472), (36004,425), (246,441), (7559,512)] (by decide +kernel)
private theorem r40231 : OptReplay.Span certDb 40231 40232 :=
  OptReplay.advanceRup certDb 40231 [(40166,469), (86,501), (31661,421), (36408,428), (7442,504), (34462,413), (7380,416), (1736,409), (7376,512)] (by decide +kernel)
private theorem r40232 : OptReplay.Span certDb 40232 40233 :=
  OptReplay.advanceRup certDb 40232 [(40210,489), (143,453), (40221,136), (853,161), (848,217), (40225,393), (40230,208), (798,249), (21791,129), (40155,184), (21787,153), (35474,169), (21807,193), (7408,448), (40231,508), (24,429), (1446,413), (34305,477), (35093,389), (7390,424), (7376,408), (7426,472), (13993,416), (2854,512)] (by decide +kernel)
private theorem r40233 : OptReplay.Span certDb 40233 40234 :=
  OptReplay.advanceRup certDb 40233 [(854,145), (7369,400), (21807,185), (21689,129), (34583,209), (14030,432), (38517,465), (38516,385), (2836,449), (16644,512)] (by decide +kernel)
private theorem r40234 : OptReplay.Span certDb 40234 40235 :=
  OptReplay.advanceRup certDb 40234 [(39029,177), (7408,448), (7400,432), (2836,512)] (by decide +kernel)
private theorem r40235 : OptReplay.Span certDb 40235 40236 :=
  OptReplay.advanceRup certDb 40235 [(854,145), (7369,400), (848,217), (24358,445), (34305,477), (31448,453), (35093,389), (40203,420), (7426,472), (7533,468), (1497,437), (40234,192), (21807,185), (21689,129), (40233,408), (34583,209), (370,385), (2839,449), (2821,465), (16644,512)] (by decide +kernel)
private theorem r40236 : OptReplay.Span certDb 40236 40237 :=
  OptReplay.advanceRup certDb 40236 [(7369,400), (370,385), (2856,417), (2821,465), (7380,420), (16644,388), (39031,512)] (by decide +kernel)
private theorem r40237 : OptReplay.Span certDb 40237 40238 :=
  OptReplay.advanceRup certDb 40237 [(39031,421), (25139,429), (7380,416), (22543,456), (3212,425), (2951,465), (7390,168), (7419,468), (6020,225), (28557,485), (27224,501), (23507,461), (14071,512)] (by decide +kernel)
private theorem r40238 : OptReplay.Span certDb 40238 40239 :=
  OptReplay.advanceRup certDb 40238 [(36308,424), (2975,512)] (by decide +kernel)
private theorem r40239 : OptReplay.Span certDb 40239 40240 :=
  OptReplay.advanceRup certDb 40239 [(854,145), (21807,185), (34583,209), (7419,468), (21689,129), (7369,400), (369,393), (370,385), (848,217), (853,161), (3212,417), (1750,505), (7380,420), (7442,248), (39031,389), (21818,176), (16644,448), (5489,169), (2839,473), (13993,428), (7426,476), (19930,512)] (by decide +kernel)
private theorem r40240 : OptReplay.Span certDb 40240 40241 :=
  OptReplay.advanceRup certDb 40240 [(854,145), (7369,400), (40238,465), (370,385), (848,217), (853,161), (5763,201), (21807,185), (21689,129), (34583,209), (40239,425), (23348,416), (2856,473), (3150,449), (7426,476), (16644,388), (40237,512)] (by decide +kernel)
private theorem r40241 : OptReplay.Span certDb 40241 40242 :=
  OptReplay.advanceRup certDb 40241 [(854,145), (7369,400), (848,217), (853,161), (346,433), (40240,193), (39029,177), (7408,448), (7400,436), (3150,417), (2839,473), (7380,420), (7426,476), (39031,389), (24320,512)] (by decide +kernel)
private theorem r40242 : OptReplay.Span certDb 40242 40243 :=
  OptReplay.advanceRup certDb 40242 [(853,161), (848,217), (7383,184), (35474,169), (7408,448), (1868,501), (24511,429), (7390,424), (3149,393), (3073,457), (3148,417), (7539,472), (7380,420), (40234,436), (39031,389), (24320,512)] (by decide +kernel)
private theorem r40243 : OptReplay.Span certDb 40243 40244 :=
  OptReplay.advanceRup certDb 40243 [(848,217), (853,161), (7408,448), (7383,184), (21787,153), (7376,412), (40242,477), (7426,472), (40234,436), (1699,505), (2841,393), (24979,457), (2328,397), (288,461), (7442,248), (16675,200), (5551,512)] (by decide +kernel)
private theorem r40244 : OptReplay.Span certDb 40244 40245 :=
  OptReplay.advanceRup certDb 40244 [(853,161), (244,417), (1699,505), (2841,393), (24979,457), (7380,420), (40179,388), (39031,512)] (by decide +kernel)
private theorem r40245 : OptReplay.Span certDb 40245 40246 :=
  OptReplay.advanceRup certDb 40245 [(854,145), (21807,185), (34583,209), (21689,129), (5763,201), (848,217), (853,161), (277,465), (7419,468), (40244,473), (7426,476), (19930,429), (27224,501), (24597,445), (26429,461), (14030,432), (123,497), (7570,504), (34728,392), (1735,425), (3152,417), (7390,168), (7380,420), (6020,225), (39031,389), (24320,437), (14060,176), (40226,153), (5489,249), (7350,512)] (by decide +kernel)
private theorem r40246 : OptReplay.Span certDb 40246 40247 :=
  OptReplay.advanceRup certDb 40246 [(1724,465), (36030,444), (7419,468), (24597,512)] (by decide +kernel)
private theorem r40247 : OptReplay.Span certDb 40247 40248 :=
  OptReplay.advanceRup certDb 40247 [(27380,385), (40246,505), (7528,480), (2681,417), (34935,433), (7380,420), (14030,444), (25132,512)] (by decide +kernel)
private theorem r40248 : OptReplay.Span certDb 40248 40249 :=
  OptReplay.advanceRup certDb 40248 [(5763,201), (796,225), (21818,176), (40226,153), (7376,412), (2255,485), (35907,461), (14071,512)] (by decide +kernel)
private theorem r40249 : OptReplay.Span certDb 40249 40250 :=
  OptReplay.advanceRup certDb 40249 [(28557,469), (2253,445), (7419,464), (14030,432), (31369,512)] (by decide +kernel)
private theorem r40250 : OptReplay.Span certDb 40250 40251 :=
  OptReplay.advanceRup certDb 40250 [(854,145), (21807,185), (34583,209), (5763,201), (843,233), (853,161), (40247,393), (40248,249), (7442,504), (7393,168), (6020,225), (40249,485), (14071,460), (17093,436), (23455,388), (23832,501), (23575,445), (23507,469), (14030,432), (7419,464), (31369,512)] (by decide +kernel)
private theorem r40251 : OptReplay.Span certDb 40251 40252 :=
  OptReplay.advanceRup certDb 40251 [(7369,400), (62,465), (35702,385), (7419,468), (16644,388), (39031,421), (32761,445), (7555,512)] (by decide +kernel)
private theorem r40252 : OptReplay.Span certDb 40252 40253 :=
  OptReplay.advanceRup certDb 40252 [(7555,420), (40233,388), (39031,512)] (by decide +kernel)
private theorem r40253 : OptReplay.Span certDb 40253 40254 :=
  OptReplay.advanceRup certDb 40253 [(40210,489), (40232,405), (40235,509), (854,145), (7369,400), (848,217), (40241,409), (40243,192), (5763,201), (21807,185), (21689,129), (34583,209), (40245,449), (40250,477), (7426,472), (40251,505), (7442,248), (796,225), (21818,176), (40226,153), (7376,412), (40252,444), (1882,501), (23575,461), (2263,485), (14071,512)] (by decide +kernel)
private theorem r40254 : OptReplay.Span certDb 40254 40255 :=
  OptReplay.advanceRup certDb 40254 [(854,145), (21807,185), (34583,209), (14030,432), (38517,465), (23237,457), (40117,417), (37918,393), (7419,468), (7566,480), (40179,504), (1690,512)] (by decide +kernel)
private theorem r40255 : OptReplay.Span certDb 40255 40256 :=
  OptReplay.advanceRup certDb 40255 [(139,461), (31450,397), (142,445), (848,217), (853,161), (7426,472), (24329,437), (7543,412), (2317,389), (40254,193), (39029,177), (7383,184), (7400,432), (21787,153), (23237,457), (37918,393), (7566,480), (16675,200), (1690,505), (5551,249), (7442,512)] (by decide +kernel)
private theorem r40256 : OptReplay.Span certDb 40256 40257 :=
  OptReplay.advanceRup certDb 40256 [(38501,389), (25671,512)] (by decide +kernel)
private theorem r40257 : OptReplay.Span certDb 40257 40258 :=
  OptReplay.advanceRup certDb 40257 [(848,217), (40256,477), (7426,472), (853,161), (40255,448), (244,417), (40244,469), (7380,420), (40172,512)] (by decide +kernel)
private theorem r40258 : OptReplay.Span certDb 40258 40259 :=
  OptReplay.advanceRup certDb 40258 [(40232,405), (40210,489), (853,161), (854,145), (848,217), (7369,400), (40235,509), (40253,452), (31450,397), (139,461), (40256,477), (7426,472), (24329,437), (40257,408), (31211,505), (2839,449), (2856,417), (346,433), (7442,248), (7380,420), (7400,176), (796,225), (182,485), (21798,201), (14071,512)] (by decide +kernel)
private theorem r40259 : OptReplay.Span certDb 40259 40260 :=
  OptReplay.advanceRup certDb 40259 [(35383,509), (21712,453), (7408,192), (31211,505), (7442,248), (798,209), (5485,145), (5484,161), (23607,129), (40236,512)] (by decide +kernel)
private theorem r40260 : OptReplay.Span certDb 40260 40261 :=
  OptReplay.advanceRup certDb 40260 [(35383,509), (21712,453), (7408,192), (26043,468), (7426,216), (846,209), (5744,177), (5745,145), (21815,129), (7400,436), (16644,388), (2921,512)] (by decide +kernel)
private theorem r40261 : OptReplay.Span certDb 40261 40262 :=
  OptReplay.advanceRup certDb 40261 [(35383,509), (21712,453), (7408,192), (40259,473), (40260,476), (40189,469), (23643,436), (27629,388), (7419,208), (3037,461), (2267,485), (850,145), (798,249), (849,177), (5712,233), (5754,185), (7393,168), (7371,152), (968,201), (6008,225), (14071,512)] (by decide +kernel)
private theorem r40262 : OptReplay.Span certDb 40262 40263 :=
  OptReplay.advanceRup certDb 40262 [(370,385), (369,393), (346,433), (40238,465), (7359,396), (35383,509), (40261,448), (2839,473), (1737,505), (7442,248), (798,209), (797,217), (7419,468), (7426,476), (40189,512)] (by decide +kernel)
private theorem r40263 : OptReplay.Span certDb 40263 40264 :=
  OptReplay.advanceRup certDb 40263 [(35383,509), (850,209), (842,233), (40189,469), (23643,436), (24508,429), (7419,464), (2319,445), (23598,505), (2956,441), (7442,248), (5492,169), (5488,185), (16702,512)] (by decide +kernel)
private theorem r40264 : OptReplay.Span certDb 40264 40265 :=
  OptReplay.advanceRup certDb 40264 [(35383,509), (852,177), (7538,496), (40263,477), (7426,216), (847,161), (797,249), (7442,504), (23528,441), (34728,433), (35381,425), (19393,512)] (by decide +kernel)
private theorem r40265 : OptReplay.Span certDb 40265 40266 :=
  OptReplay.advanceRup certDb 40265 [(850,209), (35383,509), (21712,453), (40264,392), (2962,465), (3151,417), (7419,468), (40189,477), (7426,216), (847,161), (5745,193), (5748,185), (7380,420), (14047,444), (2262,485), (19952,512)] (by decide +kernel)
private theorem r40266 : OptReplay.Span certDb 40266 40267 :=
  OptReplay.advanceRup certDb 40266 [(39031,389), (24339,412), (25396,429), (24112,461), (323,437), (14060,512)] (by decide +kernel)
private theorem r40267 : OptReplay.Span certDb 40267 40268 :=
  OptReplay.advanceRup certDb 40267 [(40266,445), (14047,452), (139,461), (24329,437), (14060,512)] (by decide +kernel)
private theorem r40268 : OptReplay.Span certDb 40268 40269 :=
  OptReplay.advanceRup certDb 40268 [(850,209), (2962,465), (7419,468), (3151,417), (852,177), (7426,216), (847,161), (797,249), (5745,193), (5748,185), (5743,201), (7380,420), (40267,424), (1751,505), (7442,508), (33818,433), (1497,437), (7400,512)] (by decide +kernel)
private theorem r40269 : OptReplay.Span certDb 40269 40270 :=
  OptReplay.advanceRup certDb 40269 [(850,209), (2962,465), (7419,468), (27224,501), (26429,461), (34305,509), (3151,417), (852,177), (5485,249), (5762,201), (5770,161), (7442,504), (7380,420), (23871,425), (39031,389), (24320,437), (14060,512)] (by decide +kernel)
private theorem r40270 : OptReplay.Span certDb 40270 40271 :=
  OptReplay.advanceRup certDb 40270 [(850,209), (40265,397), (7359,392), (2962,465), (3151,417), (7419,468), (40268,476), (34305,509), (36330,453), (19930,429), (24597,445), (40269,193), (14047,184), (5488,249), (5771,169), (7442,504), (7390,424), (23871,512)] (by decide +kernel)
private theorem r40271 : OptReplay.Span certDb 40271 40272 :=
  OptReplay.advanceRup certDb 40271 [(852,177), (40270,472), (248,393), (7359,396), (7538,496), (40263,477), (38515,433), (7400,436), (2328,413), (39861,512)] (by decide +kernel)
private theorem r40272 : OptReplay.Span certDb 40272 40273 :=
  OptReplay.advanceRup certDb 40272 [(7359,396), (7538,496), (35383,509), (21712,453), (22748,505), (7442,248), (7408,192), (5485,512)] (by decide +kernel)
private theorem r40273 : OptReplay.Span certDb 40273 40274 :=
  OptReplay.advanceRup certDb 40273 [(40262,401), (7369,144), (852,177), (40271,449), (40272,392), (371,385), (7527,464), (38863,505), (2971,433), (2976,425), (7400,436), (7559,440), (35385,429), (3181,417), (7390,168), (5774,161), (5492,249), (7380,420), (7442,508), (40172,468), (1497,512)] (by decide +kernel)
private theorem r40274 : OptReplay.Span certDb 40274 40275 :=
  OptReplay.advanceRup certDb 40274 [(22557,473), (19196,457), (7539,512)] (by decide +kernel)
private theorem r40275 : OptReplay.Span certDb 40275 40276 :=
  OptReplay.advanceRup certDb 40275 [(27529,413), (35383,509), (21712,453), (87,501), (23506,485), (7555,476), (36866,388), (38332,429), (7548,436), (40189,469), (3037,461), (38379,402), (38380,443), (1245,58), (31660,123), (32032,82), (38381,75), (1248,458), (37535,427), (19967,467), (1242,42), (22347,11), (23970,512)] (by decide +kernel)
private theorem r40276 : OptReplay.Span certDb 40276 40277 :=
  OptReplay.advanceRup certDb 40276 [(851,161), (5750,217), (7380,416), (7426,472), (244,512)] (by decide +kernel)
private theorem r40277 : OptReplay.Span certDb 40277 40278 :=
  OptReplay.advanceRup certDb 40277 [(2836,473), (123,497), (7570,512)] (by decide +kernel)
private theorem r40278 : OptReplay.Span certDb 40278 40279 :=
  OptReplay.advanceRup certDb 40278 [(34728,505), (19457,441), (7559,424), (22420,481), (21858,385), (7528,512)] (by decide +kernel)
private theorem r40279 : OptReplay.Span certDb 40279 40280 :=
  OptReplay.advanceRup certDb 40279 [(32031,491), (1245,442), (36853,90), (27817,123), (39999,99), (34787,512)] (by decide +kernel)
private theorem r40280 : OptReplay.Span certDb 40280 40281 :=
  OptReplay.advanceRup certDb 40280 [(23437,91), (33452,26), (37706,11), (17742,512)] (by decide +kernel)
private theorem r40281 : OptReplay.Span certDb 40281 40282 :=
  OptReplay.advanceRup certDb 40281 [(27317,451), (21385,458), (37976,506), (21381,402), (28597,418), (37166,499), (40279,58), (34528,99), (1257,482), (34519,91), (1567,475), (1254,512)] (by decide +kernel)
private theorem r40282 : OptReplay.Span certDb 40282 40283 :=
  OptReplay.advanceRup certDb 40282 [(35985,377), (25752,265), (7443,382), (7360,270), (27315,321), (38472,287), (7409,326), (7475,318), (20197,512)] (by decide +kernel)
private theorem r40283 : OptReplay.Span certDb 40283 40284 :=
  OptReplay.advanceRup certDb 40283 [(24264,307), (29403,512)] (by decide +kernel)
private theorem r40284 : OptReplay.Span certDb 40284 40285 :=
  OptReplay.advanceRup certDb 40284 [(1245,444), (28486,483), (34957,419), (1257,484), (37821,476), (1891,512)] (by decide +kernel)
private theorem r40285 : OptReplay.Span certDb 40285 40286 :=
  OptReplay.advanceRup certDb 40285 [(40284,451), (22389,507), (21381,402), (23230,419), (100,499), (37821,476), (22567,512)] (by decide +kernel)
private theorem r40286 : OptReplay.Span certDb 40286 40287 :=
  OptReplay.advanceRup certDb 40286 [(100,499), (37733,475), (37556,512)] (by decide +kernel)
private theorem r40287 : OptReplay.Span certDb 40287 40288 :=
  OptReplay.advanceRup certDb 40287 [(40284,451), (1245,444), (40285,466), (32123,395), (40286,403), (1233,404), (32671,410), (21524,512)] (by decide +kernel)
private theorem r40288 : OptReplay.Span certDb 40288 40289 :=
  OptReplay.advanceRup certDb 40288 [(21381,402), (28559,474), (35165,476), (34808,512)] (by decide +kernel)
private theorem r40289 : OptReplay.Span certDb 40289 40290 :=
  OptReplay.advanceRup certDb 40289 [(569,323), (7502,448), (572,291), (7482,314), (31800,505), (2961,417), (28467,473), (20183,512)] (by decide +kernel)
private theorem r40290 : OptReplay.Span certDb 40290 40291 :=
  OptReplay.advanceRup certDb 40290 [(33742,239), (5949,151), (5948,167), (39871,220), (40096,247), (1240,164), (36449,253), (5831,229), (32964,212), (8895,180), (6054,512)] (by decide +kernel)
private theorem r40291 : OptReplay.Span certDb 40291 40292 :=
  OptReplay.advanceRup certDb 40291 [(40290,231), (1258,228), (34036,165), (1240,166), (19063,247), (19290,512)] (by decide +kernel)
private theorem r40292 : OptReplay.Span certDb 40292 40293 :=
  OptReplay.advanceRup certDb 40292 [(40102,79), (35810,39), (19068,127), (26753,46), (37872,7), (7273,30), (39588,63), (1079,111), (7321,70), (6998,95), (7207,15), (1087,87), (1089,55), (40291,237), (1261,238), (33742,231), (36486,246), (5816,167), (39548,512)] (by decide +kernel)
private theorem r40293 : OptReplay.Span certDb 40293 40294 :=
  OptReplay.advanceRup certDb 40293 [(22389,507), (244,473), (3151,393), (1736,505), (7460,264), (14098,280), (7524,376), (626,345), (39763,512)] (by decide +kernel)
private theorem r40294 : OptReplay.Span certDb 40294 40295 :=
  OptReplay.advanceRup certDb 40294 [(622,345), (34481,361), (3726,281), (7520,488), (7476,408), (7462,264), (39015,305), (5054,337), (33562,512)] (by decide +kernel)
private theorem r40295 : OptReplay.Span certDb 40295 40296 :=
  OptReplay.advanceRup certDb 40295 [(22389,507), (7524,504), (693,257), (1715,465), (1659,489), (60,481), (7510,336), (7520,360), (5054,265), (31844,497), (26478,305), (7550,432), (26734,512)] (by decide +kernel)
private theorem r40296 : OptReplay.Span certDb 40296 40297 :=
  OptReplay.advanceRup certDb 40296 [(22418,432), (542,273), (26478,305), (32385,401), (21406,440), (3138,425), (23869,465), (21391,512)] (by decide +kernel)
private theorem r40297 : OptReplay.Span certDb 40297 40298 :=
  OptReplay.advanceRup certDb 40297 [(693,257), (34512,467), (22389,507), (40294,377), (7524,504), (40295,409), (32622,392), (40296,361), (7520,488), (7490,296), (1651,465), (5053,337), (7510,512)] (by decide +kernel)
private theorem r40298 : OptReplay.Span certDb 40298 40299 :=
  OptReplay.advanceRup certDb 40298 [(622,345), (693,257), (692,273), (24272,265), (17288,369), (26706,377), (39862,280), (31711,336), (5050,512)] (by decide +kernel)
private theorem r40299 : OptReplay.Span certDb 40299 40300 :=
  OptReplay.advanceRup certDb 40299 [(693,257), (5054,265), (5053,297), (7460,392), (17607,305), (38893,433), (21379,512)] (by decide +kernel)
private theorem r40300 : OptReplay.Span certDb 40300 40301 :=
  OptReplay.advanceRup certDb 40300 [(34512,467), (22389,507), (7478,288), (693,257), (40298,313), (40294,377), (40297,449), (7524,504), (40299,337), (7510,464), (21387,400), (31766,392), (1724,512)] (by decide +kernel)
private theorem r40301 : OptReplay.Span certDb 40301 40302 :=
  OptReplay.advanceRup certDb 40301 [(693,257), (40299,337), (7510,464), (21387,400), (31766,392), (1724,512)] (by decide +kernel)
private theorem r40302 : OptReplay.Span certDb 40302 40303 :=
  OptReplay.advanceRup certDb 40302 [(693,257), (40301,448), (1714,465), (1658,489), (1734,425), (7520,360), (21391,304), (26478,512)] (by decide +kernel)
private theorem r40303 : OptReplay.Span certDb 40303 40304 :=
  OptReplay.advanceRup certDb 40303 [(1714,465), (1658,489), (1734,425), (7510,336), (7520,360), (32337,345), (36702,369), (31130,264), (36684,512)] (by decide +kernel)
private theorem r40304 : OptReplay.Span certDb 40304 40305 :=
  OptReplay.advanceRup certDb 40304 [(478,307), (7510,336), (658,257), (23531,353), (7449,280), (5052,305), (21379,432), (32612,424), (345,512)] (by decide +kernel)
private theorem r40305 : OptReplay.Span certDb 40305 40306 :=
  OptReplay.advanceRup certDb 40305 [(24480,379), (29172,267), (478,307), (22389,507), (40283,363), (569,323), (7524,504), (40302,289), (40303,449), (40304,464), (24844,433), (1721,393), (62,473), (21379,304), (14098,280), (31766,336), (5052,512)] (by decide +kernel)
private theorem r40306 : OptReplay.Span certDb 40306 40307 :=
  OptReplay.advanceRup certDb 40306 [(27420,304), (5052,281), (39015,409), (7476,512)] (by decide +kernel)
private theorem r40307 : OptReplay.Span certDb 40307 40308 :=
  OptReplay.advanceRup certDb 40307 [(2436,425), (1666,505), (14118,512)] (by decide +kernel)
private theorem r40308 : OptReplay.Span certDb 40308 40309 :=
  OptReplay.advanceRup certDb 40308 [(1714,505), (2450,425), (14118,512)] (by decide +kernel)
private theorem r40309 : OptReplay.Span certDb 40309 40310 :=
  OptReplay.advanceRup certDb 40309 [(34481,361), (7520,488), (34512,467), (40308,449), (38960,408), (21387,400), (40307,512)] (by decide +kernel)
private theorem r40310 : OptReplay.Span certDb 40310 40311 :=
  OptReplay.advanceRup certDb 40310 [(24480,379), (29172,267), (34512,467), (40283,363), (573,283), (569,323), (40305,376), (31172,257), (34481,361), (7520,488), (40306,337), (40309,465), (7510,512)] (by decide +kernel)
private theorem r40311 : OptReplay.Span certDb 40311 40312 :=
  OptReplay.advanceRup certDb 40311 [(40298,289), (34562,257), (444,281), (20173,369), (3673,353), (7476,408), (7479,304), (22888,337), (7510,464), (31763,393), (14098,472), (2856,401), (244,449), (21387,512)] (by decide +kernel)
private theorem r40312 : OptReplay.Span certDb 40312 40313 :=
  OptReplay.advanceRup certDb 40312 [(24480,379), (29172,267), (34512,467), (478,307), (22389,507), (40283,363), (573,283), (572,291), (569,323), (40300,416), (40310,312), (34562,257), (40298,289), (40311,377), (7524,504), (26477,305), (40303,449), (21379,432), (345,425), (24844,465), (21391,512)] (by decide +kernel)
private theorem r40313 : OptReplay.Span certDb 40313 40314 :=
  OptReplay.advanceRup certDb 40313 [(538,361), (28524,305), (28505,265), (7520,488), (21379,432), (7460,392), (35658,512)] (by decide +kernel)
private theorem r40314 : OptReplay.Span certDb 40314 40315 :=
  OptReplay.advanceRup certDb 40314 [(2401,481), (2065,497), (7550,512)] (by decide +kernel)
private theorem r40315 : OptReplay.Span certDb 40315 40316 :=
  OptReplay.advanceRup certDb 40315 [(32084,329), (163,457), (168,425), (7558,432), (21391,304), (35094,409), (5052,281), (7476,512)] (by decide +kernel)
private theorem r40316 : OptReplay.Span certDb 40316 40317 :=
  OptReplay.advanceRup certDb 40316 [(5052,281), (659,297), (23737,313), (7476,408), (7490,376), (39015,512)] (by decide +kernel)
private theorem r40317 : OptReplay.Span certDb 40317 40318 :=
  OptReplay.advanceRup certDb 40317 [(34512,467), (7510,336), (32084,329), (22389,507), (40283,363), (573,283), (24480,379), (7520,488), (40315,393), (7460,264), (40316,305), (32612,424), (27420,377), (59,505), (7524,512)] (by decide +kernel)
private theorem r40318 : OptReplay.Span certDb 40318 40319 :=
  OptReplay.advanceRup certDb 40318 [(7553,418), (37931,512)] (by decide +kernel)
private theorem r40319 : OptReplay.Span certDb 40319 40320 :=
  OptReplay.advanceRup certDb 40319 [(653,339), (4866,331), (7328,82), (7324,74), (1178,512)] (by decide +kernel)
private theorem r40320 : OptReplay.Span certDb 40320 40321 :=
  OptReplay.advanceRup certDb 40320 [(1183,3), (1072,123), (7270,26), (1181,51), (34860,35), (37859,114), (1101,512)] (by decide +kernel)
private theorem r40321 : OptReplay.Span certDb 40321 40322 :=
  OptReplay.advanceRup certDb 40321 [(1246,188), (782,253), (5869,165), (5870,157), (5861,213), (5868,181), (1240,166), (8904,222), (37374,238), (8886,150), (5806,512)] (by decide +kernel)
private theorem r40322 : OptReplay.Span certDb 40322 40323 :=
  OptReplay.advanceRup certDb 40322 [(1252,214), (1261,238), (8904,222), (35056,196), (5796,151), (6165,157), (8886,512)] (by decide +kernel)
private theorem r40323 : OptReplay.Span certDb 40323 40324 :=
  OptReplay.advanceRup certDb 40323 [(40322,252), (792,157), (5466,197), (1237,158), (8886,150), (33253,512)] (by decide +kernel)
private theorem r40324 : OptReplay.Span certDb 40324 40325 :=
  OptReplay.advanceRup certDb 40324 [(5468,253), (6163,197), (35056,512)] (by decide +kernel)
private theorem r40325 : OptReplay.Span certDb 40325 40326 :=
  OptReplay.advanceRup certDb 40325 [(39382,183), (39757,135), (1261,238), (1252,214), (40324,181), (40323,167), (7388,230), (35735,199), (7389,222), (34054,512)] (by decide +kernel)
private theorem r40326 : OptReplay.Span certDb 40326 40327 :=
  OptReplay.advanceRup certDb 40326 [(1087,87), (29161,15), (40102,79), (26753,46), (37872,7), (25084,63), (1246,188), (35810,39), (6510,71), (33494,31), (19068,127), (1079,111), (1089,55), (1249,204), (40106,247), (40321,237), (1261,238), (40325,212), (957,197), (33513,150), (35811,166), (8901,230), (5792,512)] (by decide +kernel)
private theorem r40327 : OptReplay.Span certDb 40327 40328 :=
  OptReplay.advanceRup certDb 40327 [(7390,172), (7391,174), (869,237), (862,239), (1261,512)] (by decide +kernel)
private theorem r40328 : OptReplay.Span certDb 40328 40329 :=
  OptReplay.advanceRup certDb 40328 [(1246,188), (40321,246), (34610,244), (33476,512)] (by decide +kernel)
private theorem r40329 : OptReplay.Span certDb 40329 40330 :=
  OptReplay.advanceRup certDb 40329 [(39382,183), (5733,241), (6014,161), (14038,512)] (by decide +kernel)
private theorem r40330 : OptReplay.Span certDb 40330 40331 :=
  OptReplay.advanceRup certDb 40330 [(457,295), (23567,271), (7457,512)] (by decide +kernel)
private theorem r40331 : OptReplay.Span certDb 40331 40332 :=
  OptReplay.advanceRup certDb 40331 [(445,297), (34914,353), (18297,265), (7391,168), (7431,224), (7360,136), (6020,512)] (by decide +kernel)
private theorem r40332 : OptReplay.Span certDb 40332 40333 :=
  OptReplay.advanceRup certDb 40332 [(7511,368), (7427,216), (24300,353), (23604,248), (7431,224), (5511,512)] (by decide +kernel)
private theorem r40333 : OptReplay.Span certDb 40333 40334 :=
  OptReplay.advanceRup certDb 40333 [(39382,183), (7511,368), (27376,353), (34719,329), (502,265), (31091,305), (7431,224), (7360,136), (7462,280), (7401,176), (910,129), (753,257), (38923,313), (39856,217), (6015,185), (7427,350), (7405,318), (590,512)] (by decide +kernel)
private theorem r40334 : OptReplay.Span certDb 40334 40335 :=
  OptReplay.advanceRup certDb 40334 [(34920,383), (34919,343), (31929,367), (7497,512)] (by decide +kernel)
private theorem r40335 : OptReplay.Span certDb 40335 40336 :=
  OptReplay.advanceRup certDb 40335 [(1089,55), (1087,87), (40102,79), (26753,46), (1252,212), (39463,30), (35810,39), (37872,7), (35462,95), (39588,63), (33494,70), (39253,103), (19068,127), (34197,512)] (by decide +kernel)
private theorem r40336 : OptReplay.Span certDb 40336 40337 :=
  OptReplay.advanceRup certDb 40336 [(39757,135), (858,175), (33742,231), (859,143), (7356,166), (5571,247), (5816,191), (5799,223), (5347,159), (35742,150), (5342,215), (40335,119), (35876,111), (1170,87), (34277,31), (39463,78), (35889,102), (1128,512)] (by decide +kernel)
private theorem r40337 : OptReplay.Span certDb 40337 40338 :=
  OptReplay.advanceRup certDb 40337 [(36869,412), (181,512)] (by decide +kernel)
private theorem r40338 : OptReplay.Span certDb 40338 40339 :=
  OptReplay.advanceRup certDb 40338 [(40166,493), (38348,445), (94,501), (261,453), (38366,512)] (by decide +kernel)
private theorem r40339 : OptReplay.Span certDb 40339 40340 :=
  OptReplay.advanceRup certDb 40339 [(984,177), (17539,137), (6179,185), (7348,128), (36579,512)] (by decide +kernel)
private theorem r40340 : OptReplay.Span certDb 40340 40341 :=
  OptReplay.advanceRup certDb 40340 [(39282,129), (5921,137), (7348,512)] (by decide +kernel)
private theorem r40341 : OptReplay.Span certDb 40341 40342 :=
  OptReplay.advanceRup certDb 40341 [(993,133), (5471,253), (7355,512)] (by decide +kernel)
private theorem r40342 : OptReplay.Span certDb 40342 40343 :=
  OptReplay.advanceRup certDb 40342 [(40341,197), (7413,236), (828,245), (5881,165), (7386,180), (5879,512)] (by decide +kernel)
private theorem r40343 : OptReplay.Span certDb 40343 40344 :=
  OptReplay.advanceRup certDb 40343 [(40342,149), (873,189), (875,141), (7374,180), (7366,220), (962,213), (37041,512)] (by decide +kernel)
private theorem r40344 : OptReplay.Span certDb 40344 40345 :=
  OptReplay.advanceRup certDb 40344 [(260,429), (38172,509), (32034,445), (7563,512)] (by decide +kernel)
private theorem r40345 : OptReplay.Span certDb 40345 40346 :=
  OptReplay.advanceRup certDb 40345 [(17098,437), (40109,512)] (by decide +kernel)
private theorem r40346 : OptReplay.Span certDb 40346 40347 :=
  OptReplay.advanceRup certDb 40346 [(6135,201), (969,193), (6010,225), (7410,512)] (by decide +kernel)
private theorem r40347 : OptReplay.Span certDb 40347 40348 :=
  OptReplay.advanceRup certDb 40347 [(967,177), (968,169), (970,129), (969,145), (17539,137), (7371,184), (7348,160), (994,512)] (by decide +kernel)
private theorem r40348 : OptReplay.Span certDb 40348 40349 :=
  OptReplay.advanceRup certDb 40348 [(40154,405), (20273,444), (22497,512)] (by decide +kernel)
private theorem r40349 : OptReplay.Span certDb 40349 40350 :=
  OptReplay.advanceRup certDb 40349 [(23508,429), (27529,397), (7532,388), (39030,436), (2920,512)] (by decide +kernel)
private theorem r40350 : OptReplay.Span certDb 40350 40351 :=
  OptReplay.advanceRup certDb 40350 [(40349,420), (93,501), (2327,397), (2773,477), (7438,240), (33402,512)] (by decide +kernel)
private theorem r40351 : OptReplay.Span certDb 40351 40352 :=
  OptReplay.advanceRup certDb 40351 [(1249,206), (37031,63), (36486,191), (1246,512)] (by decide +kernel)
private theorem r40352 : OptReplay.Span certDb 40352 40353 :=
  OptReplay.advanceRup certDb 40352 [(40102,23), (1234,150), (36829,206), (5809,512)] (by decide +kernel)
private theorem r40353 : OptReplay.Span certDb 40353 40354 :=
  OptReplay.advanceRup certDb 40353 [(40352,79), (1249,206), (40351,30), (33742,231), (36486,191), (1258,102), (1246,62), (29161,15), (1135,7), (25084,512)] (by decide +kernel)
private theorem r40354 : OptReplay.Span certDb 40354 40355 :=
  OptReplay.advanceRup certDb 40354 [(40342,149), (40343,237), (7413,196), (36905,189), (7374,180), (36931,213), (35215,165), (6066,221), (7366,140), (1027,133), (7355,252), (5407,245), (37099,247), (36935,87), (1264,118), (1252,214), (40353,239), (1261,110), (1079,23), (1234,150), (36923,207), (37059,79), (1249,512)] (by decide +kernel)
private theorem r40355 : OptReplay.Span certDb 40355 40356 :=
  OptReplay.advanceRup certDb 40355 [(1252,214), (1079,23), (1080,15), (1045,127), (1234,150), (34198,230), (34156,159), (5945,167), (35939,94), (1237,30), (1240,38), (33554,512)] (by decide +kernel)
private theorem r40356 : OptReplay.Span certDb 40356 40357 :=
  OptReplay.advanceRup certDb 40356 [(951,199), (6104,207), (5946,231), (7414,512)] (by decide +kernel)
private theorem r40357 : OptReplay.Span certDb 40357 40358 :=
  OptReplay.advanceRup certDb 40357 [(1114,63), (38034,54), (33377,512)] (by decide +kernel)
private theorem r40358 : OptReplay.Span certDb 40358 40359 :=
  OptReplay.advanceRup certDb 40358 [(33498,95), (32985,512)] (by decide +kernel)
private theorem r40359 : OptReplay.Span certDb 40359 40360 :=
  OptReplay.advanceRup certDb 40359 [(20164,95), (25625,512)] (by decide +kernel)
private theorem r40360 : OptReplay.Span certDb 40360 40361 :=
  OptReplay.advanceRup certDb 40360 [(23604,248), (5511,512)] (by decide +kernel)
private theorem r40361 : OptReplay.Span certDb 40361 40362 :=
  OptReplay.advanceRup certDb 40361 [(21,469), (28465,512)] (by decide +kernel)
private theorem r40362 : OptReplay.Span certDb 40362 40363 :=
  OptReplay.advanceRup certDb 40362 [(36645,440), (1631,512)] (by decide +kernel)
private theorem r40363 : OptReplay.Span certDb 40363 40364 :=
  OptReplay.advanceRup certDb 40363 [(34897,425), (34717,512)] (by decide +kernel)
private theorem r40364 : OptReplay.Span certDb 40364 40365 :=
  OptReplay.advanceRup certDb 40364 [(34305,509), (40349,469), (2255,485), (1888,501), (35907,461), (224,445), (7554,436), (38440,512)] (by decide +kernel)
private theorem r40365 : OptReplay.Span certDb 40365 40366 :=
  OptReplay.advanceRup certDb 40365 [(941,201), (7410,224), (804,209), (39808,177), (803,129), (7349,144), (7392,168), (8541,512)] (by decide +kernel)
private theorem r40366 : OptReplay.Span certDb 40366 40367 :=
  OptReplay.advanceRup certDb 40366 [(31200,505), (36556,409), (7528,512)] (by decide +kernel)
private theorem r40367 : OptReplay.Span certDb 40367 40368 :=
  OptReplay.advanceRup certDb 40367 [(994,185), (5540,249), (6140,169), (7393,512)] (by decide +kernel)
private theorem r40368 : OptReplay.Span certDb 40368 40369 :=
  OptReplay.advanceRup certDb 40368 [(909,225), (39429,176), (1020,512)] (by decide +kernel)
private theorem r40369 : OptReplay.Span certDb 40369 40370 :=
  OptReplay.advanceRup certDb 40369 [(1685,449), (27843,489), (14071,512)] (by decide +kernel)
private theorem r40370 : OptReplay.Span certDb 40370 40371 :=
  OptReplay.advanceRup certDb 40370 [(2836,433), (2632,409), (14030,512)] (by decide +kernel)
private theorem r40371 : OptReplay.Span certDb 40371 40372 :=
  OptReplay.advanceRup certDb 40371 [(34305,509), (2255,485), (1868,501), (35907,461), (224,445), (28560,469), (38440,512)] (by decide +kernel)
private theorem r40372 : OptReplay.Span certDb 40372 40373 :=
  OptReplay.advanceRup certDb 40372 [(40334,302), (32175,512)] (by decide +kernel)
private theorem r40373 : OptReplay.Span certDb 40373 40374 :=
  OptReplay.advanceRup certDb 40373 [(39382,183), (39757,135), (1249,204), (35491,239), (1261,110), (35467,23), (38355,127), (1234,150), (951,215), (988,191), (7398,174), (5390,255), (6193,167), (7358,230), (1240,38), (5592,247), (37699,103), (40358,30), (8895,54), (1201,63), (1088,119), (1212,47), (6974,95), (34737,15), (1246,188), (33375,512)] (by decide +kernel)
private theorem r40374 : OptReplay.Span certDb 40374 40375 :=
  OptReplay.advanceRup certDb 40374 [(6974,95), (34737,15), (8882,512)] (by decide +kernel)
private theorem r40375 : OptReplay.Span certDb 40375 40376 :=
  OptReplay.advanceRup certDb 40375 [(23643,436), (27267,405), (40275,444), (2319,512)] (by decide +kernel)
private theorem r40376 : OptReplay.Span certDb 40376 40377 :=
  OptReplay.advanceRup certDb 40376 [(869,237), (979,181), (959,213), (1008,189), (6168,197), (17266,221), (5695,245), (6175,157), (7365,148), (37306,512)] (by decide +kernel)
private theorem r40377 : OptReplay.Span certDb 40377 40378 :=
  OptReplay.advanceRup certDb 40377 [(5981,229), (40376,512)] (by decide +kernel)
private theorem r40378 : OptReplay.Span certDb 40378 40379 :=
  OptReplay.advanceRup certDb 40378 [(38374,389), (37763,429), (180,461), (2267,493), (27374,501), (19786,477), (40108,509), (7572,512)] (by decide +kernel)
private theorem r40379 : OptReplay.Span certDb 40379 40380 :=
  OptReplay.advanceRup certDb 40379 [(39213,500), (19,512)] (by decide +kernel)
private theorem r40380 : OptReplay.Span certDb 40380 40381 :=
  OptReplay.advanceRup certDb 40380 [(38374,389), (1907,429), (27374,512)] (by decide +kernel)
private theorem r40381 : OptReplay.Span certDb 40381 40382 :=
  OptReplay.advanceRup certDb 40381 [(123,497), (346,409), (280,465), (27702,489), (312,449), (40274,392), (19406,512)] (by decide +kernel)
private theorem r40382 : OptReplay.Span certDb 40382 40383 :=
  OptReplay.advanceRup certDb 40382 [(36878,233), (851,241), (37388,512)] (by decide +kernel)
private theorem r40383 : OptReplay.Span certDb 40383 40384 :=
  OptReplay.advanceRup certDb 40383 [(851,241), (37388,512)] (by decide +kernel)
private theorem r40384 : OptReplay.Span certDb 40384 40385 :=
  OptReplay.advanceRup certDb 40384 [(38454,287), (505,335), (33780,382), (512,271), (38709,512)] (by decide +kernel)
private theorem r40385 : OptReplay.Span certDb 40385 40386 :=
  OptReplay.advanceRup certDb 40385 [(4904,273), (24306,512)] (by decide +kernel)
private theorem r40386 : OptReplay.Span certDb 40386 40387 :=
  OptReplay.advanceRup certDb 40386 [(4708,289), (23531,321), (7480,512)] (by decide +kernel)
private theorem r40387 : OptReplay.Span certDb 40387 40388 :=
  OptReplay.advanceRup certDb 40387 [(845,241), (33314,145), (7361,512)] (by decide +kernel)
private theorem r40388 : OptReplay.Span certDb 40388 40389 :=
  OptReplay.advanceRup certDb 40388 [(39757,135), (39382,183), (978,159), (888,231), (6155,167), (7358,254), (7388,246), (5327,512)] (by decide +kernel)
private theorem r40389 : OptReplay.Span certDb 40389 40390 :=
  OptReplay.advanceRup certDb 40389 [(35467,87), (40357,31), (6716,79), (39463,512)] (by decide +kernel)
private theorem r40390 : OptReplay.Span certDb 40390 40391 :=
  OptReplay.advanceRup certDb 40390 [(39382,183), (7375,150), (39481,22), (1252,212), (39462,31), (35462,119), (1237,156), (39463,78), (1264,244), (5690,189), (39519,63), (1246,512)] (by decide +kernel)
private theorem r40391 : OptReplay.Span certDb 40391 40392 :=
  OptReplay.advanceRup certDb 40391 [(39382,183), (7375,150), (39481,22), (40389,111), (40390,86), (1175,7), (36784,39), (1170,71), (35813,79), (37117,63), (20164,31), (38662,102), (1246,188), (1237,156), (35911,512)] (by decide +kernel)
private theorem r40392 : OptReplay.Span certDb 40392 40393 :=
  OptReplay.advanceRup certDb 40392 [(39382,183), (859,239), (977,175), (919,223), (978,159), (40388,199), (5327,247), (5387,191), (5361,231), (5376,215), (40391,95), (7375,150), (39481,22), (1087,119), (36784,39), (35813,79), (39539,31), (35359,512)] (by decide +kernel)
private theorem r40393 : OptReplay.Span certDb 40393 40394 :=
  OptReplay.advanceRup certDb 40393 [(39382,183), (40388,199), (978,159), (919,223), (977,175), (859,239), (5327,247), (5387,191), (5361,231), (5376,215), (7375,150), (39481,22), (40391,95), (1255,220), (40392,87), (1252,212), (39462,31), (832,245), (35359,78), (1264,118), (40102,512)] (by decide +kernel)
private theorem r40394 : OptReplay.Span certDb 40394 40395 :=
  OptReplay.advanceRup certDb 40394 [(1255,220), (929,205), (40102,119), (1264,244), (7330,126), (832,213), (5682,181), (24109,38), (7396,172), (39712,512)] (by decide +kernel)
private theorem r40395 : OptReplay.Span certDb 40395 40396 :=
  OptReplay.advanceRup certDb 40395 [(1255,220), (40394,23), (1234,148), (37437,39), (6074,165), (1240,512)] (by decide +kernel)
private theorem r40396 : OptReplay.Span certDb 40396 40397 :=
  OptReplay.advanceRup certDb 40396 [(1234,148), (7272,70), (5860,237), (37361,111), (1261,512)] (by decide +kernel)
private theorem r40397 : OptReplay.Span certDb 40397 40398 :=
  OptReplay.advanceRup certDb 40397 [(1255,220), (1237,156), (40395,79), (24374,7), (7282,14), (40396,22), (35810,39), (34859,47), (27738,111), (1240,164), (1261,236), (39559,512)] (by decide +kernel)
private theorem r40398 : OptReplay.Span certDb 40398 40399 :=
  OptReplay.advanceRup certDb 40398 [(35810,39), (1225,7), (39735,118), (32408,70), (40292,102), (6510,512)] (by decide +kernel)
private theorem r40399 : OptReplay.Span certDb 40399 40400 :=
  OptReplay.advanceRup certDb 40399 [(39757,135), (859,239), (977,175), (40393,255), (7399,190), (978,159), (7358,230), (5949,151), (919,223), (35392,167), (5590,247), (40397,30), (40398,23), (1234,148), (1255,220), (1240,164), (34048,237), (6072,181), (6058,213), (1261,110), (37795,103), (36319,127), (39402,55), (32964,252), (8895,228), (5432,512)] (by decide +kernel)
private theorem r40400 : OptReplay.Span certDb 40400 40401 :=
  OptReplay.advanceRup certDb 40400 [(39757,135), (859,239), (977,175), (40393,255), (7399,190), (978,159), (7358,230), (5949,151), (919,223), (35392,167), (5590,247), (40397,30), (40398,23), (1234,148), (1255,220), (7272,70), (40399,38), (20440,111), (39544,118), (39869,127), (1193,63), (1261,236), (30758,253), (5851,213), (32964,512)] (by decide +kernel)
private theorem r40401 : OptReplay.Span certDb 40401 40402 :=
  OptReplay.advanceRup certDb 40401 [(39757,135), (859,239), (977,175), (919,223), (978,159), (40393,255), (7399,190), (35392,167), (7358,230), (5949,151), (5590,247), (40397,30), (1255,220), (40398,23), (1234,148), (40400,6), (1059,127), (34916,111), (34831,39), (34359,237), (1261,512)] (by decide +kernel)
private theorem r40402 : OptReplay.Span certDb 40402 40403 :=
  OptReplay.advanceRup certDb 40402 [(39757,135), (919,223), (1255,220), (978,159), (40393,255), (7358,230), (5590,247), (859,239), (977,175), (7399,190), (5949,151), (35392,167), (40397,30), (40401,78), (39458,23), (1234,148), (37437,39), (1240,164), (33605,127), (5859,237), (32935,118), (1261,110), (39295,512)] (by decide +kernel)
private theorem r40403 : OptReplay.Span certDb 40403 40404 :=
  OptReplay.advanceRup certDb 40403 [(35813,23), (1169,47), (38550,63), (37002,119), (1167,71), (1234,148), (1243,172), (1264,244), (5679,189), (5677,197), (8898,512)] (by decide +kernel)
private theorem r40404 : OptReplay.Span certDb 40404 40405 :=
  OptReplay.advanceRup certDb 40404 [(169,393), (27702,441), (39251,449), (7359,396), (7404,444), (7408,452), (3118,389), (3116,413), (7346,384), (7376,408), (370,512)] (by decide +kernel)
private theorem r40405 : OptReplay.Span certDb 40405 40406 :=
  OptReplay.advanceRup certDb 40405 [(35383,509), (21712,453), (7408,448), (312,441), (277,465), (26481,385), (7404,444), (7419,468), (7346,388), (2319,437), (2320,421), (39030,512)] (by decide +kernel)
private theorem r40406 : OptReplay.Span certDb 40406 40407 :=
  OptReplay.advanceRup certDb 40406 [(2317,453), (39031,421), (2323,445), (40364,477), (7555,512)] (by decide +kernel)
private theorem r40407 : OptReplay.Span certDb 40407 40408 :=
  OptReplay.advanceRup certDb 40407 [(40404,489), (7434,492), (40405,397), (7359,392), (369,409), (27380,385), (7376,412), (7346,388), (40406,512)] (by decide +kernel)
private theorem r40408 : OptReplay.Span certDb 40408 40409 :=
  OptReplay.advanceRup certDb 40408 [(2962,465), (3140,441), (7419,468), (7404,444), (2735,477), (32761,512)] (by decide +kernel)
private theorem r40409 : OptReplay.Span certDb 40409 40410 :=
  OptReplay.advanceRup certDb 40409 [(40406,413), (7359,392), (40408,449), (7408,452), (139,461), (40256,477), (7543,512)] (by decide +kernel)
private theorem r40410 : OptReplay.Span certDb 40410 40411 :=
  OptReplay.advanceRup certDb 40410 [(39031,421), (40406,413), (7376,408), (40409,396), (87,501), (373,405), (38374,485), (40275,444), (38433,512)] (by decide +kernel)
private theorem r40411 : OptReplay.Span certDb 40411 40412 :=
  OptReplay.advanceRup certDb 40411 [(38382,509), (352,429), (7563,444), (3162,437), (3118,453), (7400,432), (7408,448), (32086,512)] (by decide +kernel)
private theorem r40412 : OptReplay.Span certDb 40412 40413 :=
  OptReplay.advanceRup certDb 40412 [(40411,397), (7359,392), (2453,449), (371,385), (2459,441), (7408,452), (7404,444), (34933,433), (3113,437), (7400,512)] (by decide +kernel)
private theorem r40413 : OptReplay.Span certDb 40413 40414 :=
  OptReplay.advanceRup certDb 40413 [(40410,493), (7434,488), (40412,409), (7376,412), (368,397), (367,405), (7359,392), (7542,500), (1941,469), (1966,437), (7419,464), (7400,432), (35658,512)] (by decide +kernel)
private theorem r40414 : OptReplay.Span certDb 40414 40415 :=
  OptReplay.advanceRup certDb 40414 [(371,409), (200,481), (3142,441), (38852,497), (26698,457), (7404,444), (14016,476), (24358,509), (24323,512)] (by decide +kernel)
private theorem r40415 : OptReplay.Span certDb 40415 40416 :=
  OptReplay.advanceRup certDb 40415 [(139,461), (31448,509), (40256,477), (7415,456), (7442,504), (24329,437), (39227,433), (7400,512)] (by decide +kernel)
private theorem r40416 : OptReplay.Span certDb 40416 40417 :=
  OptReplay.advanceRup certDb 40416 [(40387,136), (1033,512)] (by decide +kernel)
private theorem r40417 : OptReplay.Span certDb 40417 40418 :=
  OptReplay.advanceRup certDb 40417 [(878,193), (5894,145), (5887,209), (7349,512)] (by decide +kernel)
private theorem r40418 : OptReplay.Span certDb 40418 40419 :=
  OptReplay.advanceRup certDb 40418 [(39757,135), (950,215), (6159,151), (6149,199), (7357,512)] (by decide +kernel)
private theorem r40419 : OptReplay.Span certDb 40419 40420 :=
  OptReplay.advanceRup certDb 40419 [(4937,273), (714,313), (14036,512)] (by decide +kernel)
private theorem r40420 : OptReplay.Span certDb 40420 40421 :=
  OptReplay.advanceRup certDb 40420 [(39757,135), (888,231), (6154,159), (7358,512)] (by decide +kernel)
private theorem r40421 : OptReplay.Span certDb 40421 40422 :=
  OptReplay.advanceRup certDb 40421 [(33742,239), (5950,175), (5948,191), (7399,512)] (by decide +kernel)
private theorem r40422 : OptReplay.Span certDb 40422 40423 :=
  OptReplay.advanceRup certDb 40422 [(39757,135), (40421,231), (7358,158), (40420,199), (7357,150), (35639,239), (17512,512)] (by decide +kernel)
private theorem r40423 : OptReplay.Span certDb 40423 40424 :=
  OptReplay.advanceRup certDb 40423 [(33942,311), (35988,512)] (by decide +kernel)
private theorem r40424 : OptReplay.Span certDb 40424 40425 :=
  OptReplay.advanceRup certDb 40424 [(7497,302), (26875,512)] (by decide +kernel)
private theorem r40425 : OptReplay.Span certDb 40425 40426 :=
  OptReplay.advanceRup certDb 40425 [(37117,95), (39472,78), (20453,512)] (by decide +kernel)
private theorem r40426 : OptReplay.Span certDb 40426 40427 :=
  OptReplay.advanceRup certDb 40426 [(832,213), (5675,205), (5680,189), (828,237), (1252,86), (1246,62), (1261,110), (1050,127), (6480,119), (37117,95), (36924,23), (36206,7), (40425,31), (7273,102), (1106,79), (35251,512)] (by decide +kernel)
private theorem r40427 : OptReplay.Span certDb 40427 40428 :=
  OptReplay.advanceRup certDb 40427 [(1264,118), (1087,23), (34619,95), (38393,7), (1048,127), (37002,79), (39472,31), (7273,102), (18587,14), (32667,62), (1090,39), (1080,111), (6565,47), (38858,253), (37000,156), (36672,512)] (by decide +kernel)
private theorem r40428 : OptReplay.Span certDb 40428 40429 :=
  OptReplay.advanceRup certDb 40428 [(40426,245), (1264,118), (40427,87), (1252,212), (926,205), (6059,157), (35480,237), (6053,189), (35760,172), (32833,228), (37033,78), (39487,512)] (by decide +kernel)
private theorem r40429 : OptReplay.Span certDb 40429 40430 :=
  OptReplay.advanceRup certDb 40429 [(40102,23), (37059,111), (1261,236), (5850,173), (5829,229), (5849,189), (1243,46), (1258,102), (1246,62), (38397,15), (24027,95), (35286,31), (33556,7), (25084,512)] (by decide +kernel)
private theorem r40430 : OptReplay.Span certDb 40430 40431 :=
  OptReplay.advanceRup certDb 40430 [(1264,118), (40427,87), (1252,212), (926,205), (40429,79), (39475,31), (37031,63), (1246,188), (6051,181), (6052,173), (5849,237), (8894,54), (1243,46), (1261,110), (38055,95), (37406,512)] (by decide +kernel)
private theorem r40431 : OptReplay.Span certDb 40431 40432 :=
  OptReplay.advanceRup certDb 40431 [(1261,236), (5637,197), (5636,205), (16483,512)] (by decide +kernel)
private theorem r40432 : OptReplay.Span certDb 40432 40433 :=
  OptReplay.advanceRup certDb 40432 [(832,213), (1252,86), (1258,102), (20463,7), (37949,31), (34439,71), (779,253), (40431,110), (35467,23), (35251,204), (5674,173), (38423,14), (37313,512)] (by decide +kernel)
private theorem r40433 : OptReplay.Span certDb 40433 40434 :=
  OptReplay.advanceRup certDb 40433 [(40428,149), (40430,244), (832,213), (33109,229), (1252,86), (1258,102), (40432,78), (1169,47), (1106,111), (1243,172), (1261,236), (5639,512)] (by decide +kernel)
private theorem r40434 : OptReplay.Span certDb 40434 40435 :=
  OptReplay.advanceRup certDb 40434 [(38608,477), (27583,437), (38172,461), (37990,405), (1515,421), (7400,432), (7369,400), (7380,416), (23750,512)] (by decide +kernel)
private theorem r40435 : OptReplay.Span certDb 40435 40436 :=
  OptReplay.advanceRup certDb 40435 [(31211,409), (1673,481), (13997,512)] (by decide +kernel)
private theorem r40436 : OptReplay.Span certDb 40436 40437 :=
  OptReplay.advanceRup certDb 40436 [(37934,500), (38361,477), (1420,421), (1408,453), (7426,472), (7380,416), (7408,448), (244,512)] (by decide +kernel)
private theorem r40437 : OptReplay.Span certDb 40437 40438 :=
  OptReplay.advanceRup certDb 40437 [(1736,409), (244,473), (1734,425), (7376,412), (7426,476), (7390,428), (368,397), (36500,500), (1924,512)] (by decide +kernel)
private theorem r40438 : OptReplay.Span certDb 40438 40439 :=
  OptReplay.advanceRup certDb 40438 [(186,485), (39031,493), (37947,397), (36929,445), (7568,460), (36977,512)] (by decide +kernel)
private theorem r40439 : OptReplay.Span certDb 40439 40440 :=
  OptReplay.advanceRup certDb 40439 [(40438,452), (305,512)] (by decide +kernel)
private theorem r40440 : OptReplay.Span certDb 40440 40441 :=
  OptReplay.advanceRup certDb 40440 [(39031,493), (34323,477), (40439,512)] (by decide +kernel)
private theorem r40441 : OptReplay.Span certDb 40441 40442 :=
  OptReplay.advanceRup certDb 40441 [(35702,505), (370,409), (7442,508), (7376,412), (40434,512)] (by decide +kernel)
private theorem r40442 : OptReplay.Span certDb 40442 40443 :=
  OptReplay.advanceRup certDb 40442 [(33529,417), (26481,401), (7380,420), (7369,404), (24320,437), (2778,413), (7400,432), (7376,408), (32086,489), (23616,512)] (by decide +kernel)
private theorem r40443 : OptReplay.Span certDb 40443 40444 :=
  OptReplay.advanceRup certDb 40443 [(61,481), (24397,409), (13997,512)] (by decide +kernel)
private theorem r40444 : OptReplay.Span certDb 40444 40445 :=
  OptReplay.advanceRup certDb 40444 [(1255,94), (34619,87), (1252,212), (1246,62), (23559,78), (6473,111), (6856,103), (1261,236), (1258,228), (866,205), (39865,181), (5835,173), (39479,157), (36954,512)] (by decide +kernel)
private theorem r40445 : OptReplay.Span certDb 40445 40446 :=
  OptReplay.advanceRup certDb 40445 [(873,173), (34610,205), (1243,46), (38055,55), (6531,7), (8894,78), (40102,23), (1148,31), (24854,512)] (by decide +kernel)
private theorem r40446 : OptReplay.Span certDb 40446 40447 :=
  OptReplay.advanceRup certDb 40446 [(40441,401), (7369,404), (36060,501), (36018,413), (7438,496), (7376,408), (2160,433), (38346,425), (246,441), (19137,512)] (by decide +kernel)
private theorem r40447 : OptReplay.Span certDb 40447 40448 :=
  OptReplay.advanceRup certDb 40447 [(40446,453), (7408,448), (35905,409), (2842,393), (7376,412), (35906,512)] (by decide +kernel)
private theorem r40448 : OptReplay.Span certDb 40448 40449 :=
  OptReplay.advanceRup certDb 40448 [(7346,384), (40447,473), (7426,476), (40442,449), (7408,452), (40256,493), (218,461), (222,421), (38608,509), (7415,456), (7380,416), (7442,504), (3088,433), (24397,409), (7400,436), (7376,412), (23576,501), (34774,512)] (by decide +kernel)
private theorem r40449 : OptReplay.Span certDb 40449 40450 :=
  OptReplay.advanceRup certDb 40449 [(38501,453), (7408,448), (1626,497), (1736,409), (7438,500), (7376,412), (1868,493), (1924,429), (224,445), (7563,512)] (by decide +kernel)
private theorem r40450 : OptReplay.Span certDb 40450 40451 :=
  OptReplay.advanceRup certDb 40450 [(40448,388), (40436,509), (7442,504), (40440,421), (7380,416), (40449,477), (7426,472), (31211,409), (244,449), (1647,489), (7376,412), (7408,452), (40117,433), (3123,437), (7400,512)] (by decide +kernel)
private theorem r40451 : OptReplay.Span certDb 40451 40452 :=
  OptReplay.advanceRup certDb 40451 [(34619,87), (1004,173), (5866,237), (1243,46), (1261,110), (22804,39), (1109,79), (38055,55), (35111,103), (6477,31), (30712,512)] (by decide +kernel)
private theorem r40452 : OptReplay.Span certDb 40452 40453 :=
  OptReplay.advanceRup certDb 40452 [(497,369), (38934,360), (23740,313), (7439,374), (7405,318), (34968,512)] (by decide +kernel)
private theorem r40453 : OptReplay.Span certDb 40453 40454 :=
  OptReplay.advanceRup certDb 40453 [(497,337), (4167,281), (7420,342), (7377,286), (37334,383), (33501,310), (38459,512)] (by decide +kernel)
private theorem r40454 : OptReplay.Span certDb 40454 40455 :=
  OptReplay.advanceRup certDb 40454 [(4954,295), (33501,310), (38460,512)] (by decide +kernel)
private theorem r40455 : OptReplay.Span certDb 40455 40456 :=
  OptReplay.advanceRup certDb 40455 [(26669,367), (382,359), (3216,335), (7507,512)] (by decide +kernel)
private theorem r40456 : OptReplay.Span certDb 40456 40457 :=
  OptReplay.advanceRup certDb 40456 [(555,263), (18403,343), (32066,512)] (by decide +kernel)
private theorem r40457 : OptReplay.Span certDb 40457 40458 :=
  OptReplay.advanceRup certDb 40457 [(35212,289), (19542,360), (4727,313), (24287,344), (19867,337), (23895,297), (14064,512)] (by decide +kernel)
private theorem r40458 : OptReplay.Span certDb 40458 40459 :=
  OptReplay.advanceRup certDb 40458 [(39382,183), (917,223), (888,231), (7375,150), (857,239), (39481,22), (40390,86), (40389,111), (34619,119), (37117,63), (36784,39), (1261,236), (39539,31), (1246,188), (35930,512)] (by decide +kernel)
private theorem r40459 : OptReplay.Span certDb 40459 40460 :=
  OptReplay.advanceRup certDb 40459 [(39382,183), (7375,150), (888,231), (857,239), (917,223), (5620,247), (39481,22), (40458,95), (1255,220), (40428,149), (40430,244), (33568,102), (832,213), (1252,86), (35813,79), (6876,31), (35359,512)] (by decide +kernel)
private theorem r40460 : OptReplay.Span certDb 40460 40461 :=
  OptReplay.advanceRup certDb 40460 [(35018,173), (1243,46), (35051,204), (6118,213), (35052,237), (1252,86), (1261,110), (6711,512)] (by decide +kernel)
private theorem r40461 : OptReplay.Span certDb 40461 40462 :=
  OptReplay.advanceRup certDb 40461 [(878,193), (841,241), (877,201), (799,249), (36391,177), (35994,208), (887,145), (23537,129), (35989,161), (5883,217), (36568,153), (40450,512)] (by decide +kernel)
private theorem r40462 : OptReplay.Span certDb 40462 40463 :=
  OptReplay.advanceRup certDb 40462 [(25752,265), (27315,321), (21890,297), (5065,337), (14064,512)] (by decide +kernel)
private theorem r40463 : OptReplay.Span certDb 40463 40464 :=
  OptReplay.advanceRup certDb 40463 [(1135,7), (37795,111), (37949,87), (1261,236), (1252,212), (5849,512)] (by decide +kernel)
private theorem r40464 : OptReplay.Span certDb 40464 40465 :=
  OptReplay.advanceRup certDb 40464 [(39757,135), (822,215), (814,239), (826,143), (5626,159), (5602,223), (5589,231), (7356,166), (5632,191), (1246,188), (35896,79), (40463,103), (1258,228), (35897,94), (5830,237), (33503,15), (1261,110), (6477,119), (6718,71), (32930,512)] (by decide +kernel)
private theorem r40465 : OptReplay.Span certDb 40465 40466 :=
  OptReplay.advanceRup certDb 40465 [(40357,23), (35931,244), (832,213), (5679,173), (5678,181), (1252,86), (7396,204), (1243,46), (38621,55), (6481,119), (33548,14), (31019,512)] (by decide +kernel)
private theorem r40466 : OptReplay.Span certDb 40466 40467 :=
  OptReplay.advanceRup certDb 40466 [(1264,244), (832,213), (1252,86), (33488,38), (39454,512)] (by decide +kernel)
private theorem r40467 : OptReplay.Span certDb 40467 40468 :=
  OptReplay.advanceRup certDb 40467 [(39382,183), (7398,206), (35876,239), (40357,23), (40465,189), (1246,190), (6038,223), (5949,231), (7425,254), (40466,118), (1045,127), (6477,95), (37406,55), (37059,79), (36604,39), (39596,86), (23992,512)] (by decide +kernel)
private theorem r40468 : OptReplay.Span certDb 40468 40469 :=
  OptReplay.advanceRup certDb 40468 [(504,359), (3763,295), (35920,512)] (by decide +kernel)
private theorem r40469 : OptReplay.Span certDb 40469 40470 :=
  OptReplay.advanceRup certDb 40469 [(39382,183), (7401,304), (31210,345), (7427,350), (34919,343), (31929,367), (7435,360), (34481,377), (26478,512)] (by decide +kernel)
private theorem r40470 : OptReplay.Span certDb 40470 40471 :=
  OptReplay.advanceRup certDb 40470 [(39382,183), (773,175), (764,239), (769,223), (774,159), (7398,214), (7368,142), (762,247), (5380,167), (5393,151), (39713,512)] (by decide +kernel)
private theorem r40471 : OptReplay.Span certDb 40471 40472 :=
  OptReplay.advanceRup certDb 40471 [(24431,359), (681,295), (39045,287), (7486,310), (7377,280), (23610,297), (7391,302), (33780,382), (391,512)] (by decide +kernel)
private theorem r40472 : OptReplay.Span certDb 40472 40473 :=
  OptReplay.advanceRup certDb 40472 [(39382,183), (582,353), (4167,305), (14038,512)] (by decide +kernel)
private theorem r40473 : OptReplay.Span certDb 40473 40474 :=
  OptReplay.advanceRup certDb 40473 [(33780,382), (391,512)] (by decide +kernel)
private theorem r40474 : OptReplay.Span certDb 40474 40475 :=
  OptReplay.advanceRup certDb 40474 [(24431,359), (681,295), (7486,512)] (by decide +kernel)
private theorem r40475 : OptReplay.Span certDb 40475 40476 :=
  OptReplay.advanceRup certDb 40475 [(661,337), (39996,345), (7420,342), (7427,350), (584,512)] (by decide +kernel)
private theorem r40476 : OptReplay.Span certDb 40476 40477 :=
  OptReplay.advanceRup certDb 40476 [(34968,319), (26876,343), (32522,367), (33942,311), (33952,512)] (by decide +kernel)
private theorem r40477 : OptReplay.Span certDb 40477 40478 :=
  OptReplay.advanceRup certDb 40477 [(39382,183), (38966,361), (25752,305), (7435,366), (7401,310), (31892,512)] (by decide +kernel)
private theorem r40478 : OptReplay.Span certDb 40478 40479 :=
  OptReplay.advanceRup certDb 40478 [(5518,209), (5523,193), (5528,177), (799,233), (40365,217), (7383,160), (1028,169), (8542,201), (7392,512)] (by decide +kernel)
private theorem r40479 : OptReplay.Span certDb 40479 40480 :=
  OptReplay.advanceRup certDb 40479 [(2960,425), (1713,505), (14062,512)] (by decide +kernel)
private theorem r40480 : OptReplay.Span certDb 40480 40481 :=
  OptReplay.advanceRup certDb 40480 [(68,409), (1710,457), (14016,512)] (by decide +kernel)
private theorem r40481 : OptReplay.Span certDb 40481 40482 :=
  OptReplay.advanceRup certDb 40481 [(3140,409), (3068,457), (14016,512)] (by decide +kernel)
private theorem r40482 : OptReplay.Span certDb 40482 40483 :=
  OptReplay.advanceRup certDb 40482 [(20185,432), (296,512)] (by decide +kernel)
private theorem r40483 : OptReplay.Span certDb 40483 40484 :=
  OptReplay.advanceRup certDb 40483 [(21,509), (93,437), (38350,413), (14034,512)] (by decide +kernel)
private theorem r40484 : OptReplay.Span certDb 40484 40485 :=
  OptReplay.advanceRup certDb 40484 [(35186,441), (3150,401), (14034,512)] (by decide +kernel)
private theorem r40485 : OptReplay.Span certDb 40485 40486 :=
  OptReplay.advanceRup certDb 40485 [(1729,457), (38893,433), (40480,465), (39218,512)] (by decide +kernel)
private theorem r40486 : OptReplay.Span certDb 40486 40487 :=
  OptReplay.advanceRup certDb 40486 [(37795,103), (40467,512)] (by decide +kernel)
private theorem r40487 : OptReplay.Span certDb 40487 40488 :=
  OptReplay.advanceRup certDb 40487 [(7563,508), (13993,388), (39782,512)] (by decide +kernel)
private theorem r40488 : OptReplay.Span certDb 40488 40489 :=
  OptReplay.advanceRup certDb 40488 [(424,259), (3573,267), (23347,512)] (by decide +kernel)
private theorem r40489 : OptReplay.Span certDb 40489 40490 :=
  OptReplay.advanceRup certDb 40489 [(1181,43), (1100,115), (1182,19), (1242,426), (1263,498), (1233,402), (2045,512)] (by decide +kernel)
private theorem r40490 : OptReplay.Span certDb 40490 40491 :=
  OptReplay.advanceRup certDb 40490 [(36926,504), (1725,512)] (by decide +kernel)
private theorem r40491 : OptReplay.Span certDb 40491 40492 :=
  OptReplay.advanceRup certDb 40491 [(7542,492), (37206,459), (23575,461), (1248,512)] (by decide +kernel)
private theorem r40492 : OptReplay.Span certDb 40492 40493 :=
  OptReplay.advanceRup certDb 40492 [(7543,412), (27833,469), (1248,458), (37765,475), (33,509), (1960,421), (7562,428), (1254,90), (37768,58), (36512,512)] (by decide +kernel)
private theorem r40493 : OptReplay.Span certDb 40493 40494 :=
  OptReplay.advanceRup certDb 40493 [(1177,51), (26022,115), (37905,91), (1254,474), (31286,59), (25113,99), (7297,34), (24643,19), (21720,443), (37870,512)] (by decide +kernel)
private theorem r40494 : OptReplay.Span certDb 40494 40495 :=
  OptReplay.advanceRup certDb 40494 [(27415,427), (646,331), (651,275), (650,299), (7488,424), (3149,401), (40490,457), (7470,402), (7508,458), (19967,512)] (by decide +kernel)
private theorem r40495 : OptReplay.Span certDb 40495 40496 :=
  OptReplay.advanceRup certDb 40495 [(1258,102), (929,205), (5640,245), (5856,197), (5858,173), (1264,118), (1243,46), (25983,71), (35708,111), (34845,39), (16483,78), (32668,512)] (by decide +kernel)
private theorem r40496 : OptReplay.Span certDb 40496 40497 :=
  OptReplay.advanceRup certDb 40496 [(39757,135), (774,159), (1237,156), (788,253), (929,205), (934,189), (40470,206), (40393,143), (764,239), (773,175), (5374,215), (5359,231), (39459,150), (7356,166), (5632,247), (5383,199), (769,223), (1258,102), (40495,237), (1261,110), (7397,172), (35401,244), (1106,79), (6057,213), (35251,87), (1252,512)] (by decide +kernel)
private theorem r40497 : OptReplay.Span certDb 40497 40498 :=
  OptReplay.advanceRup certDb 40497 [(39757,135), (934,189), (773,175), (40470,206), (40393,143), (7356,166), (5832,237), (5659,245), (35401,512)] (by decide +kernel)
private theorem r40498 : OptReplay.Span certDb 40498 40499 :=
  OptReplay.advanceRup certDb 40498 [(39757,135), (773,175), (40470,206), (40393,143), (7356,166), (5374,215), (764,239), (769,223), (1261,110), (35401,244), (23547,14), (1106,79), (31853,86), (35251,512)] (by decide +kernel)
private theorem r40499 : OptReplay.Span certDb 40499 40500 :=
  OptReplay.advanceRup certDb 40499 [(39757,135), (774,159), (40470,206), (40393,143), (764,239), (773,175), (5374,215), (5359,231), (39459,150), (7356,166), (5632,247), (934,189), (929,205), (40497,229), (1258,102), (39687,95), (34982,71), (40498,236), (5640,245), (5858,173), (1264,118), (1243,46), (23557,23), (6565,15), (6897,7), (38423,87), (7272,512)] (by decide +kernel)
private theorem r40500 : OptReplay.Span certDb 40500 40501 :=
  OptReplay.advanceRup certDb 40500 [(32550,95), (1052,127), (1135,7), (34982,71), (36604,39), (37949,87), (32408,512)] (by decide +kernel)
private theorem r40501 : OptReplay.Span certDb 40501 40502 :=
  OptReplay.advanceRup certDb 40501 [(1258,228), (1055,127), (1261,236), (26036,7), (5834,181), (5836,149), (37362,157), (30854,189), (7374,512)] (by decide +kernel)
private theorem r40502 : OptReplay.Span certDb 40502 40503 :=
  OptReplay.advanceRup certDb 40502 [(20164,87), (1148,79), (1055,127), (32550,63), (1258,228), (40501,110), (40357,23), (6477,119), (6718,71), (1264,244), (32787,54), (32947,46), (33425,512)] (by decide +kernel)
private theorem r40503 : OptReplay.Span certDb 40503 40504 :=
  OptReplay.advanceRup certDb 40503 [(39757,135), (769,223), (1255,94), (774,159), (40470,206), (40393,143), (764,239), (773,175), (5374,215), (5359,231), (39459,150), (7356,166), (5632,247), (32550,63), (33503,15), (1055,127), (1148,79), (36604,39), (20164,87), (1252,212), (40502,102), (1135,7), (37795,111), (6500,119), (1261,236), (28958,71), (1264,244), (39316,205), (33820,512)] (by decide +kernel)
private theorem r40504 : OptReplay.Span certDb 40504 40505 :=
  OptReplay.advanceRup certDb 40504 [(39757,135), (774,159), (40503,31), (1237,156), (40470,206), (5374,215), (1252,212), (40393,143), (764,239), (773,175), (5359,231), (39459,150), (7356,166), (5632,247), (1264,244), (5663,229), (5685,205), (769,223), (1255,94), (39687,63), (5383,199), (1261,236), (39858,164), (5644,173), (5642,197), (1243,46), (39434,78), (38291,39), (1147,71), (24027,22), (32527,127), (33478,6), (37959,512)] (by decide +kernel)
private theorem r40505 : OptReplay.Span certDb 40505 40506 :=
  OptReplay.advanceRup certDb 40505 [(39757,135), (40470,206), (5374,215), (1252,212), (774,159), (40503,31), (1237,156), (764,239), (5359,231), (773,175), (769,223), (1255,94), (39687,63), (40393,143), (39459,150), (7356,166), (5632,247), (1264,244), (5685,205), (40504,110), (1107,71), (1106,79), (37699,39), (33781,54), (35104,127), (39419,46), (23493,6), (6705,512)] (by decide +kernel)
private theorem r40506 : OptReplay.Span certDb 40506 40507 :=
  OptReplay.advanceRup certDb 40506 [(1237,156), (1081,55), (1046,127), (35111,111), (38509,7), (24062,22), (39303,46), (1261,236), (39577,181), (6556,79), (35365,253), (8894,204), (8877,132), (35052,512)] (by decide +kernel)
private theorem r40507 : OptReplay.Span certDb 40507 40508 :=
  OptReplay.advanceRup certDb 40507 [(39757,135), (774,159), (40503,31), (1237,156), (769,223), (1255,94), (40470,206), (40393,143), (764,239), (773,175), (5374,215), (5359,231), (39459,150), (7356,166), (5632,247), (39687,63), (40506,119), (1264,244), (40505,86), (24483,79), (33498,39), (35250,205), (28791,55), (33276,110), (35251,512)] (by decide +kernel)
private theorem r40508 : OptReplay.Span certDb 40508 40509 :=
  OptReplay.advanceRup certDb 40508 [(37117,63), (34439,71), (33498,39), (32667,119), (38662,6), (1264,244), (1175,23), (26555,15), (26561,47), (827,237), (38628,173), (1243,512)] (by decide +kernel)
private theorem r40509 : OptReplay.Span certDb 40509 40510 :=
  OptReplay.advanceRup certDb 40509 [(39757,135), (774,159), (40470,206), (40393,143), (764,239), (773,175), (5374,215), (5359,231), (39459,150), (7356,166), (5632,247), (769,223), (1255,94), (40503,31), (1237,156), (40507,103), (1258,228), (899,205), (903,181), (37101,149), (40508,87), (1252,212), (5663,245), (39479,79), (5975,173), (1264,118), (8894,54), (1243,46), (38055,512)] (by decide +kernel)
private theorem r40510 : OptReplay.Span certDb 40510 40511 :=
  OptReplay.advanceRup certDb 40510 [(39757,135), (774,159), (40509,220), (40470,206), (5359,231), (1258,228), (40497,157), (1237,30), (40393,143), (764,239), (773,175), (5374,215), (39459,150), (7356,166), (5632,247), (36600,237), (1261,110), (40467,62), (38601,38), (34823,512)] (by decide +kernel)
private theorem r40511 : OptReplay.Span certDb 40511 40512 :=
  OptReplay.advanceRup certDb 40511 [(34915,296), (738,265), (4091,361), (7360,270), (7435,366), (32522,512)] (by decide +kernel)
private theorem r40512 : OptReplay.Span certDb 40512 40513 :=
  OptReplay.advanceRup certDb 40512 [(39757,135), (40511,257), (7347,262), (3751,367), (32340,334), (3776,359), (7435,360), (39070,271), (491,265), (7360,512)] (by decide +kernel)
private theorem r40513 : OptReplay.Span certDb 40513 40514 :=
  OptReplay.advanceRup certDb 40513 [(39757,135), (40512,369), (36624,257), (7347,262), (3751,367), (32340,334), (3776,359), (7435,360), (39070,271), (36684,265), (7360,512)] (by decide +kernel)
private theorem r40514 : OptReplay.Span certDb 40514 40515 :=
  OptReplay.advanceRup certDb 40514 [(36684,361), (5054,289), (7435,366), (3766,287), (7377,280), (5052,305), (19876,353), (7479,512)] (by decide +kernel)
private theorem r40515 : OptReplay.Span certDb 40515 40516 :=
  OptReplay.advanceRup certDb 40515 [(39382,183), (28574,345), (32084,329), (7360,270), (7462,280), (36509,334), (5052,305), (25333,311), (7401,512)] (by decide +kernel)
private theorem r40516 : OptReplay.Span certDb 40516 40517 :=
  OptReplay.advanceRup certDb 40516 [(40509,220), (774,159), (1237,156), (40497,229), (40499,63), (40496,512)] (by decide +kernel)
private theorem r40517 : OptReplay.Span certDb 40517 40518 :=
  OptReplay.advanceRup certDb 40517 [(21868,467), (31446,395), (7510,338), (7460,266), (26803,346), (23814,512)] (by decide +kernel)
private theorem r40518 : OptReplay.Span certDb 40518 40519 :=
  OptReplay.advanceRup certDb 40518 [(26803,346), (4855,283), (23814,267), (38306,355), (21388,512)] (by decide +kernel)
private theorem r40519 : OptReplay.Span certDb 40519 40520 :=
  OptReplay.advanceRup certDb 40519 [(38506,355), (751,283), (21388,512)] (by decide +kernel)
private theorem r40520 : OptReplay.Span certDb 40520 40521 :=
  OptReplay.advanceRup certDb 40520 [(7524,378), (24205,483), (24480,355), (7518,512)] (by decide +kernel)
private theorem r40521 : OptReplay.Span certDb 40521 40522 :=
  OptReplay.advanceRup certDb 40521 [(7554,500), (21868,467), (28597,418), (1251,82), (40493,75), (37765,475), (40492,51), (37771,512)] (by decide +kernel)
private theorem r40522 : OptReplay.Span certDb 40522 40523 :=
  OptReplay.advanceRup certDb 40522 [(37763,437), (350,421), (37747,477), (366,405), (2585,485), (27529,493), (7555,452), (7554,500), (39205,74), (27373,115), (37905,91), (1254,474), (31287,512)] (by decide +kernel)
private theorem r40523 : OptReplay.Span certDb 40523 40524 :=
  OptReplay.advanceRup certDb 40523 [(4167,305), (31220,512)] (by decide +kernel)
private theorem r40524 : OptReplay.Span certDb 40524 40525 :=
  OptReplay.advanceRup certDb 40524 [(39382,183), (18545,305), (14031,512)] (by decide +kernel)
private theorem r40525 : OptReplay.Span certDb 40525 40526 :=
  OptReplay.advanceRup certDb 40525 [(19984,499), (19967,403), (24205,419), (27944,411), (1239,34), (36077,512)] (by decide +kernel)
private theorem r40526 : OptReplay.Span certDb 40526 40527 :=
  OptReplay.advanceRup certDb 40526 [(23508,469), (24,509), (7555,452), (36060,405), (19984,499), (34747,475), (19967,403), (40525,483), (19828,59), (21382,410), (31299,512)] (by decide +kernel)
private theorem r40527 : OptReplay.Span certDb 40527 40528 :=
  OptReplay.advanceRup certDb 40527 [(34678,83), (37808,67), (6943,99), (7188,51), (35803,107), (28565,43), (7041,91), (18224,58), (39201,34), (7243,512)] (by decide +kernel)
private theorem r40528 : OptReplay.Span certDb 40528 40529 :=
  OptReplay.advanceRup certDb 40528 [(7286,274), (13944,338), (651,512)] (by decide +kernel)
private theorem r40529 : OptReplay.Span certDb 40529 40530 :=
  OptReplay.advanceRup certDb 40529 [(1184,83), (35782,123), (33874,485), (341,437), (350,397), (6943,99), (7188,51), (6826,107), (7041,91), (27804,58), (1257,482), (1254,474), (7184,11), (33883,418), (21720,443), (2598,411), (17742,403), (21383,512)] (by decide +kernel)
private theorem r40530 : OptReplay.Span certDb 40530 40531 :=
  OptReplay.advanceRup certDb 40530 [(804,217), (5515,193), (5517,161), (7383,512)] (by decide +kernel)
private theorem r40531 : OptReplay.Span certDb 40531 40532 :=
  OptReplay.advanceRup certDb 40531 [(40463,103), (5830,229), (1258,512)] (by decide +kernel)
private theorem r40532 : OptReplay.Span certDb 40532 40533 :=
  OptReplay.advanceRup certDb 40532 [(5859,237), (6058,213), (1261,110), (1252,86), (37795,103), (40467,62), (6480,512)] (by decide +kernel)
private theorem r40533 : OptReplay.Span certDb 40533 40534 :=
  OptReplay.advanceRup certDb 40533 [(786,253), (936,157), (40531,189), (5833,229), (7374,180), (7355,132), (8606,512)] (by decide +kernel)
private theorem r40534 : OptReplay.Span certDb 40534 40535 :=
  OptReplay.advanceRup certDb 40534 [(786,253), (40533,237), (1261,110), (7397,188), (37795,103), (40465,512)] (by decide +kernel)
private theorem r40535 : OptReplay.Span certDb 40535 40536 :=
  OptReplay.advanceRup certDb 40535 [(39757,135), (40516,30), (40509,220), (774,159), (40470,206), (40393,143), (764,239), (773,175), (5374,215), (5359,231), (39459,150), (7356,166), (5632,247), (37795,103), (40467,62), (40510,86), (6480,512)] (by decide +kernel)
private theorem r40536 : OptReplay.Span certDb 40536 40537 :=
  OptReplay.advanceRup certDb 40536 [(832,213), (779,253), (1252,86), (33537,127), (37949,103), (8877,132), (1258,228), (5671,173), (827,237), (38839,180), (830,512)] (by decide +kernel)
private theorem r40537 : OptReplay.Span certDb 40537 40538 :=
  OptReplay.advanceRup certDb 40537 [(40535,111), (40516,30), (40470,206), (764,239), (6558,79), (40292,102), (35810,39), (6510,71), (38649,512)] (by decide +kernel)
private theorem r40538 : OptReplay.Span certDb 40538 40539 :=
  OptReplay.advanceRup certDb 40538 [(40516,30), (33939,87), (1135,103), (40510,512)] (by decide +kernel)
private theorem r40539 : OptReplay.Span certDb 40539 40540 :=
  OptReplay.advanceRup certDb 40539 [(7468,278), (17588,318), (698,512)] (by decide +kernel)
private theorem r40540 : OptReplay.Span certDb 40540 40541 :=
  OptReplay.advanceRup certDb 40540 [(22135,287), (40019,351), (40539,270), (38746,383), (32521,319), (35319,512)] (by decide +kernel)
private theorem r40541 : OptReplay.Span certDb 40541 40542 :=
  OptReplay.advanceRup certDb 40541 [(35862,123), (18505,27), (38302,3), (19510,90), (21322,82), (24489,512)] (by decide +kernel)
private theorem r40542 : OptReplay.Span certDb 40542 40543 :=
  OptReplay.advanceRup certDb 40542 [(38374,485), (1412,509), (1942,469), (87,493), (1953,453), (1962,413), (36499,460), (1957,437), (35665,405), (36387,115), (24441,477), (38384,59), (1260,106), (40541,99), (1257,482), (27622,421), (21322,82), (40493,75), (18167,474), (26809,443), (2593,419), (37179,402), (32760,411), (8888,42), (1239,34), (1236,26), (36723,512)] (by decide +kernel)
private theorem r40543 : OptReplay.Span certDb 40543 40544 :=
  OptReplay.advanceRup certDb 40543 [(87,493), (1953,453), (1942,469), (1962,413), (36499,460), (1957,437), (1412,509), (35665,405), (38374,485), (36387,115), (24441,477), (38384,59), (1260,106), (40541,99), (1257,482), (25628,499), (40542,122), (1066,43), (35076,51), (32714,419), (8893,512)] (by decide +kernel)
private theorem r40544 : OptReplay.Span certDb 40544 40545 :=
  OptReplay.advanceRup certDb 40544 [(1942,469), (38374,485), (1412,509), (87,493), (1957,437), (1962,413), (24441,477), (1953,453), (27622,421), (35665,405), (40543,490), (31772,475), (24647,499), (18167,74), (32574,512)] (by decide +kernel)
private theorem r40545 : OptReplay.Span certDb 40545 40546 :=
  OptReplay.advanceRup certDb 40545 [(1254,90), (18167,74), (27720,59), (36514,512)] (by decide +kernel)
private theorem r40546 : OptReplay.Span certDb 40546 40547 :=
  OptReplay.advanceRup certDb 40546 [(35665,405), (1962,413), (27622,421), (1953,453), (24441,477), (1957,437), (87,493), (1412,509), (38374,485), (1942,469), (36499,460), (36387,115), (27344,451), (40545,474), (40544,459), (22389,507), (40493,83), (1251,466), (2334,483), (21382,410), (21384,418), (24496,512)] (by decide +kernel)
private theorem r40547 : OptReplay.Span certDb 40547 40548 :=
  OptReplay.advanceRup certDb 40547 [(26607,443), (22389,507), (1257,98), (21382,410), (21384,418), (17714,67), (2367,403), (8900,106), (1233,18), (32141,512)] (by decide +kernel)
private theorem r40548 : OptReplay.Span certDb 40548 40549 :=
  OptReplay.advanceRup certDb 40548 [(87,493), (1953,453), (1942,469), (1962,413), (36499,460), (1957,437), (1412,509), (35665,405), (38374,485), (36387,115), (40544,459), (24441,477), (27622,421), (27344,451), (40545,474), (26607,443), (40546,75), (40547,482), (35165,411), (2336,419), (2334,467), (1236,26), (1239,34), (1251,82), (22407,59), (38657,99), (8893,50), (7059,91), (7219,67), (16479,512)] (by decide +kernel)
private theorem r40549 : OptReplay.Span certDb 40549 40550 :=
  OptReplay.advanceRup certDb 40549 [(87,493), (1953,453), (1942,469), (1962,413), (36499,460), (1957,437), (1412,509), (35665,405), (38374,485), (36387,115), (24441,477), (27622,421), (40548,498), (34006,443), (27828,475), (100,403), (1254,90), (18167,74), (32106,512)] (by decide +kernel)
private theorem r40550 : OptReplay.Span certDb 40550 40551 :=
  OptReplay.advanceRup certDb 40550 [(87,493), (40549,491), (1260,106), (40544,459), (22389,507), (1953,453), (1942,469), (1962,413), (36499,460), (1957,437), (1412,509), (35665,405), (38374,485), (36387,115), (24441,477), (27622,421), (34006,443), (34564,419), (34512,467), (1239,34), (1251,82), (24452,19), (22407,59), (40493,75), (1233,402), (38740,26), (18167,474), (37351,451), (2025,411), (32709,42), (35313,91), (18109,123), (35077,67), (16479,512)] (by decide +kernel)
private theorem r40551 : OptReplay.Span certDb 40551 40552 :=
  OptReplay.advanceRup certDb 40551 [(196,457), (200,385), (2660,425), (2095,497), (1683,505), (7526,392), (7558,432), (25783,512)] (by decide +kernel)
private theorem r40552 : OptReplay.Span certDb 40552 40553 :=
  OptReplay.advanceRup certDb 40552 [(5560,153), (5529,225), (14006,512)] (by decide +kernel)
private theorem r40553 : OptReplay.Span certDb 40553 40554 :=
  OptReplay.advanceRup certDb 40553 [(1263,498), (34574,98), (7329,82), (34578,42), (1178,512)] (by decide +kernel)
private theorem r40554 : OptReplay.Span certDb 40554 40555 :=
  OptReplay.advanceRup certDb 40554 [(36427,419), (36858,35), (1239,512)] (by decide +kernel)
private theorem r40555 : OptReplay.Span certDb 40555 40556 :=
  OptReplay.advanceRup certDb 40555 [(7563,492), (36408,405), (7548,436), (39861,476), (31660,123), (36866,388), (38501,453), (40275,397), (22389,507), (1248,74), (37623,490), (40554,115), (27345,91), (40553,512)] (by decide +kernel)
private theorem r40556 : OptReplay.Span certDb 40556 40557 :=
  OptReplay.advanceRup certDb 40556 [(7563,492), (36408,405), (7548,436), (39861,476), (31660,123), (40555,458), (37535,427), (21322,82), (1242,42), (23629,10), (22347,512)] (by decide +kernel)
private theorem r40557 : OptReplay.Span certDb 40557 40558 :=
  OptReplay.advanceRup certDb 40557 [(909,225), (7442,248), (14006,152), (5554,512)] (by decide +kernel)
private theorem r40558 : OptReplay.Span certDb 40558 40559 :=
  OptReplay.advanceRup certDb 40558 [(21485,452), (39768,512)] (by decide +kernel)
private theorem r40559 : OptReplay.Span certDb 40559 40560 :=
  OptReplay.advanceRup certDb 40559 [(352,397), (37476,437), (40162,405), (25139,477), (18629,461), (7548,412), (7555,452), (36500,500), (1941,469), (2331,493), (183,485), (37759,74), (27586,499), (27951,442), (28219,90), (24895,115), (28080,59), (36513,512)] (by decide +kernel)
private theorem r40560 : OptReplay.Span certDb 40560 40561 :=
  OptReplay.advanceRup certDb 40560 [(5690,157), (832,221), (5660,205), (8564,141), (7366,512)] (by decide +kernel)
private theorem r40561 : OptReplay.Span certDb 40561 40562 :=
  OptReplay.advanceRup certDb 40561 [(169,393), (39251,512)] (by decide +kernel)
private theorem r40562 : OptReplay.Span certDb 40562 40563 :=
  OptReplay.advanceRup certDb 40562 [(802,153), (5525,185), (7371,512)] (by decide +kernel)
private theorem r40563 : OptReplay.Span certDb 40563 40564 :=
  OptReplay.advanceRup certDb 40563 [(28332,75), (27810,11), (24934,114), (36379,99), (23565,512)] (by decide +kernel)
private theorem r40564 : OptReplay.Span certDb 40564 40565 :=
  OptReplay.advanceRup certDb 40564 [(1446,405), (38172,461), (40361,501), (35383,397), (34305,477), (31448,453), (24358,445), (16942,507), (38002,403), (1233,18), (23190,35), (40563,91), (23043,10), (24257,512)] (by decide +kernel)
private theorem r40565 : OptReplay.Span certDb 40565 40566 :=
  OptReplay.advanceRup certDb 40565 [(23043,10), (1254,474), (25150,19), (26809,459), (232,451), (1248,74), (27717,114), (7183,35), (7179,51), (7167,67), (26022,83), (21336,98), (7269,2), (23487,512)] (by decide +kernel)
private theorem r40566 : OptReplay.Span certDb 40566 40567 :=
  OptReplay.advanceRup certDb 40566 [(1070,123), (1099,115), (7052,43), (26228,512)] (by decide +kernel)
private theorem r40567 : OptReplay.Span certDb 40567 40568 :=
  OptReplay.advanceRup certDb 40567 [(35383,397), (24,429), (35093,389), (7532,420), (34305,477), (27398,468), (24488,485), (36913,412), (31436,405), (40361,501), (24358,445), (40564,58), (40565,90), (24395,107), (19531,51), (40566,11), (24934,114), (23437,74), (7035,19), (6915,99), (1233,402), (1257,482), (24614,512)] (by decide +kernel)
private theorem r40568 : OptReplay.Span certDb 40568 40569 :=
  OptReplay.advanceRup certDb 40568 [(528,363), (4656,355), (5164,283), (34631,257), (21388,512)] (by decide +kernel)
private theorem r40569 : OptReplay.Span certDb 40569 40570 :=
  OptReplay.advanceRup certDb 40569 [(714,305), (5059,273), (31926,329), (26706,377), (7508,330), (40568,299), (21391,338), (5012,283), (4643,355), (7476,280), (21388,256), (5061,512)] (by decide +kernel)
private theorem r40570 : OptReplay.Span certDb 40570 40571 :=
  OptReplay.advanceRup certDb 40570 [(624,345), (26804,512)] (by decide +kernel)
private theorem r40571 : OptReplay.Span certDb 40571 40572 :=
  OptReplay.advanceRup certDb 40571 [(40569,337), (7510,338), (652,299), (424,379), (40570,281), (7476,282), (751,267), (573,355), (30144,362), (29629,512)] (by decide +kernel)
private theorem r40572 : OptReplay.Span certDb 40572 40573 :=
  OptReplay.advanceRup certDb 40572 [(1260,106), (26022,83), (23658,58), (1251,468), (38964,512)] (by decide +kernel)
private theorem r40573 : OptReplay.Span certDb 40573 40574 :=
  OptReplay.advanceRup certDb 40573 [(34839,452), (34711,512)] (by decide +kernel)
private theorem r40574 : OptReplay.Span certDb 40574 40575 :=
  OptReplay.advanceRup certDb 40574 [(28486,451), (38363,395), (28547,499), (7540,402), (28559,474), (32760,459), (2622,419), (21380,426), (28552,467), (34808,477), (35165,461), (1248,74), (34672,443), (1260,106), (40572,115), (23651,59), (1245,444), (34838,35), (40573,421), (1239,512)] (by decide +kernel)
private theorem r40575 : OptReplay.Span certDb 40575 40576 :=
  OptReplay.advanceRup certDb 40575 [(23650,445), (38963,59), (1245,512)] (by decide +kernel)
private theorem r40576 : OptReplay.Span certDb 40576 40577 :=
  OptReplay.advanceRup certDb 40576 [(28486,451), (38363,395), (28552,467), (28547,499), (7540,402), (28559,474), (32760,459), (2622,419), (21380,426), (34808,477), (35165,461), (1248,74), (34672,443), (40574,492), (40575,501), (1263,114), (26022,83), (1251,468), (1245,444), (27222,91), (34838,35), (24358,509), (1239,420), (2320,397), (2262,485), (37178,512)] (by decide +kernel)
private theorem r40577 : OptReplay.Span certDb 40577 40578 :=
  OptReplay.advanceRup certDb 40577 [(24358,509), (2320,397), (2262,485), (37178,512)] (by decide +kernel)
private theorem r40578 : OptReplay.Span certDb 40578 40579 :=
  OptReplay.advanceRup certDb 40578 [(40166,405), (40275,397), (40349,413), (7543,512)] (by decide +kernel)
private theorem r40579 : OptReplay.Span certDb 40579 40580 :=
  OptReplay.advanceRup certDb 40579 [(2312,437), (182,485), (37171,512)] (by decide +kernel)
private theorem r40580 : OptReplay.Span certDb 40580 40581 :=
  OptReplay.advanceRup certDb 40580 [(36811,229), (5459,157), (5457,189), (957,205), (37064,512)] (by decide +kernel)
private theorem r40581 : OptReplay.Span certDb 40581 40582 :=
  OptReplay.advanceRup certDb 40581 [(21816,145), (848,137), (5709,233), (40122,152), (7410,224), (914,512)] (by decide +kernel)
private theorem r40582 : OptReplay.Span certDb 40582 40583 :=
  OptReplay.advanceRup certDb 40582 [(6122,173), (6121,181), (36353,512)] (by decide +kernel)
private theorem r40583 : OptReplay.Span certDb 40583 40584 :=
  OptReplay.advanceRup certDb 40583 [(6117,189), (958,181), (23756,149), (982,157), (7374,512)] (by decide +kernel)
private theorem r40584 : OptReplay.Span certDb 40584 40585 :=
  OptReplay.advanceRup certDb 40584 [(2424,489), (244,417), (38515,497), (23721,481), (34023,385), (40278,408), (31484,512)] (by decide +kernel)
private theorem r40585 : OptReplay.Span certDb 40585 40586 :=
  OptReplay.advanceRup certDb 40585 [(37947,389), (2327,493), (24190,512)] (by decide +kernel)
private theorem r40586 : OptReplay.Span certDb 40586 40587 :=
  OptReplay.advanceRup certDb 40586 [(21711,465), (2633,449), (248,409), (25784,433), (7546,512)] (by decide +kernel)
private theorem r40587 : OptReplay.Span certDb 40587 40588 :=
  OptReplay.advanceRup certDb 40587 [(40586,393), (7538,496), (38515,433), (2085,409), (7546,512)] (by decide +kernel)
private theorem r40588 : OptReplay.Span certDb 40588 40589 :=
  OptReplay.advanceRup certDb 40588 [(2679,417), (2664,449), (7551,512)] (by decide +kernel)
private theorem r40589 : OptReplay.Span certDb 40589 40590 :=
  OptReplay.advanceRup certDb 40589 [(3212,417), (23626,441), (7551,512)] (by decide +kernel)
private theorem r40590 : OptReplay.Span certDb 40590 40591 :=
  OptReplay.advanceRup certDb 40590 [(36421,221), (785,253), (830,245), (8646,213), (7424,512)] (by decide +kernel)
private theorem r40591 : OptReplay.Span certDb 40591 40592 :=
  OptReplay.advanceRup certDb 40591 [(27415,467), (34808,403), (2808,419), (26811,443), (19518,483), (1233,18), (1245,58), (1257,98), (17926,43), (26751,512)] (by decide +kernel)
private theorem r40592 : OptReplay.Span certDb 40592 40593 :=
  OptReplay.advanceRup certDb 40592 [(1248,74), (38362,507), (27415,467), (38363,395), (40591,475), (37931,419), (7571,498), (1239,34), (31259,58), (34581,91), (7183,11), (7182,27), (16463,512)] (by decide +kernel)
private theorem r40593 : OptReplay.Span certDb 40593 40594 :=
  OptReplay.advanceRup certDb 40593 [(38362,507), (27415,467), (1248,74), (40592,411), (21382,482), (1236,26), (28486,451), (1138,99), (1190,51), (21381,402), (22460,443), (1245,58), (22441,83), (1211,19), (7182,35), (1075,123), (32778,43), (1239,418), (21629,512)] (by decide +kernel)
private theorem r40594 : OptReplay.Span certDb 40594 40595 :=
  OptReplay.advanceRup certDb 40594 [(93,501), (27415,467), (38362,507), (40593,458), (39800,443), (25963,419), (23233,491), (1245,58), (1239,34), (19603,27), (22952,19), (1236,410), (1233,402), (3061,512)] (by decide +kernel)
private theorem r40595 : OptReplay.Span certDb 40595 40596 :=
  OptReplay.advanceRup certDb 40595 [(38363,395), (31299,58), (21380,418), (23629,83), (38706,483), (22518,114), (1257,98), (34528,512)] (by decide +kernel)
private theorem r40596 : OptReplay.Span certDb 40596 40597 :=
  OptReplay.advanceRup certDb 40596 [(443,377), (661,257), (39917,369), (7449,352), (7522,370), (4721,321), (38774,323), (7502,512)] (by decide +kernel)
private theorem r40597 : OptReplay.Span certDb 40597 40598 :=
  OptReplay.advanceRup certDb 40597 [(24511,429), (1257,98), (21381,402), (35060,453), (7568,492), (24597,445), (1245,58), (17844,115), (1124,107), (19582,19), (22526,90), (32532,512)] (by decide +kernel)
private theorem r40598 : OptReplay.Span certDb 40598 40599 :=
  OptReplay.advanceRup certDb 40598 [(21385,458), (25628,483), (1257,98), (37976,506), (28597,418), (38358,475), (40042,405), (27317,451), (21381,402), (2047,411), (24647,491), (23491,443), (16942,509), (31547,501), (24511,429), (1242,42), (40597,469), (1251,82), (31590,413), (34780,27), (1236,512)] (by decide +kernel)
private theorem r40599 : OptReplay.Span certDb 40599 40600 :=
  OptReplay.advanceRup certDb 40599 [(37976,506), (16942,509), (21385,458), (28597,418), (38358,475), (40598,477), (1254,90), (22590,115), (25628,483), (1257,98), (27317,451), (21381,402), (2047,411), (24647,491), (23491,443), (34962,412), (22513,59), (1245,444), (34965,500), (34853,512)] (by decide +kernel)
private theorem r40600 : OptReplay.Span certDb 40600 40601 :=
  OptReplay.advanceRup certDb 40600 [(21385,458), (37976,506), (28597,418), (38358,475), (40042,405), (27317,451), (21381,402), (2047,411), (24647,491), (25628,483), (16942,509), (40598,477), (1254,90), (22590,115), (40599,469), (1251,82), (16906,107), (17855,43), (26201,122), (35791,512)] (by decide +kernel)
private theorem r40601 : OptReplay.Span certDb 40601 40602 :=
  OptReplay.advanceRup certDb 40601 [(28597,418), (38358,475), (1254,90), (16942,509), (1251,82), (16906,107), (17855,43), (26201,122), (35791,512)] (by decide +kernel)
private theorem r40602 : OptReplay.Span certDb 40602 40603 :=
  OptReplay.advanceRup certDb 40602 [(34780,27), (19573,388), (35819,107), (1236,412), (40406,493), (1260,512)] (by decide +kernel)
private theorem r40603 : OptReplay.Span certDb 40603 40604 :=
  OptReplay.advanceRup certDb 40603 [(40600,460), (21385,458), (25628,483), (1257,98), (37976,506), (28597,418), (38358,475), (40042,405), (27317,451), (21381,402), (2047,411), (24647,491), (23491,443), (16942,509), (1254,90), (22590,115), (40601,468), (260,429), (1242,42), (40602,83), (22514,444), (34965,500), (38350,413), (37643,106), (23377,512)] (by decide +kernel)
private theorem r40604 : OptReplay.Span certDb 40604 40605 :=
  OptReplay.advanceRup certDb 40604 [(37976,506), (28597,418), (38358,475), (21385,458), (27317,451), (21381,402), (2047,411), (24647,491), (25628,483), (23491,443), (16942,509), (1257,98), (40600,460), (40603,476), (35907,413), (31547,501), (1236,26), (20104,445), (37614,115), (1138,75), (38657,83), (22518,512)] (by decide +kernel)
private theorem r40605 : OptReplay.Span certDb 40605 40606 :=
  OptReplay.advanceRup certDb 40605 [(22433,413), (1236,26), (19930,429), (2535,389), (28557,493), (1242,42), (36866,444), (40345,461), (1260,106), (16977,91), (17845,115), (31527,74), (1120,512)] (by decide +kernel)
private theorem r40606 : OptReplay.Span certDb 40606 40607 :=
  OptReplay.advanceRup certDb 40606 [(7561,506), (16942,509), (22433,413), (35059,453), (1236,26), (40605,469), (1251,82), (7533,388), (186,421), (38374,397), (25139,429), (1242,42), (19786,492), (2253,445), (85,501), (19793,461), (17844,115), (36014,512)] (by decide +kernel)
private theorem r40607 : OptReplay.Span certDb 40607 40608 :=
  OptReplay.advanceRup certDb 40607 [(25186,475), (23491,443), (25628,483), (24647,491), (19984,467), (27317,451), (7553,418), (22579,402), (2047,411), (40042,405), (40604,484), (40606,477), (1254,90), (35791,123), (7561,506), (16942,509), (37575,501), (27307,59), (21945,34), (7572,468), (1245,444), (35316,43), (24433,437), (37492,389), (34966,461), (37664,512)] (by decide +kernel)
private theorem r40608 : OptReplay.Span certDb 40608 40609 :=
  OptReplay.advanceRup certDb 40608 [(25186,475), (23491,443), (25628,483), (24647,491), (19984,467), (27317,451), (7553,418), (22579,402), (2047,411), (40042,405), (40604,484), (40606,477), (1254,90), (37905,75), (40607,27), (1236,412), (181,461), (31181,437), (8892,50), (1181,43), (38716,107), (1242,428), (1260,492), (2269,512)] (by decide +kernel)
private theorem r40609 : OptReplay.Span certDb 40609 40610 :=
  OptReplay.advanceRup certDb 40609 [(873,189), (783,253), (7387,196), (7424,212), (5865,512)] (by decide +kernel)
private theorem r40610 : OptReplay.Span certDb 40610 40611 :=
  OptReplay.advanceRup certDb 40610 [(869,205), (5878,157), (5841,229), (40354,512)] (by decide +kernel)
private theorem r40611 : OptReplay.Span certDb 40611 40612 :=
  OptReplay.advanceRup certDb 40611 [(723,291), (4419,275), (26894,267), (417,379), (25433,512)] (by decide +kernel)
private theorem r40612 : OptReplay.Span certDb 40612 40613 :=
  OptReplay.advanceRup certDb 40612 [(31446,395), (28597,418), (22389,458), (23485,451), (148,491), (38706,411), (14123,456), (7476,408), (21389,440), (3067,512)] (by decide +kernel)
private theorem r40613 : OptReplay.Span certDb 40613 40614 :=
  OptReplay.advanceRup certDb 40613 [(38362,427), (28597,418), (22399,402), (371,409), (3142,441), (38852,497), (358,425), (7476,410), (7488,296), (2057,499), (332,443), (441,377), (7522,368), (7500,312), (39917,512)] (by decide +kernel)
private theorem r40614 : OptReplay.Span certDb 40614 40615 :=
  OptReplay.advanceRup certDb 40614 [(28597,418), (22399,402), (22389,458), (2057,499), (32760,475), (14128,512)] (by decide +kernel)
private theorem r40615 : OptReplay.Span certDb 40615 40616 :=
  OptReplay.advanceRup certDb 40615 [(22399,402), (22389,458), (23737,313), (23531,353), (7500,442), (7518,482), (2608,512)] (by decide +kernel)
private theorem r40616 : OptReplay.Span certDb 40616 40617 :=
  OptReplay.advanceRup certDb 40616 [(626,345), (39013,288), (5062,512)] (by decide +kernel)
private theorem r40617 : OptReplay.Span certDb 40617 40618 :=
  OptReplay.advanceRup certDb 40617 [(754,257), (40616,337), (7510,464), (31752,512)] (by decide +kernel)
private theorem r40618 : OptReplay.Span certDb 40618 40619 :=
  OptReplay.advanceRup certDb 40618 [(32183,369), (4708,289), (40385,345), (31130,512)] (by decide +kernel)
private theorem r40619 : OptReplay.Span certDb 40619 40620 :=
  OptReplay.advanceRup certDb 40619 [(22389,458), (25628,499), (16942,509), (38350,501), (1263,114), (32168,475), (224,477), (1254,90), (31446,395), (28597,418), (38706,411), (148,491), (38362,427), (21868,467), (1242,42), (37482,492), (18544,75), (19539,51), (25259,512)] (by decide +kernel)
private theorem r40620 : OptReplay.Span certDb 40620 40621 :=
  OptReplay.advanceRup certDb 40620 [(22389,458), (22399,402), (2608,443), (25628,499), (148,491), (32168,475), (38362,427), (16942,509), (224,477), (38350,501), (17793,461), (40619,428), (2574,485), (25834,512)] (by decide +kernel)
private theorem r40621 : OptReplay.Span certDb 40621 40622 :=
  OptReplay.advanceRup certDb 40621 [(260,461), (19930,477), (25396,493), (7543,396), (1254,90), (1260,106), (22136,501), (6800,67), (1263,114), (20120,512)] (by decide +kernel)
private theorem r40622 : OptReplay.Span certDb 40622 40623 :=
  OptReplay.advanceRup certDb 40622 [(38362,427), (1242,42), (31446,395), (22389,458), (28597,418), (38706,411), (40620,413), (1236,26), (25628,499), (148,491), (32168,475), (21868,467), (16942,509), (1263,114), (23913,461), (17845,477), (37482,492), (19798,512)] (by decide +kernel)
private theorem r40623 : OptReplay.Span certDb 40623 40624 :=
  OptReplay.advanceRup certDb 40623 [(31446,395), (22389,458), (28597,418), (38706,411), (25628,499), (148,491), (32168,475), (38362,427), (40620,413), (1236,26), (40621,429), (1242,42), (40622,500), (27224,477), (38364,493), (22634,115), (1254,90), (1260,106), (35313,512)] (by decide +kernel)
private theorem r40624 : OptReplay.Span certDb 40624 40625 :=
  OptReplay.advanceRup certDb 40624 [(40349,493), (7555,476), (40345,461), (40152,512)] (by decide +kernel)
private theorem r40625 : OptReplay.Span certDb 40625 40626 :=
  OptReplay.advanceRup certDb 40625 [(878,233), (6018,169), (6015,185), (7393,512)] (by decide +kernel)
private theorem r40626 : OptReplay.Span certDb 40626 40627 :=
  OptReplay.advanceRup certDb 40626 [(942,217), (35389,209), (5768,241), (7421,512)] (by decide +kernel)
private theorem r40627 : OptReplay.Span certDb 40627 40628 :=
  OptReplay.advanceRup certDb 40627 [(23636,306), (1193,71), (7319,326), (631,343), (682,279), (38468,512)] (by decide +kernel)
private theorem r40628 : OptReplay.Span certDb 40628 40629 :=
  OptReplay.advanceRup certDb 40628 [(681,327), (4963,343), (3339,383), (38422,512)] (by decide +kernel)
private theorem r40629 : OptReplay.Span certDb 40629 40630 :=
  OptReplay.advanceRup certDb 40629 [(32168,475), (1254,90), (22389,458), (22399,402), (2608,443), (1245,58), (148,491), (16942,509), (35385,429), (184,485), (32654,501), (31525,115), (37158,512)] (by decide +kernel)
private theorem r40630 : OptReplay.Span certDb 40630 40631 :=
  OptReplay.advanceRup certDb 40630 [(7345,126), (7443,254), (37475,87), (40470,206), (5374,215), (1252,512)] (by decide +kernel)
private theorem r40631 : OptReplay.Span certDb 40631 40632 :=
  OptReplay.advanceRup certDb 40631 [(21868,467), (1251,82), (22389,458), (16942,509), (38485,115), (31330,512)] (by decide +kernel)
private theorem r40632 : OptReplay.Span certDb 40632 40633 :=
  OptReplay.advanceRup certDb 40632 [(35907,461), (37563,429), (40256,493), (38503,420), (24535,512)] (by decide +kernel)
private theorem r40633 : OptReplay.Span certDb 40633 40634 :=
  OptReplay.advanceRup certDb 40633 [(31446,395), (22389,458), (28597,418), (38706,411), (1236,412), (22399,402), (2608,443), (148,491), (32168,475), (38362,427), (21868,467), (1251,82), (40608,499), (16942,509), (40632,477), (1254,90), (37905,75), (38485,115), (40631,59), (38952,35), (1245,444), (38742,18), (323,437), (3013,461), (24046,51), (37771,512)] (by decide +kernel)
private theorem r40634 : OptReplay.Span certDb 40634 40635 :=
  OptReplay.advanceRup certDb 40634 [(21868,467), (1251,82), (31446,395), (28597,418), (22389,458), (16942,509), (148,491), (38706,411), (1236,412), (40633,453), (7533,388), (18389,397), (40440,421), (40406,493), (1260,106), (7542,500), (22665,115), (38717,19), (38742,445), (40559,429), (7563,512)] (by decide +kernel)
private theorem r40635 : OptReplay.Span certDb 40635 40636 :=
  OptReplay.advanceRup certDb 40635 [(23531,312), (4721,512)] (by decide +kernel)
private theorem r40636 : OptReplay.Span certDb 40636 40637 :=
  OptReplay.advanceRup certDb 40636 [(40348,492), (22389,458), (22399,402), (2608,443), (148,491), (32168,475), (28597,418), (16942,509), (27224,477), (93,437), (1950,461), (1885,429), (1254,90), (32674,10), (23328,512)] (by decide +kernel)
private theorem r40637 : OptReplay.Span certDb 40637 40638 :=
  OptReplay.advanceRup certDb 40637 [(38485,91), (26022,75), (22492,98), (38508,3), (37200,43), (34495,512)] (by decide +kernel)
private theorem r40638 : OptReplay.Span certDb 40638 40639 :=
  OptReplay.advanceRup certDb 40638 [(22389,458), (22399,402), (2608,443), (40634,468), (40623,445), (1245,58), (31446,395), (28597,418), (38706,411), (1236,412), (25628,499), (148,491), (32168,475), (16942,509), (40637,115), (1263,500), (27224,477), (1941,389), (25094,485), (26531,461), (40636,421), (1254,90), (40578,493), (21281,107), (1260,512)] (by decide +kernel)
private theorem r40639 : OptReplay.Span certDb 40639 40640 :=
  OptReplay.advanceRup certDb 40639 [(22389,458), (22399,402), (2608,443), (1245,58), (25628,499), (148,491), (32168,475), (16942,509), (27224,477), (1941,389), (26531,461), (40636,421), (1254,90), (40578,493), (1070,123), (1260,106), (31281,512)] (by decide +kernel)
private theorem r40640 : OptReplay.Span certDb 40640 40641 :=
  OptReplay.advanceRup certDb 40640 [(681,327), (554,359), (40628,311), (7319,70), (7336,102), (13971,118), (33608,127), (34982,63), (6510,23), (7345,382), (13961,286), (392,512)] (by decide +kernel)
private theorem r40641 : OptReplay.Span certDb 40641 40642 :=
  OptReplay.advanceRup certDb 40641 [(13961,286), (7288,30), (3313,343), (33612,87), (7328,512)] (by decide +kernel)
private theorem r40642 : OptReplay.Span certDb 40642 40643 :=
  OptReplay.advanceRup certDb 40642 [(13971,118), (1081,55), (7286,278), (40641,62), (34982,71), (7319,326), (23500,343), (40051,303), (7328,86), (7305,46), (24269,512)] (by decide +kernel)
private theorem r40643 : OptReplay.Span certDb 40643 40644 :=
  OptReplay.advanceRup certDb 40643 [(13971,118), (33608,127), (7345,382), (40642,22), (1087,87), (6510,71), (7328,342), (7319,326), (23500,512)] (by decide +kernel)
private theorem r40644 : OptReplay.Span certDb 40644 40645 :=
  OptReplay.advanceRup certDb 40644 [(3310,343), (3338,287), (7328,86), (7291,30), (6876,512)] (by decide +kernel)
private theorem r40645 : OptReplay.Span certDb 40645 40646 :=
  OptReplay.advanceRup certDb 40645 [(40644,383), (32038,366), (7345,126), (7459,286), (38454,327), (27855,94), (6259,71), (7319,512)] (by decide +kernel)
private theorem r40646 : OptReplay.Span certDb 40646 40647 :=
  OptReplay.advanceRup certDb 40646 [(7296,294), (40643,310), (719,303), (7305,46), (40645,23), (7286,278), (633,343), (720,287), (7328,86), (7291,30), (1169,79), (20164,95), (25625,111), (39247,512)] (by decide +kernel)
private theorem r40647 : OptReplay.Span certDb 40647 40648 :=
  OptReplay.advanceRup certDb 40647 [(552,311), (7286,278), (13961,286), (4563,512)] (by decide +kernel)
private theorem r40648 : OptReplay.Span certDb 40648 40649 :=
  OptReplay.advanceRup certDb 40648 [(7296,294), (40646,358), (552,311), (24430,327), (7319,70), (1107,111), (1128,79), (34982,63), (40647,22), (6510,119), (1170,87), (34277,31), (7328,342), (7291,286), (4521,335), (3270,383), (4528,303), (7345,126), (16608,54), (27855,94), (34820,512)] (by decide +kernel)
private theorem r40649 : OptReplay.Span certDb 40649 40650 :=
  OptReplay.advanceRup certDb 40649 [(1170,87), (7328,342), (3270,383), (4528,303), (7345,126), (7305,46), (19068,119), (19061,95), (7207,15), (38292,512)] (by decide +kernel)
private theorem r40650 : OptReplay.Span certDb 40650 40651 :=
  OptReplay.advanceRup certDb 40650 [(22751,331), (7296,294), (40640,263), (40648,103), (7336,358), (24430,327), (7319,70), (40649,23), (7286,278), (40647,62), (4530,343), (4193,367), (7328,86), (13985,78), (38550,512)] (by decide +kernel)
private theorem r40651 : OptReplay.Span certDb 40651 40652 :=
  OptReplay.advanceRup certDb 40651 [(39655,30), (7328,342), (39254,311), (4531,287), (13961,512)] (by decide +kernel)
private theorem r40652 : OptReplay.Span certDb 40652 40653 :=
  OptReplay.advanceRup certDb 40652 [(3530,379), (22674,346), (4371,339), (29171,355), (23636,306), (4876,315), (24540,275), (40651,86), (35793,127), (7345,382), (382,287), (3281,311), (37349,512)] (by decide +kernel)
private theorem r40653 : OptReplay.Span certDb 40653 40654 :=
  OptReplay.advanceRup certDb 40653 [(22674,346), (4371,339), (4411,323), (3530,379), (24540,275), (7286,278), (40652,62), (40627,263), (1193,71), (7319,326), (547,335), (28567,343), (4547,287), (4549,271), (7328,86), (17624,375), (38709,383), (37475,127), (7345,512)] (by decide +kernel)
private theorem r40654 : OptReplay.Span certDb 40654 40655 :=
  OptReplay.advanceRup certDb 40654 [(24431,263), (504,367), (547,335), (24430,295), (28567,279), (3773,375), (4524,311), (4525,303), (24292,270), (23500,383), (37994,287), (38027,31), (38014,512)] (by decide +kernel)
private theorem r40655 : OptReplay.Span certDb 40655 40656 :=
  OptReplay.advanceRup certDb 40655 [(25125,291), (751,283), (24540,275), (3530,379), (4411,323), (477,371), (22674,346), (4371,339), (23636,306), (4876,315), (32201,299), (29171,355), (40650,38), (40653,22), (35810,78), (36784,87), (34843,7), (40102,119), (7328,342), (40654,327), (7319,70), (38694,47), (28945,31), (7305,302), (7291,286), (4529,512)] (by decide +kernel)
private theorem r40656 : OptReplay.Span certDb 40656 40657 :=
  OptReplay.advanceRup certDb 40656 [(34845,47), (7305,302), (1131,71), (7319,326), (27225,7), (37699,111), (35810,78), (36784,87), (6910,15), (6878,63), (37792,31), (7328,342), (38945,383), (7291,286), (4218,367), (4957,319), (16607,512)] (by decide +kernel)
private theorem r40657 : OptReplay.Span certDb 40657 40658 :=
  OptReplay.advanceRup certDb 40657 [(3530,379), (22674,346), (4371,339), (29171,355), (32201,299), (23636,306), (4876,315), (477,371), (4411,323), (24540,275), (751,283), (25125,291), (1161,67), (1070,123), (1163,35), (23437,74), (1099,11), (6915,99), (7035,19), (7033,51), (6796,107), (32485,43), (40650,38), (40655,359), (7336,102), (1131,71), (34845,47), (7319,326), (7305,302), (40656,23), (7286,278), (37054,86), (40051,383), (37475,127), (7345,512)] (by decide +kernel)
private theorem r40658 : OptReplay.Span certDb 40658 40659 :=
  OptReplay.advanceRup certDb 40658 [(23775,375), (23663,334), (36031,512)] (by decide +kernel)
private theorem r40659 : OptReplay.Span certDb 40659 40660 :=
  OptReplay.advanceRup certDb 40659 [(40510,191), (1246,188), (38946,229), (871,237), (1258,230), (1261,238), (763,512)] (by decide +kernel)
private theorem r40660 : OptReplay.Span certDb 40660 40661 :=
  OptReplay.advanceRup certDb 40660 [(28486,483), (21382,410), (27317,426), (27415,467), (27344,498), (22749,395), (1233,18), (23190,35), (21284,501), (1239,420), (23601,445), (31259,58), (36916,461), (24803,83), (1251,468), (33885,397), (24488,485), (1257,98), (18482,491), (36813,512)] (by decide +kernel)
private theorem r40661 : OptReplay.Span certDb 40661 40662 :=
  OptReplay.advanceRup certDb 40661 [(3310,311), (23500,512)] (by decide +kernel)
private theorem r40662 : OptReplay.Span certDb 40662 40663 :=
  OptReplay.advanceRup certDb 40662 [(7312,306), (37349,512)] (by decide +kernel)
private theorem r40663 : OptReplay.Span certDb 40663 40664 :=
  OptReplay.advanceRup certDb 40663 [(35411,312), (3678,512)] (by decide +kernel)
private theorem r40664 : OptReplay.Span certDb 40664 40665 :=
  OptReplay.advanceRup certDb 40664 [(38017,369), (3711,281), (40663,353), (21389,410), (7518,482), (7479,288), (34672,443), (5059,313), (7500,512)] (by decide +kernel)
private theorem r40665 : OptReplay.Span certDb 40665 40666 :=
  OptReplay.advanceRup certDb 40665 [(445,257), (26532,512)] (by decide +kernel)
private theorem r40666 : OptReplay.Span certDb 40666 40667 :=
  OptReplay.advanceRup certDb 40666 [(861,239), (951,215), (988,191), (1246,188), (933,165), (40531,230), (1240,166), (891,512)] (by decide +kernel)
private theorem r40667 : OptReplay.Span certDb 40667 40668 :=
  OptReplay.advanceRup certDb 40667 [(1087,23), (38423,14), (6515,512)] (by decide +kernel)
private theorem r40668 : OptReplay.Span certDb 40668 40669 :=
  OptReplay.advanceRup certDb 40668 [(38064,51), (1121,107), (1191,43), (37210,91), (6401,123), (6942,19), (28449,67), (18102,58), (7329,82), (34477,512)] (by decide +kernel)
private theorem r40669 : OptReplay.Span certDb 40669 40670 :=
  OptReplay.advanceRup certDb 40669 [(24854,30), (6500,512)] (by decide +kernel)
private theorem r40670 : OptReplay.Span certDb 40670 40671 :=
  OptReplay.advanceRup certDb 40670 [(25619,378), (26894,363), (3597,275), (13950,512)] (by decide +kernel)
private theorem r40671 : OptReplay.Span certDb 40671 40672 :=
  OptReplay.advanceRup certDb 40671 [(7291,26), (7475,278), (40051,327), (7319,66), (37808,3), (7268,34), (7224,19), (7174,75), (7219,51), (7306,82), (16585,58), (31686,512)] (by decide +kernel)
private theorem r40672 : OptReplay.Span certDb 40672 40673 :=
  OptReplay.advanceRup certDb 40672 [(382,359), (3341,295), (3336,311), (7486,512)] (by decide +kernel)
private theorem r40673 : OptReplay.Span certDb 40673 40674 :=
  OptReplay.advanceRup certDb 40673 [(4783,351), (33838,512)] (by decide +kernel)
private theorem r40674 : OptReplay.Span certDb 40674 40675 :=
  OptReplay.advanceRup certDb 40674 [(37808,3), (6404,99), (23249,34), (6444,59), (37984,512)] (by decide +kernel)
private theorem r40675 : OptReplay.Span certDb 40675 40676 :=
  OptReplay.advanceRup certDb 40675 [(665,335), (512,367), (719,311), (28382,342), (31251,512)] (by decide +kernel)
private theorem r40676 : OptReplay.Span certDb 40676 40677 :=
  OptReplay.advanceRup certDb 40676 [(535,267), (476,371), (533,315), (7342,118), (7315,62), (26696,95), (23917,46), (1193,39), (7333,346), (6565,15), (13938,290), (4381,512)] (by decide +kernel)
private theorem r40677 : OptReplay.Span certDb 40677 40678 :=
  OptReplay.advanceRup certDb 40677 [(416,379), (37347,15), (25251,127), (6728,87), (13992,338), (4390,259), (3969,371), (7267,6), (7342,118), (6488,512)] (by decide +kernel)
private theorem r40678 : OptReplay.Span certDb 40678 40679 :=
  OptReplay.advanceRup certDb 40678 [(26696,95), (37511,79), (7199,31), (24374,512)] (by decide +kernel)
private theorem r40679 : OptReplay.Span certDb 40679 40680 :=
  OptReplay.advanceRup certDb 40679 [(1195,23), (19080,127), (6997,47), (37361,111), (7309,512)] (by decide +kernel)
private theorem r40680 : OptReplay.Span certDb 40680 40681 :=
  OptReplay.advanceRup certDb 40680 [(38969,291), (477,267), (13938,512)] (by decide +kernel)
private theorem r40681 : OptReplay.Span certDb 40681 40682 :=
  OptReplay.advanceRup certDb 40681 [(38647,58), (7270,26), (1211,512)] (by decide +kernel)
private theorem r40682 : OptReplay.Span certDb 40682 40683 :=
  OptReplay.advanceRup certDb 40682 [(382,287), (3277,311), (13961,512)] (by decide +kernel)
private theorem r40683 : OptReplay.Span certDb 40683 40684 :=
  OptReplay.advanceRup certDb 40683 [(56,497), (24984,457), (7522,498), (7508,458), (25628,512)] (by decide +kernel)
private theorem r40684 : OptReplay.Span certDb 40684 40685 :=
  OptReplay.advanceRup certDb 40684 [(36624,321), (21890,512)] (by decide +kernel)
private theorem r40685 : OptReplay.Span certDb 40685 40686 :=
  OptReplay.advanceRup certDb 40685 [(1190,51), (1138,99), (1211,59), (6824,107), (31865,115), (31184,512)] (by decide +kernel)
private theorem r40686 : OptReplay.Span certDb 40686 40687 :=
  OptReplay.advanceRup certDb 40686 [(2608,403), (22399,507), (34672,411), (2607,419), (148,491), (26809,475), (23491,499), (37572,468), (37576,26), (40685,19), (1233,404), (23291,476), (38348,445), (40166,493), (40153,512)] (by decide +kernel)
private theorem r40687 : OptReplay.Span certDb 40687 40688 :=
  OptReplay.advanceRup certDb 40687 [(40166,493), (40153,512)] (by decide +kernel)
private theorem r40688 : OptReplay.Span certDb 40688 40689 :=
  OptReplay.advanceRup certDb 40688 [(1145,79), (38123,46), (6983,23), (38119,512)] (by decide +kernel)
private theorem r40689 : OptReplay.Span certDb 40689 40690 :=
  OptReplay.advanceRup certDb 40689 [(23780,115), (6830,43), (7342,374), (7305,302), (3843,512)] (by decide +kernel)
private theorem r40690 : OptReplay.Span certDb 40690 40691 :=
  OptReplay.advanceRup certDb 40690 [(737,289), (5313,305), (754,265), (31774,337), (21379,432), (7460,392), (7510,464), (24030,512)] (by decide +kernel)
private theorem r40691 : OptReplay.Span certDb 40691 40692 :=
  OptReplay.advanceRup certDb 40691 [(446,377), (7510,336), (5061,313), (5065,305), (39962,369), (7500,440), (20215,329), (3138,425), (21391,512)] (by decide +kernel)
private theorem r40692 : OptReplay.Span certDb 40692 40693 :=
  OptReplay.advanceRup certDb 40692 [(31257,474), (36557,512)] (by decide +kernel)
private theorem r40693 : OptReplay.Span certDb 40693 40694 :=
  OptReplay.advanceRup certDb 40693 [(34865,98), (32039,66), (6618,512)] (by decide +kernel)
private theorem r40694 : OptReplay.Span certDb 40694 40695 :=
  OptReplay.advanceRup certDb 40694 [(631,343), (36312,335), (7496,512)] (by decide +kernel)
private theorem r40695 : OptReplay.Span certDb 40695 40696 :=
  OptReplay.advanceRup certDb 40695 [(36966,83), (7298,34), (7280,10), (31447,19), (21564,3), (7269,512)] (by decide +kernel)
private theorem r40696 : OptReplay.Span certDb 40696 40697 :=
  OptReplay.advanceRup certDb 40696 [(38489,306), (27312,512)] (by decide +kernel)
private theorem r40697 : OptReplay.Span certDb 40697 40698 :=
  OptReplay.advanceRup certDb 40697 [(39382,183), (814,151), (34017,231), (759,255), (33291,159), (7375,190), (39555,512)] (by decide +kernel)
private theorem r40698 : OptReplay.Span certDb 40698 40699 :=
  OptReplay.advanceRup certDb 40698 [(1711,409), (1710,441), (7546,512)] (by decide +kernel)
private theorem r40699 : OptReplay.Span certDb 40699 40700 :=
  OptReplay.advanceRup certDb 40699 [(27460,385), (31174,456), (31173,512)] (by decide +kernel)
private theorem r40700 : OptReplay.Span certDb 40700 40701 :=
  OptReplay.advanceRup certDb 40700 [(23761,129), (23899,512)] (by decide +kernel)
private theorem r40701 : OptReplay.Span certDb 40701 40702 :=
  OptReplay.advanceRup certDb 40701 [(963,213), (1252,214), (872,197), (874,189), (5880,165), (7387,220), (5879,173), (1240,166), (34359,126), (5943,175), (20166,47), (1243,512)] (by decide +kernel)
private theorem r40702 : OptReplay.Span certDb 40702 40703 :=
  OptReplay.advanceRup certDb 40702 [(963,213), (5880,165), (5879,173), (5842,229), (874,189), (872,197), (828,245), (1128,103), (1167,87), (1147,95), (1258,230), (1252,214), (37067,23), (40701,38), (1193,63), (6551,119), (33443,30), (39747,512)] (by decide +kernel)
private theorem r40703 : OptReplay.Span certDb 40703 40704 :=
  OptReplay.advanceRup certDb 40703 [(39757,135), (34277,118), (1193,63), (1151,95), (34974,87), (1088,55), (34525,127), (1246,190), (40402,143), (32964,246), (35146,512)] (by decide +kernel)
private theorem r40704 : OptReplay.Span certDb 40704 40705 :=
  OptReplay.advanceRup certDb 40704 [(890,159), (1237,30), (34277,118), (40703,39), (1240,166), (5939,215), (5948,191), (1252,86), (1246,62), (6538,512)] (by decide +kernel)
private theorem r40705 : OptReplay.Span certDb 40705 40706 :=
  OptReplay.advanceRup certDb 40705 [(872,197), (874,189), (5880,165), (7387,220), (963,213), (1019,157), (5427,253), (5842,229), (828,245), (34720,7), (1131,39), (34982,63), (1240,166), (1246,190), (30858,86), (35120,30), (37949,512)] (by decide +kernel)
private theorem r40706 : OptReplay.Span certDb 40706 40707 :=
  OptReplay.advanceRup certDb 40706 [(963,213), (1019,157), (5427,253), (5872,205), (5880,165), (5842,229), (874,189), (40702,79), (1249,206), (40705,103), (1258,230), (40704,110), (28772,63), (37347,15), (1246,190), (25251,127), (5948,167), (5931,223), (40096,247), (35446,87), (8904,512)] (by decide +kernel)
private theorem r40707 : OptReplay.Span certDb 40707 40708 :=
  OptReplay.advanceRup certDb 40707 [(1252,214), (34823,39), (5939,167), (1240,512)] (by decide +kernel)
private theorem r40708 : OptReplay.Span certDb 40708 40709 :=
  OptReplay.advanceRup certDb 40708 [(39757,135), (1249,206), (874,189), (872,197), (828,245), (7321,110), (1258,230), (888,199), (890,159), (1237,30), (40357,23), (40707,86), (38621,55), (23992,38), (37435,151), (7357,214), (35045,62), (5585,247), (35442,512)] (by decide +kernel)
private theorem r40709 : OptReplay.Span certDb 40709 40710 :=
  OptReplay.advanceRup certDb 40709 [(1133,55), (1135,7), (37949,87), (1252,214), (7272,22), (7308,46), (36450,118), (36441,512)] (by decide +kernel)
private theorem r40710 : OptReplay.Span certDb 40710 40711 :=
  OptReplay.advanceRup certDb 40710 [(1252,214), (35045,62), (6102,191), (37031,119), (28828,55), (34996,512)] (by decide +kernel)
private theorem r40711 : OptReplay.Span certDb 40711 40712 :=
  OptReplay.advanceRup certDb 40711 [(950,175), (5612,247), (1243,46), (1264,118), (6515,512)] (by decide +kernel)
private theorem r40712 : OptReplay.Span certDb 40712 40713 :=
  OptReplay.advanceRup certDb 40712 [(38423,14), (1090,39), (37000,512)] (by decide +kernel)
private theorem r40713 : OptReplay.Span certDb 40713 40714 :=
  OptReplay.advanceRup certDb 40713 [(40706,71), (872,197), (874,189), (5880,165), (7387,220), (963,213), (1019,157), (5427,253), (5872,205), (5879,173), (5842,229), (828,245), (1249,206), (40708,102), (40709,31), (1237,158), (890,231), (40710,86), (36947,23), (38423,14), (40688,95), (40711,215), (35639,239), (40712,119), (1264,246), (5626,151), (33799,38), (37429,512)] (by decide +kernel)
private theorem r40714 : OptReplay.Span certDb 40714 40715 :=
  OptReplay.advanceRup certDb 40714 [(1106,111), (1169,47), (24483,62), (37002,119), (6867,23), (1243,174), (6878,39), (7281,14), (1264,246), (1240,166), (6316,127), (5578,239), (17517,512)] (by decide +kernel)
private theorem r40715 : OptReplay.Span certDb 40715 40716 :=
  OptReplay.advanceRup certDb 40715 [(28826,63), (1264,246), (35045,207), (33359,512)] (by decide +kernel)
private theorem r40716 : OptReplay.Span certDb 40716 40717 :=
  OptReplay.advanceRup certDb 40716 [(40714,87), (1252,214), (40715,118), (40102,23), (36434,39), (1046,127), (35286,31), (7272,6), (1240,166), (32668,62), (6897,47), (35054,512)] (by decide +kernel)
private theorem r40717 : OptReplay.Span certDb 40717 40718 :=
  OptReplay.advanceRup certDb 40717 [(5842,229), (828,245), (872,197), (874,189), (5879,173), (5880,165), (5427,253), (1019,157), (963,213), (40706,71), (40713,78), (40716,103), (1258,230), (7387,220), (1252,214), (40701,38), (36429,95), (36434,119), (37067,23), (35856,512)] (by decide +kernel)
private theorem r40718 : OptReplay.Span certDb 40718 40719 :=
  OptReplay.advanceRup certDb 40718 [(874,189), (872,197), (828,245), (5842,229), (5879,173), (5880,165), (5427,253), (1019,157), (963,213), (40706,71), (40713,78), (40716,103), (1258,230), (40717,86), (1169,47), (37002,119), (38550,63), (1243,174), (1264,246), (1246,190), (5594,512)] (by decide +kernel)
private theorem r40719 : OptReplay.Span certDb 40719 40720 :=
  OptReplay.advanceRup certDb 40719 [(36812,489), (34728,449), (1690,481), (7566,512)] (by decide +kernel)
private theorem r40720 : OptReplay.Span certDb 40720 40721 :=
  OptReplay.advanceRup certDb 40720 [(23599,473), (1737,409), (7539,512)] (by decide +kernel)
private theorem r40721 : OptReplay.Span certDb 40721 40722 :=
  OptReplay.advanceRup certDb 40721 [(871,189), (868,205), (867,229), (5876,157), (5875,165), (5648,245), (5864,213), (7366,220), (37047,512)] (by decide +kernel)
private theorem r40722 : OptReplay.Span certDb 40722 40723 :=
  OptReplay.advanceRup certDb 40722 [(1167,71), (1169,47), (37002,119), (35813,23), (1243,174), (1264,246), (1234,150), (5624,207), (36953,39), (23989,62), (814,239), (39539,31), (38607,512)] (by decide +kernel)
private theorem r40723 : OptReplay.Span certDb 40723 40724 :=
  OptReplay.advanceRup certDb 40723 [(1264,246), (822,151), (1234,22), (37043,512)] (by decide +kernel)
private theorem r40724 : OptReplay.Span certDb 40724 40725 :=
  OptReplay.advanceRup certDb 40724 [(40721,197), (40610,173), (40722,87), (1252,214), (40723,118), (40102,23), (36434,39), (1234,150), (822,247), (36944,127), (36439,167), (8904,222), (37433,230), (5930,159), (5796,239), (6029,191), (37442,94), (1237,30), (38652,70), (1147,512)] (by decide +kernel)
private theorem r40725 : OptReplay.Span certDb 40725 40726 :=
  OptReplay.advanceRup certDb 40725 [(39757,135), (762,255), (5585,231), (5612,159), (7358,512)] (by decide +kernel)
private theorem r40726 : OptReplay.Span certDb 40726 40727 :=
  OptReplay.advanceRup certDb 40726 [(1252,214), (950,175), (1243,46), (40725,247), (1264,118), (32964,126), (36943,151), (1046,103), (1057,63), (1234,22), (40292,191), (1246,512)] (by decide +kernel)
private theorem r40727 : OptReplay.Span certDb 40727 40728 :=
  OptReplay.advanceRup certDb 40727 [(39628,213), (1264,118), (34619,95), (1048,127), (1087,23), (38393,7), (1234,150), (40712,103), (36951,39), (1258,230), (7273,30), (40359,111), (5949,191), (890,159), (30312,70), (38645,512)] (by decide +kernel)
private theorem r40728 : OptReplay.Span certDb 40728 40729 :=
  OptReplay.advanceRup certDb 40728 [(27843,489), (54,497), (7538,512)] (by decide +kernel)
private theorem r40729 : OptReplay.Span certDb 40729 40730 :=
  OptReplay.advanceRup certDb 40729 [(36449,221), (868,205), (5424,157), (7366,512)] (by decide +kernel)
private theorem r40730 : OptReplay.Span certDb 40730 40731 :=
  OptReplay.advanceRup certDb 40730 [(876,141), (40718,181), (828,245), (7386,228), (7380,416), (5847,157), (1753,409), (7376,512)] (by decide +kernel)
private theorem r40731 : OptReplay.Span certDb 40731 40732 :=
  OptReplay.advanceRup certDb 40731 [(6076,209), (6095,129), (7349,512)] (by decide +kernel)
private theorem r40732 : OptReplay.Span certDb 40732 40733 :=
  OptReplay.advanceRup certDb 40732 [(2633,449), (37919,465), (19407,512)] (by decide +kernel)
private theorem r40733 : OptReplay.Span certDb 40733 40734 :=
  OptReplay.advanceRup certDb 40733 [(324,405), (1517,389), (1494,469), (7533,512)] (by decide +kernel)
private theorem r40734 : OptReplay.Span certDb 40734 40735 :=
  OptReplay.advanceRup certDb 40734 [(868,205), (5876,157), (5875,165), (5648,245), (7415,200), (7376,152), (7380,160), (7438,240), (5766,512)] (by decide +kernel)
private theorem r40735 : OptReplay.Span certDb 40735 40736 :=
  OptReplay.advanceRup certDb 40735 [(5648,237), (5699,189), (7397,512)] (by decide +kernel)
private theorem r40736 : OptReplay.Span certDb 40736 40737 :=
  OptReplay.advanceRup certDb 40736 [(943,217), (36417,137), (14016,512)] (by decide +kernel)
private theorem r40737 : OptReplay.Span certDb 40737 40738 :=
  OptReplay.advanceRup certDb 40737 [(2655,417), (2094,497), (14045,512)] (by decide +kernel)
private theorem r40738 : OptReplay.Span certDb 40738 40739 :=
  OptReplay.advanceRup certDb 40738 [(369,401), (371,385), (296,433), (40482,449), (198,481), (36371,465), (7527,512)] (by decide +kernel)
private theorem r40739 : OptReplay.Span certDb 40739 40740 :=
  OptReplay.advanceRup certDb 40739 [(832,213), (5671,173), (7396,512)] (by decide +kernel)
private theorem r40740 : OptReplay.Span certDb 40740 40741 :=
  OptReplay.advanceRup certDb 40740 [(39757,135), (36948,167), (826,143), (5624,175), (7356,512)] (by decide +kernel)
private theorem r40741 : OptReplay.Span certDb 40741 40742 :=
  OptReplay.advanceRup certDb 40741 [(690,275), (527,363), (7286,278), (7339,366), (3255,512)] (by decide +kernel)
private theorem r40742 : OptReplay.Span certDb 40742 40743 :=
  OptReplay.advanceRup certDb 40742 [(21481,367), (552,295), (7339,362), (7296,290), (4399,512)] (by decide +kernel)
private theorem r40743 : OptReplay.Span certDb 40743 40744 :=
  OptReplay.advanceRup certDb 40743 [(739,295), (755,279), (7296,290), (7286,274), (23807,512)] (by decide +kernel)
private theorem r40744 : OptReplay.Span certDb 40744 40745 :=
  OptReplay.advanceRup certDb 40744 [(7360,264), (7278,266), (738,297), (673,299), (7488,512)] (by decide +kernel)
private theorem r40745 : OptReplay.Span certDb 40745 40746 :=
  OptReplay.advanceRup certDb 40745 [(28024,318), (34704,512)] (by decide +kernel)
private theorem r40746 : OptReplay.Span certDb 40746 40747 :=
  OptReplay.advanceRup certDb 40746 [(729,303), (739,295), (755,279), (35099,318), (32341,342), (7296,290), (7286,274), (4221,367), (4420,363), (7339,512)] (by decide +kernel)
private theorem r40747 : OptReplay.Span certDb 40747 40748 :=
  OptReplay.advanceRup certDb 40747 [(822,247), (1246,190), (35043,70), (34606,30), (6029,223), (6551,39), (33605,127), (19345,512)] (by decide +kernel)
private theorem r40748 : OptReplay.Span certDb 40748 40749 :=
  OptReplay.advanceRup certDb 40748 [(7272,6), (27225,103), (36429,95), (1090,15), (36984,127), (1217,47), (1088,55), (34831,31), (34094,512)] (by decide +kernel)
private theorem r40749 : OptReplay.Span certDb 40749 40750 :=
  OptReplay.advanceRup certDb 40749 [(5829,213), (1252,214), (5842,149), (5830,189), (1234,150), (37058,118), (822,247), (37059,111), (40747,62), (38710,71), (40748,39), (1240,166), (6035,223), (6115,175), (19345,126), (1243,46), (20166,512)] (by decide +kernel)
private theorem r40750 : OptReplay.Span certDb 40750 40751 :=
  OptReplay.advanceRup certDb 40750 [(40102,119), (1240,166), (24109,127), (5617,191), (7330,94), (1246,62), (39519,512)] (by decide +kernel)
private theorem r40751 : OptReplay.Span certDb 40751 40752 :=
  OptReplay.advanceRup certDb 40751 [(40102,119), (1264,246), (7153,15), (36459,142), (8883,238), (815,512)] (by decide +kernel)
private theorem r40752 : OptReplay.Span certDb 40752 40753 :=
  OptReplay.advanceRup certDb 40752 [(39757,135), (1246,190), (7357,198), (920,223), (860,239), (987,167), (8883,14), (8898,70), (38699,512)] (by decide +kernel)
private theorem r40753 : OptReplay.Span certDb 40753 40754 :=
  OptReplay.advanceRup certDb 40753 [(1264,246), (1246,190), (40752,150), (40740,207), (33360,512)] (by decide +kernel)
private theorem r40754 : OptReplay.Span certDb 40754 40755 :=
  OptReplay.advanceRup certDb 40754 [(40102,119), (1264,246), (40753,62), (28826,103), (39588,31), (1258,230), (1237,158), (35145,150), (5599,512)] (by decide +kernel)
private theorem r40755 : OptReplay.Span certDb 40755 40756 :=
  OptReplay.advanceRup certDb 40755 [(5849,189), (39639,165), (832,245), (40102,119), (1264,246), (40723,215), (40754,39), (1240,166), (24109,127), (817,231), (819,223), (24439,31), (35424,63), (1237,158), (1246,190), (5631,512)] (by decide +kernel)
private theorem r40756 : OptReplay.Span certDb 40756 40757 :=
  OptReplay.advanceRup certDb 40756 [(34185,231), (34606,30), (1258,102), (35879,512)] (by decide +kernel)
private theorem r40757 : OptReplay.Span certDb 40757 40758 :=
  OptReplay.advanceRup certDb 40757 [(38710,71), (33606,55), (1148,95), (35286,103), (18449,15), (33605,127), (23558,47), (38649,238), (33955,512)] (by decide +kernel)
private theorem r40758 : OptReplay.Span certDb 40758 40759 :=
  OptReplay.advanceRup certDb 40758 [(39382,183), (39639,165), (832,245), (37058,118), (37059,111), (5849,189), (1240,166), (36439,215), (40756,62), (40757,31), (1237,158), (6049,223), (5634,247), (6207,175), (5959,231), (7425,254), (40029,191), (7398,206), (5347,239), (40429,512)] (by decide +kernel)
private theorem r40759 : OptReplay.Span certDb 40759 40760 :=
  OptReplay.advanceRup certDb 40759 [(7413,236), (5849,189), (39639,165), (832,245), (36449,253), (40354,173), (37042,87), (40755,23), (1234,150), (37058,118), (37059,111), (40758,38), (6551,71), (40748,512)] (by decide +kernel)
private theorem r40760 : OptReplay.Span certDb 40760 40761 :=
  OptReplay.advanceRup certDb 40760 [(23791,70), (37054,103), (1193,63), (30860,512)] (by decide +kernel)
private theorem r40761 : OptReplay.Span certDb 40761 40762 :=
  OptReplay.advanceRup certDb 40761 [(646,339), (37923,291), (7328,342), (7296,294), (3310,383), (4222,367), (32038,512)] (by decide +kernel)
private theorem r40762 : OptReplay.Span certDb 40762 40763 :=
  OptReplay.advanceRup certDb 40762 [(33943,350), (34911,512)] (by decide +kernel)
private theorem r40763 : OptReplay.Span certDb 40763 40764 :=
  OptReplay.advanceRup certDb 40763 [(295,433), (34736,512)] (by decide +kernel)
private theorem r40764 : OptReplay.Span certDb 40764 40765 :=
  OptReplay.advanceRup certDb 40764 [(39757,135), (40740,151), (5620,199), (7357,512)] (by decide +kernel)
private theorem r40765 : OptReplay.Span certDb 40765 40766 :=
  OptReplay.advanceRup certDb 40765 [(6143,185), (6141,193), (7383,512)] (by decide +kernel)
private theorem r40766 : OptReplay.Span certDb 40766 40767 :=
  OptReplay.advanceRup certDb 40766 [(971,177), (5714,241), (5888,225), (7382,512)] (by decide +kernel)
private theorem r40767 : OptReplay.Span certDb 40767 40768 :=
  OptReplay.advanceRup certDb 40767 [(40712,103), (22384,512)] (by decide +kernel)
private theorem r40768 : OptReplay.Span certDb 40768 40769 :=
  OptReplay.advanceRup certDb 40768 [(1249,206), (1252,214), (36942,63), (6103,191), (1246,512)] (by decide +kernel)
private theorem r40769 : OptReplay.Span certDb 40769 40770 :=
  OptReplay.advanceRup certDb 40769 [(1249,206), (36947,87), (35810,39), (1252,214), (36942,63), (1240,166), (6101,191), (1246,512)] (by decide +kernel)
private theorem r40770 : OptReplay.Span certDb 40770 40771 :=
  OptReplay.advanceRup certDb 40770 [(40102,79), (36947,87), (26753,46), (1249,206), (1252,214), (36441,512)] (by decide +kernel)
private theorem r40771 : OptReplay.Span certDb 40771 40772 :=
  OptReplay.advanceRup certDb 40771 [(39382,183), (1249,206), (40725,247), (33742,231), (5808,191), (40351,30), (1246,62), (34111,55), (23558,70), (38602,7), (6565,15), (25084,103), (1193,39), (16471,512)] (by decide +kernel)
private theorem r40772 : OptReplay.Span certDb 40772 40773 :=
  OptReplay.advanceRup certDb 40772 [(1249,206), (915,223), (40771,239), (1261,110), (35708,103), (22804,39), (1045,127), (32399,54), (37406,94), (38055,512)] (by decide +kernel)
private theorem r40773 : OptReplay.Span certDb 40773 40774 :=
  OptReplay.advanceRup certDb 40773 [(1249,206), (40772,47), (7308,54), (1088,39), (1240,166), (6101,191), (1246,62), (37031,30), (34111,512)] (by decide +kernel)
private theorem r40774 : OptReplay.Span certDb 40774 40775 :=
  OptReplay.advanceRup certDb 40774 [(35843,98), (36321,512)] (by decide +kernel)
private theorem r40775 : OptReplay.Span certDb 40775 40776 :=
  OptReplay.advanceRup certDb 40775 [(19460,318), (4185,512)] (by decide +kernel)
private theorem r40776 : OptReplay.Span certDb 40776 40777 :=
  OptReplay.advanceRup certDb 40776 [(34710,263), (3246,383), (7459,512)] (by decide +kernel)
private theorem r40777 : OptReplay.Span certDb 40777 40778 :=
  OptReplay.advanceRup certDb 40777 [(26561,7), (1056,127), (7273,512)] (by decide +kernel)
private theorem r40778 : OptReplay.Span certDb 40778 40779 :=
  OptReplay.advanceRup certDb 40778 [(1067,123), (1138,75), (38657,83), (7328,342), (34710,263), (3246,383), (13940,2), (38655,18), (1228,512)] (by decide +kernel)
private theorem r40779 : OptReplay.Span certDb 40779 40780 :=
  OptReplay.advanceRup certDb 40779 [(1047,95), (38977,79), (6228,15), (7282,512)] (by decide +kernel)
private theorem r40780 : OptReplay.Span certDb 40780 40781 :=
  OptReplay.advanceRup certDb 40780 [(7270,122), (7280,74), (1074,59), (1063,83), (23967,512)] (by decide +kernel)
private theorem r40781 : OptReplay.Span certDb 40781 40782 :=
  OptReplay.advanceRup certDb 40781 [(37338,331), (427,299), (34781,283), (424,339), (39182,346), (5271,267), (24281,512)] (by decide +kernel)
private theorem r40782 : OptReplay.Span certDb 40782 40783 :=
  OptReplay.advanceRup certDb 40782 [(39382,183), (1258,230), (1249,204), (5468,181), (5455,213), (791,173), (16476,214), (822,247), (5945,167), (8895,512)] (by decide +kernel)
private theorem r40783 : OptReplay.Span certDb 40783 40784 :=
  OptReplay.advanceRup certDb 40783 [(3086,457), (3179,425), (7558,512)] (by decide +kernel)
private theorem r40784 : OptReplay.Span certDb 40784 40785 :=
  OptReplay.advanceRup certDb 40784 [(40203,476), (34305,512)] (by decide +kernel)
private theorem r40785 : OptReplay.Span certDb 40785 40786 :=
  OptReplay.advanceRup certDb 40785 [(36408,508), (40784,512)] (by decide +kernel)
private theorem r40786 : OptReplay.Span certDb 40786 40787 :=
  OptReplay.advanceRup certDb 40786 [(305,421), (28000,509), (40559,444), (3115,512)] (by decide +kernel)
private theorem r40787 : OptReplay.Span certDb 40787 40788 :=
  OptReplay.advanceRup certDb 40787 [(40157,405), (24221,501), (24511,512)] (by decide +kernel)
private theorem r40788 : OptReplay.Span certDb 40788 40789 :=
  OptReplay.advanceRup certDb 40788 [(39382,183), (656,337), (677,265), (24055,305), (539,361), (7420,342), (7360,270), (7401,310), (7435,366), (4222,512)] (by decide +kernel)
private theorem r40789 : OptReplay.Span certDb 40789 40790 :=
  OptReplay.advanceRup certDb 40789 [(34528,99), (36790,35), (28377,512)] (by decide +kernel)
private theorem r40790 : OptReplay.Span certDb 40790 40791 :=
  OptReplay.advanceRup certDb 40790 [(1075,27), (6448,51), (26064,512)] (by decide +kernel)
private theorem r40791 : OptReplay.Span certDb 40791 40792 :=
  OptReplay.advanceRup certDb 40791 [(7345,382), (35788,362), (708,315), (17188,346), (4884,283), (4885,275), (38080,323), (38237,287), (40671,512)] (by decide +kernel)
private theorem r40792 : OptReplay.Span certDb 40792 40793 :=
  OptReplay.advanceRup certDb 40792 [(3344,271), (3229,375), (40051,327), (38703,319), (7487,512)] (by decide +kernel)
private theorem r40793 : OptReplay.Span certDb 40793 40794 :=
  OptReplay.advanceRup certDb 40793 [(384,343), (7496,310), (7507,358), (3264,512)] (by decide +kernel)
private theorem r40794 : OptReplay.Span certDb 40794 40795 :=
  OptReplay.advanceRup certDb 40794 [(1013,145), (5890,233), (844,241), (7361,512)] (by decide +kernel)
private theorem r40795 : OptReplay.Span certDb 40795 40796 :=
  OptReplay.advanceRup certDb 40795 [(39757,135), (5342,255), (33742,231), (7358,512)] (by decide +kernel)
private theorem r40796 : OptReplay.Span certDb 40796 40797 :=
  OptReplay.advanceRup certDb 40796 [(4695,353), (37773,512)] (by decide +kernel)
private theorem r40797 : OptReplay.Span certDb 40797 40798 :=
  OptReplay.advanceRup certDb 40797 [(40796,345), (22758,377), (40635,337), (39277,512)] (by decide +kernel)
private theorem r40798 : OptReplay.Span certDb 40798 40799 :=
  OptReplay.advanceRup certDb 40798 [(39028,169), (39041,249), (7393,512)] (by decide +kernel)
private theorem r40799 : OptReplay.Span certDb 40799 40800 :=
  OptReplay.advanceRup certDb 40799 [(40470,206), (40393,143), (764,239), (7367,512)] (by decide +kernel)
private theorem r40800 : OptReplay.Span certDb 40800 40801 :=
  OptReplay.advanceRup certDb 40800 [(39382,183), (7375,190), (40470,206), (40393,143), (764,239), (36586,231), (5374,215), (39459,512)] (by decide +kernel)
private theorem r40801 : OptReplay.Span certDb 40801 40802 :=
  OptReplay.advanceRup certDb 40801 [(38747,257), (34686,304), (7449,352), (19541,361), (26477,313), (18545,297), (7490,512)] (by decide +kernel)
private theorem r40802 : OptReplay.Span certDb 40802 40803 :=
  OptReplay.advanceRup certDb 40802 [(39382,183), (39757,135), (7358,230), (7375,190), (920,223), (860,239), (987,167), (888,207), (5951,175), (7425,214), (39713,512)] (by decide +kernel)
private theorem r40803 : OptReplay.Span certDb 40803 40804 :=
  OptReplay.advanceRup certDb 40803 [(39757,135), (39382,183), (7358,230), (7375,190), (40802,246), (5591,512)] (by decide +kernel)
private theorem r40804 : OptReplay.Span certDb 40804 40805 :=
  OptReplay.advanceRup certDb 40804 [(7520,490), (28426,419), (7478,290), (572,355), (32405,275), (7504,330), (7470,402), (32739,283), (2393,411), (7476,512)] (by decide +kernel)
private theorem r40805 : OptReplay.Span certDb 40805 40806 :=
  OptReplay.advanceRup certDb 40805 [(115,481), (1625,449), (1635,385), (34903,512)] (by decide +kernel)
private theorem r40806 : OptReplay.Span certDb 40806 40807 :=
  OptReplay.advanceRup certDb 40806 [(33400,291), (32525,331), (7450,298), (7504,362), (532,512)] (by decide +kernel)
private theorem r40807 : OptReplay.Span certDb 40807 40808 :=
  OptReplay.advanceRup certDb 40807 [(39267,107), (1220,43), (7307,122), (23235,18), (35782,512)] (by decide +kernel)
private theorem r40808 : OptReplay.Span certDb 40808 40809 :=
  OptReplay.advanceRup certDb 40808 [(38472,278), (743,512)] (by decide +kernel)
private theorem r40809 : OptReplay.Span certDb 40809 40810 :=
  OptReplay.advanceRup certDb 40809 [(512,303), (3261,263), (27532,512)] (by decide +kernel)
private theorem r40810 : OptReplay.Span certDb 40810 40811 :=
  OptReplay.advanceRup certDb 40810 [(34364,374), (23500,343), (40808,287), (38056,279), (36025,335), (31783,512)] (by decide +kernel)
private theorem r40811 : OptReplay.Span certDb 40811 40812 :=
  OptReplay.advanceRup certDb 40811 [(31447,115), (35782,123), (7066,91), (7329,512)] (by decide +kernel)
private theorem r40812 : OptReplay.Span certDb 40812 40813 :=
  OptReplay.advanceRup certDb 40812 [(22942,403), (38348,405), (1233,18), (24824,509), (24256,475), (28597,507), (37976,426), (39800,459), (34250,491), (1239,420), (38744,501), (37049,461), (25132,477), (1248,74), (1254,90), (36196,107), (7035,59), (31036,11), (1260,492), (26608,115), (24934,396), (2320,512)] (by decide +kernel)
private theorem r40813 : OptReplay.Span certDb 40813 40814 :=
  OptReplay.advanceRup certDb 40813 [(7463,266), (17704,512)] (by decide +kernel)
private theorem r40814 : OptReplay.Span certDb 40814 40815 :=
  OptReplay.advanceRup certDb 40814 [(391,383), (27535,367), (5100,287), (4765,351), (35319,512)] (by decide +kernel)
private theorem r40815 : OptReplay.Span certDb 40815 40816 :=
  OptReplay.advanceRup certDb 40815 [(40807,35), (7298,90), (7297,114), (27222,512)] (by decide +kernel)
private theorem r40816 : OptReplay.Span certDb 40816 40817 :=
  OptReplay.advanceRup certDb 40816 [(40815,75), (7320,106), (7306,42), (6601,115), (39267,35), (7297,512)] (by decide +kernel)
private theorem r40817 : OptReplay.Span certDb 40817 40818 :=
  OptReplay.advanceRup certDb 40817 [(1079,119), (37699,39), (13971,512)] (by decide +kernel)
private theorem r40818 : OptReplay.Span certDb 40818 40819 :=
  OptReplay.advanceRup certDb 40818 [(39757,135), (858,175), (1243,172), (7356,166), (5571,247), (5816,191), (5799,223), (1264,244), (1246,188), (1255,220), (5679,512)] (by decide +kernel)
private theorem r40819 : OptReplay.Span certDb 40819 40820 :=
  OptReplay.advanceRup certDb 40819 [(39018,221), (873,189), (39020,191), (1246,512)] (by decide +kernel)
private theorem r40820 : OptReplay.Span certDb 40820 40821 :=
  OptReplay.advanceRup certDb 40820 [(7524,504), (7502,320), (31043,473), (34562,257), (7551,416), (22360,512)] (by decide +kernel)
private theorem r40821 : OptReplay.Span certDb 40821 40822 :=
  OptReplay.advanceRup certDb 40821 [(22360,378), (362,385), (1693,481), (1753,409), (21421,512)] (by decide +kernel)
private theorem r40822 : OptReplay.Span certDb 40822 40823 :=
  OptReplay.advanceRup certDb 40822 [(33575,329), (40298,512)] (by decide +kernel)
private theorem r40823 : OptReplay.Span certDb 40823 40824 :=
  OptReplay.advanceRup certDb 40823 [(27843,481), (32086,409), (21388,512)] (by decide +kernel)
private theorem r40824 : OptReplay.Span certDb 40824 40825 :=
  OptReplay.advanceRup certDb 40824 [(31926,337), (20216,345), (7511,512)] (by decide +kernel)
private theorem r40825 : OptReplay.Span certDb 40825 40826 :=
  OptReplay.advanceRup certDb 40825 [(7511,344), (40570,281), (25212,512)] (by decide +kernel)
private theorem r40826 : OptReplay.Span certDb 40826 40827 :=
  OptReplay.advanceRup certDb 40826 [(25243,280), (624,512)] (by decide +kernel)
private theorem r40827 : OptReplay.Span certDb 40827 40828 :=
  OptReplay.advanceRup certDb 40827 [(7524,504), (296,409), (39226,473), (31175,393), (21388,480), (16954,512)] (by decide +kernel)
private theorem r40828 : OptReplay.Span certDb 40828 40829 :=
  OptReplay.advanceRup certDb 40828 [(31369,465), (34728,449), (40827,457), (40719,401), (7527,384), (40728,481), (24397,409), (21388,512)] (by decide +kernel)
private theorem r40829 : OptReplay.Span certDb 40829 40830 :=
  OptReplay.advanceRup certDb 40829 [(31212,306), (37926,512)] (by decide +kernel)
private theorem r40830 : OptReplay.Span certDb 40830 40831 :=
  OptReplay.advanceRup certDb 40830 [(17288,289), (7447,512)] (by decide +kernel)
private theorem r40831 : OptReplay.Span certDb 40831 40832 :=
  OptReplay.advanceRup certDb 40831 [(7520,362), (14123,330), (527,512)] (by decide +kernel)
private theorem r40832 : OptReplay.Span certDb 40832 40833 :=
  OptReplay.advanceRup certDb 40832 [(25203,331), (39180,315), (20473,363), (7492,512)] (by decide +kernel)
private theorem r40833 : OptReplay.Span certDb 40833 40834 :=
  OptReplay.advanceRup certDb 40833 [(31774,304), (5065,512)] (by decide +kernel)
private theorem r40834 : OptReplay.Span certDb 40834 40835 :=
  OptReplay.advanceRup certDb 40834 [(23620,369), (662,337), (4937,345), (7511,512)] (by decide +kernel)
private theorem r40835 : OptReplay.Span certDb 40835 40836 :=
  OptReplay.advanceRup certDb 40835 [(5231,299), (569,355), (3489,379), (4051,307), (23912,283), (37518,512)] (by decide +kernel)
private theorem r40836 : OptReplay.Span certDb 40836 40837 :=
  OptReplay.advanceRup certDb 40836 [(31071,306), (23914,266), (5271,512)] (by decide +kernel)
private theorem r40837 : OptReplay.Span certDb 40837 40838 :=
  OptReplay.advanceRup certDb 40837 [(7520,488), (23570,402), (19967,467), (32678,395), (7510,464), (7460,392), (1654,505), (31805,512)] (by decide +kernel)
private theorem r40838 : OptReplay.Span certDb 40838 40839 :=
  OptReplay.advanceRup certDb 40838 [(38893,448), (33474,473), (14110,416), (22421,401), (1664,489), (14095,512)] (by decide +kernel)
private theorem r40839 : OptReplay.Span certDb 40839 40840 :=
  OptReplay.advanceRup certDb 40839 [(7516,472), (36798,433), (2818,465), (21379,304), (14128,368), (499,512)] (by decide +kernel)
private theorem r40840 : OptReplay.Span certDb 40840 40841 :=
  OptReplay.advanceRup certDb 40840 [(168,489), (358,385), (40839,344), (625,265), (25215,369), (31843,497), (14095,400), (3149,449), (2977,465), (34740,433), (36019,377), (21379,304), (7524,506), (4896,337), (21868,467), (7510,512)] (by decide +kernel)
private theorem r40841 : OptReplay.Span certDb 40841 40842 :=
  OptReplay.advanceRup certDb 40841 [(36762,384), (34930,512)] (by decide +kernel)
private theorem r40842 : OptReplay.Span certDb 40842 40843 :=
  OptReplay.advanceRup certDb 40842 [(5062,337), (25755,512)] (by decide +kernel)
private theorem r40843 : OptReplay.Span certDb 40843 40844 :=
  OptReplay.advanceRup certDb 40843 [(34663,375), (38539,295), (3283,359), (7486,512)] (by decide +kernel)
private theorem r40844 : OptReplay.Span certDb 40844 40845 :=
  OptReplay.advanceRup certDb 40844 [(37780,3), (35840,123), (7336,358), (13940,382), (7270,26), (3273,303), (1227,19), (34942,43), (7305,512)] (by decide +kernel)
private theorem r40845 : OptReplay.Span certDb 40845 40846 :=
  OptReplay.advanceRup certDb 40845 [(37780,3), (1138,75), (28409,59), (23542,512)] (by decide +kernel)
private theorem r40846 : OptReplay.Span certDb 40846 40847 :=
  OptReplay.advanceRup certDb 40846 [(20405,79), (7282,94), (26696,63), (1151,39), (40679,7), (7271,512)] (by decide +kernel)
private theorem r40847 : OptReplay.Span certDb 40847 40848 :=
  OptReplay.advanceRup certDb 40847 [(39810,500), (40440,421), (37476,429), (324,405), (288,413), (23830,493), (25889,477), (1957,397), (180,485), (93,469), (38386,512)] (by decide +kernel)
private theorem r40848 : OptReplay.Span certDb 40848 40849 :=
  OptReplay.advanceRup certDb 40848 [(40008,22), (6295,512)] (by decide +kernel)
private theorem r40849 : OptReplay.Span certDb 40849 40850 :=
  OptReplay.advanceRup certDb 40849 [(665,303), (507,367), (38056,279), (33952,263), (23667,319), (23990,512)] (by decide +kernel)
private theorem r40850 : OptReplay.Span certDb 40850 40851 :=
  OptReplay.advanceRup certDb 40850 [(24480,259), (36523,512)] (by decide +kernel)
private theorem r40851 : OptReplay.Span certDb 40851 40852 :=
  OptReplay.advanceRup certDb 40851 [(39422,351), (553,287), (28691,335), (7333,94), (35644,279), (38277,15), (27799,118), (6477,31), (6473,79), (16572,512)] (by decide +kernel)
private theorem r40852 : OptReplay.Span certDb 40852 40853 :=
  OptReplay.advanceRup certDb 40852 [(416,363), (7339,110), (37795,31), (1106,79), (426,283), (7282,94), (39303,119), (27799,278), (743,287), (23641,382), (3294,351), (16572,512)] (by decide +kernel)
private theorem r40853 : OptReplay.Span certDb 40853 40854 :=
  OptReplay.advanceRup certDb 40853 [(7280,26), (37271,42), (40852,18), (40320,512)] (by decide +kernel)
private theorem r40854 : OptReplay.Span certDb 40854 40855 :=
  OptReplay.advanceRup certDb 40854 [(7280,26), (37271,42), (34780,99), (416,363), (7339,110), (426,283), (7464,330), (1106,79), (37795,31), (40853,327), (25330,287), (7507,358), (16572,350), (39422,512)] (by decide +kernel)
private theorem r40855 : OptReplay.Span certDb 40855 40856 :=
  OptReplay.advanceRup certDb 40855 [(7280,26), (37271,42), (1072,123), (34780,99), (40320,19), (416,363), (7339,110), (38508,3), (426,283), (7464,330), (40488,339), (40850,355), (40854,103), (7336,358), (39422,351), (23553,263), (40851,342), (7333,94), (35644,279), (3269,383), (27799,118), (13940,30), (6477,512)] (by decide +kernel)
private theorem r40856 : OptReplay.Span certDb 40856 40857 :=
  OptReplay.advanceRup certDb 40856 [(552,295), (39422,351), (7296,38), (7333,94), (35644,279), (37786,79), (7286,22), (35810,512)] (by decide +kernel)
private theorem r40857 : OptReplay.Span certDb 40857 40858 :=
  OptReplay.advanceRup certDb 40857 [(416,363), (7339,110), (426,283), (7464,330), (40488,339), (40850,355), (3586,323), (7280,26), (37271,42), (34780,99), (40320,19), (7320,66), (32727,114), (6648,35), (40855,291), (33502,275), (7451,258), (40856,359), (7336,102), (1106,79), (37795,31), (37699,39), (23547,63), (7282,94), (7271,6), (7296,294), (38488,54), (39303,119), (6904,23), (5294,279), (35794,512)] (by decide +kernel)
private theorem r40858 : OptReplay.Span certDb 40858 40859 :=
  OptReplay.advanceRup certDb 40858 [(1178,43), (25699,18), (38743,26), (1211,59), (6430,123), (7307,512)] (by decide +kernel)
private theorem r40859 : OptReplay.Span certDb 40859 40860 :=
  OptReplay.advanceRup certDb 40859 [(38508,3), (40858,75), (7280,26), (37271,42), (23629,59), (34780,99), (40320,19), (416,363), (7339,110), (426,283), (7464,330), (40488,339), (40850,355), (3586,323), (40857,14), (37347,71), (38277,95), (1080,119), (17282,7), (34737,55), (7333,350), (593,287), (21315,319), (40019,263), (39422,359), (36789,382), (7267,258), (32494,31), (3294,279), (40781,307), (13959,512)] (by decide +kernel)
private theorem r40860 : OptReplay.Span certDb 40860 40861 :=
  OptReplay.advanceRup certDb 40860 [(416,363), (7339,110), (38508,3), (426,283), (7464,330), (40488,339), (40850,355), (40858,75), (7280,26), (37271,42), (34780,99), (40320,19), (7320,66), (32727,114), (6648,35), (40859,334), (25333,326), (5093,295), (628,343), (28691,359), (587,351), (5085,279), (7336,102), (7333,94), (37699,39), (38277,15), (39303,119), (7296,290), (27799,512)] (by decide +kernel)
private theorem r40861 : OptReplay.Span certDb 40861 40862 :=
  OptReplay.advanceRup certDb 40861 [(38508,3), (1101,115), (1182,51), (37859,34), (38686,74), (34681,11), (40858,512)] (by decide +kernel)
private theorem r40862 : OptReplay.Span certDb 40862 40863 :=
  OptReplay.advanceRup certDb 40862 [(39382,183), (39757,135), (21047,512)] (by decide +kernel)
private theorem r40863 : OptReplay.Span certDb 40863 40864 :=
  OptReplay.advanceRup certDb 40863 [(39382,183), (39757,135), (20910,512)] (by decide +kernel)
private theorem r40864 : OptReplay.Span certDb 40864 40865 :=
  OptReplay.advanceRup certDb 40864 [(39382,183), (39757,135), (20912,512)] (by decide +kernel)
private theorem r40865 : OptReplay.Span certDb 40865 40866 :=
  OptReplay.advanceRup certDb 40865 [(39382,183), (39757,135), (20929,512)] (by decide +kernel)
private theorem r40866 : OptReplay.Span certDb 40866 40867 :=
  OptReplay.advanceRup certDb 40866 [(39382,183), (39757,135), (20931,512)] (by decide +kernel)
private theorem r40867 : OptReplay.Span certDb 40867 40868 :=
  OptReplay.advanceRup certDb 40867 [(39382,183), (39757,135), (20934,512)] (by decide +kernel)
private theorem r40868 : OptReplay.Span certDb 40868 40869 :=
  OptReplay.advanceRup certDb 40868 [(39382,183), (39757,135), (20935,512)] (by decide +kernel)
private theorem r40869 : OptReplay.Span certDb 40869 40870 :=
  OptReplay.advanceRup certDb 40869 [(39382,183), (39757,135), (20938,512)] (by decide +kernel)
private theorem r40870 : OptReplay.Span certDb 40870 40871 :=
  OptReplay.advanceRup certDb 40870 [(39382,183), (39757,135), (20982,512)] (by decide +kernel)
private theorem r40871 : OptReplay.Span certDb 40871 40872 :=
  OptReplay.advanceRup certDb 40871 [(39382,183), (39757,135), (20983,512)] (by decide +kernel)
private theorem r40872 : OptReplay.Span certDb 40872 40873 :=
  OptReplay.advanceRup certDb 40872 [(39382,183), (39757,135), (20985,512)] (by decide +kernel)
private theorem r40873 : OptReplay.Span certDb 40873 40874 :=
  OptReplay.advanceRup certDb 40873 [(39382,183), (39757,135), (20993,512)] (by decide +kernel)
private theorem r40874 : OptReplay.Span certDb 40874 40875 :=
  OptReplay.advanceRup certDb 40874 [(39382,183), (39757,135), (20994,512)] (by decide +kernel)
private theorem r40875 : OptReplay.Span certDb 40875 40876 :=
  OptReplay.advanceRup certDb 40875 [(39382,183), (39757,135), (20996,512)] (by decide +kernel)
private theorem r40876 : OptReplay.Span certDb 40876 40877 :=
  OptReplay.advanceRup certDb 40876 [(39382,183), (39757,135), (21036,512)] (by decide +kernel)
private theorem r40877 : OptReplay.Span certDb 40877 40878 :=
  OptReplay.advanceRup certDb 40877 [(39382,183), (39757,135), (21037,512)] (by decide +kernel)
private theorem r40878 : OptReplay.Span certDb 40878 40879 :=
  OptReplay.advanceRup certDb 40878 [(39382,183), (39757,135), (21040,512)] (by decide +kernel)
private theorem r40879 : OptReplay.Span certDb 40879 40880 :=
  OptReplay.advanceRup certDb 40879 [(39382,183), (39757,135), (21077,512)] (by decide +kernel)
private theorem r40880 : OptReplay.Span certDb 40880 40881 :=
  OptReplay.advanceRup certDb 40880 [(39382,183), (39757,135), (21078,512)] (by decide +kernel)
private theorem r40881 : OptReplay.Span certDb 40881 40882 :=
  OptReplay.advanceRup certDb 40881 [(39382,183), (39757,135), (21079,512)] (by decide +kernel)
private theorem r40882 : OptReplay.Span certDb 40882 40883 :=
  OptReplay.advanceRup certDb 40882 [(39382,183), (39757,135), (21080,512)] (by decide +kernel)
private theorem r40883 : OptReplay.Span certDb 40883 40884 :=
  OptReplay.advanceRup certDb 40883 [(39382,183), (39757,135), (21082,512)] (by decide +kernel)
private theorem r40884 : OptReplay.Span certDb 40884 40885 :=
  OptReplay.advanceRup certDb 40884 [(39382,183), (39757,135), (21083,512)] (by decide +kernel)
private theorem r40885 : OptReplay.Span certDb 40885 40886 :=
  OptReplay.advanceRup certDb 40885 [(39382,183), (39757,135), (21085,512)] (by decide +kernel)
private theorem r40886 : OptReplay.Span certDb 40886 40887 :=
  OptReplay.advanceRup certDb 40886 [(39382,183), (39757,135), (21086,512)] (by decide +kernel)
private theorem r40887 : OptReplay.Span certDb 40887 40888 :=
  OptReplay.advanceRup certDb 40887 [(39382,183), (39757,135), (21089,512)] (by decide +kernel)
private theorem r40888 : OptReplay.Span certDb 40888 40889 :=
  OptReplay.advanceRup certDb 40888 [(39382,183), (39757,135), (21090,512)] (by decide +kernel)
private theorem r40889 : OptReplay.Span certDb 40889 40890 :=
  OptReplay.advanceRup certDb 40889 [(39382,183), (39757,135), (21095,512)] (by decide +kernel)
private theorem r40890 : OptReplay.Span certDb 40890 40891 :=
  OptReplay.advanceRup certDb 40890 [(39382,183), (39757,135), (21098,512)] (by decide +kernel)
private theorem r40891 : OptReplay.Span certDb 40891 40892 :=
  OptReplay.advanceRup certDb 40891 [(39382,183), (39757,135), (21100,512)] (by decide +kernel)
private theorem r40892 : OptReplay.Span certDb 40892 40893 :=
  OptReplay.advanceRup certDb 40892 [(39382,183), (39757,135), (21101,512)] (by decide +kernel)
private theorem r40893 : OptReplay.Span certDb 40893 40894 :=
  OptReplay.advanceRup certDb 40893 [(39382,183), (39757,135), (21111,512)] (by decide +kernel)
private theorem r40894 : OptReplay.Span certDb 40894 40895 :=
  OptReplay.advanceRup certDb 40894 [(39382,183), (39757,135), (21112,512)] (by decide +kernel)
private theorem r40895 : OptReplay.Span certDb 40895 40896 :=
  OptReplay.advanceRup certDb 40895 [(39382,183), (39757,135), (21114,512)] (by decide +kernel)
private theorem r40896 : OptReplay.Span certDb 40896 40897 :=
  OptReplay.advanceRup certDb 40896 [(39382,183), (39757,135), (21115,512)] (by decide +kernel)
private theorem r40897 : OptReplay.Span certDb 40897 40898 :=
  OptReplay.advanceRup certDb 40897 [(39382,183), (39757,135), (21124,512)] (by decide +kernel)
private theorem r40898 : OptReplay.Span certDb 40898 40899 :=
  OptReplay.advanceRup certDb 40898 [(39382,183), (39757,135), (21125,512)] (by decide +kernel)
private theorem r40899 : OptReplay.Span certDb 40899 40900 :=
  OptReplay.advanceRup certDb 40899 [(39382,183), (39757,135), (21127,512)] (by decide +kernel)
private theorem r40900 : OptReplay.Span certDb 40900 40901 :=
  OptReplay.advanceRup certDb 40900 [(39382,183), (39757,135), (21128,512)] (by decide +kernel)
private theorem r40901 : OptReplay.Span certDb 40901 40902 :=
  OptReplay.advanceRup certDb 40901 [(39382,183), (39757,135), (21142,512)] (by decide +kernel)
private theorem r40902 : OptReplay.Span certDb 40902 40903 :=
  OptReplay.advanceRup certDb 40902 [(39382,183), (39757,135), (21144,512)] (by decide +kernel)
private theorem r40903 : OptReplay.Span certDb 40903 40904 :=
  OptReplay.advanceRup certDb 40903 [(39382,183), (39757,135), (21146,512)] (by decide +kernel)
private theorem r40904 : OptReplay.Span certDb 40904 40905 :=
  OptReplay.advanceRup certDb 40904 [(39382,183), (39757,135), (21147,512)] (by decide +kernel)
private theorem r40905 : OptReplay.Span certDb 40905 40906 :=
  OptReplay.advanceRup certDb 40905 [(39382,183), (39757,135), (21148,512)] (by decide +kernel)
private theorem r40906 : OptReplay.Span certDb 40906 40907 :=
  OptReplay.advanceRup certDb 40906 [(39382,183), (39757,135), (21149,512)] (by decide +kernel)
private theorem r40907 : OptReplay.Span certDb 40907 40908 :=
  OptReplay.advanceRup certDb 40907 [(39382,183), (39757,135), (21179,512)] (by decide +kernel)
private theorem r40908 : OptReplay.Span certDb 40908 40909 :=
  OptReplay.advanceRup certDb 40908 [(39382,183), (39757,135), (21181,512)] (by decide +kernel)
private theorem r40909 : OptReplay.Span certDb 40909 40910 :=
  OptReplay.advanceRup certDb 40909 [(39382,183), (39757,135), (21183,512)] (by decide +kernel)
private theorem r40910 : OptReplay.Span certDb 40910 40911 :=
  OptReplay.advanceRup certDb 40910 [(39382,183), (39757,135), (21185,512)] (by decide +kernel)
private theorem r40911 : OptReplay.Span certDb 40911 40912 :=
  OptReplay.advanceRup certDb 40911 [(39382,183), (39757,135), (21197,512)] (by decide +kernel)
private theorem r40912 : OptReplay.Span certDb 40912 40913 :=
  OptReplay.advanceRup certDb 40912 [(39382,183), (39757,135), (21198,512)] (by decide +kernel)
private theorem r40913 : OptReplay.Span certDb 40913 40914 :=
  OptReplay.advanceRup certDb 40913 [(39382,183), (39757,135), (21201,512)] (by decide +kernel)
private theorem r40914 : OptReplay.Span certDb 40914 40915 :=
  OptReplay.advanceRup certDb 40914 [(39382,183), (39757,135), (21211,512)] (by decide +kernel)
private theorem r40915 : OptReplay.Span certDb 40915 40916 :=
  OptReplay.advanceRup certDb 40915 [(39382,183), (39757,135), (21212,512)] (by decide +kernel)
private theorem r40916 : OptReplay.Span certDb 40916 40917 :=
  OptReplay.advanceRup certDb 40916 [(39382,183), (39757,135), (21214,512)] (by decide +kernel)
private theorem r40917 : OptReplay.Span certDb 40917 40918 :=
  OptReplay.advanceRup certDb 40917 [(39382,183), (39757,135), (21231,512)] (by decide +kernel)
private theorem r40918 : OptReplay.Span certDb 40918 40919 :=
  OptReplay.advanceRup certDb 40918 [(39382,183), (39757,135), (21232,512)] (by decide +kernel)
private theorem r40919 : OptReplay.Span certDb 40919 40920 :=
  OptReplay.advanceRup certDb 40919 [(39382,183), (39757,135), (21234,512)] (by decide +kernel)
private theorem r40920 : OptReplay.Span certDb 40920 40921 :=
  OptReplay.advanceRup certDb 40920 [(39382,183), (39757,135), (21240,512)] (by decide +kernel)
private theorem r40921 : OptReplay.Span certDb 40921 40922 :=
  OptReplay.advanceRup certDb 40921 [(39382,183), (39757,135), (21241,512)] (by decide +kernel)
private theorem r40922 : OptReplay.Span certDb 40922 40923 :=
  OptReplay.advanceRup certDb 40922 [(39382,183), (39757,135), (21244,512)] (by decide +kernel)
private theorem r40923 : OptReplay.Span certDb 40923 40924 :=
  OptReplay.advanceRup certDb 40923 [(39382,183), (39757,135), (20924,512)] (by decide +kernel)
private theorem r40924 : OptReplay.Span certDb 40924 40925 :=
  OptReplay.advanceRup certDb 40924 [(39382,183), (39757,135), (20925,512)] (by decide +kernel)
private theorem r40925 : OptReplay.Span certDb 40925 40926 :=
  OptReplay.advanceRup certDb 40925 [(39382,183), (39757,135), (20927,512)] (by decide +kernel)
private theorem r40926 : OptReplay.Span certDb 40926 40927 :=
  OptReplay.advanceRup certDb 40926 [(39382,183), (39757,135), (20928,512)] (by decide +kernel)
private theorem r40927 : OptReplay.Span certDb 40927 40928 :=
  OptReplay.advanceRup certDb 40927 [(39382,183), (39757,135), (20966,512)] (by decide +kernel)
private theorem r40928 : OptReplay.Span certDb 40928 40929 :=
  OptReplay.advanceRup certDb 40928 [(39382,183), (39757,135), (20967,512)] (by decide +kernel)
private theorem r40929 : OptReplay.Span certDb 40929 40930 :=
  OptReplay.advanceRup certDb 40929 [(39382,183), (39757,135), (20969,512)] (by decide +kernel)
private theorem r40930 : OptReplay.Span certDb 40930 40931 :=
  OptReplay.advanceRup certDb 40930 [(39382,183), (39757,135), (20970,512)] (by decide +kernel)
private theorem r40931 : OptReplay.Span certDb 40931 40932 :=
  OptReplay.advanceRup certDb 40931 [(39382,183), (39757,135), (20971,512)] (by decide +kernel)
private theorem r40932 : OptReplay.Span certDb 40932 40933 :=
  OptReplay.advanceRup certDb 40932 [(39382,183), (39757,135), (20981,512)] (by decide +kernel)
private theorem r40933 : OptReplay.Span certDb 40933 40934 :=
  OptReplay.advanceRup certDb 40933 [(39382,183), (39757,135), (21019,512)] (by decide +kernel)
private theorem r40934 : OptReplay.Span certDb 40934 40935 :=
  OptReplay.advanceRup certDb 40934 [(39382,183), (39757,135), (21022,512)] (by decide +kernel)
private theorem r40935 : OptReplay.Span certDb 40935 40936 :=
  OptReplay.advanceRup certDb 40935 [(39382,183), (39757,135), (21023,512)] (by decide +kernel)
private theorem r40936 : OptReplay.Span certDb 40936 40937 :=
  OptReplay.advanceRup certDb 40936 [(39382,183), (39757,135), (21024,512)] (by decide +kernel)
private theorem r40937 : OptReplay.Span certDb 40937 40938 :=
  OptReplay.advanceRup certDb 40937 [(39382,183), (39757,135), (21027,512)] (by decide +kernel)
private theorem r40938 : OptReplay.Span certDb 40938 40939 :=
  OptReplay.advanceRup certDb 40938 [(39382,183), (39757,135), (21028,512)] (by decide +kernel)
private theorem r40939 : OptReplay.Span certDb 40939 40940 :=
  OptReplay.advanceRup certDb 40939 [(39382,183), (39757,135), (21029,512)] (by decide +kernel)
private theorem r40940 : OptReplay.Span certDb 40940 40941 :=
  OptReplay.advanceRup certDb 40940 [(39382,183), (39757,135), (21081,512)] (by decide +kernel)
private theorem r40941 : OptReplay.Span certDb 40941 40942 :=
  OptReplay.advanceRup certDb 40941 [(39382,183), (39757,135), (21084,512)] (by decide +kernel)
private theorem r40942 : OptReplay.Span certDb 40942 40943 :=
  OptReplay.advanceRup certDb 40942 [(39382,183), (39757,135), (21099,512)] (by decide +kernel)
private theorem r40943 : OptReplay.Span certDb 40943 40944 :=
  OptReplay.advanceRup certDb 40943 [(39382,183), (39757,135), (21102,512)] (by decide +kernel)
private theorem r40944 : OptReplay.Span certDb 40944 40945 :=
  OptReplay.advanceRup certDb 40944 [(39382,183), (39757,135), (21123,512)] (by decide +kernel)
private theorem r40945 : OptReplay.Span certDb 40945 40946 :=
  OptReplay.advanceRup certDb 40945 [(39382,183), (39757,135), (21126,512)] (by decide +kernel)
private theorem r40946 : OptReplay.Span certDb 40946 40947 :=
  OptReplay.advanceRup certDb 40946 [(39382,183), (39757,135), (21129,512)] (by decide +kernel)
private theorem r40947 : OptReplay.Span certDb 40947 40948 :=
  OptReplay.advanceRup certDb 40947 [(39382,183), (39757,135), (21130,512)] (by decide +kernel)
private theorem r40948 : OptReplay.Span certDb 40948 40949 :=
  OptReplay.advanceRup certDb 40948 [(39382,183), (39757,135), (21131,512)] (by decide +kernel)
private theorem r40949 : OptReplay.Span certDb 40949 40950 :=
  OptReplay.advanceRup certDb 40949 [(39382,183), (39757,135), (21177,512)] (by decide +kernel)
private theorem r40950 : OptReplay.Span certDb 40950 40951 :=
  OptReplay.advanceRup certDb 40950 [(39382,183), (39757,135), (21178,512)] (by decide +kernel)
private theorem r40951 : OptReplay.Span certDb 40951 40952 :=
  OptReplay.advanceRup certDb 40951 [(39382,183), (39757,135), (21180,512)] (by decide +kernel)
private theorem r40952 : OptReplay.Span certDb 40952 40953 :=
  OptReplay.advanceRup certDb 40952 [(39382,183), (39757,135), (21182,512)] (by decide +kernel)
private theorem r40953 : OptReplay.Span certDb 40953 40954 :=
  OptReplay.advanceRup certDb 40953 [(39382,183), (39757,135), (21191,512)] (by decide +kernel)
private theorem r40954 : OptReplay.Span certDb 40954 40955 :=
  OptReplay.advanceRup certDb 40954 [(39382,183), (39757,135), (21192,512)] (by decide +kernel)
private theorem r40955 : OptReplay.Span certDb 40955 40956 :=
  OptReplay.advanceRup certDb 40955 [(39382,183), (39757,135), (21193,512)] (by decide +kernel)
private theorem r40956 : OptReplay.Span certDb 40956 40957 :=
  OptReplay.advanceRup certDb 40956 [(39382,183), (39757,135), (21199,512)] (by decide +kernel)
private theorem r40957 : OptReplay.Span certDb 40957 40958 :=
  OptReplay.advanceRup certDb 40957 [(39382,183), (39757,135), (21200,512)] (by decide +kernel)
private theorem r40958 : OptReplay.Span certDb 40958 40959 :=
  OptReplay.advanceRup certDb 40958 [(39382,183), (39757,135), (21202,512)] (by decide +kernel)
private theorem r40959 : OptReplay.Span certDb 40959 40960 :=
  OptReplay.advanceRup certDb 40959 [(39382,183), (39757,135), (21226,512)] (by decide +kernel)
private theorem r40960 : OptReplay.Span certDb 40960 40961 :=
  OptReplay.advanceRup certDb 40960 [(39382,183), (39757,135), (21227,512)] (by decide +kernel)
private theorem r40961 : OptReplay.Span certDb 40961 40962 :=
  OptReplay.advanceRup certDb 40961 [(39382,183), (39757,135), (21228,512)] (by decide +kernel)
private theorem r40962 : OptReplay.Span certDb 40962 40963 :=
  OptReplay.advanceRup certDb 40962 [(39382,183), (39757,135), (21233,512)] (by decide +kernel)
private theorem r40963 : OptReplay.Span certDb 40963 40964 :=
  OptReplay.advanceRup certDb 40963 [(39382,183), (39757,135), (21235,512)] (by decide +kernel)
private theorem r40964 : OptReplay.Span certDb 40964 40965 :=
  OptReplay.advanceRup certDb 40964 [(39382,183), (39757,135), (21092,512)] (by decide +kernel)
private theorem r40965 : OptReplay.Span certDb 40965 40966 :=
  OptReplay.advanceRup certDb 40965 [(39382,183), (39757,135), (21093,512)] (by decide +kernel)
private theorem r40966 : OptReplay.Span certDb 40966 40967 :=
  OptReplay.advanceRup certDb 40966 [(39382,183), (39757,135), (21097,512)] (by decide +kernel)
private theorem r40967 : OptReplay.Span certDb 40967 40968 :=
  OptReplay.advanceRup certDb 40967 [(39382,183), (39757,135), (21143,512)] (by decide +kernel)
private theorem r40968 : OptReplay.Span certDb 40968 40969 :=
  OptReplay.advanceRup certDb 40968 [(39382,183), (39757,135), (21203,512)] (by decide +kernel)
private theorem r40969 : OptReplay.Span certDb 40969 40970 :=
  OptReplay.advanceRup certDb 40969 [(39382,183), (39757,135), (20973,512)] (by decide +kernel)
private theorem r40970 : OptReplay.Span certDb 40970 40971 :=
  OptReplay.advanceRup certDb 40970 [(39382,183), (39757,135), (20974,512)] (by decide +kernel)
private theorem r40971 : OptReplay.Span certDb 40971 40972 :=
  OptReplay.advanceRup certDb 40971 [(39382,183), (39757,135), (20976,512)] (by decide +kernel)
private theorem r40972 : OptReplay.Span certDb 40972 40973 :=
  OptReplay.advanceRup certDb 40972 [(39382,183), (39757,135), (20977,512)] (by decide +kernel)
private theorem r40973 : OptReplay.Span certDb 40973 40974 :=
  OptReplay.advanceRup certDb 40973 [(39382,183), (39757,135), (20978,512)] (by decide +kernel)
private theorem r40974 : OptReplay.Span certDb 40974 40975 :=
  OptReplay.advanceRup certDb 40974 [(39382,183), (39757,135), (21031,512)] (by decide +kernel)
private theorem r40975 : OptReplay.Span certDb 40975 40976 :=
  OptReplay.advanceRup certDb 40975 [(39382,183), (39757,135), (21032,512)] (by decide +kernel)
private theorem r40976 : OptReplay.Span certDb 40976 40977 :=
  OptReplay.advanceRup certDb 40976 [(39382,183), (39757,135), (21034,512)] (by decide +kernel)
private theorem r40977 : OptReplay.Span certDb 40977 40978 :=
  OptReplay.advanceRup certDb 40977 [(39382,183), (39757,135), (21035,512)] (by decide +kernel)
private theorem r40978 : OptReplay.Span certDb 40978 40979 :=
  OptReplay.advanceRup certDb 40978 [(39382,183), (39757,135), (21060,512)] (by decide +kernel)
private theorem r40979 : OptReplay.Span certDb 40979 40980 :=
  OptReplay.advanceRup certDb 40979 [(39382,183), (39757,135), (21063,512)] (by decide +kernel)
private theorem r40980 : OptReplay.Span certDb 40980 40981 :=
  OptReplay.advanceRup certDb 40980 [(39382,183), (39757,135), (21064,512)] (by decide +kernel)
private theorem r40981 : OptReplay.Span certDb 40981 40982 :=
  OptReplay.advanceRup certDb 40981 [(39382,183), (39757,135), (21065,512)] (by decide +kernel)
private theorem r40982 : OptReplay.Span certDb 40982 40983 :=
  OptReplay.advanceRup certDb 40982 [(39382,183), (39757,135), (21068,512)] (by decide +kernel)
private theorem r40983 : OptReplay.Span certDb 40983 40984 :=
  OptReplay.advanceRup certDb 40983 [(39382,183), (39757,135), (21069,512)] (by decide +kernel)
private theorem r40984 : OptReplay.Span certDb 40984 40985 :=
  OptReplay.advanceRup certDb 40984 [(39382,183), (39757,135), (21070,512)] (by decide +kernel)
private theorem r40985 : OptReplay.Span certDb 40985 40986 :=
  OptReplay.advanceRup certDb 40985 [(39382,183), (39757,135), (21105,512)] (by decide +kernel)
private theorem r40986 : OptReplay.Span certDb 40986 40987 :=
  OptReplay.advanceRup certDb 40986 [(39382,183), (39757,135), (21107,512)] (by decide +kernel)
private theorem r40987 : OptReplay.Span certDb 40987 40988 :=
  OptReplay.advanceRup certDb 40987 [(39382,183), (39757,135), (21110,512)] (by decide +kernel)
private theorem r40988 : OptReplay.Span certDb 40988 40989 :=
  OptReplay.advanceRup certDb 40988 [(39382,183), (39757,135), (21136,512)] (by decide +kernel)
private theorem r40989 : OptReplay.Span certDb 40989 40990 :=
  OptReplay.advanceRup certDb 40989 [(39382,183), (39757,135), (21139,512)] (by decide +kernel)
private theorem r40990 : OptReplay.Span certDb 40990 40991 :=
  OptReplay.advanceRup certDb 40990 [(39382,183), (39757,135), (21158,512)] (by decide +kernel)
private theorem r40991 : OptReplay.Span certDb 40991 40992 :=
  OptReplay.advanceRup certDb 40991 [(39382,183), (39757,135), (21161,512)] (by decide +kernel)
private theorem r40992 : OptReplay.Span certDb 40992 40993 :=
  OptReplay.advanceRup certDb 40992 [(39382,183), (39757,135), (21162,512)] (by decide +kernel)
private theorem r40993 : OptReplay.Span certDb 40993 40994 :=
  OptReplay.advanceRup certDb 40993 [(39382,183), (39757,135), (21165,512)] (by decide +kernel)
private theorem r40994 : OptReplay.Span certDb 40994 40995 :=
  OptReplay.advanceRup certDb 40994 [(39382,183), (39757,135), (21194,512)] (by decide +kernel)
private theorem r40995 : OptReplay.Span certDb 40995 40996 :=
  OptReplay.advanceRup certDb 40995 [(39382,183), (39757,135), (21195,512)] (by decide +kernel)
private theorem r40996 : OptReplay.Span certDb 40996 40997 :=
  OptReplay.advanceRup certDb 40996 [(39382,183), (39757,135), (21196,512)] (by decide +kernel)
private theorem r40997 : OptReplay.Span certDb 40997 40998 :=
  OptReplay.advanceRup certDb 40997 [(39382,183), (39757,135), (21206,512)] (by decide +kernel)
private theorem r40998 : OptReplay.Span certDb 40998 40999 :=
  OptReplay.advanceRup certDb 40998 [(39382,183), (39757,135), (21207,512)] (by decide +kernel)
private theorem r40999 : OptReplay.Span certDb 40999 41000 :=
  OptReplay.advanceRup certDb 40999 [(39382,183), (39757,135), (21209,512)] (by decide +kernel)
private theorem r41000 : OptReplay.Span certDb 41000 41001 :=
  OptReplay.advanceRup certDb 41000 [(39382,183), (39757,135), (21210,512)] (by decide +kernel)
private theorem r41001 : OptReplay.Span certDb 41001 41002 :=
  OptReplay.advanceRup certDb 41001 [(39382,183), (39757,135), (21229,512)] (by decide +kernel)
private theorem r41002 : OptReplay.Span certDb 41002 41003 :=
  OptReplay.advanceRup certDb 41002 [(39382,183), (39757,135), (21230,512)] (by decide +kernel)
private theorem r41003 : OptReplay.Span certDb 41003 41004 :=
  OptReplay.advanceRup certDb 41003 [(39382,183), (39757,135), (21237,512)] (by decide +kernel)
private theorem r41004 : OptReplay.Span certDb 41004 41005 :=
  OptReplay.advanceRup certDb 41004 [(39382,183), (39757,135), (21239,512)] (by decide +kernel)
private theorem r41005 : OptReplay.Span certDb 41005 41006 :=
  OptReplay.advanceRup certDb 41005 [(39382,183), (39757,135), (21257,512)] (by decide +kernel)
private theorem r41006 : OptReplay.Span certDb 41006 41007 :=
  OptReplay.advanceRup certDb 41006 [(39382,183), (39757,135), (21258,512)] (by decide +kernel)
private theorem r41007 : OptReplay.Span certDb 41007 41008 :=
  OptReplay.advanceRup certDb 41007 [(39382,183), (39757,135), (21259,512)] (by decide +kernel)
private theorem r41008 : OptReplay.Span certDb 41008 41009 :=
  OptReplay.advanceRup certDb 41008 [(39382,183), (39757,135), (21261,512)] (by decide +kernel)
private theorem r41009 : OptReplay.Span certDb 41009 41010 :=
  OptReplay.advanceRup certDb 41009 [(39382,183), (39757,135), (21264,512)] (by decide +kernel)
private theorem r41010 : OptReplay.Span certDb 41010 41011 :=
  OptReplay.advanceRup certDb 41010 [(39382,183), (39757,135), (20987,512)] (by decide +kernel)
private theorem r41011 : OptReplay.Span certDb 41011 41012 :=
  OptReplay.advanceRup certDb 41011 [(39382,183), (39757,135), (20988,512)] (by decide +kernel)
private theorem r41012 : OptReplay.Span certDb 41012 41013 :=
  OptReplay.advanceRup certDb 41012 [(39382,183), (39757,135), (20990,512)] (by decide +kernel)
private theorem r41013 : OptReplay.Span certDb 41013 41014 :=
  OptReplay.advanceRup certDb 41013 [(39382,183), (39757,135), (21042,512)] (by decide +kernel)
private theorem r41014 : OptReplay.Span certDb 41014 41015 :=
  OptReplay.advanceRup certDb 41014 [(39382,183), (39757,135), (21044,512)] (by decide +kernel)
private theorem r41015 : OptReplay.Span certDb 41015 41016 :=
  OptReplay.advanceRup certDb 41015 [(39382,183), (39757,135), (21071,512)] (by decide +kernel)
private theorem r41016 : OptReplay.Span certDb 41016 41017 :=
  OptReplay.advanceRup certDb 41016 [(39382,183), (39757,135), (21073,512)] (by decide +kernel)
private theorem r41017 : OptReplay.Span certDb 41017 41018 :=
  OptReplay.advanceRup certDb 41017 [(39382,183), (39757,135), (21074,512)] (by decide +kernel)
private theorem r41018 : OptReplay.Span certDb 41018 41019 :=
  OptReplay.advanceRup certDb 41018 [(39382,183), (39757,135), (21106,512)] (by decide +kernel)
private theorem r41019 : OptReplay.Span certDb 41019 41020 :=
  OptReplay.advanceRup certDb 41019 [(39382,183), (39757,135), (21109,512)] (by decide +kernel)
private theorem r41020 : OptReplay.Span certDb 41020 41021 :=
  OptReplay.advanceRup certDb 41020 [(39382,183), (39757,135), (21118,512)] (by decide +kernel)
private theorem r41021 : OptReplay.Span certDb 41021 41022 :=
  OptReplay.advanceRup certDb 41021 [(39382,183), (39757,135), (21121,512)] (by decide +kernel)
private theorem r41022 : OptReplay.Span certDb 41022 41023 :=
  OptReplay.advanceRup certDb 41022 [(39382,183), (39757,135), (21134,512)] (by decide +kernel)
private theorem r41023 : OptReplay.Span certDb 41023 41024 :=
  OptReplay.advanceRup certDb 41023 [(39382,183), (39757,135), (21135,512)] (by decide +kernel)
private theorem r41024 : OptReplay.Span certDb 41024 41025 :=
  OptReplay.advanceRup certDb 41024 [(39382,183), (39757,135), (21138,512)] (by decide +kernel)
private theorem r41025 : OptReplay.Span certDb 41025 41026 :=
  OptReplay.advanceRup certDb 41025 [(39382,183), (39757,135), (21152,512)] (by decide +kernel)
private theorem r41026 : OptReplay.Span certDb 41026 41027 :=
  OptReplay.advanceRup certDb 41026 [(39382,183), (39757,135), (21156,512)] (by decide +kernel)
private theorem r41027 : OptReplay.Span certDb 41027 41028 :=
  OptReplay.advanceRup certDb 41027 [(39382,183), (39757,135), (21160,512)] (by decide +kernel)
private theorem r41028 : OptReplay.Span certDb 41028 41029 :=
  OptReplay.advanceRup certDb 41028 [(39382,183), (39757,135), (21164,512)] (by decide +kernel)
private theorem r41029 : OptReplay.Span certDb 41029 41030 :=
  OptReplay.advanceRup certDb 41029 [(39382,183), (39757,135), (21169,512)] (by decide +kernel)
private theorem r41030 : OptReplay.Span certDb 41030 41031 :=
  OptReplay.advanceRup certDb 41030 [(39382,183), (39757,135), (21170,512)] (by decide +kernel)
private theorem r41031 : OptReplay.Span certDb 41031 41032 :=
  OptReplay.advanceRup certDb 41031 [(39382,183), (39757,135), (21174,512)] (by decide +kernel)
private theorem r41032 : OptReplay.Span certDb 41032 41033 :=
  OptReplay.advanceRup certDb 41032 [(39382,183), (39757,135), (21175,512)] (by decide +kernel)
private theorem r41033 : OptReplay.Span certDb 41033 41034 :=
  OptReplay.advanceRup certDb 41033 [(39382,183), (39757,135), (21216,512)] (by decide +kernel)
private theorem r41034 : OptReplay.Span certDb 41034 41035 :=
  OptReplay.advanceRup certDb 41034 [(39382,183), (39757,135), (21217,512)] (by decide +kernel)
private theorem r41035 : OptReplay.Span certDb 41035 41036 :=
  OptReplay.advanceRup certDb 41035 [(39382,183), (39757,135), (21219,512)] (by decide +kernel)
private theorem r41036 : OptReplay.Span certDb 41036 41037 :=
  OptReplay.advanceRup certDb 41036 [(39382,183), (39757,135), (21246,512)] (by decide +kernel)
private theorem r41037 : OptReplay.Span certDb 41037 41038 :=
  OptReplay.advanceRup certDb 41037 [(39382,183), (39757,135), (21248,512)] (by decide +kernel)
private theorem r41038 : OptReplay.Span certDb 41038 41039 :=
  OptReplay.advanceRup certDb 41038 [(39382,183), (39757,135), (21265,512)] (by decide +kernel)
private theorem r41039 : OptReplay.Span certDb 41039 41040 :=
  OptReplay.advanceRup certDb 41039 [(39382,183), (39757,135), (21267,512)] (by decide +kernel)
private theorem r41040 : OptReplay.Span certDb 41040 41041 :=
  OptReplay.advanceRup certDb 41040 [(39382,183), (39757,135), (21268,512)] (by decide +kernel)
private theorem r41041 : OptReplay.Span certDb 41041 41042 :=
  OptReplay.advanceRup certDb 41041 [(39382,183), (39757,135), (21096,512)] (by decide +kernel)
private theorem r41042 : OptReplay.Span certDb 41042 41043 :=
  OptReplay.advanceRup certDb 41042 [(39382,183), (39757,135), (20979,512)] (by decide +kernel)
private theorem r41043 : OptReplay.Span certDb 41043 41044 :=
  OptReplay.advanceRup certDb 41043 [(39382,183), (39757,135), (20980,512)] (by decide +kernel)
private theorem r41044 : OptReplay.Span certDb 41044 41045 :=
  OptReplay.advanceRup certDb 41044 [(39382,183), (39757,135), (20943,512)] (by decide +kernel)
private theorem r41045 : OptReplay.Span certDb 41045 41046 :=
  OptReplay.advanceRup certDb 41045 [(39382,183), (39757,135), (20944,512)] (by decide +kernel)
private theorem r41046 : OptReplay.Span certDb 41046 41047 :=
  OptReplay.advanceRup certDb 41046 [(39382,183), (39757,135), (20946,512)] (by decide +kernel)
private theorem r41047 : OptReplay.Span certDb 41047 41048 :=
  OptReplay.advanceRup certDb 41047 [(39382,183), (39757,135), (20947,512)] (by decide +kernel)
private theorem r41048 : OptReplay.Span certDb 41048 41049 :=
  OptReplay.advanceRup certDb 41048 [(39382,183), (39757,135), (20948,512)] (by decide +kernel)
private theorem r41049 : OptReplay.Span certDb 41049 41050 :=
  OptReplay.advanceRup certDb 41049 [(39382,183), (39757,135), (20999,512)] (by decide +kernel)
private theorem r41050 : OptReplay.Span certDb 41050 41051 :=
  OptReplay.advanceRup certDb 41050 [(39382,183), (39757,135), (21001,512)] (by decide +kernel)
private theorem r41051 : OptReplay.Span certDb 41051 41052 :=
  OptReplay.advanceRup certDb 41051 [(39382,183), (39757,135), (21050,512)] (by decide +kernel)
private theorem r41052 : OptReplay.Span certDb 41052 41053 :=
  OptReplay.advanceRup certDb 41052 [(39382,183), (39757,135), (21053,512)] (by decide +kernel)
private theorem r41053 : OptReplay.Span certDb 41053 41054 :=
  OptReplay.advanceRup certDb 41053 [(39382,183), (39757,135), (20888,512)] (by decide +kernel)
private theorem r41054 : OptReplay.Span certDb 41054 41055 :=
  OptReplay.advanceRup certDb 41054 [(39382,183), (39757,135), (20889,512)] (by decide +kernel)
private theorem r41055 : OptReplay.Span certDb 41055 41056 :=
  OptReplay.advanceRup certDb 41055 [(39382,183), (39757,135), (20899,512)] (by decide +kernel)
private theorem r41056 : OptReplay.Span certDb 41056 41057 :=
  OptReplay.advanceRup certDb 41056 [(39382,183), (39757,135), (20900,512)] (by decide +kernel)
private theorem r41057 : OptReplay.Span certDb 41057 41058 :=
  OptReplay.advanceRup certDb 41057 [(39382,183), (39757,135), (20901,512)] (by decide +kernel)
private theorem r41058 : OptReplay.Span certDb 41058 41059 :=
  OptReplay.advanceRup certDb 41058 [(39382,183), (39757,135), (20906,512)] (by decide +kernel)
private theorem r41059 : OptReplay.Span certDb 41059 41060 :=
  OptReplay.advanceRup certDb 41059 [(39382,183), (39757,135), (20907,512)] (by decide +kernel)
private theorem r41060 : OptReplay.Span certDb 41060 41061 :=
  OptReplay.advanceRup certDb 41060 [(39382,183), (39757,135), (20908,512)] (by decide +kernel)
private theorem r41061 : OptReplay.Span certDb 41061 41062 :=
  OptReplay.advanceRup certDb 41061 [(39382,183), (39757,135), (20957,512)] (by decide +kernel)
private theorem r41062 : OptReplay.Span certDb 41062 41063 :=
  OptReplay.advanceRup certDb 41062 [(39382,183), (39757,135), (20958,512)] (by decide +kernel)
private theorem r41063 : OptReplay.Span certDb 41063 41064 :=
  OptReplay.advanceRup certDb 41063 [(39382,183), (39757,135), (20962,512)] (by decide +kernel)
private theorem r41064 : OptReplay.Span certDb 41064 41065 :=
  OptReplay.advanceRup certDb 41064 [(39382,183), (39757,135), (21008,512)] (by decide +kernel)
private theorem r41065 : OptReplay.Span certDb 41065 41066 :=
  OptReplay.advanceRup certDb 41065 [(39382,183), (39757,135), (21010,512)] (by decide +kernel)
private theorem r41066 : OptReplay.Span certDb 41066 41067 :=
  OptReplay.advanceRup certDb 41066 [(39382,183), (39757,135), (21015,512)] (by decide +kernel)
private theorem r41067 : OptReplay.Span certDb 41067 41068 :=
  OptReplay.advanceRup certDb 41067 [(39382,183), (39757,135), (21054,512)] (by decide +kernel)
private theorem r41068 : OptReplay.Span certDb 41068 41069 :=
  OptReplay.advanceRup certDb 41068 [(39382,183), (39757,135), (21057,512)] (by decide +kernel)
private theorem r41069 : OptReplay.Span certDb 41069 41070 :=
  OptReplay.advanceRup certDb 41069 [(39382,183), (39757,135), (20909,512)] (by decide +kernel)
private theorem r41070 : OptReplay.Span certDb 41070 41071 :=
  OptReplay.advanceRup certDb 41070 [(39382,183), (39757,135), (20884,512)] (by decide +kernel)
private theorem r41071 : OptReplay.Span certDb 41071 41072 :=
  OptReplay.advanceRup certDb 41071 [(39382,183), (39757,135), (20885,512)] (by decide +kernel)
private theorem r41072 : OptReplay.Span certDb 41072 41073 :=
  OptReplay.advanceRup certDb 41072 [(39382,183), (39757,135), (20894,512)] (by decide +kernel)
private theorem r41073 : OptReplay.Span certDb 41073 41074 :=
  OptReplay.advanceRup certDb 41073 [(39382,183), (39757,135), (20895,512)] (by decide +kernel)
private theorem r41074 : OptReplay.Span certDb 41074 41075 :=
  OptReplay.advanceRup certDb 41074 [(39382,183), (39757,135), (20902,512)] (by decide +kernel)
private theorem r41075 : OptReplay.Span certDb 41075 41076 :=
  OptReplay.advanceRup certDb 41075 [(39382,183), (39757,135), (20903,512)] (by decide +kernel)
private theorem r41076 : OptReplay.Span certDb 41076 41077 :=
  OptReplay.advanceRup certDb 41076 [(39382,183), (39757,135), (20904,512)] (by decide +kernel)
private theorem r41077 : OptReplay.Span certDb 41077 41078 :=
  OptReplay.advanceRup certDb 41077 [(39382,183), (39757,135), (20905,512)] (by decide +kernel)
private theorem r41078 : OptReplay.Span certDb 41078 41079 :=
  OptReplay.advanceRup certDb 41078 [(39382,183), (39757,135), (20972,512)] (by decide +kernel)
private theorem r41079 : OptReplay.Span certDb 41079 41080 :=
  OptReplay.advanceRup certDb 41079 [(39382,183), (39757,135), (20975,512)] (by decide +kernel)
private theorem r41080 : OptReplay.Span certDb 41080 41081 :=
  OptReplay.advanceRup certDb 41080 [(39382,183), (39757,135), (21030,512)] (by decide +kernel)
private theorem r41081 : OptReplay.Span certDb 41081 41082 :=
  OptReplay.advanceRup certDb 41081 [(39382,183), (39757,135), (21033,512)] (by decide +kernel)
private theorem r41082 : OptReplay.Span certDb 41082 41083 :=
  OptReplay.advanceRup certDb 41082 [(39382,183), (39757,135), (21061,512)] (by decide +kernel)
private theorem r41083 : OptReplay.Span certDb 41083 41084 :=
  OptReplay.advanceRup certDb 41083 [(39382,183), (39757,135), (21062,512)] (by decide +kernel)
private theorem r41084 : OptReplay.Span certDb 41084 41085 :=
  OptReplay.advanceRup certDb 41084 [(39382,183), (39757,135), (21066,512)] (by decide +kernel)
private theorem r41085 : OptReplay.Span certDb 41085 41086 :=
  OptReplay.advanceRup certDb 41085 [(39382,183), (39757,135), (21067,512)] (by decide +kernel)
private theorem r41086 : OptReplay.Span certDb 41086 41087 :=
  OptReplay.advanceRup certDb 41086 [(39382,183), (39757,135), (20989,512)] (by decide +kernel)
private theorem r41087 : OptReplay.Span certDb 41087 41088 :=
  OptReplay.advanceRup certDb 41087 [(39382,183), (39757,135), (20991,512)] (by decide +kernel)
private theorem r41088 : OptReplay.Span certDb 41088 41089 :=
  OptReplay.advanceRup certDb 41088 [(39382,183), (39757,135), (21043,512)] (by decide +kernel)
private theorem r41089 : OptReplay.Span certDb 41089 41090 :=
  OptReplay.advanceRup certDb 41089 [(39382,183), (39757,135), (21046,512)] (by decide +kernel)
private theorem r41090 : OptReplay.Span certDb 41090 41091 :=
  OptReplay.advanceRup certDb 41090 [(39382,183), (39757,135), (21072,512)] (by decide +kernel)
private theorem r41091 : OptReplay.Span certDb 41091 41092 :=
  OptReplay.advanceRup certDb 41091 [(39382,183), (39757,135), (21075,512)] (by decide +kernel)
private theorem r41092 : OptReplay.Span certDb 41092 41093 :=
  OptReplay.advanceRup certDb 41092 [(39382,183), (39757,135), (21076,512)] (by decide +kernel)
private theorem r41093 : OptReplay.Span certDb 41093 41094 :=
  OptReplay.advanceRup certDb 41093 [(39382,183), (17545,512)] (by decide +kernel)
private theorem r41094 : OptReplay.Span certDb 41094 41095 :=
  OptReplay.advanceRup certDb 41094 [(39382,183), (37696,512)] (by decide +kernel)
private theorem r41095 : OptReplay.Span certDb 41095 41096 :=
  OptReplay.advanceRup certDb 41095 [(39382,183), (19352,512)] (by decide +kernel)
private theorem r41096 : OptReplay.Span certDb 41096 41097 :=
  OptReplay.advanceRup certDb 41096 [(39757,135), (17548,512)] (by decide +kernel)
private theorem r41097 : OptReplay.Span certDb 41097 41098 :=
  OptReplay.advanceRup certDb 41097 [(39757,135), (17592,512)] (by decide +kernel)
private theorem r41098 : OptReplay.Span certDb 41098 41099 :=
  OptReplay.advanceRup certDb 41098 [(39382,183), (16476,512)] (by decide +kernel)
private theorem r41099 : OptReplay.Span certDb 41099 41100 :=
  OptReplay.advanceRup certDb 41099 [(39382,183), (17611,512)] (by decide +kernel)
private theorem r41100 : OptReplay.Span certDb 41100 41101 :=
  OptReplay.advanceRup certDb 41100 [(39382,183), (19344,512)] (by decide +kernel)
private theorem r41101 : OptReplay.Span certDb 41101 41102 :=
  OptReplay.advanceRup certDb 41101 [(39382,183), (39757,135), (20933,512)] (by decide +kernel)
private theorem r41102 : OptReplay.Span certDb 41102 41103 :=
  OptReplay.advanceRup certDb 41102 [(39382,183), (39757,135), (20940,512)] (by decide +kernel)
private theorem r41103 : OptReplay.Span certDb 41103 41104 :=
  OptReplay.advanceRup certDb 41103 [(39382,183), (39757,135), (20877,512)] (by decide +kernel)
private theorem r41104 : OptReplay.Span certDb 41104 41105 :=
  OptReplay.advanceRup certDb 41104 [(39382,183), (39757,135), (20878,512)] (by decide +kernel)
private theorem r41105 : OptReplay.Span certDb 41105 41106 :=
  OptReplay.advanceRup certDb 41105 [(39382,183), (39757,135), (20882,512)] (by decide +kernel)
private theorem r41106 : OptReplay.Span certDb 41106 41107 :=
  OptReplay.advanceRup certDb 41106 [(39382,183), (39757,135), (20883,512)] (by decide +kernel)
private theorem r41107 : OptReplay.Span certDb 41107 41108 :=
  OptReplay.advanceRup certDb 41107 [(39382,183), (39757,135), (20890,512)] (by decide +kernel)
private theorem r41108 : OptReplay.Span certDb 41108 41109 :=
  OptReplay.advanceRup certDb 41108 [(39382,183), (39757,135), (20891,512)] (by decide +kernel)
private theorem r41109 : OptReplay.Span certDb 41109 41110 :=
  OptReplay.advanceRup certDb 41109 [(39382,183), (39757,135), (20892,512)] (by decide +kernel)
private theorem r41110 : OptReplay.Span certDb 41110 41111 :=
  OptReplay.advanceRup certDb 41110 [(39382,183), (39757,135), (20893,512)] (by decide +kernel)
private theorem r41111 : OptReplay.Span certDb 41111 41112 :=
  OptReplay.advanceRup certDb 41111 [(39382,183), (39757,135), (20911,512)] (by decide +kernel)
private theorem r41112 : OptReplay.Span certDb 41112 41113 :=
  OptReplay.advanceRup certDb 41112 [(39382,183), (39757,135), (20913,512)] (by decide +kernel)
private theorem r41113 : OptReplay.Span certDb 41113 41114 :=
  OptReplay.advanceRup certDb 41113 [(39382,183), (39757,135), (20923,512)] (by decide +kernel)
private theorem r41114 : OptReplay.Span certDb 41114 41115 :=
  OptReplay.advanceRup certDb 41114 [(39382,183), (39757,135), (20926,512)] (by decide +kernel)
private theorem r41115 : OptReplay.Span certDb 41115 41116 :=
  OptReplay.advanceRup certDb 41115 [(39382,183), (39757,135), (20936,512)] (by decide +kernel)
private theorem r41116 : OptReplay.Span certDb 41116 41117 :=
  OptReplay.advanceRup certDb 41116 [(39382,183), (39757,135), (20937,512)] (by decide +kernel)
private theorem r41117 : OptReplay.Span certDb 41117 41118 :=
  OptReplay.advanceRup certDb 41117 [(39382,183), (39757,135), (20939,512)] (by decide +kernel)
private theorem r41118 : OptReplay.Span certDb 41118 41119 :=
  OptReplay.advanceRup certDb 41118 [(39382,183), (39757,135), (20965,512)] (by decide +kernel)
private theorem r41119 : OptReplay.Span certDb 41119 41120 :=
  OptReplay.advanceRup certDb 41119 [(39382,183), (39757,135), (20968,512)] (by decide +kernel)
private theorem r41120 : OptReplay.Span certDb 41120 41121 :=
  OptReplay.advanceRup certDb 41120 [(39382,183), (39757,135), (20995,512)] (by decide +kernel)
private theorem r41121 : OptReplay.Span certDb 41121 41122 :=
  OptReplay.advanceRup certDb 41121 [(39382,183), (39757,135), (20997,512)] (by decide +kernel)
private theorem r41122 : OptReplay.Span certDb 41122 41123 :=
  OptReplay.advanceRup certDb 41122 [(39382,183), (39757,135), (21020,512)] (by decide +kernel)
private theorem r41123 : OptReplay.Span certDb 41123 41124 :=
  OptReplay.advanceRup certDb 41123 [(39382,183), (39757,135), (21021,512)] (by decide +kernel)
private theorem r41124 : OptReplay.Span certDb 41124 41125 :=
  OptReplay.advanceRup certDb 41124 [(39382,183), (39757,135), (21025,512)] (by decide +kernel)
private theorem r41125 : OptReplay.Span certDb 41125 41126 :=
  OptReplay.advanceRup certDb 41125 [(39382,183), (39757,135), (21026,512)] (by decide +kernel)
private theorem r41126 : OptReplay.Span certDb 41126 41127 :=
  OptReplay.advanceRup certDb 41126 [(39382,183), (39757,135), (20879,512)] (by decide +kernel)
private theorem r41127 : OptReplay.Span certDb 41127 41128 :=
  OptReplay.advanceRup certDb 41127 [(39382,183), (39757,135), (20880,512)] (by decide +kernel)
private theorem r41128 : OptReplay.Span certDb 41128 41129 :=
  OptReplay.advanceRup certDb 41128 [(39382,183), (39757,135), (20881,512)] (by decide +kernel)
private theorem r41129 : OptReplay.Span certDb 41129 41130 :=
  OptReplay.advanceRup certDb 41129 [(39382,183), (39757,135), (20886,512)] (by decide +kernel)
private theorem r41130 : OptReplay.Span certDb 41130 41131 :=
  OptReplay.advanceRup certDb 41130 [(39382,183), (39757,135), (20887,512)] (by decide +kernel)
private theorem r41131 : OptReplay.Span certDb 41131 41132 :=
  OptReplay.advanceRup certDb 41131 [(39382,183), (39757,135), (20896,512)] (by decide +kernel)
private theorem r41132 : OptReplay.Span certDb 41132 41133 :=
  OptReplay.advanceRup certDb 41132 [(39382,183), (39757,135), (20897,512)] (by decide +kernel)
private theorem r41133 : OptReplay.Span certDb 41133 41134 :=
  OptReplay.advanceRup certDb 41133 [(39382,183), (39757,135), (20898,512)] (by decide +kernel)
private theorem r41134 : OptReplay.Span certDb 41134 41135 :=
  OptReplay.advanceRup certDb 41134 [(39382,183), (39757,135), (20914,512)] (by decide +kernel)
private theorem r41135 : OptReplay.Span certDb 41135 41136 :=
  OptReplay.advanceRup certDb 41135 [(39382,183), (39757,135), (20915,512)] (by decide +kernel)
private theorem r41136 : OptReplay.Span certDb 41136 41137 :=
  OptReplay.advanceRup certDb 41136 [(39382,183), (39757,135), (20919,512)] (by decide +kernel)
private theorem r41137 : OptReplay.Span certDb 41137 41138 :=
  OptReplay.advanceRup certDb 41137 [(39382,183), (39757,135), (20930,512)] (by decide +kernel)
private theorem r41138 : OptReplay.Span certDb 41138 41139 :=
  OptReplay.advanceRup certDb 41138 [(39382,183), (39757,135), (20932,512)] (by decide +kernel)
private theorem r41139 : OptReplay.Span certDb 41139 41140 :=
  OptReplay.advanceRup certDb 41139 [(39382,183), (39757,135), (20949,512)] (by decide +kernel)
private theorem r41140 : OptReplay.Span certDb 41140 41141 :=
  OptReplay.advanceRup certDb 41140 [(39382,183), (39757,135), (20950,512)] (by decide +kernel)
private theorem r41141 : OptReplay.Span certDb 41141 41142 :=
  OptReplay.advanceRup certDb 41141 [(39382,183), (39757,135), (20954,512)] (by decide +kernel)
private theorem r41142 : OptReplay.Span certDb 41142 41143 :=
  OptReplay.advanceRup certDb 41142 [(39382,183), (39757,135), (20984,512)] (by decide +kernel)
private theorem r41143 : OptReplay.Span certDb 41143 41144 :=
  OptReplay.advanceRup certDb 41143 [(39382,183), (39757,135), (20986,512)] (by decide +kernel)
private theorem r41144 : OptReplay.Span certDb 41144 41145 :=
  OptReplay.advanceRup certDb 41144 [(39382,183), (39757,135), (21002,512)] (by decide +kernel)
private theorem r41145 : OptReplay.Span certDb 41145 41146 :=
  OptReplay.advanceRup certDb 41145 [(39382,183), (39757,135), (21005,512)] (by decide +kernel)
private theorem r41146 : OptReplay.Span certDb 41146 41147 :=
  OptReplay.advanceRup certDb 41146 [(39382,183), (39757,135), (21038,512)] (by decide +kernel)
private theorem r41147 : OptReplay.Span certDb 41147 41148 :=
  OptReplay.advanceRup certDb 41147 [(39382,183), (39757,135), (21039,512)] (by decide +kernel)
private theorem r41148 : OptReplay.Span certDb 41148 41149 :=
  OptReplay.advanceRup certDb 41148 [(39382,183), (39757,135), (21041,512)] (by decide +kernel)
private theorem r41149 : OptReplay.Span certDb 41149 41150 :=
  OptReplay.advanceRup certDb 41149 [(39382,183), (39757,135), (20918,512)] (by decide +kernel)
private theorem r41150 : OptReplay.Span certDb 41150 41151 :=
  OptReplay.advanceRup certDb 41150 [(39382,183), (39757,135), (20921,512)] (by decide +kernel)
private theorem r41151 : OptReplay.Span certDb 41151 41152 :=
  OptReplay.advanceRup certDb 41151 [(39382,183), (39757,135), (20922,512)] (by decide +kernel)
private theorem r41152 : OptReplay.Span certDb 41152 41153 :=
  OptReplay.advanceRup certDb 41152 [(39382,183), (39757,135), (20952,512)] (by decide +kernel)
private theorem r41153 : OptReplay.Span certDb 41153 41154 :=
  OptReplay.advanceRup certDb 41153 [(39382,183), (39757,135), (20956,512)] (by decide +kernel)
private theorem r41154 : OptReplay.Span certDb 41154 41155 :=
  OptReplay.advanceRup certDb 41154 [(39382,183), (39757,135), (20992,512)] (by decide +kernel)
private theorem r41155 : OptReplay.Span certDb 41155 41156 :=
  OptReplay.advanceRup certDb 41155 [(39382,183), (39757,135), (21004,512)] (by decide +kernel)
private theorem r41156 : OptReplay.Span certDb 41156 41157 :=
  OptReplay.advanceRup certDb 41156 [(39382,183), (39757,135), (21007,512)] (by decide +kernel)
private theorem r41157 : OptReplay.Span certDb 41157 41158 :=
  OptReplay.advanceRup certDb 41157 [(39382,183), (39757,135), (21184,512)] (by decide +kernel)
private theorem r41158 : OptReplay.Span certDb 41158 41159 :=
  OptReplay.advanceRup certDb 41158 [(39382,183), (39757,135), (21186,512)] (by decide +kernel)
private theorem r41159 : OptReplay.Span certDb 41159 41160 :=
  OptReplay.advanceRup certDb 41159 [(39382,183), (39757,135), (21188,512)] (by decide +kernel)
private theorem r41160 : OptReplay.Span certDb 41160 41161 :=
  OptReplay.advanceRup certDb 41160 [(39382,183), (39757,135), (21189,512)] (by decide +kernel)
private theorem r41161 : OptReplay.Span certDb 41161 41162 :=
  OptReplay.advanceRup certDb 41161 [(39382,183), (39757,135), (21190,512)] (by decide +kernel)
private theorem r41162 : OptReplay.Span certDb 41162 41163 :=
  OptReplay.advanceRup certDb 41162 [(39382,183), (39757,135), (21213,512)] (by decide +kernel)
private theorem r41163 : OptReplay.Span certDb 41163 41164 :=
  OptReplay.advanceRup certDb 41163 [(39382,183), (39757,135), (21215,512)] (by decide +kernel)
private theorem r41164 : OptReplay.Span certDb 41164 41165 :=
  OptReplay.advanceRup certDb 41164 [(39382,183), (39757,135), (21221,512)] (by decide +kernel)
private theorem r41165 : OptReplay.Span certDb 41165 41166 :=
  OptReplay.advanceRup certDb 41165 [(39382,183), (39757,135), (21222,512)] (by decide +kernel)
private theorem r41166 : OptReplay.Span certDb 41166 41167 :=
  OptReplay.advanceRup certDb 41166 [(39382,183), (39757,135), (21225,512)] (by decide +kernel)
private theorem r41167 : OptReplay.Span certDb 41167 41168 :=
  OptReplay.advanceRup certDb 41167 [(39382,183), (39757,135), (21242,512)] (by decide +kernel)
private theorem r41168 : OptReplay.Span certDb 41168 41169 :=
  OptReplay.advanceRup certDb 41168 [(39382,183), (39757,135), (21243,512)] (by decide +kernel)
private theorem r41169 : OptReplay.Span certDb 41169 41170 :=
  OptReplay.advanceRup certDb 41169 [(39382,183), (39757,135), (21245,512)] (by decide +kernel)
private theorem r41170 : OptReplay.Span certDb 41170 41171 :=
  OptReplay.advanceRup certDb 41170 [(39382,183), (39757,135), (21251,512)] (by decide +kernel)
private theorem r41171 : OptReplay.Span certDb 41171 41172 :=
  OptReplay.advanceRup certDb 41171 [(39382,183), (39757,135), (21252,512)] (by decide +kernel)
private theorem r41172 : OptReplay.Span certDb 41172 41173 :=
  OptReplay.advanceRup certDb 41172 [(39382,183), (39757,135), (20916,512)] (by decide +kernel)
private theorem r41173 : OptReplay.Span certDb 41173 41174 :=
  OptReplay.advanceRup certDb 41173 [(39382,183), (39757,135), (20917,512)] (by decide +kernel)
private theorem r41174 : OptReplay.Span certDb 41174 41175 :=
  OptReplay.advanceRup certDb 41174 [(39382,183), (39757,135), (20920,512)] (by decide +kernel)
private theorem r41175 : OptReplay.Span certDb 41175 41176 :=
  OptReplay.advanceRup certDb 41175 [(39382,183), (39757,135), (20951,512)] (by decide +kernel)
private theorem r41176 : OptReplay.Span certDb 41176 41177 :=
  OptReplay.advanceRup certDb 41176 [(39382,183), (39757,135), (20953,512)] (by decide +kernel)
private theorem r41177 : OptReplay.Span certDb 41177 41178 :=
  OptReplay.advanceRup certDb 41177 [(39382,183), (39757,135), (20955,512)] (by decide +kernel)
private theorem r41178 : OptReplay.Span certDb 41178 41179 :=
  OptReplay.advanceRup certDb 41178 [(39382,183), (39757,135), (21003,512)] (by decide +kernel)
private theorem r41179 : OptReplay.Span certDb 41179 41180 :=
  OptReplay.advanceRup certDb 41179 [(39382,183), (39757,135), (21006,512)] (by decide +kernel)
private theorem r41180 : OptReplay.Span certDb 41180 41181 :=
  OptReplay.advanceRup certDb 41180 [(39382,183), (39757,135), (21011,512)] (by decide +kernel)
private theorem r41181 : OptReplay.Span certDb 41181 41182 :=
  OptReplay.advanceRup certDb 41181 [(39382,183), (39757,135), (21087,512)] (by decide +kernel)
private theorem r41182 : OptReplay.Span certDb 41182 41183 :=
  OptReplay.advanceRup certDb 41182 [(39382,183), (39757,135), (21088,512)] (by decide +kernel)
private theorem r41183 : OptReplay.Span certDb 41183 41184 :=
  OptReplay.advanceRup certDb 41183 [(39382,183), (39757,135), (21091,512)] (by decide +kernel)
private theorem r41184 : OptReplay.Span certDb 41184 41185 :=
  OptReplay.advanceRup certDb 41184 [(39382,183), (39757,135), (21113,512)] (by decide +kernel)
private theorem r41185 : OptReplay.Span certDb 41185 41186 :=
  OptReplay.advanceRup certDb 41185 [(39382,183), (39757,135), (21116,512)] (by decide +kernel)
private theorem r41186 : OptReplay.Span certDb 41186 41187 :=
  OptReplay.advanceRup certDb 41186 [(39382,183), (39757,135), (21140,512)] (by decide +kernel)
private theorem r41187 : OptReplay.Span certDb 41187 41188 :=
  OptReplay.advanceRup certDb 41187 [(39382,183), (39757,135), (21145,512)] (by decide +kernel)
private theorem r41188 : OptReplay.Span certDb 41188 41189 :=
  OptReplay.advanceRup certDb 41188 [(39382,183), (39757,135), (21150,512)] (by decide +kernel)
private theorem r41189 : OptReplay.Span certDb 41189 41190 :=
  OptReplay.advanceRup certDb 41189 [(39382,183), (39757,135), (21094,512)] (by decide +kernel)
private theorem r41190 : OptReplay.Span certDb 41190 41191 :=
  OptReplay.advanceRup certDb 41190 [(39382,183), (39757,135), (21141,512)] (by decide +kernel)
private theorem r41191 : OptReplay.Span certDb 41191 41192 :=
  OptReplay.advanceRup certDb 41191 [(39382,183), (39757,135), (21187,512)] (by decide +kernel)
private theorem r41192 : OptReplay.Span certDb 41192 41193 :=
  OptReplay.advanceRup certDb 41192 [(39382,183), (39757,135), (20959,512)] (by decide +kernel)
private theorem r41193 : OptReplay.Span certDb 41193 41194 :=
  OptReplay.advanceRup certDb 41193 [(39382,183), (39757,135), (20960,512)] (by decide +kernel)
private theorem r41194 : OptReplay.Span certDb 41194 41195 :=
  OptReplay.advanceRup certDb 41194 [(39382,183), (39757,135), (20961,512)] (by decide +kernel)
private theorem r41195 : OptReplay.Span certDb 41195 41196 :=
  OptReplay.advanceRup certDb 41195 [(39382,183), (39757,135), (20963,512)] (by decide +kernel)
private theorem r41196 : OptReplay.Span certDb 41196 41197 :=
  OptReplay.advanceRup certDb 41196 [(39382,183), (39757,135), (20964,512)] (by decide +kernel)
private theorem r41197 : OptReplay.Span certDb 41197 41198 :=
  OptReplay.advanceRup certDb 41197 [(39382,183), (39757,135), (21009,512)] (by decide +kernel)
private theorem r41198 : OptReplay.Span certDb 41198 41199 :=
  OptReplay.advanceRup certDb 41198 [(39382,183), (39757,135), (21012,512)] (by decide +kernel)
private theorem r41199 : OptReplay.Span certDb 41199 41200 :=
  OptReplay.advanceRup certDb 41199 [(39382,183), (39757,135), (21013,512)] (by decide +kernel)
private theorem r41200 : OptReplay.Span certDb 41200 41201 :=
  OptReplay.advanceRup certDb 41200 [(39382,183), (39757,135), (21014,512)] (by decide +kernel)
private theorem r41201 : OptReplay.Span certDb 41201 41202 :=
  OptReplay.advanceRup certDb 41201 [(39382,183), (39757,135), (21016,512)] (by decide +kernel)
private theorem r41202 : OptReplay.Span certDb 41202 41203 :=
  OptReplay.advanceRup certDb 41202 [(39382,183), (39757,135), (21017,512)] (by decide +kernel)
private theorem r41203 : OptReplay.Span certDb 41203 41204 :=
  OptReplay.advanceRup certDb 41203 [(39382,183), (39757,135), (21018,512)] (by decide +kernel)
private theorem r41204 : OptReplay.Span certDb 41204 41205 :=
  OptReplay.advanceRup certDb 41204 [(39382,183), (39757,135), (21048,512)] (by decide +kernel)
private theorem r41205 : OptReplay.Span certDb 41205 41206 :=
  OptReplay.advanceRup certDb 41205 [(39382,183), (39757,135), (21055,512)] (by decide +kernel)
private theorem r41206 : OptReplay.Span certDb 41206 41207 :=
  OptReplay.advanceRup certDb 41206 [(39382,183), (39757,135), (21056,512)] (by decide +kernel)
private theorem r41207 : OptReplay.Span certDb 41207 41208 :=
  OptReplay.advanceRup certDb 41207 [(39382,183), (39757,135), (21058,512)] (by decide +kernel)
private theorem r41208 : OptReplay.Span certDb 41208 41209 :=
  OptReplay.advanceRup certDb 41208 [(39382,183), (39757,135), (21059,512)] (by decide +kernel)
private theorem r41209 : OptReplay.Span certDb 41209 41210 :=
  OptReplay.advanceRup certDb 41209 [(39382,183), (39757,135), (21103,512)] (by decide +kernel)
private theorem r41210 : OptReplay.Span certDb 41210 41211 :=
  OptReplay.advanceRup certDb 41210 [(39382,183), (39757,135), (21119,512)] (by decide +kernel)
private theorem r41211 : OptReplay.Span certDb 41211 41212 :=
  OptReplay.advanceRup certDb 41211 [(39382,183), (39757,135), (21122,512)] (by decide +kernel)
private theorem r41212 : OptReplay.Span certDb 41212 41213 :=
  OptReplay.advanceRup certDb 41212 [(39382,183), (39757,135), (21153,512)] (by decide +kernel)
private theorem r41213 : OptReplay.Span certDb 41213 41214 :=
  OptReplay.advanceRup certDb 41213 [(39382,183), (39757,135), (21154,512)] (by decide +kernel)
private theorem r41214 : OptReplay.Span certDb 41214 41215 :=
  OptReplay.advanceRup certDb 41214 [(39382,183), (39757,135), (21157,512)] (by decide +kernel)
private theorem r41215 : OptReplay.Span certDb 41215 41216 :=
  OptReplay.advanceRup certDb 41215 [(39382,183), (39757,135), (21166,512)] (by decide +kernel)
private theorem r41216 : OptReplay.Span certDb 41216 41217 :=
  OptReplay.advanceRup certDb 41216 [(39382,183), (39757,135), (21171,512)] (by decide +kernel)
private theorem r41217 : OptReplay.Span certDb 41217 41218 :=
  OptReplay.advanceRup certDb 41217 [(39382,183), (39757,135), (21176,512)] (by decide +kernel)
private theorem r41218 : OptReplay.Span certDb 41218 41219 :=
  OptReplay.advanceRup certDb 41218 [(39382,183), (39757,135), (21218,512)] (by decide +kernel)
private theorem r41219 : OptReplay.Span certDb 41219 41220 :=
  OptReplay.advanceRup certDb 41219 [(39382,183), (39757,135), (21220,512)] (by decide +kernel)
private theorem r41220 : OptReplay.Span certDb 41220 41221 :=
  OptReplay.advanceRup certDb 41220 [(39382,183), (39757,135), (21223,512)] (by decide +kernel)
private theorem r41221 : OptReplay.Span certDb 41221 41222 :=
  OptReplay.advanceRup certDb 41221 [(39382,183), (39757,135), (21224,512)] (by decide +kernel)
private theorem r41222 : OptReplay.Span certDb 41222 41223 :=
  OptReplay.advanceRup certDb 41222 [(39382,183), (39757,135), (21247,512)] (by decide +kernel)
private theorem r41223 : OptReplay.Span certDb 41223 41224 :=
  OptReplay.advanceRup certDb 41223 [(39382,183), (39757,135), (21250,512)] (by decide +kernel)
private theorem r41224 : OptReplay.Span certDb 41224 41225 :=
  OptReplay.advanceRup certDb 41224 [(39382,183), (39757,135), (21253,512)] (by decide +kernel)
private theorem r41225 : OptReplay.Span certDb 41225 41226 :=
  OptReplay.advanceRup certDb 41225 [(39382,183), (39757,135), (21254,512)] (by decide +kernel)
private theorem r41226 : OptReplay.Span certDb 41226 41227 :=
  OptReplay.advanceRup certDb 41226 [(39382,183), (39757,135), (21255,512)] (by decide +kernel)
private theorem r41227 : OptReplay.Span certDb 41227 41228 :=
  OptReplay.advanceRup certDb 41227 [(39382,183), (39757,135), (21256,512)] (by decide +kernel)
private theorem r41228 : OptReplay.Span certDb 41228 41229 :=
  OptReplay.advanceRup certDb 41228 [(39382,183), (39757,135), (21266,512)] (by decide +kernel)
private theorem r41229 : OptReplay.Span certDb 41229 41230 :=
  OptReplay.advanceRup certDb 41229 [(39382,183), (39757,135), (21269,512)] (by decide +kernel)
private theorem r41230 : OptReplay.Span certDb 41230 41231 :=
  OptReplay.advanceRup certDb 41230 [(39382,183), (39757,135), (21270,512)] (by decide +kernel)
private theorem r41231 : OptReplay.Span certDb 41231 41232 :=
  OptReplay.advanceRup certDb 41231 [(39382,183), (39757,135), (21271,512)] (by decide +kernel)
private theorem r41232 : OptReplay.Span certDb 41232 41233 :=
  OptReplay.advanceRup certDb 41232 [(39382,183), (39757,135), (21272,512)] (by decide +kernel)
private theorem r41233 : OptReplay.Span certDb 41233 41234 :=
  OptReplay.advanceRup certDb 41233 [(39382,183), (39757,135), (21045,512)] (by decide +kernel)
private theorem r41234 : OptReplay.Span certDb 41234 41235 :=
  OptReplay.advanceRup certDb 41234 [(39382,183), (39757,135), (20941,512)] (by decide +kernel)
private theorem r41235 : OptReplay.Span certDb 41235 41236 :=
  OptReplay.advanceRup certDb 41235 [(39382,183), (39757,135), (20942,512)] (by decide +kernel)
private theorem r41236 : OptReplay.Span certDb 41236 41237 :=
  OptReplay.advanceRup certDb 41236 [(39382,183), (39757,135), (20945,512)] (by decide +kernel)
private theorem r41237 : OptReplay.Span certDb 41237 41238 :=
  OptReplay.advanceRup certDb 41237 [(39382,183), (39757,135), (20998,512)] (by decide +kernel)
private theorem r41238 : OptReplay.Span certDb 41238 41239 :=
  OptReplay.advanceRup certDb 41238 [(39382,183), (39757,135), (21000,512)] (by decide +kernel)
private theorem r41239 : OptReplay.Span certDb 41239 41240 :=
  OptReplay.advanceRup certDb 41239 [(39382,183), (39757,135), (21049,512)] (by decide +kernel)
private theorem r41240 : OptReplay.Span certDb 41240 41241 :=
  OptReplay.advanceRup certDb 41240 [(39382,183), (39757,135), (21051,512)] (by decide +kernel)
private theorem r41241 : OptReplay.Span certDb 41241 41242 :=
  OptReplay.advanceRup certDb 41241 [(39382,183), (39757,135), (21052,512)] (by decide +kernel)
private theorem r41242 : OptReplay.Span certDb 41242 41243 :=
  OptReplay.advanceRup certDb 41242 [(39382,183), (39757,135), (21104,512)] (by decide +kernel)
private theorem r41243 : OptReplay.Span certDb 41243 41244 :=
  OptReplay.advanceRup certDb 41243 [(39382,183), (39757,135), (21108,512)] (by decide +kernel)
private theorem r41244 : OptReplay.Span certDb 41244 41245 :=
  OptReplay.advanceRup certDb 41244 [(39382,183), (39757,135), (21117,512)] (by decide +kernel)
private theorem r41245 : OptReplay.Span certDb 41245 41246 :=
  OptReplay.advanceRup certDb 41245 [(39382,183), (39757,135), (21120,512)] (by decide +kernel)
private theorem r41246 : OptReplay.Span certDb 41246 41247 :=
  OptReplay.advanceRup certDb 41246 [(39382,183), (39757,135), (21132,512)] (by decide +kernel)
private theorem r41247 : OptReplay.Span certDb 41247 41248 :=
  OptReplay.advanceRup certDb 41247 [(39382,183), (39757,135), (21133,512)] (by decide +kernel)
private theorem r41248 : OptReplay.Span certDb 41248 41249 :=
  OptReplay.advanceRup certDb 41248 [(39382,183), (39757,135), (21137,512)] (by decide +kernel)
private theorem r41249 : OptReplay.Span certDb 41249 41250 :=
  OptReplay.advanceRup certDb 41249 [(39382,183), (39757,135), (21151,512)] (by decide +kernel)
private theorem r41250 : OptReplay.Span certDb 41250 41251 :=
  OptReplay.advanceRup certDb 41250 [(39382,183), (39757,135), (21155,512)] (by decide +kernel)
private theorem r41251 : OptReplay.Span certDb 41251 41252 :=
  OptReplay.advanceRup certDb 41251 [(39382,183), (39757,135), (21159,512)] (by decide +kernel)
private theorem r41252 : OptReplay.Span certDb 41252 41253 :=
  OptReplay.advanceRup certDb 41252 [(39382,183), (39757,135), (21163,512)] (by decide +kernel)
private theorem r41253 : OptReplay.Span certDb 41253 41254 :=
  OptReplay.advanceRup certDb 41253 [(39382,183), (39757,135), (21167,512)] (by decide +kernel)
private theorem r41254 : OptReplay.Span certDb 41254 41255 :=
  OptReplay.advanceRup certDb 41254 [(39382,183), (39757,135), (21168,512)] (by decide +kernel)
private theorem r41255 : OptReplay.Span certDb 41255 41256 :=
  OptReplay.advanceRup certDb 41255 [(39382,183), (39757,135), (21172,512)] (by decide +kernel)
private theorem r41256 : OptReplay.Span certDb 41256 41257 :=
  OptReplay.advanceRup certDb 41256 [(39382,183), (39757,135), (21173,512)] (by decide +kernel)
private theorem r41257 : OptReplay.Span certDb 41257 41258 :=
  OptReplay.advanceRup certDb 41257 [(39382,183), (39757,135), (21204,512)] (by decide +kernel)
private theorem r41258 : OptReplay.Span certDb 41258 41259 :=
  OptReplay.advanceRup certDb 41258 [(39382,183), (39757,135), (21205,512)] (by decide +kernel)
private theorem r41259 : OptReplay.Span certDb 41259 41260 :=
  OptReplay.advanceRup certDb 41259 [(39382,183), (39757,135), (21208,512)] (by decide +kernel)
private theorem r41260 : OptReplay.Span certDb 41260 41261 :=
  OptReplay.advanceRup certDb 41260 [(39382,183), (39757,135), (21236,512)] (by decide +kernel)
private theorem r41261 : OptReplay.Span certDb 41261 41262 :=
  OptReplay.advanceRup certDb 41261 [(39382,183), (39757,135), (21238,512)] (by decide +kernel)
private theorem r41262 : OptReplay.Span certDb 41262 41263 :=
  OptReplay.advanceRup certDb 41262 [(39382,183), (39757,135), (21249,512)] (by decide +kernel)
private theorem r41263 : OptReplay.Span certDb 41263 41264 :=
  OptReplay.advanceRup certDb 41263 [(39382,183), (39757,135), (21260,512)] (by decide +kernel)
private theorem r41264 : OptReplay.Span certDb 41264 41265 :=
  OptReplay.advanceRup certDb 41264 [(39382,183), (39757,135), (21262,512)] (by decide +kernel)
private theorem r41265 : OptReplay.Span certDb 41265 41266 :=
  OptReplay.advanceRup certDb 41265 [(39382,183), (39757,135), (21263,512)] (by decide +kernel)
private theorem r41266 : OptReplay.Span certDb 41266 41267 :=
  OptReplay.advanceRup certDb 41266 [(39382,183), (39757,135), (21273,512)] (by decide +kernel)
private theorem r41267 : OptReplay.Span certDb 41267 41268 :=
  OptReplay.advanceRup certDb 41267 [(39382,183), (7388,512)] (by decide +kernel)
private theorem r41268 : OptReplay.Span certDb 41268 41269 :=
  OptReplay.advanceRup certDb 41268 [(39382,183), (14038,512)] (by decide +kernel)
private theorem r41269 : OptReplay.Span certDb 41269 41270 :=
  OptReplay.advanceRup certDb 41269 [(39382,183), (7398,512)] (by decide +kernel)
private theorem r41270 : OptReplay.Span certDb 41270 41271 :=
  OptReplay.advanceRup certDb 41270 [(39382,183), (14053,512)] (by decide +kernel)
private theorem r41271 : OptReplay.Span certDb 41271 41272 :=
  OptReplay.advanceRup certDb 41271 [(39382,183), (7401,512)] (by decide +kernel)
private theorem r41272 : OptReplay.Span certDb 41272 41273 :=
  OptReplay.advanceRup certDb 41272 [(39382,183), (16471,512)] (by decide +kernel)
private theorem r41273 : OptReplay.Span certDb 41273 41274 :=
  OptReplay.advanceRup certDb 41273 [(39382,183), (21396,512)] (by decide +kernel)
private theorem r41274 : OptReplay.Span certDb 41274 41275 :=
  OptReplay.advanceRup certDb 41274 [(39382,183), (16698,512)] (by decide +kernel)
private theorem r41275 : OptReplay.Span certDb 41275 41276 :=
  OptReplay.advanceRup certDb 41275 [(39382,183), (16708,512)] (by decide +kernel)
private theorem r41276 : OptReplay.Span certDb 41276 41277 :=
  OptReplay.advanceRup certDb 41276 [(39382,183), (16713,512)] (by decide +kernel)
private theorem r41277 : OptReplay.Span certDb 41277 41278 :=
  OptReplay.advanceRup certDb 41277 [(39382,183), (16704,512)] (by decide +kernel)
private theorem r41278 : OptReplay.Span certDb 41278 41279 :=
  OptReplay.advanceRup certDb 41278 [(39382,183), (16689,512)] (by decide +kernel)
private theorem r41279 : OptReplay.Span certDb 41279 41280 :=
  OptReplay.advanceRup certDb 41279 [(39757,135), (7358,512)] (by decide +kernel)
private theorem r41280 : OptReplay.Span certDb 41280 41281 :=
  OptReplay.advanceRup certDb 41280 [(39382,183), (7375,512)] (by decide +kernel)
private theorem r41281 : OptReplay.Span certDb 41281 41282 :=
  OptReplay.advanceRup certDb 41281 [(39382,183), (14031,512)] (by decide +kernel)
private theorem r41282 : OptReplay.Span certDb 41282 41283 :=
  OptReplay.advanceRup certDb 41282 [(39757,135), (14012,512)] (by decide +kernel)
private theorem r41283 : OptReplay.Span certDb 41283 41284 :=
  OptReplay.advanceRup certDb 41283 [(39757,135), (16660,512)] (by decide +kernel)
private theorem r41284 : OptReplay.Span certDb 41284 41285 :=
  OptReplay.advanceRup certDb 41284 [(39382,183), (16683,512)] (by decide +kernel)
private theorem r41285 : OptReplay.Span certDb 41285 41286 :=
  OptReplay.advanceRup certDb 41285 [(39757,135), (7357,512)] (by decide +kernel)
private theorem r41286 : OptReplay.Span certDb 41286 41287 :=
  OptReplay.advanceRup certDb 41286 [(39382,183), (39757,135), (16659,512)] (by decide +kernel)
private theorem r41287 : OptReplay.Span certDb 41287 41288 :=
  OptReplay.advanceRup certDb 41287 [(39382,183), (16680,512)] (by decide +kernel)
private theorem r41288 : OptReplay.Span certDb 41288 41289 :=
  OptReplay.advanceRup certDb 41288 [(39382,183), (16681,512)] (by decide +kernel)
private theorem r41289 : OptReplay.Span certDb 41289 41290 :=
  OptReplay.advanceRup certDb 41289 [(39382,183), (16468,512)] (by decide +kernel)
private theorem r41290 : OptReplay.Span certDb 41290 41291 :=
  OptReplay.advanceRup certDb 41290 [(39757,135), (14010,512)] (by decide +kernel)
private theorem r41291 : OptReplay.Span certDb 41291 41292 :=
  OptReplay.advanceRup certDb 41291 [(39757,135), (16658,512)] (by decide +kernel)
private theorem r41292 : OptReplay.Span certDb 41292 41293 :=
  OptReplay.advanceRup certDb 41292 [(39757,135), (7356,512)] (by decide +kernel)
private theorem r41293 : OptReplay.Span certDb 41293 41294 :=
  OptReplay.advanceRup certDb 41293 [(39382,183), (39757,135), (16654,512)] (by decide +kernel)
private theorem r41294 : OptReplay.Span certDb 41294 41295 :=
  OptReplay.advanceRup certDb 41294 [(39757,135), (39382,183), (16655,512)] (by decide +kernel)
private theorem r41295 : OptReplay.Span certDb 41295 41296 :=
  OptReplay.advanceRup certDb 41295 [(39382,183), (39757,135), (16656,512)] (by decide +kernel)
private theorem r41296 : OptReplay.Span certDb 41296 41297 :=
  OptReplay.advanceRup certDb 41296 [(39382,183), (39757,135), (16657,512)] (by decide +kernel)
private theorem r41297 : OptReplay.Span certDb 41297 41298 :=
  OptReplay.advanceRup certDb 41297 [(39757,135), (14008,512)] (by decide +kernel)
private theorem r41298 : OptReplay.Span certDb 41298 41299 :=
  OptReplay.advanceRup certDb 41298 [(39757,135), (16653,512)] (by decide +kernel)
private theorem r41299 : OptReplay.Span certDb 41299 41300 :=
  OptReplay.advanceRup certDb 41299 [(39757,135), (7347,512)] (by decide +kernel)
private theorem r41300 : OptReplay.Span certDb 41300 41301 :=
  OptReplay.advanceRup certDb 41300 [(39757,135), (16638,512)] (by decide +kernel)
private theorem r41301 : OptReplay.Span certDb 41301 41302 :=
  OptReplay.advanceRup certDb 41301 [(39757,135), (16639,512)] (by decide +kernel)
private theorem r41302 : OptReplay.Span certDb 41302 41303 :=
  OptReplay.advanceRup certDb 41302 [(39757,135), (16640,512)] (by decide +kernel)
private theorem r41303 : OptReplay.Span certDb 41303 41304 :=
  OptReplay.advanceRup certDb 41303 [(39757,135), (16641,512)] (by decide +kernel)
private theorem r41304 : OptReplay.Span certDb 41304 41305 :=
  OptReplay.advanceRup certDb 41304 [(39757,135), (16642,512)] (by decide +kernel)
private theorem r41305 : OptReplay.Span certDb 41305 41306 :=
  OptReplay.advanceRup certDb 41305 [(39757,135), (21395,512)] (by decide +kernel)
private theorem r41306 : OptReplay.Span certDb 41306 41307 :=
  OptReplay.advanceRup certDb 41306 [(39382,183), (37709,512)] (by decide +kernel)
private theorem r41307 : OptReplay.Span certDb 41307 41308 :=
  OptReplay.advanceRup certDb 41307 [(39757,135), (21587,512)] (by decide +kernel)
private theorem r41308 : OptReplay.Span certDb 41308 41309 :=
  OptReplay.advanceRup certDb 41308 [(39757,135), (21811,512)] (by decide +kernel)
private theorem r41309 : OptReplay.Span certDb 41309 41310 :=
  OptReplay.advanceRup certDb 41309 [(39382,183), (21762,512)] (by decide +kernel)
private theorem r41310 : OptReplay.Span certDb 41310 41311 :=
  OptReplay.advanceRup certDb 41310 [(39382,183), (21724,512)] (by decide +kernel)
private theorem r41311 : OptReplay.Span certDb 41311 41312 :=
  OptReplay.advanceRup certDb 41311 [(39382,183), (21764,512)] (by decide +kernel)
private theorem r41312 : OptReplay.Span certDb 41312 41313 :=
  OptReplay.advanceRup certDb 41312 [(39757,135), (33752,512)] (by decide +kernel)
private theorem r41313 : OptReplay.Span certDb 41313 41314 :=
  OptReplay.advanceRup certDb 41313 [(39757,135), (33846,512)] (by decide +kernel)
private theorem r41314 : OptReplay.Span certDb 41314 41315 :=
  OptReplay.advanceRup certDb 41314 [(39382,183), (32824,512)] (by decide +kernel)
private theorem r41315 : OptReplay.Span certDb 41315 41316 :=
  OptReplay.advanceRup certDb 41315 [(39757,135), (33720,512)] (by decide +kernel)
private theorem r41316 : OptReplay.Span certDb 41316 41317 :=
  OptReplay.advanceRup certDb 41316 [(39382,183), (33421,512)] (by decide +kernel)
private theorem r41317 : OptReplay.Span certDb 41317 41318 :=
  OptReplay.advanceRup certDb 41317 [(39382,183), (33415,512)] (by decide +kernel)
private theorem r41318 : OptReplay.Span certDb 41318 41319 :=
  OptReplay.advanceRup certDb 41318 [(39757,135), (33853,512)] (by decide +kernel)
private theorem r41319 : OptReplay.Span certDb 41319 41320 :=
  OptReplay.advanceRup certDb 41319 [(39757,135), (34054,512)] (by decide +kernel)
private theorem r41320 : OptReplay.Span certDb 41320 41321 :=
  OptReplay.advanceRup certDb 41320 [(39382,183), (34105,512)] (by decide +kernel)
private theorem r41321 : OptReplay.Span certDb 41321 41322 :=
  OptReplay.advanceRup certDb 41321 [(39757,135), (33963,512)] (by decide +kernel)
private theorem r41322 : OptReplay.Span certDb 41322 41323 :=
  OptReplay.advanceRup certDb 41322 [(39382,183), (34113,512)] (by decide +kernel)
private theorem r41323 : OptReplay.Span certDb 41323 41324 :=
  OptReplay.advanceRup certDb 41323 [(39382,183), (34213,512)] (by decide +kernel)
private theorem r41324 : OptReplay.Span certDb 41324 41325 :=
  OptReplay.advanceRup certDb 41324 [(39382,183), (34215,512)] (by decide +kernel)
private theorem r41325 : OptReplay.Span certDb 41325 41326 :=
  OptReplay.advanceRup certDb 41325 [(39382,183), (34045,512)] (by decide +kernel)
private theorem r41326 : OptReplay.Span certDb 41326 41327 :=
  OptReplay.advanceRup certDb 41326 [(39382,183), (34119,512)] (by decide +kernel)
private theorem r41327 : OptReplay.Span certDb 41327 41328 :=
  OptReplay.advanceRup certDb 41327 [(39757,135), (35476,512)] (by decide +kernel)
private theorem r41328 : OptReplay.Span certDb 41328 41329 :=
  OptReplay.advanceRup certDb 41328 [(39382,183), (35136,512)] (by decide +kernel)
private theorem r41329 : OptReplay.Span certDb 41329 41330 :=
  OptReplay.advanceRup certDb 41329 [(39382,183), (35491,512)] (by decide +kernel)
private theorem r41330 : OptReplay.Span certDb 41330 41331 :=
  OptReplay.advanceRup certDb 41330 [(39382,183), (39757,135), (35137,512)] (by decide +kernel)
private theorem r41331 : OptReplay.Span certDb 41331 41332 :=
  OptReplay.advanceRup certDb 41331 [(39382,183), (39757,135), (36490,512)] (by decide +kernel)
private theorem r41332 : OptReplay.Span certDb 41332 41333 :=
  OptReplay.advanceRup certDb 41332 [(39382,183), (35143,512)] (by decide +kernel)
private theorem r41333 : OptReplay.Span certDb 41333 41334 :=
  OptReplay.advanceRup certDb 41333 [(39382,183), (36497,512)] (by decide +kernel)
private theorem r41334 : OptReplay.Span certDb 41334 41335 :=
  OptReplay.advanceRup certDb 41334 [(39757,135), (35146,512)] (by decide +kernel)
private theorem r41335 : OptReplay.Span certDb 41335 41336 :=
  OptReplay.advanceRup certDb 41335 [(39757,135), (35817,512)] (by decide +kernel)
private theorem r41336 : OptReplay.Span certDb 41336 41337 :=
  OptReplay.advanceRup certDb 41336 [(39382,183), (36028,512)] (by decide +kernel)
private theorem r41337 : OptReplay.Span certDb 41337 41338 :=
  OptReplay.advanceRup certDb 41337 [(39382,183), (36029,512)] (by decide +kernel)
private theorem r41338 : OptReplay.Span certDb 41338 41339 :=
  OptReplay.advanceRup certDb 41338 [(39382,183), (35174,512)] (by decide +kernel)
private theorem r41339 : OptReplay.Span certDb 41339 41340 :=
  OptReplay.advanceRup certDb 41339 [(39382,183), (39757,135), (35141,512)] (by decide +kernel)
private theorem r41340 : OptReplay.Span certDb 41340 41341 :=
  OptReplay.advanceRup certDb 41340 [(39757,135), (35990,512)] (by decide +kernel)
private theorem r41341 : OptReplay.Span certDb 41341 41342 :=
  OptReplay.advanceRup certDb 41341 [(39757,135), (36388,512)] (by decide +kernel)
private theorem r41342 : OptReplay.Span certDb 41342 41343 :=
  OptReplay.advanceRup certDb 41342 [(39382,183), (35175,512)] (by decide +kernel)
private theorem r41343 : OptReplay.Span certDb 41343 41344 :=
  OptReplay.advanceRup certDb 41343 [(39757,135), (35640,512)] (by decide +kernel)
private theorem r41344 : OptReplay.Span certDb 41344 41345 :=
  OptReplay.advanceRup certDb 41344 [(39757,135), (37248,512)] (by decide +kernel)
private theorem r41345 : OptReplay.Span certDb 41345 41346 :=
  OptReplay.advanceRup certDb 41345 [(39382,183), (39757,135), (37308,512)] (by decide +kernel)
private theorem r41346 : OptReplay.Span certDb 41346 41347 :=
  OptReplay.advanceRup certDb 41346 [(39757,135), (37323,512)] (by decide +kernel)
private theorem r41347 : OptReplay.Span certDb 41347 41348 :=
  OptReplay.advanceRup certDb 41347 [(39757,135), (37447,512)] (by decide +kernel)
private theorem r41348 : OptReplay.Span certDb 41348 41349 :=
  OptReplay.advanceRup certDb 41348 [(39382,183), (36586,512)] (by decide +kernel)
private theorem r41349 : OptReplay.Span certDb 41349 41350 :=
  OptReplay.advanceRup certDb 41349 [(39382,183), (37261,512)] (by decide +kernel)
private theorem r41350 : OptReplay.Span certDb 41350 41351 :=
  OptReplay.advanceRup certDb 41350 [(39382,183), (37332,512)] (by decide +kernel)
private theorem r41351 : OptReplay.Span certDb 41351 41352 :=
  OptReplay.advanceRup certDb 41351 [(39757,135), (37147,512)] (by decide +kernel)
private theorem r41352 : OptReplay.Span certDb 41352 41353 :=
  OptReplay.advanceRup certDb 41352 [(39382,183), (36607,512)] (by decide +kernel)
private theorem r41353 : OptReplay.Span certDb 41353 41354 :=
  OptReplay.advanceRup certDb 41353 [(39757,135), (37450,512)] (by decide +kernel)
private theorem r41354 : OptReplay.Span certDb 41354 41355 :=
  OptReplay.advanceRup certDb 41354 [(39757,135), (37267,512)] (by decide +kernel)
private theorem r41355 : OptReplay.Span certDb 41355 41356 :=
  OptReplay.advanceRup certDb 41355 [(39382,183), (37307,512)] (by decide +kernel)
private theorem r41356 : OptReplay.Span certDb 41356 41357 :=
  OptReplay.advanceRup certDb 41356 [(39757,135), (37337,512)] (by decide +kernel)
private theorem r41357 : OptReplay.Span certDb 41357 41358 :=
  OptReplay.advanceRup certDb 41357 [(39382,183), (38540,512)] (by decide +kernel)
private theorem r41358 : OptReplay.Span certDb 41358 41359 :=
  OptReplay.advanceRup certDb 41358 [(39382,183), (38615,512)] (by decide +kernel)
private theorem r41359 : OptReplay.Span certDb 41359 41360 :=
  OptReplay.advanceRup certDb 41359 [(39382,183), (38616,512)] (by decide +kernel)
private theorem r41360 : OptReplay.Span certDb 41360 41361 :=
  OptReplay.advanceRup certDb 41360 [(39757,135), (38833,512)] (by decide +kernel)
private theorem r41361 : OptReplay.Span certDb 41361 41362 :=
  OptReplay.advanceRup certDb 41361 [(39382,183), (39027,512)] (by decide +kernel)
private theorem r41362 : OptReplay.Span certDb 41362 41363 :=
  OptReplay.advanceRup certDb 41362 [(39757,135), (39040,512)] (by decide +kernel)
private theorem r41363 : OptReplay.Span certDb 41363 41364 :=
  OptReplay.advanceRup certDb 41363 [(39382,183), (39042,512)] (by decide +kernel)
private theorem r41364 : OptReplay.Span certDb 41364 41365 :=
  OptReplay.advanceRup certDb 41364 [(39757,135), (39191,512)] (by decide +kernel)
private theorem r41365 : OptReplay.Span certDb 41365 41366 :=
  OptReplay.advanceRup certDb 41365 [(39757,135), (39193,512)] (by decide +kernel)
private theorem r41366 : OptReplay.Span certDb 41366 41367 :=
  OptReplay.advanceRup certDb 41366 [(39757,135), (39273,512)] (by decide +kernel)
private theorem r41367 : OptReplay.Span certDb 41367 41368 :=
  OptReplay.advanceRup certDb 41367 [(39757,135), (39428,512)] (by decide +kernel)
private theorem r41368 : OptReplay.Span certDb 41368 41369 :=
  OptReplay.advanceRup certDb 41368 [(1151,71), (34845,103), (6989,79), (7321,512)] (by decide +kernel)
private theorem r41369 : OptReplay.Span certDb 41369 41370 :=
  OptReplay.advanceRup certDb 41369 [(23496,266), (3515,512)] (by decide +kernel)
private theorem r41370 : OptReplay.Span certDb 41370 41371 :=
  OptReplay.advanceRup certDb 41370 [(32522,271), (3759,295), (13942,512)] (by decide +kernel)
private theorem r41371 : OptReplay.Span certDb 41371 41372 :=
  OptReplay.advanceRup certDb 41371 [(38629,18), (6627,512)] (by decide +kernel)
private theorem r41372 : OptReplay.Span certDb 41372 41373 :=
  OptReplay.advanceRup certDb 41372 [(34528,59), (6623,11), (7315,318), (41370,375), (41371,3), (7267,262), (4244,295), (4186,359), (13942,270), (18949,512)] (by decide +kernel)
private theorem r41373 : OptReplay.Span certDb 41373 41374 :=
  OptReplay.advanceRup certDb 41373 [(24629,275), (3537,355), (7286,22), (7336,102), (37137,512)] (by decide +kernel)
private theorem r41374 : OptReplay.Span certDb 41374 41375 :=
  OptReplay.advanceRup certDb 41374 [(37137,23), (6853,87), (37054,512)] (by decide +kernel)
private theorem r41375 : OptReplay.Span certDb 41375 41376 :=
  OptReplay.advanceRup certDb 41375 [(23685,75), (23276,512)] (by decide +kernel)
private theorem r41376 : OptReplay.Span certDb 41376 41377 :=
  OptReplay.advanceRup certDb 41376 [(424,379), (751,283), (24936,306), (23352,512)] (by decide +kernel)
private theorem r41377 : OptReplay.Span certDb 41377 41378 :=
  OptReplay.advanceRup certDb 41377 [(37957,119), (7160,23), (39544,512)] (by decide +kernel)
private theorem r41378 : OptReplay.Span certDb 41378 41379 :=
  OptReplay.advanceRup certDb 41378 [(652,299), (41376,314), (36522,370), (4029,512)] (by decide +kernel)
private theorem r41379 : OptReplay.Span certDb 41379 41380 :=
  OptReplay.advanceRup certDb 41379 [(26668,375), (39261,271), (13950,512)] (by decide +kernel)
private theorem r41380 : OptReplay.Span certDb 41380 41381 :=
  OptReplay.advanceRup certDb 41380 [(7502,320), (33575,313), (538,361), (24170,400), (7520,488), (22865,384), (2417,481), (169,393), (36812,505), (26702,425), (14118,512)] (by decide +kernel)
private theorem r41381 : OptReplay.Span certDb 41381 41382 :=
  OptReplay.advanceRup certDb 41381 [(34023,425), (32053,409), (7476,280), (444,313), (4483,361), (14118,512)] (by decide +kernel)
private theorem r41382 : OptReplay.Span certDb 41382 41383 :=
  OptReplay.advanceRup certDb 41382 [(34728,505), (7524,376), (26532,272), (41381,385), (19138,424), (7528,408), (19378,400), (346,512)] (by decide +kernel)
private theorem r41383 : OptReplay.Span certDb 41383 41384 :=
  OptReplay.advanceRup certDb 41383 [(7476,280), (21379,432), (23877,313), (538,321), (4483,273), (22421,401), (14110,472), (21406,440), (40841,512)] (by decide +kernel)
private theorem r41384 : OptReplay.Span certDb 41384 41385 :=
  OptReplay.advanceRup certDb 41384 [(7476,280), (41383,361), (7520,488), (24149,337), (37452,369), (2425,473), (19162,345), (26804,313), (26880,321), (14110,512)] (by decide +kernel)
private theorem r41385 : OptReplay.Span certDb 41385 41386 :=
  OptReplay.advanceRup certDb 41385 [(21379,432), (33818,504), (41384,408), (2453,489), (7520,360), (538,321), (31798,312), (23617,280), (40570,336), (31926,512)] (by decide +kernel)
private theorem r41386 : OptReplay.Span certDb 41386 41387 :=
  OptReplay.advanceRup certDb 41386 [(34728,505), (41382,480), (22420,512)] (by decide +kernel)
private theorem r41387 : OptReplay.Span certDb 41387 41388 :=
  OptReplay.advanceRup certDb 41387 [(7478,288), (41385,512)] (by decide +kernel)
private theorem r41388 : OptReplay.Span certDb 41388 41389 :=
  OptReplay.advanceRup certDb 41388 [(21379,432), (7508,328), (41380,448), (41386,392), (33818,504), (41387,416), (1664,489), (1739,441), (1753,409), (3152,401), (7520,360), (7476,280), (26340,288), (23877,313), (4483,273), (21406,512)] (by decide +kernel)
private theorem r41389 : OptReplay.Span certDb 41389 41390 :=
  OptReplay.advanceRup certDb 41389 [(7520,488), (32086,409), (40164,417), (7476,280), (7478,288), (38033,512)] (by decide +kernel)
private theorem r41390 : OptReplay.Span certDb 41390 41391 :=
  OptReplay.advanceRup certDb 41390 [(29419,321), (7502,448), (41389,360), (36564,281), (7476,408), (36526,289), (346,401), (32086,489), (7478,416), (7538,392), (3151,512)] (by decide +kernel)
private theorem r41391 : OptReplay.Span certDb 41391 41392 :=
  OptReplay.advanceRup certDb 41391 [(25752,265), (27315,321), (35985,377), (28486,451), (5313,297), (676,329), (715,313), (4167,369), (5065,337), (7508,456), (40683,465), (40056,425), (22778,432), (14127,472), (39226,512)] (by decide +kernel)
private theorem r41392 : OptReplay.Span certDb 41392 41393 :=
  OptReplay.advanceRup certDb 41392 [(28486,451), (35985,377), (25752,265), (7524,504), (27315,321), (7502,448), (41391,281), (7476,408), (1726,457), (31211,473), (1659,489), (1736,417), (7508,328), (14127,336), (39970,512)] (by decide +kernel)
private theorem r41393 : OptReplay.Span certDb 41393 41394 :=
  OptReplay.advanceRup certDb 41393 [(29571,265), (575,353), (39842,369), (7449,376), (23665,313), (36555,361), (7520,488), (19346,425), (1659,505), (14118,512)] (by decide +kernel)
private theorem r41394 : OptReplay.Span certDb 41394 41395 :=
  OptReplay.advanceRup certDb 41394 [(7502,448), (41393,329), (7508,456), (1726,505), (24291,512)] (by decide +kernel)
private theorem r41395 : OptReplay.Span certDb 41395 41396 :=
  OptReplay.advanceRup certDb 41395 [(7476,408), (41394,320), (28524,329), (31210,345), (7508,456), (34693,361), (296,433), (198,481), (7520,488), (7550,416), (162,425), (1656,505), (2444,401), (3075,449), (7524,376), (14118,312), (21387,336), (38941,512)] (by decide +kernel)
private theorem r41396 : OptReplay.Span certDb 41396 41397 :=
  OptReplay.advanceRup certDb 41396 [(888,231), (921,223), (948,215), (40420,254), (6154,159), (857,239), (987,191), (5323,247), (39478,512)] (by decide +kernel)
private theorem r41397 : OptReplay.Span certDb 41397 41398 :=
  OptReplay.advanceRup certDb 41397 [(25749,489), (31200,473), (1626,417), (1620,457), (7520,360), (7478,288), (14110,312), (7508,328), (23617,280), (40570,336), (31926,512)] (by decide +kernel)
private theorem r41398 : OptReplay.Span certDb 41398 41399 :=
  OptReplay.advanceRup certDb 41398 [(25226,345), (434,361), (444,281), (7520,488), (7476,408), (23590,424), (2061,473), (2069,457), (2453,393), (16771,512)] (by decide +kernel)
private theorem r41399 : OptReplay.Span certDb 41399 41400 :=
  OptReplay.advanceRup certDb 41399 [(7520,488), (14118,424), (2071,417), (2061,473), (14110,512)] (by decide +kernel)
private theorem r41400 : OptReplay.Span certDb 41400 41401 :=
  OptReplay.advanceRup certDb 41400 [(31801,393), (41399,360), (36555,305), (21379,432), (34685,417), (115,481), (14110,472), (37376,512)] (by decide +kernel)
private theorem r41401 : OptReplay.Span certDb 41401 41402 :=
  OptReplay.advanceRup certDb 41401 [(24256,443), (7502,448), (41397,505), (7524,376), (41400,312), (434,361), (444,281), (41398,264), (7476,408), (24154,329), (3728,289), (35767,512)] (by decide +kernel)
private theorem r41402 : OptReplay.Span certDb 41402 41403 :=
  OptReplay.advanceRup certDb 41402 [(40822,289), (33575,329), (35767,512)] (by decide +kernel)
private theorem r41403 : OptReplay.Span certDb 41403 41404 :=
  OptReplay.advanceRup certDb 41403 [(24256,443), (27489,257), (34481,361), (7520,488), (25749,505), (41402,313), (14118,424), (162,457), (36794,433), (7508,328), (21379,304), (28524,512)] (by decide +kernel)
private theorem r41404 : OptReplay.Span certDb 41404 41405 :=
  OptReplay.advanceRup certDb 41404 [(41401,320), (41403,377), (7524,504), (56,465), (25749,489), (7520,360), (538,329), (36677,345), (36684,265), (7508,456), (7462,280), (1620,449), (23274,385), (7527,400), (123,433), (21379,304), (26478,256), (27315,512)] (by decide +kernel)
private theorem r41405 : OptReplay.Span certDb 41405 41406 :=
  OptReplay.advanceRup certDb 41405 [(6184,161), (5763,241), (19022,512)] (by decide +kernel)
private theorem r41406 : OptReplay.Span certDb 41406 41407 :=
  OptReplay.advanceRup certDb 41406 [(7439,246), (7438,244), (40725,215), (38805,151), (41285,512)] (by decide +kernel)
private theorem r41407 : OptReplay.Span certDb 41407 41408 :=
  OptReplay.advanceRup certDb 41407 [(19060,385), (34479,512)] (by decide +kernel)
private theorem r41408 : OptReplay.Span certDb 41408 41409 :=
  OptReplay.advanceRup certDb 41408 [(7520,488), (7508,328), (7524,376), (14118,312), (23260,369), (23674,257), (23665,305), (41388,512)] (by decide +kernel)
private theorem r41409 : OptReplay.Span certDb 41409 41410 :=
  OptReplay.advanceRup certDb 41409 [(7502,448), (7520,488), (19346,425), (41408,504), (27843,481), (1646,473), (1658,417), (1651,465), (1659,409), (31159,385), (7478,288), (14110,312), (40571,512)] (by decide +kernel)
private theorem r41410 : OptReplay.Span certDb 41410 41411 :=
  OptReplay.advanceRup certDb 41410 [(7508,328), (21379,432), (41388,256), (41390,512)] (by decide +kernel)
private theorem r41411 : OptReplay.Span certDb 41411 41412 :=
  OptReplay.advanceRup certDb 41411 [(1105,11), (1061,99), (38776,75), (27817,91), (7320,66), (7280,26), (6456,512)] (by decide +kernel)
private theorem r41412 : OptReplay.Span certDb 41412 41413 :=
  OptReplay.advanceRup certDb 41412 [(384,343), (1123,67), (19510,99), (26672,51), (7298,34), (7312,310), (38668,74), (6847,43), (3292,303), (1121,11), (6824,27), (13977,82), (38743,512)] (by decide +kernel)
private theorem r41413 : OptReplay.Span certDb 41413 41414 :=
  OptReplay.advanceRup certDb 41413 [(28597,507), (676,281), (39847,265), (499,289), (31114,377), (7476,408), (7478,416), (7524,504), (1736,512)] (by decide +kernel)
private theorem r41414 : OptReplay.Span certDb 41414 41415 :=
  OptReplay.advanceRup certDb 41414 [(7502,448), (41413,305), (21379,432), (41390,257), (24065,265), (32660,345), (21885,297), (40830,313), (7480,288), (24840,272), (24148,361), (23620,376), (7520,488), (23260,512)] (by decide +kernel)
private theorem r41415 : OptReplay.Span certDb 41415 41416 :=
  OptReplay.advanceRup certDb 41415 [(1029,161), (7431,224), (41268,240), (914,153), (40329,201), (40581,217), (7362,512)] (by decide +kernel)
private theorem r41416 : OptReplay.Span certDb 41416 41417 :=
  OptReplay.advanceRup certDb 41416 [(7390,172), (40327,191), (979,181), (981,141), (7405,184), (7400,176), (7359,136), (38612,512)] (by decide +kernel)
private theorem r41417 : OptReplay.Span certDb 41417 41418 :=
  OptReplay.advanceRup certDb 41417 [(24148,361), (7520,488), (7490,376), (23260,512)] (by decide +kernel)
private theorem r41418 : OptReplay.Span certDb 41418 41419 :=
  OptReplay.advanceRup certDb 41418 [(24065,265), (40830,512)] (by decide +kernel)
private theorem r41419 : OptReplay.Span certDb 41419 41420 :=
  OptReplay.advanceRup certDb 41419 [(41413,305), (21379,432), (28597,507), (41417,312), (41418,256), (41389,360), (434,377), (4092,289), (7524,504), (7478,416), (1626,512)] (by decide +kernel)
private theorem r41420 : OptReplay.Span certDb 41420 41421 :=
  OptReplay.advanceRup certDb 41420 [(41413,305), (21379,432), (115,481), (37376,473), (18291,489), (41419,296), (539,361), (7520,512)] (by decide +kernel)
private theorem r41421 : OptReplay.Span certDb 41421 41422 :=
  OptReplay.advanceRup certDb 41421 [(22389,507), (7567,482), (34564,499), (40576,411), (1263,500), (1236,412), (86,405), (1882,445), (1884,437), (1245,442), (21392,402), (32613,512)] (by decide +kernel)
private theorem r41422 : OptReplay.Span certDb 41422 41423 :=
  OptReplay.advanceRup certDb 41422 [(23485,507), (22749,395), (27344,498), (27317,426), (28486,483), (34957,419), (2362,475), (1978,467), (21382,410), (1239,420), (1251,468), (31259,444), (25301,477), (35350,509), (38744,501), (16485,512)] (by decide +kernel)
private theorem r41423 : OptReplay.Span certDb 41423 41424 :=
  OptReplay.advanceRup certDb 41423 [(38363,395), (27421,467), (21380,426), (21381,402), (2393,512)] (by decide +kernel)
private theorem r41424 : OptReplay.Span certDb 41424 41425 :=
  OptReplay.advanceRup certDb 41424 [(28426,427), (21385,458), (38359,402), (2382,512)] (by decide +kernel)
private theorem r41425 : OptReplay.Span certDb 41425 41426 :=
  OptReplay.advanceRup certDb 41425 [(38364,493), (36692,453), (8900,512)] (by decide +kernel)
private theorem r41426 : OptReplay.Span certDb 41426 41427 :=
  OptReplay.advanceRup certDb 41426 [(41423,418), (41424,466), (28426,427), (38363,395), (19967,459), (2340,483), (2939,443), (100,499), (24402,475), (1245,444), (1263,500), (41425,469), (31974,508), (37527,493), (1405,453), (8900,512)] (by decide +kernel)
private theorem r41427 : OptReplay.Span certDb 41427 41428 :=
  OptReplay.advanceRup certDb 41427 [(34728,392), (1638,512)] (by decide +kernel)
private theorem r41428 : OptReplay.Span certDb 41428 41429 :=
  OptReplay.advanceRup certDb 41428 [(7470,272), (14095,368), (31091,512)] (by decide +kernel)
private theorem r41429 : OptReplay.Span certDb 41429 41430 :=
  OptReplay.advanceRup certDb 41429 [(926,205), (832,245), (6053,189), (5851,237), (6059,157), (35760,172), (32833,228), (37033,512)] (by decide +kernel)
private theorem r41430 : OptReplay.Span certDb 41430 41431 :=
  OptReplay.advanceRup certDb 41430 [(7516,472), (14096,408), (2836,401), (248,393), (2117,497), (32086,489), (7538,512)] (by decide +kernel)
private theorem r41431 : OptReplay.Span certDb 41431 41432 :=
  OptReplay.advanceRup certDb 41431 [(40584,392), (36798,512)] (by decide +kernel)
private theorem r41432 : OptReplay.Span certDb 41432 41433 :=
  OptReplay.advanceRup certDb 41432 [(1880,437), (1882,413), (26063,512)] (by decide +kernel)
private theorem r41433 : OptReplay.Span certDb 41433 41434 :=
  OptReplay.advanceRup certDb 41433 [(23565,98), (1095,512)] (by decide +kernel)
private theorem r41434 : OptReplay.Span certDb 41434 41435 :=
  OptReplay.advanceRup certDb 41434 [(3267,359), (39070,512)] (by decide +kernel)
private theorem r41435 : OptReplay.Span certDb 41435 41436 :=
  OptReplay.advanceRup certDb 41435 [(32116,43), (27415,427), (1242,428), (25387,11), (7060,35), (7268,2), (6781,99), (6806,27), (7037,75), (6422,123), (1209,59), (1182,83), (1245,444), (34512,490), (37857,477), (35351,499), (321,437), (25396,493), (32,509), (1263,500), (36686,485), (1959,397), (1257,482), (40492,460), (38418,412), (31642,468), (40344,512)] (by decide +kernel)
private theorem r41436 : OptReplay.Span certDb 41436 41437 :=
  OptReplay.advanceRup certDb 41436 [(1233,18), (7060,35), (7037,75), (6422,123), (1209,59), (25387,11), (1182,83), (6806,27), (32116,43), (6781,99), (7268,2), (36694,451), (21381,466), (27415,427), (1242,428), (41435,442), (36666,444), (37857,477), (35351,499), (325,421), (1263,500), (1239,418), (36686,485), (1959,397), (234,475), (38418,412), (25708,512)] (by decide +kernel)
private theorem r41437 : OptReplay.Span certDb 41437 41438 :=
  OptReplay.advanceRup certDb 41437 [(507,335), (512,303), (3246,343), (7496,512)] (by decide +kernel)
private theorem r41438 : OptReplay.Span certDb 41438 41439 :=
  OptReplay.advanceRup certDb 41438 [(1233,18), (26672,90), (41436,114), (41433,512)] (by decide +kernel)
private theorem r41439 : OptReplay.Span certDb 41439 41440 :=
  OptReplay.advanceRup certDb 41439 [(37868,90), (23565,98), (1095,512)] (by decide +kernel)
private theorem r41440 : OptReplay.Span certDb 41440 41441 :=
  OptReplay.advanceRup certDb 41440 [(25708,474), (33,509), (234,419), (38744,512)] (by decide +kernel)
private theorem r41441 : OptReplay.Span certDb 41441 41442 :=
  OptReplay.advanceRup certDb 41441 [(7057,27), (1263,500), (41440,413), (1236,410), (27421,418), (27289,475), (34672,483), (19933,459), (25326,492), (41425,469), (24358,509), (19851,512)] (by decide +kernel)
private theorem r41442 : OptReplay.Span certDb 41442 41443 :=
  OptReplay.advanceRup certDb 41442 [(21381,466), (41441,498), (27714,458), (19984,512)] (by decide +kernel)
private theorem r41443 : OptReplay.Span certDb 41443 41444 :=
  OptReplay.advanceRup certDb 41443 [(41442,450), (27344,498), (27317,426), (28486,483), (34957,419), (22364,468), (25946,467), (40812,512)] (by decide +kernel)
private theorem r41444 : OptReplay.Span certDb 41444 41445 :=
  OptReplay.advanceRup certDb 41444 [(25311,419), (23491,459), (1239,420), (24901,492), (25714,461), (1248,512)] (by decide +kernel)
private theorem r41445 : OptReplay.Span certDb 41445 41446 :=
  OptReplay.advanceRup certDb 41445 [(1239,420), (24901,492), (25714,461), (1878,453), (1885,429), (40361,509), (1248,458), (37948,512)] (by decide +kernel)
private theorem r41446 : OptReplay.Span certDb 41446 41447 :=
  OptReplay.advanceRup certDb 41446 [(38360,427), (234,475), (2927,467), (1251,468), (40002,99), (94,405), (40011,512)] (by decide +kernel)
private theorem r41447 : OptReplay.Span certDb 41447 41448 :=
  OptReplay.advanceRup certDb 41447 [(7060,35), (7044,67), (7037,75), (6422,123), (1209,59), (25387,11), (1182,83), (36667,500), (41444,499), (41445,418), (234,475), (41446,459), (22389,507), (1248,460), (32613,403), (23079,493), (25326,106), (32332,99), (6806,27), (41438,404), (31281,508), (25439,512)] (by decide +kernel)
private theorem r41448 : OptReplay.Span certDb 41448 41449 :=
  OptReplay.advanceRup certDb 41448 [(86,493), (37725,429), (1411,509), (32373,512)] (by decide +kernel)
private theorem r41449 : OptReplay.Span certDb 41449 41450 :=
  OptReplay.advanceRup certDb 41449 [(25311,499), (234,475), (1263,500), (41446,459), (22389,507), (1248,460), (32613,403), (37861,477), (41448,405), (41438,107), (7307,42), (41443,512)] (by decide +kernel)
private theorem r41450 : OptReplay.Span certDb 41450 41451 :=
  OptReplay.advanceRup certDb 41450 [(1239,420), (38744,508), (1410,512)] (by decide +kernel)
private theorem r41451 : OptReplay.Span certDb 41451 41452 :=
  OptReplay.advanceRup certDb 41451 [(41449,419), (1239,420), (41450,501), (1263,498), (31654,468), (23491,459), (37049,461), (1248,512)] (by decide +kernel)
private theorem r41452 : OptReplay.Span certDb 41452 41453 :=
  OptReplay.advanceRup certDb 41452 [(7060,35), (7044,67), (7037,75), (6422,123), (1209,59), (1182,83), (41447,444), (41451,512)] (by decide +kernel)
private theorem r41453 : OptReplay.Span certDb 41453 41454 :=
  OptReplay.advanceRup certDb 41453 [(1245,444), (28597,507), (1239,420), (41450,501), (25301,477), (1263,498), (25255,395), (21380,426), (27415,467), (1251,468), (35350,509), (37049,461), (16485,474), (1248,458), (2015,512)] (by decide +kernel)
private theorem r41454 : OptReplay.Span certDb 41454 41455 :=
  OptReplay.advanceRup certDb 41454 [(1263,498), (1182,83), (1209,59), (6422,123), (7037,75), (7044,67), (7060,35), (41452,443), (41453,418), (1245,444), (32116,107), (32391,98), (25305,492), (34965,459), (23575,461), (1248,512)] (by decide +kernel)
private theorem r41455 : OptReplay.Span certDb 41455 41456 :=
  OptReplay.advanceRup certDb 41455 [(1209,59), (41452,443), (1245,444), (7037,75), (6422,123), (1182,83), (1263,498), (41454,43), (33436,106), (35351,26), (6806,512)] (by decide +kernel)
private theorem r41456 : OptReplay.Span certDb 41456 41457 :=
  OptReplay.advanceRup certDb 41456 [(1209,59), (41452,443), (1245,444), (7037,75), (6422,123), (1182,83), (6806,27), (32116,43), (35351,512)] (by decide +kernel)
private theorem r41457 : OptReplay.Span certDb 41457 41458 :=
  OptReplay.advanceRup certDb 41457 [(22579,402), (25316,512)] (by decide +kernel)
private theorem r41458 : OptReplay.Span certDb 41458 41459 :=
  OptReplay.advanceRup certDb 41458 [(34721,127), (6897,47), (13983,512)] (by decide +kernel)
private theorem r41459 : OptReplay.Span certDb 41459 41460 :=
  OptReplay.advanceRup certDb 41459 [(625,289), (496,369), (31226,512)] (by decide +kernel)
private theorem r41460 : OptReplay.Span certDb 41460 41461 :=
  OptReplay.advanceRup certDb 41460 [(31446,507), (38363,411), (21382,512)] (by decide +kernel)
private theorem r41461 : OptReplay.Span certDb 41461 41462 :=
  OptReplay.advanceRup certDb 41461 [(5074,327), (5092,279), (3301,343), (32220,263), (7458,512)] (by decide +kernel)
private theorem r41462 : OptReplay.Span certDb 41462 41463 :=
  OptReplay.advanceRup certDb 41462 [(23534,320), (4724,273), (4723,297), (7470,400), (7488,424), (26702,512)] (by decide +kernel)
private theorem r41463 : OptReplay.Span certDb 41463 41464 :=
  OptReplay.advanceRup certDb 41463 [(31447,115), (39784,43), (7329,90), (26507,59), (7307,106), (6805,512)] (by decide +kernel)
private theorem r41464 : OptReplay.Span certDb 41464 41465 :=
  OptReplay.advanceRup certDb 41464 [(1109,111), (38397,15), (16570,512)] (by decide +kernel)
private theorem r41465 : OptReplay.Span certDb 41465 41466 :=
  OptReplay.advanceRup certDb 41465 [(38746,383), (39261,512)] (by decide +kernel)
private theorem r41466 : OptReplay.Span certDb 41466 41467 :=
  OptReplay.advanceRup certDb 41466 [(7328,338), (34720,103), (37511,79), (40678,63), (7336,354), (38636,299), (7315,314), (572,259), (24259,282), (4354,512)] (by decide +kernel)
private theorem r41467 : OptReplay.Span certDb 41467 41468 :=
  OptReplay.advanceRup certDb 41467 [(38393,87), (1217,39), (37852,55), (6531,95), (17722,290), (41466,71), (7300,62), (38665,355), (6897,103), (7336,512)] (by decide +kernel)
private theorem r41468 : OptReplay.Span certDb 41468 41469 :=
  OptReplay.advanceRup certDb 41468 [(7267,258), (6565,15), (1057,127), (25084,103), (7273,30), (7336,354), (23558,70), (572,291), (1193,39), (13938,512)] (by decide +kernel)
private theorem r41469 : OptReplay.Span certDb 41469 41470 :=
  OptReplay.advanceRup certDb 41469 [(7463,362), (41467,7), (7267,258), (41468,63), (7315,314), (24206,323), (4390,339), (13939,70), (7328,86), (23914,346), (4637,355), (7336,102), (25983,30), (37949,512)] (by decide +kernel)
private theorem r41470 : OptReplay.Span certDb 41470 41471 :=
  OptReplay.advanceRup certDb 41470 [(38686,74), (7463,362), (35316,43), (1163,59), (34980,99), (7066,3), (37905,83), (41469,47), (7305,298), (532,315), (25250,323), (7315,62), (34981,355), (13939,70), (7336,102), (34982,512)] (by decide +kernel)
private theorem r41471 : OptReplay.Span certDb 41471 41472 :=
  OptReplay.advanceRup certDb 41471 [(40678,7), (1193,39), (6538,87), (38710,79), (7271,14), (7308,54), (6563,512)] (by decide +kernel)
private theorem r41472 : OptReplay.Span certDb 41472 41473 :=
  OptReplay.advanceRup certDb 41472 [(23571,99), (1191,11), (32747,115), (7279,18), (7329,122), (39786,512)] (by decide +kernel)
private theorem r41473 : OptReplay.Span certDb 41473 41474 :=
  OptReplay.advanceRup certDb 41473 [(1189,51), (1074,59), (23967,512)] (by decide +kernel)
private theorem r41474 : OptReplay.Span certDb 41474 41475 :=
  OptReplay.advanceRup certDb 41474 [(1239,420), (23244,91), (1254,476), (25132,445), (1245,442), (7279,114), (22634,501), (7287,26), (6446,123), (17748,429), (28597,507), (23222,99), (1260,492), (34550,499), (20075,402), (39031,389), (7571,466), (332,411), (20267,468), (27415,427), (32774,484), (17776,512)] (by decide +kernel)
private theorem r41475 : OptReplay.Span certDb 41475 41476 :=
  OptReplay.advanceRup certDb 41475 [(7287,26), (6446,123), (1239,420), (17748,429), (23222,99), (23244,91), (1254,476), (25132,445), (1245,442), (41474,490), (34250,466), (156,403), (1233,404), (40687,469), (20265,512)] (by decide +kernel)
private theorem r41476 : OptReplay.Span certDb 41476 41477 :=
  OptReplay.advanceRup certDb 41476 [(37773,345), (34986,272), (3730,313), (28549,321), (39763,512)] (by decide +kernel)
private theorem r41477 : OptReplay.Span certDb 41477 41478 :=
  OptReplay.advanceRup certDb 41477 [(1258,228), (1089,55), (35810,39), (1249,204), (40106,247), (35127,181), (5964,165), (5656,245), (41272,512)] (by decide +kernel)
private theorem r41478 : OptReplay.Span certDb 41478 41479 :=
  OptReplay.advanceRup certDb 41478 [(36612,252), (787,512)] (by decide +kernel)
private theorem r41479 : OptReplay.Span certDb 41479 41480 :=
  OptReplay.advanceRup certDb 41479 [(35810,39), (32408,70), (6510,103), (19068,127), (1079,111), (1089,55), (41477,206), (40398,191), (32398,159), (1246,188), (41478,512)] (by decide +kernel)
private theorem r41480 : OptReplay.Span certDb 41480 41481 :=
  OptReplay.advanceRup certDb 41480 [(40102,79), (26753,46), (37872,7), (35810,39), (19068,127), (7273,30), (39588,63), (1079,111), (1087,87), (1089,55), (32398,207), (1249,204), (40106,247), (926,213), (37404,166), (1252,214), (34156,252), (5955,191), (787,189), (1246,512)] (by decide +kernel)
private theorem r41481 : OptReplay.Span certDb 41481 41482 :=
  OptReplay.advanceRup certDb 41481 [(41480,159), (40102,79), (35810,39), (1079,111), (1087,87), (1089,55), (926,213), (35127,181), (37404,166), (1252,214), (39297,237), (5945,151), (1261,238), (41280,190), (5785,512)] (by decide +kernel)
private theorem r41482 : OptReplay.Span certDb 41482 41483 :=
  OptReplay.advanceRup certDb 41482 [(40102,79), (26753,46), (37872,7), (35810,39), (19068,127), (7273,30), (39588,63), (1079,111), (7321,70), (6998,95), (1087,87), (41481,205), (1249,206), (40402,143), (33742,239), (7367,150), (1261,236), (30860,213), (5940,215), (1252,512)] (by decide +kernel)
private theorem r41483 : OptReplay.Span certDb 41483 41484 :=
  OptReplay.advanceRup certDb 41483 [(817,167), (40106,206), (40096,512)] (by decide +kernel)
private theorem r41484 : OptReplay.Span certDb 41484 41485 :=
  OptReplay.advanceRup certDb 41484 [(890,159), (33742,239), (1237,156), (1261,236), (934,189), (5856,197), (1246,190), (35045,215), (40516,255), (5931,223), (7425,512)] (by decide +kernel)
private theorem r41485 : OptReplay.Span certDb 41485 41486 :=
  OptReplay.advanceRup certDb 41485 [(41483,247), (40102,79), (26753,46), (37872,7), (35810,39), (1079,111), (1087,87), (1089,55), (41482,102), (6515,15), (25084,63), (6510,71), (33494,31), (33255,245), (41484,207), (1249,204), (926,213), (928,197), (929,157), (35127,181), (34390,189), (1252,214), (1237,158), (39297,237), (22860,222), (5930,512)] (by decide +kernel)
private theorem r41486 : OptReplay.Span certDb 41486 41487 :=
  OptReplay.advanceRup certDb 41486 [(33715,223), (5786,159), (5785,167), (1237,156), (1240,164), (39307,512)] (by decide +kernel)
private theorem r41487 : OptReplay.Span certDb 41487 41488 :=
  OptReplay.advanceRup certDb 41487 [(1237,156), (41289,148), (5873,512)] (by decide +kernel)
private theorem r41488 : OptReplay.Span certDb 41488 41489 :=
  OptReplay.advanceRup certDb 41488 [(1261,236), (5871,181), (34610,189), (41487,158), (923,223), (5955,167), (36052,512)] (by decide +kernel)
private theorem r41489 : OptReplay.Span certDb 41489 41490 :=
  OptReplay.advanceRup certDb 41489 [(37208,295), (3246,367), (7381,160), (7435,232), (5716,512)] (by decide +kernel)
private theorem r41490 : OptReplay.Span certDb 41490 41491 :=
  OptReplay.advanceRup certDb 41490 [(6141,153), (878,225), (41282,512)] (by decide +kernel)
private theorem r41491 : OptReplay.Span certDb 41491 41492 :=
  OptReplay.advanceRup certDb 41491 [(843,241), (887,145), (39276,129), (41299,262), (3288,351), (383,359), (35988,327), (41490,193), (41290,278), (3235,375), (14081,216), (5883,225), (947,153), (41282,512)] (by decide +kernel)
private theorem r41492 : OptReplay.Span certDb 41492 41493 :=
  OptReplay.advanceRup certDb 41492 [(7420,208), (41491,137), (7360,270), (41461,319), (587,351), (32220,263), (28691,359), (7475,278), (41299,128), (460,375), (41366,512)] (by decide +kernel)
private theorem r41493 : OptReplay.Span certDb 41493 41494 :=
  OptReplay.advanceRup certDb 41493 [(27347,377), (37446,257), (497,369), (36761,345), (31908,289), (31130,512)] (by decide +kernel)
private theorem r41494 : OptReplay.Span certDb 41494 41495 :=
  OptReplay.advanceRup certDb 41494 [(7420,208), (41492,335), (7496,302), (391,263), (40843,271), (41299,128), (7360,136), (33729,241), (39276,512)] (by decide +kernel)
private theorem r41495 : OptReplay.Span certDb 41495 41496 :=
  OptReplay.advanceRup certDb 41495 [(40393,207), (38605,175), (41269,512)] (by decide +kernel)
private theorem r41496 : OptReplay.Span certDb 41496 41497 :=
  OptReplay.advanceRup certDb 41496 [(14073,320), (7431,352), (26477,313), (4723,297), (7490,512)] (by decide +kernel)
private theorem r41497 : OptReplay.Span certDb 41497 41498 :=
  OptReplay.advanceRup certDb 41497 [(33494,31), (7300,94), (7288,54), (32667,87), (32668,79), (1237,156), (1047,127), (38055,47), (1252,212), (39406,512)] (by decide +kernel)
private theorem r41498 : OptReplay.Span certDb 41498 41499 :=
  OptReplay.advanceRup certDb 41498 [(6486,55), (39596,512)] (by decide +kernel)
private theorem r41499 : OptReplay.Span certDb 41499 41500 :=
  OptReplay.advanceRup certDb 41499 [(1258,228), (30854,6), (827,245), (34610,205), (37852,55), (37511,79), (8894,512)] (by decide +kernel)
private theorem r41500 : OptReplay.Span certDb 41500 41501 :=
  OptReplay.advanceRup certDb 41500 [(41279,254), (1252,212), (5800,239), (5368,175), (41498,111), (1261,236), (7309,46), (5866,181), (41499,102), (5861,205), (5643,245), (40445,95), (1133,55), (28600,79), (8894,512)] (by decide +kernel)
private theorem r41501 : OptReplay.Span certDb 41501 41502 :=
  OptReplay.advanceRup certDb 41501 [(1258,228), (30854,6), (827,245), (5838,165), (5830,221), (39865,181), (1217,39), (41272,512)] (by decide +kernel)
private theorem r41502 : OptReplay.Span certDb 41502 41503 :=
  OptReplay.advanceRup certDb 41502 [(6510,23), (35084,95), (25983,30), (1255,220), (40531,512)] (by decide +kernel)
private theorem r41503 : OptReplay.Span certDb 41503 41504 :=
  OptReplay.advanceRup certDb 41503 [(1237,30), (40501,512)] (by decide +kernel)
private theorem r41504 : OptReplay.Span certDb 41504 41505 :=
  OptReplay.advanceRup certDb 41504 [(1261,236), (871,197), (874,149), (41502,103), (1258,228), (827,245), (5839,157), (5838,165), (5840,133), (5830,221), (39865,181), (7354,212), (1255,94), (41503,158), (1151,39), (1147,79), (40445,174), (6162,151), (1240,166), (36042,512)] (by decide +kernel)
private theorem r41505 : OptReplay.Span certDb 41505 41506 :=
  OptReplay.advanceRup certDb 41505 [(873,173), (1243,46), (1258,228), (827,245), (1264,118), (5839,157), (1237,30), (5830,221), (39865,181), (5838,165), (41499,126), (33538,55), (6216,39), (41272,512)] (by decide +kernel)
private theorem r41506 : OptReplay.Span certDb 41506 41507 :=
  OptReplay.advanceRup certDb 41506 [(1261,236), (874,149), (871,197), (1258,228), (5840,133), (7354,212), (5830,221), (5839,157), (827,245), (873,173), (41279,254), (1237,30), (41503,95), (1255,222), (761,247), (768,215), (41267,166), (1264,118), (5372,175), (1243,46), (36749,87), (41505,71), (38649,38), (7321,78), (23558,63), (37983,7), (37957,512)] (by decide +kernel)
private theorem r41507 : OptReplay.Span certDb 41507 41508 :=
  OptReplay.advanceRup certDb 41507 [(874,149), (37002,87), (40102,23), (37437,39), (1234,150), (1240,166), (40356,215), (6207,175), (6049,223), (40445,95), (1255,512)] (by decide +kernel)
private theorem r41508 : OptReplay.Span certDb 41508 41509 :=
  OptReplay.advanceRup certDb 41508 [(41506,158), (1261,236), (1258,228), (5830,221), (39865,181), (866,205), (5838,165), (827,245), (41507,79), (1249,206), (7321,70), (918,223), (41504,214), (1255,94), (40725,247), (6523,55), (1151,39), (41272,512)] (by decide +kernel)
private theorem r41509 : OptReplay.Span certDb 41509 41510 :=
  OptReplay.advanceRup certDb 41509 [(34277,31), (39725,15), (26696,63), (1151,39), (40679,7), (7281,22), (7271,46), (24876,512)] (by decide +kernel)
private theorem r41510 : OptReplay.Span certDb 41510 41511 :=
  OptReplay.advanceRup certDb 41510 [(34277,31), (34439,87), (41509,95), (1255,222), (7330,126), (923,191), (918,207), (819,167), (5610,151), (1249,78), (1240,38), (8886,54), (23786,512)] (by decide +kernel)
private theorem r41511 : OptReplay.Span certDb 41511 41512 :=
  OptReplay.advanceRup certDb 41511 [(41299,128), (970,193), (34385,161), (937,217), (7383,184), (5907,233), (33971,153), (37389,240), (7435,366), (5730,225), (37136,359), (3254,287), (41282,512)] (by decide +kernel)
private theorem r41512 : OptReplay.Span certDb 41512 41513 :=
  OptReplay.advanceRup certDb 41512 [(3676,313), (3680,273), (7405,184), (7370,144), (6134,512)] (by decide +kernel)
private theorem r41513 : OptReplay.Span certDb 41513 41514 :=
  OptReplay.advanceRup certDb 41513 [(25755,376), (41512,353), (7431,224), (6003,145), (908,153), (41290,192), (40347,512)] (by decide +kernel)
private theorem r41514 : OptReplay.Span certDb 41514 41515 :=
  OptReplay.advanceRup certDb 41514 [(41513,336), (25732,273), (5062,289), (7370,144), (7381,160), (850,241), (40346,153), (974,129), (6003,225), (14015,136), (7350,248), (8545,512)] (by decide +kernel)
private theorem r41515 : OptReplay.Span certDb 41515 41516 :=
  OptReplay.advanceRup certDb 41515 [(38941,313), (35411,512)] (by decide +kernel)
private theorem r41516 : OptReplay.Span certDb 41516 41517 :=
  OptReplay.advanceRup certDb 41516 [(5767,241), (1040,137), (14015,512)] (by decide +kernel)
private theorem r41517 : OptReplay.Span certDb 41517 41518 :=
  OptReplay.advanceRup certDb 41517 [(7431,352), (41282,376), (41515,512)] (by decide +kernel)
private theorem r41518 : OptReplay.Span certDb 41518 41519 :=
  OptReplay.advanceRup certDb 41518 [(7435,366), (3254,287), (3253,295), (32722,359), (26669,375), (3255,279), (3330,319), (3261,271), (38708,327), (41514,209), (7420,336), (25732,273), (5062,289), (7370,144), (7381,160), (41516,153), (41517,224), (5734,241), (6024,185), (6014,169), (14015,136), (7393,248), (8542,512)] (by decide +kernel)
private theorem r41519 : OptReplay.Span certDb 41519 41520 :=
  OptReplay.advanceRup certDb 41519 [(25732,273), (5062,289), (7370,144), (7381,160), (1041,153), (40416,225), (41517,512)] (by decide +kernel)
private theorem r41520 : OptReplay.Span certDb 41520 41521 :=
  OptReplay.advanceRup certDb 41520 [(7435,366), (3255,279), (32722,359), (3253,295), (3254,287), (41518,263), (41299,128), (38837,326), (26725,319), (41519,337), (25755,376), (7420,208), (41512,353), (37387,240), (7431,224), (5730,512)] (by decide +kernel)
private theorem r41521 : OptReplay.Span certDb 41521 41522 :=
  OptReplay.advanceRup certDb 41521 [(877,225), (25755,376), (7420,208), (5711,241), (5907,185), (39274,129), (41299,262), (3340,279), (3330,319), (383,359), (41512,353), (7431,512)] (by decide +kernel)
private theorem r41522 : OptReplay.Span certDb 41522 41523 :=
  OptReplay.advanceRup certDb 41522 [(25732,273), (877,225), (3340,279), (392,287), (7370,144), (41517,152), (5917,512)] (by decide +kernel)
private theorem r41523 : OptReplay.Span certDb 41523 41524 :=
  OptReplay.advanceRup certDb 41523 [(877,225), (842,241), (5916,177), (5927,161), (7382,512)] (by decide +kernel)
private theorem r41524 : OptReplay.Span certDb 41524 41525 :=
  OptReplay.advanceRup certDb 41524 [(25732,273), (877,225), (41522,263), (41299,128), (41523,145), (7370,278), (23663,287), (41517,152), (5914,185), (36579,512)] (by decide +kernel)
private theorem r41525 : OptReplay.Span certDb 41525 41526 :=
  OptReplay.advanceRup certDb 41525 [(37446,257), (7416,200), (41520,232), (41521,336), (25732,273), (5062,289), (41524,358), (552,295), (383,263), (3281,279), (7381,160), (41299,128), (7370,144), (5927,512)] (by decide +kernel)
private theorem r41526 : OptReplay.Span certDb 41526 41527 :=
  OptReplay.advanceRup certDb 41526 [(25732,337), (4735,353), (7420,208), (7431,224), (35992,512)] (by decide +kernel)
private theorem r41527 : OptReplay.Span certDb 41527 41528 :=
  OptReplay.advanceRup certDb 41527 [(41299,128), (7458,326), (547,359), (41526,273), (7370,144), (974,209), (1041,153), (36002,225), (7420,336), (41517,512)] (by decide +kernel)
private theorem r41528 : OptReplay.Span certDb 41528 41529 :=
  OptReplay.advanceRup certDb 41528 [(659,297), (7435,232), (7431,352), (41517,152), (41515,377), (36575,185), (39282,193), (812,249), (16710,168), (1029,161), (5904,217), (7383,512)] (by decide +kernel)
private theorem r41529 : OptReplay.Span certDb 41529 41530 :=
  OptReplay.advanceRup certDb 41529 [(25333,326), (5085,512)] (by decide +kernel)
private theorem r41530 : OptReplay.Span certDb 41530 41531 :=
  OptReplay.advanceRup certDb 41530 [(7435,232), (14015,136), (40461,225), (39276,209), (41528,337), (7420,512)] (by decide +kernel)
private theorem r41531 : OptReplay.Span certDb 41531 41532 :=
  OptReplay.advanceRup certDb 41531 [(37446,257), (41525,334), (3320,319), (3247,367), (3286,351), (663,303), (3322,263), (3214,375), (664,287), (7435,232), (41299,128), (41527,278), (35644,359), (41526,273), (41529,271), (41530,240), (841,225), (33729,209), (41528,337), (7420,512)] (by decide +kernel)
private theorem r41532 : OptReplay.Span certDb 41532 41533 :=
  OptReplay.advanceRup certDb 41532 [(36575,185), (5717,201), (36580,512)] (by decide +kernel)
private theorem r41533 : OptReplay.Span certDb 41533 41534 :=
  OptReplay.advanceRup certDb 41533 [(25252,271), (3223,375), (14015,512)] (by decide +kernel)
private theorem r41534 : OptReplay.Span certDb 41534 41535 :=
  OptReplay.advanceRup certDb 41534 [(800,249), (841,241), (5884,217), (7421,512)] (by decide +kernel)
private theorem r41535 : OptReplay.Span certDb 41535 41536 :=
  OptReplay.advanceRup certDb 41535 [(1152,63), (1246,188), (38304,7), (23639,111), (1145,87), (1148,31), (1261,236), (19228,54), (33552,512)] (by decide +kernel)
private theorem r41536 : OptReplay.Span certDb 41536 41537 :=
  OptReplay.advanceRup certDb 41536 [(41280,158), (5869,237), (6117,213), (1261,110), (35934,141), (26750,15), (8883,118), (7365,148), (34619,87), (35111,103), (35719,54), (40007,46), (38055,512)] (by decide +kernel)
private theorem r41537 : OptReplay.Span certDb 41537 41538 :=
  OptReplay.advanceRup certDb 41537 [(1246,62), (37117,87), (38808,15), (32550,31), (41280,158), (1261,110), (23547,103), (6714,79), (37031,119), (8883,140), (33070,157), (981,173), (5982,229), (40583,213), (7397,252), (1258,230), (37251,214), (37252,512)] (by decide +kernel)
private theorem r41538 : OptReplay.Span certDb 41538 41539 :=
  OptReplay.advanceRup certDb 41538 [(1246,62), (38808,15), (32550,31), (41537,236), (870,141), (5873,157), (8883,118), (8886,54), (6526,512)] (by decide +kernel)
private theorem r41539 : OptReplay.Span certDb 41539 41540 :=
  OptReplay.advanceRup certDb 41539 [(1148,31), (1147,71), (1152,39), (35024,127), (6714,111), (6856,103), (1261,236), (25142,118), (38662,6), (6526,55), (40102,23), (6531,47), (1234,148), (34360,252), (5880,181), (5428,157), (8886,512)] (by decide +kernel)
private theorem r41540 : OptReplay.Span certDb 41540 41541 :=
  OptReplay.advanceRup certDb 41540 [(1255,94), (1249,78), (41539,63), (1246,188), (1008,173), (1005,181), (7396,212), (35426,237), (6129,149), (1261,110), (1234,22), (35417,512)] (by decide +kernel)
private theorem r41541 : OptReplay.Span certDb 41541 41542 :=
  OptReplay.advanceRup certDb 41541 [(1255,94), (41540,204), (41536,189), (1246,62), (32550,31), (38808,15), (37117,87), (41539,79), (37031,119), (33788,110), (8883,140), (1114,23), (870,237), (1234,148), (41537,512)] (by decide +kernel)
private theorem r41542 : OptReplay.Span certDb 41542 41543 :=
  OptReplay.advanceRup certDb 41542 [(1246,62), (7387,196), (1152,39), (37117,87), (957,213), (1240,166), (1252,214), (35736,174), (35438,512)] (by decide +kernel)
private theorem r41543 : OptReplay.Span certDb 41543 41544 :=
  OptReplay.advanceRup certDb 41543 [(1152,39), (37117,87), (1240,166), (35736,174), (1022,143), (35438,215), (7367,246), (1252,212), (36036,23), (6119,149), (1234,512)] (by decide +kernel)
private theorem r41544 : OptReplay.Span certDb 41544 41545 :=
  OptReplay.advanceRup certDb 41544 [(1255,94), (41280,158), (5861,237), (6118,157), (6119,149), (958,181), (1261,110), (1234,22), (1079,119), (36033,79), (35745,166), (36057,175), (35736,512)] (by decide +kernel)
private theorem r41545 : OptReplay.Span certDb 41545 41546 :=
  OptReplay.advanceRup certDb 41545 [(41280,158), (35736,174), (5958,231), (35438,215), (1252,86), (38832,118), (34619,512)] (by decide +kernel)
private theorem r41546 : OptReplay.Span certDb 41546 41547 :=
  OptReplay.advanceRup certDb 41546 [(1047,127), (36599,78), (36589,512)] (by decide +kernel)
private theorem r41547 : OptReplay.Span certDb 41547 41548 :=
  OptReplay.advanceRup certDb 41547 [(41374,103), (41280,158), (1145,87), (41535,229), (1252,214), (1258,230), (5942,512)] (by decide +kernel)
private theorem r41548 : OptReplay.Span certDb 41548 41549 :=
  OptReplay.advanceRup certDb 41548 [(1255,94), (41280,158), (41542,188), (41543,63), (41544,213), (41545,167), (7389,198), (1240,38), (38304,7), (38354,15), (1151,71), (41374,103), (41546,119), (38291,47), (41547,79), (35810,23), (33442,30), (7272,86), (6974,55), (1234,148), (32882,512)] (by decide +kernel)
private theorem r41549 : OptReplay.Span certDb 41549 41550 :=
  OptReplay.advanceRup certDb 41549 [(1152,63), (1246,188), (37786,111), (1261,236), (41374,103), (41280,158), (41535,229), (41547,212), (1258,230), (35426,206), (890,512)] (by decide +kernel)
private theorem r41550 : OptReplay.Span certDb 41550 41551 :=
  OptReplay.advanceRup certDb 41550 [(628,311), (37937,512)] (by decide +kernel)
private theorem r41551 : OptReplay.Span certDb 41551 41552 :=
  OptReplay.advanceRup certDb 41551 [(23657,271), (41550,335), (31255,512)] (by decide +kernel)
private theorem r41552 : OptReplay.Span certDb 41552 41553 :=
  OptReplay.advanceRup certDb 41552 [(1030,137), (7362,216), (40122,144), (21816,512)] (by decide +kernel)
private theorem r41553 : OptReplay.Span certDb 41553 41554 :=
  OptReplay.advanceRup certDb 41553 [(1151,71), (1152,63), (41374,103), (41546,119), (1258,228), (41535,79), (1249,204), (35810,23), (33430,149), (1234,512)] (by decide +kernel)
private theorem r41554 : OptReplay.Span certDb 41554 41555 :=
  OptReplay.advanceRup certDb 41554 [(5969,213), (5979,189), (904,133), (900,197), (902,181), (831,245), (7354,148), (41538,512)] (by decide +kernel)
private theorem r41555 : OptReplay.Span certDb 41555 41556 :=
  OptReplay.advanceRup certDb 41555 [(32550,31), (38808,15), (37117,87), (28828,55), (23547,111), (33816,245), (33788,512)] (by decide +kernel)
private theorem r41556 : OptReplay.Span certDb 41556 41557 :=
  OptReplay.advanceRup certDb 41556 [(917,207), (1249,204), (5604,151), (41555,63), (30409,86), (35034,512)] (by decide +kernel)
private theorem r41557 : OptReplay.Span certDb 41557 41558 :=
  OptReplay.advanceRup certDb 41557 [(41556,118), (34619,87), (23559,63), (30409,512)] (by decide +kernel)
private theorem r41558 : OptReplay.Span certDb 41558 41559 :=
  OptReplay.advanceRup certDb 41558 [(921,167), (917,207), (41267,246), (5604,151), (41553,39), (1240,164), (1249,204), (41554,229), (1258,102), (41557,512)] (by decide +kernel)
private theorem r41559 : OptReplay.Span certDb 41559 41560 :=
  OptReplay.advanceRup certDb 41559 [(921,167), (41267,246), (5604,151), (916,215), (917,207), (41553,39), (1240,164), (41558,78), (32530,15), (1145,87), (1148,31), (41539,63), (32527,127), (1252,212), (1246,188), (32668,119), (5461,253), (1008,173), (1005,181), (5689,245), (6129,149), (8889,46), (8883,140), (1234,22), (1109,111), (36033,156), (1261,236), (8612,512)] (by decide +kernel)
private theorem r41560 : OptReplay.Span certDb 41560 41561 :=
  OptReplay.advanceRup certDb 41560 [(7300,70), (1246,188), (1108,111), (1128,103), (1261,236), (1258,228), (5838,512)] (by decide +kernel)
private theorem r41561 : OptReplay.Span certDb 41561 41562 :=
  OptReplay.advanceRup certDb 41561 [(1114,23), (1106,103), (1234,148), (39650,512)] (by decide +kernel)
private theorem r41562 : OptReplay.Span certDb 41562 41563 :=
  OptReplay.advanceRup certDb 41562 [(39650,149), (1234,22), (40102,119), (26757,512)] (by decide +kernel)
private theorem r41563 : OptReplay.Span certDb 41563 41564 :=
  OptReplay.advanceRup certDb 41563 [(27855,127), (35813,87), (40102,119), (7330,512)] (by decide +kernel)
private theorem r41564 : OptReplay.Span certDb 41564 41565 :=
  OptReplay.advanceRup certDb 41564 [(876,141), (828,245), (22842,14), (20165,47), (36206,7), (32492,31), (6316,127), (34360,252), (8886,156), (5428,512)] (by decide +kernel)
private theorem r41565 : OptReplay.Span certDb 41565 41566 :=
  OptReplay.advanceRup certDb 41565 [(1240,164), (41560,62), (41561,111), (1261,236), (41562,102), (1128,71), (1129,55), (41563,23), (1234,148), (5880,181), (5881,173), (876,141), (41564,118), (37002,87), (1046,127), (1252,212), (29161,15), (28600,47), (5420,253), (39826,512)] (by decide +kernel)
private theorem r41566 : OptReplay.Span certDb 41566 41567 :=
  OptReplay.advanceRup certDb 41566 [(1201,55), (6878,103), (1258,228), (38550,87), (21520,15), (902,181), (37437,22), (1114,111), (39588,31), (40102,119), (1261,236), (8886,156), (33020,512)] (by decide +kernel)
private theorem r41567 : OptReplay.Span certDb 41567 41568 :=
  OptReplay.advanceRup certDb 41567 [(1005,181), (5838,237), (5989,157), (5990,149), (1261,110), (1234,22), (23555,55), (40357,31), (8886,512)] (by decide +kernel)
private theorem r41568 : OptReplay.Span certDb 41568 41569 :=
  OptReplay.advanceRup certDb 41568 [(41269,174), (41566,63), (1246,188), (37983,7), (1005,181), (41567,229), (1258,102), (1132,55), (1128,71), (38595,31), (37699,111), (26727,119), (36317,15), (24483,87), (35700,245), (8886,156), (1261,236), (22842,140), (1252,212), (8612,512)] (by decide +kernel)
private theorem r41569 : OptReplay.Span certDb 41569 41570 :=
  OptReplay.advanceRup certDb 41569 [(1246,188), (1132,55), (38595,31), (37699,111), (24483,87), (1261,236), (1252,212), (19228,229), (5643,245), (5866,181), (7386,512)] (by decide +kernel)
private theorem r41570 : OptReplay.Span certDb 41570 41571 :=
  OptReplay.advanceRup certDb 41570 [(3088,433), (19931,512)] (by decide +kernel)
private theorem r41571 : OptReplay.Span certDb 41571 41572 :=
  OptReplay.advanceRup certDb 41571 [(7380,416), (37920,393), (32157,409), (19931,432), (27448,465), (23750,401), (41570,457), (40699,505), (7415,460), (7442,508), (21449,512)] (by decide +kernel)
private theorem r41572 : OptReplay.Span certDb 41572 41573 :=
  OptReplay.advanceRup certDb 41572 [(1260,490), (28397,66), (99,483), (41460,395), (1257,98), (21382,410), (36820,115), (31259,58), (7279,10), (34509,512)] (by decide +kernel)
private theorem r41573 : OptReplay.Span certDb 41573 41574 :=
  OptReplay.advanceRup certDb 41573 [(31159,456), (34995,512)] (by decide +kernel)
private theorem r41574 : OptReplay.Span certDb 41574 41575 :=
  OptReplay.advanceRup certDb 41574 [(38361,509), (40440,512)] (by decide +kernel)
private theorem r41575 : OptReplay.Span certDb 41575 41576 :=
  OptReplay.advanceRup certDb 41575 [(40781,315), (3569,275), (21389,512)] (by decide +kernel)
private theorem r41576 : OptReplay.Span certDb 41576 41577 :=
  OptReplay.advanceRup certDb 41576 [(29,413), (41574,389), (16942,507), (40787,429), (20469,485), (34305,493), (24320,437), (24221,501), (27,469), (39220,460), (39230,75), (22432,404), (222,453), (25132,445), (31510,107), (23356,59), (41439,51), (1105,11), (1101,83), (1245,442), (22980,66), (1251,466), (6618,99), (39243,91), (20265,512)] (by decide +kernel)
private theorem r41577 : OptReplay.Span certDb 41577 41578 :=
  OptReplay.advanceRup certDb 41577 [(29,413), (41574,389), (16942,507), (40787,429), (20469,485), (34305,493), (24320,437), (24221,501), (27,469), (39220,460), (39230,75), (25132,445), (23669,59), (36817,99), (1245,442), (1257,482), (27734,427), (20086,411), (1242,42), (18060,91), (39244,459), (27741,26), (25944,83), (38424,512)] (by decide +kernel)
private theorem r41578 : OptReplay.Span certDb 41578 41579 :=
  OptReplay.advanceRup certDb 41578 [(37901,500), (20,512)] (by decide +kernel)
private theorem r41579 : OptReplay.Span certDb 41579 41580 :=
  OptReplay.advanceRup certDb 41579 [(33529,449), (357,425), (3088,457), (31809,465), (13995,400), (34100,512)] (by decide +kernel)
private theorem r41580 : OptReplay.Span certDb 41580 41581 :=
  OptReplay.advanceRup certDb 41580 [(1635,505), (2160,409), (36418,425), (14062,512)] (by decide +kernel)
private theorem r41581 : OptReplay.Span certDb 41581 41582 :=
  OptReplay.advanceRup certDb 41581 [(37920,393), (118,497), (40117,488), (19329,408), (38840,464), (2814,512)] (by decide +kernel)
private theorem r41582 : OptReplay.Span certDb 41582 41583 :=
  OptReplay.advanceRup certDb 41582 [(37763,429), (3037,389), (23455,508), (40161,405), (39212,469), (1401,501), (14030,444), (36430,512)] (by decide +kernel)
private theorem r41583 : OptReplay.Span certDb 41583 41584 :=
  OptReplay.advanceRup certDb 41583 [(1102,35), (1095,99), (1239,418), (1257,482), (102,512)] (by decide +kernel)
private theorem r41584 : OptReplay.Span certDb 41584 41585 :=
  OptReplay.advanceRup certDb 41584 [(34957,451), (102,483), (7502,322), (7518,354), (569,512)] (by decide +kernel)
private theorem r41585 : OptReplay.Span certDb 41585 41586 :=
  OptReplay.advanceRup certDb 41585 [(341,429), (2326,493), (40140,512)] (by decide +kernel)
private theorem r41586 : OptReplay.Span certDb 41586 41587 :=
  OptReplay.advanceRup certDb 41586 [(184,485), (41585,405), (14030,444), (323,413), (19952,397), (36913,512)] (by decide +kernel)
private theorem r41587 : OptReplay.Span certDb 41587 41588 :=
  OptReplay.advanceRup certDb 41587 [(38357,11), (6800,91), (27822,512)] (by decide +kernel)
private theorem r41588 : OptReplay.Span certDb 41588 41589 :=
  OptReplay.advanceRup certDb 41588 [(23237,488), (34694,512)] (by decide +kernel)
private theorem r41589 : OptReplay.Span certDb 41589 41590 :=
  OptReplay.advanceRup certDb 41589 [(996,161), (36579,153), (879,233), (37416,240), (7371,176), (5769,512)] (by decide +kernel)
private theorem r41590 : OptReplay.Span certDb 41590 41591 :=
  OptReplay.advanceRup certDb 41590 [(1030,169), (808,249), (39276,233), (7393,512)] (by decide +kernel)
private theorem r41591 : OptReplay.Span certDb 41591 41592 :=
  OptReplay.advanceRup certDb 41591 [(40440,389), (7534,512)] (by decide +kernel)
private theorem r41592 : OptReplay.Span certDb 41592 41593 :=
  OptReplay.advanceRup certDb 41592 [(27950,484), (1468,512)] (by decide +kernel)
private theorem r41593 : OptReplay.Span certDb 41593 41594 :=
  OptReplay.advanceRup certDb 41593 [(40108,460), (180,512)] (by decide +kernel)
private theorem r41594 : OptReplay.Span certDb 41594 41595 :=
  OptReplay.advanceRup certDb 41594 [(246,441), (2839,449), (14039,512)] (by decide +kernel)
private theorem r41595 : OptReplay.Span certDb 41595 41596 :=
  OptReplay.advanceRup certDb 41595 [(5643,189), (1246,62), (39858,164), (827,229), (777,253), (34186,156), (5641,205), (835,181), (5644,173), (39836,14), (39853,39), (32408,6), (39854,512)] (by decide +kernel)
private theorem r41596 : OptReplay.Span certDb 41596 41597 :=
  OptReplay.advanceRup certDb 41596 [(5641,205), (39858,164), (5643,189), (835,181), (832,221), (5644,173), (777,253), (828,149), (829,141), (827,229), (41595,94), (38277,15), (39850,512)] (by decide +kernel)
private theorem r41597 : OptReplay.Span certDb 41597 41598 :=
  OptReplay.advanceRup certDb 41597 [(539,297), (429,377), (32470,336), (31915,512)] (by decide +kernel)
private theorem r41598 : OptReplay.Span certDb 41598 41599 :=
  OptReplay.advanceRup certDb 41598 [(7439,374), (31892,367), (27624,279), (14026,512)] (by decide +kernel)
private theorem r41599 : OptReplay.Span certDb 41599 41600 :=
  OptReplay.advanceRup certDb 41599 [(35985,377), (36309,273), (36069,337), (1002,167), (4914,289), (4118,369), (7381,294), (7439,374), (3839,319), (3849,279), (3231,383), (7370,150), (32565,302), (6113,215), (3816,343), (7420,512)] (by decide +kernel)
private theorem r41600 : OptReplay.Span certDb 41600 41601 :=
  OptReplay.advanceRup certDb 41600 [(7435,366), (14073,358), (504,512)] (by decide +kernel)
private theorem r41601 : OptReplay.Span certDb 41601 41602 :=
  OptReplay.advanceRup certDb 41601 [(4914,289), (1002,167), (7381,294), (37416,201), (4118,369), (35985,377), (773,255), (7439,374), (457,311), (32551,286), (3231,383), (7443,248), (803,225), (808,209), (7410,192), (41599,144), (997,512)] (by decide +kernel)
private theorem r41602 : OptReplay.Span certDb 41602 41603 :=
  OptReplay.advanceRup certDb 41602 [(4914,289), (1002,167), (7381,294), (24430,359), (35985,377), (36309,273), (36069,337), (575,353), (773,255), (40418,207), (41601,246), (33360,151), (5594,231), (5616,215), (7431,224), (803,249), (7443,382), (40661,343), (39279,279), (7420,208), (7370,144), (974,512)] (by decide +kernel)
private theorem r41603 : OptReplay.Span certDb 41603 41604 :=
  OptReplay.advanceRup certDb 41603 [(589,351), (24430,359), (773,255), (7431,224), (41279,158), (803,249), (6112,215), (7443,382), (40661,343), (36025,375), (7420,208), (14081,216), (973,169), (6078,185), (7393,512)] (by decide +kernel)
private theorem r41604 : OptReplay.Span certDb 41604 41605 :=
  OptReplay.advanceRup certDb 41604 [(4118,369), (4914,289), (35985,377), (36069,337), (575,353), (1002,167), (7381,294), (681,263), (41602,334), (23667,319), (41603,230), (5594,247), (7439,374), (37465,279), (3827,303), (19516,512)] (by decide +kernel)
private theorem r41605 : OptReplay.Span certDb 41605 41606 :=
  OptReplay.advanceRup certDb 41605 [(38277,15), (40102,119), (39849,245), (1264,512)] (by decide +kernel)
private theorem r41606 : OptReplay.Span certDb 41606 41607 :=
  OptReplay.advanceRup certDb 41606 [(1148,31), (1237,156), (1145,87), (1147,71), (7397,236), (41605,23), (1234,148), (37437,39), (24027,103), (40701,181), (828,245), (872,197), (21808,54), (1264,118), (8898,62), (6526,512)] (by decide +kernel)
private theorem r41607 : OptReplay.Span certDb 41607 41608 :=
  OptReplay.advanceRup certDb 41607 [(1148,31), (1237,156), (41606,188), (1006,181), (1009,149), (39208,197), (1234,22), (7413,236), (41605,512)] (by decide +kernel)
private theorem r41608 : OptReplay.Span certDb 41608 41609 :=
  OptReplay.advanceRup certDb 41608 [(1255,220), (7367,142), (934,157), (933,165), (1237,30), (1240,38), (38603,63), (37983,7), (39693,111), (38595,103), (39264,119), (1261,236), (32455,512)] (by decide +kernel)
private theorem r41609 : OptReplay.Span certDb 41609 41610 :=
  OptReplay.advanceRup certDb 41609 [(1255,220), (38603,63), (20454,7), (39695,71), (39264,119), (37792,103), (8898,196), (38986,512)] (by decide +kernel)
private theorem r41610 : OptReplay.Span certDb 41610 41611 :=
  OptReplay.advanceRup certDb 41610 [(7367,142), (1255,220), (41608,189), (7397,236), (41609,31), (1237,156), (40395,86), (5640,245), (5856,197), (5860,149), (40722,512)] (by decide +kernel)
private theorem r41611 : OptReplay.Span certDb 41611 41612 :=
  OptReplay.advanceRup certDb 41611 [(1249,78), (41610,94), (1148,31), (41607,228), (1237,156), (903,181), (7396,212), (5663,245), (5977,149), (1264,118), (1234,22), (40102,512)] (by decide +kernel)
private theorem r41612 : OptReplay.Span certDb 41612 41613 :=
  OptReplay.advanceRup certDb 41612 [(6716,111), (41605,237), (1261,512)] (by decide +kernel)
private theorem r41613 : OptReplay.Span certDb 41613 41614 :=
  OptReplay.advanceRup certDb 41613 [(1249,78), (41267,230), (1145,87), (1148,31), (1237,156), (41612,23), (1234,148), (37437,39), (39211,253), (1240,164), (41611,172), (6208,512)] (by decide +kernel)
private theorem r41614 : OptReplay.Span certDb 41614 41615 :=
  OptReplay.advanceRup certDb 41614 [(41613,95), (1255,220), (1249,78), (788,253), (41610,172), (6073,165), (5858,237), (1240,38), (1261,110), (39712,30), (1108,71), (39694,512)] (by decide +kernel)
private theorem r41615 : OptReplay.Span certDb 41615 41616 :=
  OptReplay.advanceRup certDb 41615 [(7367,142), (1249,78), (41613,95), (1255,220), (41608,189), (41614,157), (1237,30), (38603,63), (41609,237), (20454,7), (1261,110), (39695,71), (32492,15), (7271,38), (39693,512)] (by decide +kernel)
private theorem r41616 : OptReplay.Span certDb 41616 41617 :=
  OptReplay.advanceRup certDb 41616 [(7367,142), (1255,220), (37417,181), (929,157), (928,197), (39297,237), (1237,30), (1261,110), (38603,63), (40357,23), (1234,148), (6062,189), (5675,245), (8898,70), (1264,118), (39703,38), (6539,87), (20440,512)] (by decide +kernel)
private theorem r41617 : OptReplay.Span certDb 41617 41618 :=
  OptReplay.advanceRup certDb 41617 [(37284,119), (39317,512)] (by decide +kernel)
private theorem r41618 : OptReplay.Span certDb 41618 41619 :=
  OptReplay.advanceRup certDb 41618 [(41615,204), (41616,94), (38277,15), (41617,31), (1237,156), (899,229), (982,141), (980,181), (39311,245), (929,221), (7386,164), (1264,118), (40377,173), (6170,197), (6174,189), (39303,103), (21808,54), (6526,63), (40846,71), (37106,236), (19356,512)] (by decide +kernel)
private theorem r41619 : OptReplay.Span certDb 41619 41620 :=
  OptReplay.advanceRup certDb 41619 [(899,229), (980,181), (39311,245), (7386,164), (1264,118), (41546,39), (6531,7), (39701,31), (24854,22), (1079,111), (36052,512)] (by decide +kernel)
private theorem r41620 : OptReplay.Span certDb 41620 41621 :=
  OptReplay.advanceRup certDb 41620 [(41616,94), (41619,157), (1237,30), (1148,79), (39701,38), (39317,118), (36599,512)] (by decide +kernel)
private theorem r41621 : OptReplay.Span certDb 41621 41622 :=
  OptReplay.advanceRup certDb 41621 [(40418,207), (1002,167), (862,239), (41267,230), (5954,159), (5951,199), (41285,214), (7367,142), (6045,223), (41618,46), (41620,205), (1249,78), (38397,15), (1185,55), (1148,31), (6989,39), (1237,156), (1240,164), (39706,221), (39707,148), (37101,229), (1019,181), (33070,118), (8895,102), (40102,23), (24027,512)] (by decide +kernel)
private theorem r41622 : OptReplay.Span certDb 41622 41623 :=
  OptReplay.advanceRup certDb 41622 [(33626,245), (934,189), (5858,173), (40073,512)] (by decide +kernel)
private theorem r41623 : OptReplay.Span certDb 41623 41624 :=
  OptReplay.advanceRup certDb 41623 [(1002,167), (41267,230), (5951,199), (5954,159), (862,239), (40418,207), (7367,142), (41285,214), (6045,223), (41618,46), (41620,205), (1249,78), (1109,111), (1185,55), (38397,15), (1169,87), (1261,236), (41621,95), (1255,220), (28600,103), (41622,157), (1237,30), (7160,23), (33589,38), (37437,512)] (by decide +kernel)
private theorem r41624 : OptReplay.Span certDb 41624 41625 :=
  OptReplay.advanceRup certDb 41624 [(1109,111), (38397,15), (1169,87), (7160,23), (1261,236), (1252,212), (23484,118), (37437,39), (23810,7), (1240,164), (20453,63), (39639,221), (39628,228), (34194,512)] (by decide +kernel)
private theorem r41625 : OptReplay.Span certDb 41625 41626 :=
  OptReplay.advanceRup certDb 41625 [(40418,207), (1002,167), (862,239), (41267,230), (41623,150), (6113,215), (5954,159), (1237,30), (41624,79), (1249,204), (36743,237), (8882,140), (1261,110), (981,173), (17733,103), (40357,23), (34916,7), (23493,55), (1051,127), (37405,38), (34823,86), (6481,119), (6728,71), (1264,244), (39339,63), (32889,149), (33127,213), (33417,181), (33413,229), (8895,512)] (by decide +kernel)
private theorem r41626 : OptReplay.Span certDb 41626 41627 :=
  OptReplay.advanceRup certDb 41626 [(40418,207), (1002,167), (862,239), (41267,230), (41623,150), (6113,215), (5954,159), (1237,30), (41624,79), (1249,204), (37900,23), (1216,39), (38968,111), (35075,127), (1240,164), (1261,236), (5646,245), (19327,181), (866,229), (1264,118), (39798,512)] (by decide +kernel)
private theorem r41627 : OptReplay.Span certDb 41627 41628 :=
  OptReplay.advanceRup certDb 41627 [(41623,150), (6113,215), (1002,167), (41267,230), (5954,159), (862,239), (40418,207), (1237,30), (41624,79), (1249,204), (41626,15), (41625,220), (926,213), (1252,86), (33939,7), (1172,55), (37949,103), (33537,127), (37404,38), (38596,110), (35810,23), (6481,119), (6728,71), (1264,244), (39339,63), (33141,149), (33120,512)] (by decide +kernel)
private theorem r41628 : OptReplay.Span certDb 41628 41629 :=
  OptReplay.advanceRup certDb 41628 [(899,229), (982,141), (980,181), (929,221), (8882,14), (1216,39), (38968,111), (1240,164), (1261,236), (5646,245), (1264,118), (6228,127), (39798,512)] (by decide +kernel)
private theorem r41629 : OptReplay.Span certDb 41629 41630 :=
  OptReplay.advanceRup certDb 41629 [(41628,205), (1249,78), (1109,111), (1185,55), (38397,15), (1169,87), (1261,236), (33626,245), (28600,103), (1264,118), (37396,165), (40102,23), (1240,38), (37437,512)] (by decide +kernel)
private theorem r41630 : OptReplay.Span certDb 41630 41631 :=
  OptReplay.advanceRup certDb 41630 [(1002,167), (41267,230), (5954,159), (862,239), (40418,207), (41627,156), (41629,512)] (by decide +kernel)
private theorem r41631 : OptReplay.Span certDb 41631 41632 :=
  OptReplay.advanceRup certDb 41631 [(1148,31), (6531,7), (40102,23), (24854,512)] (by decide +kernel)
private theorem r41632 : OptReplay.Span certDb 41632 41633 :=
  OptReplay.advanceRup certDb 41632 [(1033,137), (40416,225), (996,193), (7360,270), (7410,200), (34385,209), (7420,342), (40454,287), (7377,152), (36579,184), (6188,512)] (by decide +kernel)
private theorem r41633 : OptReplay.Span certDb 41633 41634 :=
  OptReplay.advanceRup certDb 41633 [(7360,270), (7420,342), (37340,369), (37257,335), (3246,367), (37787,279), (14026,512)] (by decide +kernel)
private theorem r41634 : OptReplay.Span certDb 41634 41635 :=
  OptReplay.advanceRup certDb 41634 [(1041,145), (1042,137), (812,249), (7443,382), (41633,208), (973,169), (33971,185), (7393,512)] (by decide +kernel)
private theorem r41635 : OptReplay.Span certDb 41635 41636 :=
  OptReplay.advanceRup certDb 41635 [(35985,377), (25752,265), (973,169), (970,193), (808,249), (974,145), (7393,184), (7410,200), (7443,382), (37389,240), (37331,335), (23663,279), (3251,367), (21791,137), (40282,310), (14026,368), (3338,295), (33734,512)] (by decide +kernel)
private theorem r41636 : OptReplay.Span certDb 41636 41637 :=
  OptReplay.advanceRup certDb 41636 [(21598,193), (5551,201), (7410,512)] (by decide +kernel)
private theorem r41637 : OptReplay.Span certDb 41637 41638 :=
  OptReplay.advanceRup certDb 41637 [(1002,167), (41267,230), (5954,159), (676,281), (773,255), (41623,150), (6113,215), (6205,143), (25752,265), (36069,337), (35985,377), (41632,161), (41634,153), (7377,286), (29419,321), (5951,199), (862,239), (41635,209), (7420,342), (40454,271), (584,351), (37334,383), (24292,359), (7360,136), (7443,248), (1044,145), (41636,185), (7371,176), (23959,201), (39808,192), (21689,241), (23759,217), (41604,345), (14081,374), (34693,361), (3808,335), (14073,512)] (by decide +kernel)
private theorem r41638 : OptReplay.Span certDb 41638 41639 :=
  OptReplay.advanceRup certDb 41638 [(41623,150), (6205,143), (6113,215), (1002,167), (41267,230), (5954,159), (862,239), (773,255), (25752,265), (676,281), (36069,337), (35985,377), (41632,161), (41634,153), (7377,286), (41637,224), (803,249), (7443,382), (37334,343), (37331,335), (23663,279), (3251,367), (7420,208), (7435,360), (974,145), (34693,344), (14026,368), (4118,512)] (by decide +kernel)
private theorem r41639 : OptReplay.Span certDb 41639 41640 :=
  OptReplay.advanceRup certDb 41639 [(7377,286), (37334,343), (37331,335), (3251,367), (7435,360), (36526,289), (7381,294), (33916,311), (3341,303), (7496,512)] (by decide +kernel)
private theorem r41640 : OptReplay.Span certDb 41640 41641 :=
  OptReplay.advanceRup certDb 41640 [(36496,312), (914,153), (40416,161), (41639,280), (38613,361), (5285,289), (7435,366), (7381,294), (509,279), (3251,287), (3253,311), (31243,512)] (by decide +kernel)
private theorem r41641 : OptReplay.Span certDb 41641 41642 :=
  OptReplay.advanceRup certDb 41641 [(36496,312), (29419,321), (38613,361), (5285,289), (40833,337), (7435,366), (504,359), (509,279), (3251,287), (505,335), (32517,295), (26725,319), (7475,310), (14073,200), (7381,160), (4217,343), (34385,209), (7420,512)] (by decide +kernel)
private theorem r41642 : OptReplay.Span certDb 41642 41643 :=
  OptReplay.advanceRup certDb 41642 [(1042,137), (1041,145), (7361,240), (996,193), (5766,201), (7410,512)] (by decide +kernel)
private theorem r41643 : OptReplay.Span certDb 41643 41644 :=
  OptReplay.advanceRup certDb 41643 [(7435,366), (41600,334), (505,512)] (by decide +kernel)
private theorem r41644 : OptReplay.Span certDb 41644 41645 :=
  OptReplay.advanceRup certDb 41644 [(7410,192), (970,209), (41643,360), (36526,289), (4473,337), (7381,294), (7420,342), (4954,512)] (by decide +kernel)
private theorem r41645 : OptReplay.Span certDb 41645 41646 :=
  OptReplay.advanceRup certDb 41645 [(36526,289), (4473,337), (7381,294), (7420,342), (4954,512)] (by decide +kernel)
private theorem r41646 : OptReplay.Span certDb 41646 41647 :=
  OptReplay.advanceRup certDb 41646 [(7377,152), (1041,145), (1042,137), (7361,240), (7360,270), (41642,161), (41644,200), (984,177), (5753,209), (41645,361), (7435,366), (505,335), (32517,295), (41352,289), (7381,512)] (by decide +kernel)
private theorem r41647 : OptReplay.Span certDb 41647 41648 :=
  OptReplay.advanceRup certDb 41647 [(36496,312), (29419,321), (41640,225), (41641,281), (41646,286), (37334,343), (37331,335), (3251,367), (7435,360), (36526,289), (4473,337), (41632,161), (7420,208), (41639,152), (7381,294), (974,145), (33971,185), (41357,512)] (by decide +kernel)
private theorem r41648 : OptReplay.Span certDb 41648 41649 :=
  OptReplay.advanceRup certDb 41648 [(808,209), (803,225), (41647,383), (36496,312), (29419,321), (36564,281), (4092,289), (4473,337), (41646,286), (41632,161), (7420,342), (41645,271), (7381,294), (631,263), (4949,319), (7360,136), (28237,279), (1044,145), (41636,185), (41281,512)] (by decide +kernel)
private theorem r41649 : OptReplay.Span certDb 41649 41650 :=
  OptReplay.advanceRup certDb 41649 [(29419,321), (20215,368), (41647,383), (7443,248), (803,225), (812,153), (41648,361), (7435,366), (41643,200), (23538,271), (7360,136), (1044,145), (41636,185), (23959,177), (7371,512)] (by decide +kernel)
private theorem r41650 : OptReplay.Span certDb 41650 41651 :=
  OptReplay.advanceRup certDb 41650 [(446,281), (26552,337), (41632,161), (29419,321), (3635,289), (36496,312), (429,361), (7381,294), (41646,286), (41643,200), (32561,311), (5211,271), (37416,240), (41271,176), (7360,136), (21689,193), (39029,512)] (by decide +kernel)
private theorem r41651 : OptReplay.Span certDb 41651 41652 :=
  OptReplay.advanceRup certDb 41651 [(446,281), (26552,337), (41632,161), (29419,321), (41650,369), (34674,361), (7435,366), (41643,200), (23538,271), (37416,240), (7360,136), (21689,193), (39029,177), (1042,153), (41271,310), (7377,286), (38454,512)] (by decide +kernel)
private theorem r41652 : OptReplay.Span certDb 41652 41653 :=
  OptReplay.advanceRup certDb 41652 [(23538,271), (38454,311), (7360,136), (41271,176), (39216,512)] (by decide +kernel)
private theorem r41653 : OptReplay.Span certDb 41653 41654 :=
  OptReplay.advanceRup certDb 41653 [(446,281), (34674,368), (429,512)] (by decide +kernel)
private theorem r41654 : OptReplay.Span certDb 41654 41655 :=
  OptReplay.advanceRup certDb 41654 [(914,153), (803,249), (7377,286), (41639,383), (41652,512)] (by decide +kernel)
private theorem r41655 : OptReplay.Span certDb 41655 41656 :=
  OptReplay.advanceRup certDb 41655 [(29419,321), (41649,376), (26552,337), (446,281), (41632,161), (41653,361), (7435,366), (505,335), (41654,225), (41651,382), (41643,200), (41639,152), (3251,287), (37416,240), (5753,209), (32543,310), (7420,342), (4217,512)] (by decide +kernel)
private theorem r41656 : OptReplay.Span certDb 41656 41657 :=
  OptReplay.advanceRup certDb 41656 [(505,335), (7377,152), (32517,295), (41642,161), (7381,512)] (by decide +kernel)
private theorem r41657 : OptReplay.Span certDb 41657 41658 :=
  OptReplay.advanceRup certDb 41657 [(7435,366), (41643,200), (41656,286), (3251,383), (38454,311), (7443,248), (41271,176), (37388,240), (5480,512)] (by decide +kernel)
private theorem r41658 : OptReplay.Span certDb 41658 41659 :=
  OptReplay.advanceRup certDb 41658 [(29419,321), (41623,150), (6205,143), (6113,215), (1002,167), (41267,230), (5951,199), (5954,159), (862,239), (773,255), (41638,305), (41655,264), (18297,377), (742,289), (754,281), (38966,361), (20215,368), (41657,224), (803,249), (41640,383), (7443,512)] (by decide +kernel)
private theorem r41659 : OptReplay.Span certDb 41659 41660 :=
  OptReplay.advanceRup certDb 41659 [(509,279), (7443,248), (802,153), (7377,286), (38454,311), (41271,176), (911,161), (5528,145), (5524,185), (7381,294), (41281,318), (37982,512)] (by decide +kernel)
private theorem r41660 : OptReplay.Span certDb 41660 41661 :=
  OptReplay.advanceRup certDb 41660 [(505,335), (509,279), (41659,382), (3251,287), (26669,375), (7377,152), (32517,295), (32543,310), (38709,270), (7381,160), (4217,343), (3261,263), (6026,145), (909,193), (41302,512)] (by decide +kernel)
private theorem r41661 : OptReplay.Span certDb 41661 41662 :=
  OptReplay.advanceRup certDb 41661 [(505,335), (504,359), (3251,287), (26669,375), (7377,152), (32517,295), (984,177), (7381,160), (41274,240), (5766,512)] (by decide +kernel)
private theorem r41662 : OptReplay.Span certDb 41662 41663 :=
  OptReplay.advanceRup certDb 41662 [(505,335), (504,359), (7377,152), (32517,295), (32543,310), (984,177), (5482,241), (31892,375), (41274,512)] (by decide +kernel)
private theorem r41663 : OptReplay.Span certDb 41663 41664 :=
  OptReplay.advanceRup certDb 41663 [(29419,321), (25752,305), (738,297), (18297,377), (24653,273), (742,289), (754,281), (38966,361), (38748,312), (20215,368), (7435,366), (23734,353), (36609,337), (41660,225), (41643,200), (41661,383), (7443,248), (41662,286), (38454,311), (41271,176), (967,209), (5480,241), (5530,217), (7420,342), (584,351), (4949,319), (4218,303), (14081,374), (32565,512)] (by decide +kernel)
private theorem r41664 : OptReplay.Span certDb 41664 41665 :=
  OptReplay.advanceRup certDb 41664 [(23305,368), (499,512)] (by decide +kernel)
private theorem r41665 : OptReplay.Span certDb 41665 41666 :=
  OptReplay.advanceRup certDb 41665 [(984,177), (41271,310), (4217,343), (7420,208), (5539,249), (968,169), (6133,185), (7393,512)] (by decide +kernel)
private theorem r41666 : OptReplay.Span certDb 41666 41667 :=
  OptReplay.advanceRup certDb 41666 [(676,305), (36564,512)] (by decide +kernel)
private theorem r41667 : OptReplay.Span certDb 41667 41668 :=
  OptReplay.advanceRup certDb 41667 [(505,335), (38454,287), (4217,343), (32517,295), (7420,208), (7381,160), (40367,512)] (by decide +kernel)
private theorem r41668 : OptReplay.Span certDb 41668 41669 :=
  OptReplay.advanceRup certDb 41668 [(38708,270), (39427,318), (23766,512)] (by decide +kernel)
private theorem r41669 : OptReplay.Span certDb 41669 41670 :=
  OptReplay.advanceRup certDb 41669 [(984,153), (967,209), (7377,286), (7420,342), (37334,512)] (by decide +kernel)
private theorem r41670 : OptReplay.Span certDb 41670 41671 :=
  OptReplay.advanceRup certDb 41670 [(5539,249), (968,169), (6133,185), (7393,512)] (by decide +kernel)
private theorem r41671 : OptReplay.Span certDb 41671 41672 :=
  OptReplay.advanceRup certDb 41671 [(19279,302), (3763,295), (4218,343), (7381,160), (7420,208), (5517,512)] (by decide +kernel)
private theorem r41672 : OptReplay.Span certDb 41672 41673 :=
  OptReplay.advanceRup certDb 41672 [(796,241), (7439,374), (5518,145), (5517,161), (14026,278), (7381,294), (32080,512)] (by decide +kernel)
private theorem r41673 : OptReplay.Span certDb 41673 41674 :=
  OptReplay.advanceRup certDb 41673 [(40478,184), (5556,512)] (by decide +kernel)
private theorem r41674 : OptReplay.Span certDb 41674 41675 :=
  OptReplay.advanceRup certDb 41674 [(7443,248), (796,241), (802,153), (7439,374), (7377,286), (41671,367), (41672,209), (7420,342), (24881,279), (40454,271), (14026,144), (7360,136), (41673,512)] (by decide +kernel)
private theorem r41675 : OptReplay.Span certDb 41675 41676 :=
  OptReplay.advanceRup certDb 41675 [(6009,161), (40346,153), (850,241), (7381,294), (7377,286), (7439,374), (3231,512)] (by decide +kernel)
private theorem r41676 : OptReplay.Span certDb 41676 41677 :=
  OptReplay.advanceRup certDb 41676 [(40661,295), (34628,375), (32893,512)] (by decide +kernel)
private theorem r41677 : OptReplay.Span certDb 41677 41678 :=
  OptReplay.advanceRup certDb 41677 [(7439,240), (32893,294), (5731,169), (681,263), (13994,302), (37256,335), (38539,512)] (by decide +kernel)
private theorem r41678 : OptReplay.Span certDb 41678 41679 :=
  OptReplay.advanceRup certDb 41678 [(773,255), (1002,167), (862,239), (41267,230), (5954,159), (5951,199), (41623,150), (6113,215), (41658,129), (41663,265), (7425,222), (6205,143), (39044,353), (31834,337), (7479,304), (38036,281), (35985,377), (41674,382), (41676,343), (7420,208), (41675,145), (41677,374), (36025,335), (26669,367), (24855,279), (14026,512)] (by decide +kernel)
private theorem r41679 : OptReplay.Span certDb 41679 41680 :=
  OptReplay.advanceRup certDb 41679 [(909,161), (6006,153), (41639,512)] (by decide +kernel)
private theorem r41680 : OptReplay.Span certDb 41680 41681 :=
  OptReplay.advanceRup certDb 41680 [(36496,312), (29419,321), (36025,335), (34628,343), (40423,263), (26669,367), (24855,279), (7435,360), (41666,281), (490,273), (4086,305), (41679,193), (41302,144), (6009,161), (40346,153), (41639,512)] (by decide +kernel)
private theorem r41681 : OptReplay.Span certDb 41681 41682 :=
  OptReplay.advanceRup certDb 41681 [(37331,335), (392,263), (40672,303), (38709,270), (13994,168), (5211,295), (6007,161), (7381,512)] (by decide +kernel)
private theorem r41682 : OptReplay.Span certDb 41682 41683 :=
  OptReplay.advanceRup certDb 41682 [(802,249), (5996,217), (6008,169), (5732,241), (7393,184), (14081,350), (6023,161), (589,295), (7381,512)] (by decide +kernel)
private theorem r41683 : OptReplay.Span certDb 41683 41684 :=
  OptReplay.advanceRup certDb 41683 [(29419,321), (41680,375), (41681,287), (41682,153), (7377,280), (753,273), (38613,361), (7435,366), (509,279), (505,335), (32517,295), (32543,310), (38709,270), (7381,160), (4217,343), (41667,193), (3261,263), (6009,145), (41302,512)] (by decide +kernel)
private theorem r41684 : OptReplay.Span certDb 41684 41685 :=
  OptReplay.advanceRup certDb 41684 [(41683,209), (7420,342), (584,351), (631,263), (40661,295), (37334,287), (38480,303), (32406,367), (7381,160), (13994,168), (7435,360), (6025,153), (41666,281), (7377,512)] (by decide +kernel)
private theorem r41685 : OptReplay.Span certDb 41685 41686 :=
  OptReplay.advanceRup certDb 41685 [(7420,342), (796,241), (41673,145), (7349,192), (909,161), (6020,169), (5511,217), (7381,294), (13994,302), (14081,374), (3816,512)] (by decide +kernel)
private theorem r41686 : OptReplay.Span certDb 41686 41687 :=
  OptReplay.advanceRup certDb 41686 [(7443,248), (802,153), (7420,342), (584,351), (631,263), (41685,137), (7360,270), (23538,367), (40454,287), (40453,305), (7435,360), (7377,280), (36564,512)] (by decide +kernel)
private theorem r41687 : OptReplay.Span certDb 41687 41688 :=
  OptReplay.advanceRup certDb 41687 [(36496,312), (41684,383), (7443,248), (41686,208), (5516,177), (5517,161), (807,169), (7381,294), (681,263), (589,351), (32189,286), (32561,311), (13994,302), (34231,374), (41271,304), (3763,367), (4086,361), (7435,512)] (by decide +kernel)
private theorem r41688 : OptReplay.Span certDb 41688 41689 :=
  OptReplay.advanceRup certDb 41688 [(23538,271), (7360,136), (509,279), (504,359), (7459,286), (38454,311), (41271,176), (844,241), (5516,249), (40625,193), (39809,145), (971,169), (41302,342), (13994,302), (4218,512)] (by decide +kernel)
private theorem r41689 : OptReplay.Span certDb 41689 41690 :=
  OptReplay.advanceRup certDb 41689 [(505,335), (41688,262), (631,343), (31875,310), (681,295), (38454,287), (7381,160), (7377,152), (5517,249), (6007,169), (6023,185), (7393,512)] (by decide +kernel)
private theorem r41690 : OptReplay.Span certDb 41690 41691 :=
  OptReplay.advanceRup certDb 41690 [(23538,271), (7360,136), (41689,209), (7420,342), (631,263), (4217,311), (4218,303), (41271,176), (13994,168), (39856,217), (39288,512)] (by decide +kernel)
private theorem r41691 : OptReplay.Span certDb 41691 41692 :=
  OptReplay.advanceRup certDb 41691 [(36496,312), (29419,321), (41687,376), (35985,305), (446,281), (3638,273), (434,361), (7435,366), (509,279), (505,335), (41690,382), (3251,287), (26669,375), (7377,152), (32517,295), (32543,310), (38709,270), (7381,160), (4217,343), (41667,193), (3261,263), (6026,145), (41302,512)] (by decide +kernel)
private theorem r41692 : OptReplay.Span certDb 41692 41693 :=
  OptReplay.advanceRup certDb 41692 [(41691,336), (26552,377), (497,305), (40833,281), (22555,361), (7435,366), (505,335), (41659,382), (3251,287), (26669,375), (7377,152), (32517,295), (32543,310), (38709,270), (7381,160), (40384,303), (3261,263), (6025,169), (13994,512)] (by decide +kernel)
private theorem r41693 : OptReplay.Span certDb 41693 41694 :=
  OptReplay.advanceRup certDb 41693 [(773,255), (1002,167), (862,239), (41267,230), (5954,159), (5951,199), (41623,150), (6113,215), (41658,129), (41663,265), (6205,143), (41678,368), (41692,512)] (by decide +kernel)
private theorem r41694 : OptReplay.Span certDb 41694 41695 :=
  OptReplay.advanceRup certDb 41694 [(1251,466), (7328,338), (27415,427), (650,299), (7488,512)] (by decide +kernel)
private theorem r41695 : OptReplay.Span certDb 41695 41696 :=
  OptReplay.advanceRup certDb 41695 [(1163,35), (1070,123), (1161,67), (7296,290), (7345,378), (7269,2), (3582,267), (7056,11), (7278,512)] (by decide +kernel)
private theorem r41696 : OptReplay.Span certDb 41696 41697 :=
  OptReplay.advanceRup certDb 41696 [(39811,461), (7415,456), (24979,449), (7408,452), (34779,413), (35376,397), (7543,512)] (by decide +kernel)
private theorem r41697 : OptReplay.Span certDb 41697 41698 :=
  OptReplay.advanceRup certDb 41697 [(86,405), (40361,509), (7369,400), (7442,504), (1699,449), (35702,385), (7408,452), (7346,388), (1879,512)] (by decide +kernel)
private theorem r41698 : OptReplay.Span certDb 41698 41699 :=
  OptReplay.advanceRup certDb 41698 [(40439,421), (40406,413), (37934,509), (39861,437), (7572,468), (39030,512)] (by decide +kernel)
private theorem r41699 : OptReplay.Span certDb 41699 41700 :=
  OptReplay.advanceRup certDb 41699 [(7426,472), (41697,501), (41696,429), (7390,424), (41698,389), (7346,384), (35701,505), (38346,497), (7442,508), (32096,409), (31448,453), (25788,449), (7408,512)] (by decide +kernel)
private theorem r41700 : OptReplay.Span certDb 41700 41701 :=
  OptReplay.advanceRup certDb 41700 [(24979,457), (1698,425), (7415,460), (7390,428), (39024,512)] (by decide +kernel)
private theorem r41701 : OptReplay.Span certDb 41701 41702 :=
  OptReplay.advanceRup certDb 41701 [(34305,509), (25396,445), (39024,461), (40787,421), (40559,389), (7415,456), (7346,384), (33731,512)] (by decide +kernel)
private theorem r41702 : OptReplay.Span certDb 41702 41703 :=
  OptReplay.advanceRup certDb 41702 [(41699,476), (34305,509), (40256,453), (7442,504), (7408,448), (41701,429), (7390,424), (36408,405), (1735,401), (7369,512)] (by decide +kernel)
private theorem r41703 : OptReplay.Span certDb 41703 41704 :=
  OptReplay.advanceRup certDb 41703 [(38454,287), (4217,343), (31892,375), (7377,152), (7420,208), (7439,240), (5732,512)] (by decide +kernel)
private theorem r41704 : OptReplay.Span certDb 41704 41705 :=
  OptReplay.advanceRup certDb 41704 [(24431,359), (23538,367), (40476,375), (729,303), (18949,319), (7497,512)] (by decide +kernel)
private theorem r41705 : OptReplay.Span certDb 41705 41706 :=
  OptReplay.advanceRup certDb 41705 [(41704,271), (682,279), (681,295), (24431,359), (631,343), (31868,374), (14026,144), (33942,311), (972,177), (41271,512)] (by decide +kernel)
private theorem r41706 : OptReplay.Span certDb 41706 41707 :=
  OptReplay.advanceRup certDb 41706 [(41704,271), (7360,136), (681,295), (631,343), (41705,366), (505,335), (23632,350), (31875,310), (31869,375), (34499,287), (7439,240), (7377,152), (5758,185), (40155,512)] (by decide +kernel)
private theorem r41707 : OptReplay.Span certDb 41707 41708 :=
  OptReplay.advanceRup certDb 41707 [(682,279), (681,295), (631,343), (41704,271), (7360,136), (41706,209), (7420,336), (616,345), (31802,361), (39862,376), (7435,366), (37913,313), (505,335), (23632,350), (31875,310), (588,319), (31869,375), (34499,287), (7439,240), (7377,152), (854,145), (21787,185), (32796,512)] (by decide +kernel)
private theorem r41708 : OptReplay.Span certDb 41708 41709 :=
  OptReplay.advanceRup certDb 41708 [(682,279), (631,343), (41707,382), (35988,310), (392,287), (38708,270), (7377,152), (3261,367), (7435,360), (14026,144), (23672,337), (40346,209), (7420,512)] (by decide +kernel)
private theorem r41709 : OptReplay.Span certDb 41709 41710 :=
  OptReplay.advanceRup certDb 41709 [(7435,366), (41703,225), (41665,201), (41643,512)] (by decide +kernel)
private theorem r41710 : OptReplay.Span certDb 41710 41711 :=
  OptReplay.advanceRup certDb 41710 [(681,295), (631,343), (41708,264), (540,361), (29417,321), (7435,366), (505,335), (32375,271), (23632,350), (31875,310), (31869,375), (34499,287), (38708,383), (7439,240), (7377,152), (41709,336), (19436,352), (39048,377), (4701,289), (7443,248), (7381,160), (5493,512)] (by decide +kernel)
private theorem r41711 : OptReplay.Span certDb 41711 41712 :=
  OptReplay.advanceRup certDb 41711 [(67,425), (243,449), (58,489), (27486,481), (7566,512)] (by decide +kernel)
private theorem r41712 : OptReplay.Span certDb 41712 41713 :=
  OptReplay.advanceRup certDb 41712 [(1680,481), (1729,393), (7430,484), (7359,396), (38374,389), (39768,453), (7346,384), (19002,437), (39227,433), (7400,512)] (by decide +kernel)
private theorem r41713 : OptReplay.Span certDb 41713 41714 :=
  OptReplay.advanceRup certDb 41713 [(7408,448), (23528,392), (1683,481), (1729,457), (14067,512)] (by decide +kernel)
private theorem r41714 : OptReplay.Span certDb 41714 41715 :=
  OptReplay.advanceRup certDb 41714 [(68,409), (41711,473), (7539,392), (31049,385), (38893,433), (7346,388), (7400,436), (18977,512)] (by decide +kernel)
private theorem r41715 : OptReplay.Span certDb 41715 41716 :=
  OptReplay.advanceRup certDb 41715 [(7346,384), (13995,400), (27380,512)] (by decide +kernel)
private theorem r41716 : OptReplay.Span certDb 41716 41717 :=
  OptReplay.advanceRup certDb 41716 [(39782,444), (1512,512)] (by decide +kernel)
private theorem r41717 : OptReplay.Span certDb 41717 41718 :=
  OptReplay.advanceRup certDb 41717 [(200,481), (19275,457), (14067,512)] (by decide +kernel)
private theorem r41718 : OptReplay.Span certDb 41718 41719 :=
  OptReplay.advanceRup certDb 41718 [(19275,449), (36926,504), (28493,512)] (by decide +kernel)
private theorem r41719 : OptReplay.Span certDb 41719 41720 :=
  OptReplay.advanceRup certDb 41719 [(7404,444), (24358,509), (142,453), (25290,468), (7408,448), (38364,501), (19275,457), (23575,461), (7415,512)] (by decide +kernel)
private theorem r41720 : OptReplay.Span certDb 41720 41721 :=
  OptReplay.advanceRup certDb 41720 [(3142,393), (7359,396), (23528,505), (35383,509), (7442,512)] (by decide +kernel)
private theorem r41721 : OptReplay.Span certDb 41721 41722 :=
  OptReplay.advanceRup certDb 41721 [(40415,396), (31450,512)] (by decide +kernel)
private theorem r41722 : OptReplay.Span certDb 41722 41723 :=
  OptReplay.advanceRup certDb 41722 [(35093,509), (7442,504), (40406,413), (41721,453), (7408,448), (26481,401), (41720,441), (33731,457), (14034,436), (7404,444), (7415,460), (39861,476), (23834,512)] (by decide +kernel)
private theorem r41723 : OptReplay.Span certDb 41723 41724 :=
  OptReplay.advanceRup certDb 41723 [(39031,421), (87,501), (40375,477), (41698,512)] (by decide +kernel)
private theorem r41724 : OptReplay.Span certDb 41724 41725 :=
  OptReplay.advanceRup certDb 41724 [(31829,376), (31122,512)] (by decide +kernel)
private theorem r41725 : OptReplay.Span certDb 41725 41726 :=
  OptReplay.advanceRup certDb 41725 [(32660,345), (27376,353), (34714,297), (36559,321), (23620,289), (26472,512)] (by decide +kernel)
private theorem r41726 : OptReplay.Span certDb 41726 41727 :=
  OptReplay.advanceRup certDb 41726 [(39847,265), (676,281), (7360,136), (7377,152), (1042,512)] (by decide +kernel)
private theorem r41727 : OptReplay.Span certDb 41727 41728 :=
  OptReplay.advanceRup certDb 41727 [(38454,287), (17728,512)] (by decide +kernel)
private theorem r41728 : OptReplay.Span certDb 41728 41729 :=
  OptReplay.advanceRup certDb 41728 [(39782,509), (40559,429), (7563,512)] (by decide +kernel)
private theorem r41729 : OptReplay.Span certDb 41729 41730 :=
  OptReplay.advanceRup certDb 41729 [(39782,509), (41728,420), (40440,512)] (by decide +kernel)
private theorem r41730 : OptReplay.Span certDb 41730 41731 :=
  OptReplay.advanceRup certDb 41730 [(37763,437), (3125,405), (7400,432), (7369,400), (40381,512)] (by decide +kernel)
private theorem r41731 : OptReplay.Span certDb 41731 41732 :=
  OptReplay.advanceRup certDb 41731 [(7555,476), (40152,404), (1248,458), (27682,106), (23669,59), (27683,483), (35204,512)] (by decide +kernel)
private theorem r41732 : OptReplay.Span certDb 41732 41733 :=
  OptReplay.advanceRup certDb 41732 [(1251,466), (7328,338), (27415,427), (652,299), (7488,512)] (by decide +kernel)
private theorem r41733 : OptReplay.Span certDb 41733 41734 :=
  OptReplay.advanceRup certDb 41733 [(41731,74), (26022,512)] (by decide +kernel)
private theorem r41734 : OptReplay.Span certDb 41734 41735 :=
  OptReplay.advanceRup certDb 41734 [(38608,477), (1463,485), (35993,412), (7426,472), (7430,480), (27583,437), (40732,433), (7400,512)] (by decide +kernel)
private theorem r41735 : OptReplay.Span certDb 41735 41736 :=
  OptReplay.advanceRup certDb 41735 [(295,457), (38689,481), (14067,512)] (by decide +kernel)
private theorem r41736 : OptReplay.Span certDb 41736 41737 :=
  OptReplay.advanceRup certDb 41736 [(27583,413), (38173,461), (33885,421), (40148,512)] (by decide +kernel)
private theorem r41737 : OptReplay.Span certDb 41737 41738 :=
  OptReplay.advanceRup certDb 41737 [(2836,449), (40381,441), (14039,512)] (by decide +kernel)
private theorem r41738 : OptReplay.Span certDb 41738 41739 :=
  OptReplay.advanceRup certDb 41738 [(25396,429), (24358,509), (7390,424), (7442,504), (36408,405), (1735,401), (7369,512)] (by decide +kernel)
private theorem r41739 : OptReplay.Span certDb 41739 41740 :=
  OptReplay.advanceRup certDb 41739 [(7390,424), (41431,473), (38689,481), (7426,476), (7430,484), (17093,461), (24593,404), (22459,512)] (by decide +kernel)
private theorem r41740 : OptReplay.Span certDb 41740 41741 :=
  OptReplay.advanceRup certDb 41740 [(7442,504), (36408,405), (1735,401), (7369,512)] (by decide +kernel)
private theorem r41741 : OptReplay.Span certDb 41741 41742 :=
  OptReplay.advanceRup certDb 41741 [(7369,400), (1685,481), (1735,425), (7430,484), (7390,428), (36796,512)] (by decide +kernel)
private theorem r41742 : OptReplay.Span certDb 41742 41743 :=
  OptReplay.advanceRup certDb 41742 [(7390,424), (41735,433), (7400,436), (27583,413), (41593,485), (7430,480), (200,385), (1684,505), (14006,512)] (by decide +kernel)
private theorem r41743 : OptReplay.Span certDb 41743 41744 :=
  OptReplay.advanceRup certDb 41743 [(7390,424), (7563,444), (67,441), (221,477), (36061,405), (34711,421), (14039,448), (7369,400), (1735,512)] (by decide +kernel)
private theorem r41744 : OptReplay.Span certDb 41744 41745 :=
  OptReplay.advanceRup certDb 41744 [(7390,428), (27486,481), (1463,485), (7430,512)] (by decide +kernel)
private theorem r41745 : OptReplay.Span certDb 41745 41746 :=
  OptReplay.advanceRup certDb 41745 [(38608,477), (23510,429), (41593,437), (23573,512)] (by decide +kernel)
private theorem r41746 : OptReplay.Span certDb 41746 41747 :=
  OptReplay.advanceRup certDb 41746 [(40124,200), (5730,512)] (by decide +kernel)
private theorem r41747 : OptReplay.Span certDb 41747 41748 :=
  OptReplay.advanceRup certDb 41747 [(812,249), (973,169), (33971,185), (7393,512)] (by decide +kernel)
private theorem r41748 : OptReplay.Span certDb 41748 41749 :=
  OptReplay.advanceRup certDb 41748 [(1012,177), (41747,209), (7392,168), (7410,192), (8591,512)] (by decide +kernel)
private theorem r41749 : OptReplay.Span certDb 41749 41750 :=
  OptReplay.advanceRup certDb 41749 [(4844,315), (4369,363), (14116,512)] (by decide +kernel)
private theorem r41750 : OptReplay.Span certDb 41750 41751 :=
  OptReplay.advanceRup certDb 41750 [(7408,452), (39768,397), (38608,509), (222,421), (7359,392), (7442,504), (28493,385), (38880,425), (14002,512)] (by decide +kernel)
private theorem r41751 : OptReplay.Span certDb 41751 41752 :=
  OptReplay.advanceRup certDb 41751 [(1725,457), (1684,481), (14067,512)] (by decide +kernel)
private theorem r41752 : OptReplay.Span certDb 41752 41753 :=
  OptReplay.advanceRup certDb 41752 [(5737,169), (910,193), (21791,209), (23761,201), (21792,512)] (by decide +kernel)
private theorem r41753 : OptReplay.Span certDb 41753 41754 :=
  OptReplay.advanceRup certDb 41753 [(7390,424), (41740,512)] (by decide +kernel)
private theorem r41754 : OptReplay.Span certDb 41754 41755 :=
  OptReplay.advanceRup certDb 41754 [(424,339), (427,299), (7510,466), (7488,426), (27415,512)] (by decide +kernel)
private theorem r41755 : OptReplay.Span certDb 41755 41756 :=
  OptReplay.advanceRup certDb 41755 [(7400,436), (14037,500), (23576,512)] (by decide +kernel)
private theorem r41756 : OptReplay.Span certDb 41756 41757 :=
  OptReplay.advanceRup certDb 41756 [(39226,457), (7415,460), (30697,417), (41711,441), (28038,429), (24310,425), (7390,512)] (by decide +kernel)
private theorem r41757 : OptReplay.Span certDb 41757 41758 :=
  OptReplay.advanceRup certDb 41757 [(38501,389), (40256,493), (18944,485), (23576,501), (7534,412), (34779,512)] (by decide +kernel)
private theorem r41758 : OptReplay.Span certDb 41758 41759 :=
  OptReplay.advanceRup certDb 41758 [(1735,425), (26481,385), (14002,512)] (by decide +kernel)
private theorem r41759 : OptReplay.Span certDb 41759 41760 :=
  OptReplay.advanceRup certDb 41759 [(4556,359), (5288,287), (41282,512)] (by decide +kernel)
private theorem r41760 : OptReplay.Span certDb 41760 41761 :=
  OptReplay.advanceRup certDb 41760 [(41631,119), (23484,22), (39519,63), (1246,190), (1148,31), (1147,71), (1169,87), (1185,55), (33359,206), (23989,151), (40422,167), (40096,231), (41289,158), (39528,239), (39649,512)] (by decide +kernel)
private theorem r41761 : OptReplay.Span certDb 41761 41762 :=
  OptReplay.advanceRup certDb 41761 [(31172,377), (37446,360), (7524,378), (4091,369), (414,371), (7522,512)] (by decide +kernel)
private theorem r41762 : OptReplay.Span certDb 41762 41763 :=
  OptReplay.advanceRup certDb 41762 [(21284,501), (37934,389), (33496,429), (38608,453), (41578,445), (29,413), (20469,485), (7533,404), (1245,58), (19475,436), (1482,512)] (by decide +kernel)
private theorem r41763 : OptReplay.Span certDb 41763 41764 :=
  OptReplay.advanceRup certDb 41763 [(1443,493), (40733,445), (24390,59), (1245,512)] (by decide +kernel)
private theorem r41764 : OptReplay.Span certDb 41764 41765 :=
  OptReplay.advanceRup certDb 41764 [(21284,501), (37934,389), (7533,404), (103,475), (34512,490), (27415,427), (33496,429), (1242,42), (41762,477), (1254,90), (100,403), (27317,451), (25255,395), (26495,483), (21868,507), (1257,98), (41763,437), (7554,420), (7562,460), (19475,59), (35687,397), (1245,444), (24358,493), (36967,26), (36820,115), (37087,512)] (by decide +kernel)
private theorem r41765 : OptReplay.Span certDb 41765 41766 :=
  OptReplay.advanceRup certDb 41765 [(21284,501), (37934,389), (7533,404), (103,475), (34512,490), (27415,427), (33496,429), (1242,42), (41762,477), (1254,90), (41764,484), (1469,437), (1467,445), (27746,59), (1245,512)] (by decide +kernel)
private theorem r41766 : OptReplay.Span certDb 41766 41767 :=
  OptReplay.advanceRup certDb 41766 [(34512,490), (27415,427), (33496,429), (1242,42), (41762,477), (21284,501), (37934,389), (7533,404), (41765,412), (38172,461), (37990,512)] (by decide +kernel)
private theorem r41767 : OptReplay.Span certDb 41767 41768 :=
  OptReplay.advanceRup certDb 41767 [(31448,493), (38001,413), (38608,477), (36061,445), (36860,420), (1245,58), (3122,437), (27746,512)] (by decide +kernel)
private theorem r41768 : OptReplay.Span certDb 41768 41769 :=
  OptReplay.advanceRup certDb 41768 [(7554,420), (18481,512)] (by decide +kernel)
private theorem r41769 : OptReplay.Span certDb 41769 41770 :=
  OptReplay.advanceRup certDb 41769 [(1029,169), (1011,185), (7393,512)] (by decide +kernel)
private theorem r41770 : OptReplay.Span certDb 41770 41771 :=
  OptReplay.advanceRup certDb 41770 [(41769,161), (7393,168), (7383,216), (983,201), (35380,145), (39217,512)] (by decide +kernel)
private theorem r41771 : OptReplay.Span certDb 41771 41772 :=
  OptReplay.advanceRup certDb 41771 [(7393,168), (41770,192), (973,209), (6091,217), (5769,241), (7421,512)] (by decide +kernel)
private theorem r41772 : OptReplay.Span certDb 41772 41773 :=
  OptReplay.advanceRup certDb 41772 [(8613,157), (39628,228), (5838,512)] (by decide +kernel)
private theorem r41773 : OptReplay.Span certDb 41773 41774 :=
  OptReplay.advanceRup certDb 41773 [(5840,229), (5866,181), (5643,245), (41772,165), (7386,512)] (by decide +kernel)
private theorem r41774 : OptReplay.Span certDb 41774 41775 :=
  OptReplay.advanceRup certDb 41774 [(31434,509), (3127,453), (2587,485), (7442,504), (7408,448), (7430,480), (1685,512)] (by decide +kernel)
private theorem r41775 : OptReplay.Span certDb 41775 41776 :=
  OptReplay.advanceRup certDb 41775 [(40120,461), (342,437), (366,397), (7415,456), (40338,469), (7359,392), (7419,464), (18030,421), (2949,417), (7380,512)] (by decide +kernel)
private theorem r41776 : OptReplay.Span certDb 41776 41777 :=
  OptReplay.advanceRup certDb 41776 [(3151,449), (124,497), (7408,452), (7438,500), (36060,512)] (by decide +kernel)
private theorem r41777 : OptReplay.Span certDb 41777 41778 :=
  OptReplay.advanceRup certDb 41777 [(40338,436), (261,453), (38348,445), (40166,493), (17098,477), (7555,512)] (by decide +kernel)
private theorem r41778 : OptReplay.Span certDb 41778 41779 :=
  OptReplay.advanceRup certDb 41778 [(39870,461), (40338,436), (41777,420), (41585,512)] (by decide +kernel)
private theorem r41779 : OptReplay.Span certDb 41779 41780 :=
  OptReplay.advanceRup certDb 41779 [(125,497), (3152,417), (3149,425), (7438,500), (7380,420), (7390,428), (28635,512)] (by decide +kernel)
private theorem r41780 : OptReplay.Span certDb 41780 41781 :=
  OptReplay.advanceRup certDb 41780 [(7376,408), (3212,425), (2164,497), (7390,428), (7438,500), (22136,512)] (by decide +kernel)
private theorem r41781 : OptReplay.Span certDb 41781 41782 :=
  OptReplay.advanceRup certDb 41781 [(24023,322), (41369,512)] (by decide +kernel)
private theorem r41782 : OptReplay.Span certDb 41782 41783 :=
  OptReplay.advanceRup certDb 41782 [(3490,371), (708,291), (25995,346), (24174,512)] (by decide +kernel)
private theorem r41783 : OptReplay.Span certDb 41783 41784 :=
  OptReplay.advanceRup certDb 41783 [(7490,360), (7500,314), (24148,369), (40781,259), (20215,257), (21378,512)] (by decide +kernel)
private theorem r41784 : OptReplay.Span certDb 41784 41785 :=
  OptReplay.advanceRup certDb 41784 [(1252,214), (36945,79), (822,247), (1249,206), (1264,118), (36943,512)] (by decide +kernel)
private theorem r41785 : OptReplay.Span certDb 41785 41786 :=
  OptReplay.advanceRup certDb 41785 [(40102,119), (1224,31), (6883,103), (38989,512)] (by decide +kernel)
private theorem r41786 : OptReplay.Span certDb 41786 41787 :=
  OptReplay.advanceRup certDb 41786 [(30236,283), (30253,330), (31822,291), (671,299), (32207,512)] (by decide +kernel)
private theorem r41787 : OptReplay.Span certDb 41787 41788 :=
  OptReplay.advanceRup certDb 41787 [(671,299), (37924,512)] (by decide +kernel)
private theorem r41788 : OptReplay.Span certDb 41788 41789 :=
  OptReplay.advanceRup certDb 41788 [(41786,379), (35788,362), (4884,283), (32421,512)] (by decide +kernel)
private theorem r41789 : OptReplay.Span certDb 41789 41790 :=
  OptReplay.advanceRup certDb 41789 [(7409,198), (41290,214), (951,512)] (by decide +kernel)
private theorem r41790 : OptReplay.Span certDb 41790 41791 :=
  OptReplay.advanceRup certDb 41790 [(4018,371), (36522,512)] (by decide +kernel)
private theorem r41791 : OptReplay.Span certDb 41791 41792 :=
  OptReplay.advanceRup certDb 41791 [(931,197), (7354,132), (7413,228), (36421,512)] (by decide +kernel)
private theorem r41792 : OptReplay.Span certDb 41792 41793 :=
  OptReplay.advanceRup certDb 41792 [(6102,207), (5618,247), (1249,78), (1264,118), (40102,512)] (by decide +kernel)
private theorem r41793 : OptReplay.Span certDb 41793 41794 :=
  OptReplay.advanceRup certDb 41793 [(23496,323), (28383,512)] (by decide +kernel)
private theorem r41794 : OptReplay.Span certDb 41794 41795 :=
  OptReplay.advanceRup certDb 41794 [(526,355), (20473,291), (7481,512)] (by decide +kernel)
private theorem r41795 : OptReplay.Span certDb 41795 41796 :=
  OptReplay.advanceRup certDb 41795 [(6355,43), (37797,66), (23545,512)] (by decide +kernel)
private theorem r41796 : OptReplay.Span certDb 41796 41797 :=
  OptReplay.advanceRup certDb 41796 [(30087,267), (7512,346), (23637,259), (32421,282), (20188,512)] (by decide +kernel)
private theorem r41797 : OptReplay.Span certDb 41797 41798 :=
  OptReplay.advanceRup certDb 41797 [(39588,31), (1087,87), (40102,79), (37031,512)] (by decide +kernel)
private theorem r41798 : OptReplay.Span certDb 41798 41799 :=
  OptReplay.advanceRup certDb 41798 [(35854,122), (6426,91), (40861,512)] (by decide +kernel)
private theorem r41799 : OptReplay.Span certDb 41799 41800 :=
  OptReplay.advanceRup certDb 41799 [(34968,319), (26876,343), (7315,58), (7328,82), (40861,90), (7020,512)] (by decide +kernel)
private theorem r41800 : OptReplay.Span certDb 41800 41801 :=
  OptReplay.advanceRup certDb 41800 [(38696,34), (25150,59), (6968,99), (7315,318), (7336,358), (36310,512)] (by decide +kernel)
private theorem r41801 : OptReplay.Span certDb 41801 41802 :=
  OptReplay.advanceRup certDb 41801 [(41800,11), (41799,271), (7278,512)] (by decide +kernel)
private theorem r41802 : OptReplay.Span certDb 41802 41803 :=
  OptReplay.advanceRup certDb 41802 [(34439,71), (34527,39), (37117,95), (36206,7), (32419,512)] (by decide +kernel)
private theorem r41803 : OptReplay.Span certDb 41803 41804 :=
  OptReplay.advanceRup certDb 41803 [(40861,90), (37905,512)] (by decide +kernel)
private theorem r41804 : OptReplay.Span certDb 41804 41805 :=
  OptReplay.advanceRup certDb 41804 [(1056,127), (37117,95), (40777,30), (19361,38), (23558,70), (38700,512)] (by decide +kernel)
private theorem r41805 : OptReplay.Span certDb 41805 41806 :=
  OptReplay.advanceRup certDb 41805 [(391,303), (25949,319), (40334,310), (40019,512)] (by decide +kernel)
private theorem r41806 : OptReplay.Span certDb 41806 41807 :=
  OptReplay.advanceRup certDb 41806 [(860,191), (951,151), (916,223), (948,207), (5567,247), (856,231), (39504,512)] (by decide +kernel)
private theorem r41807 : OptReplay.Span certDb 41807 41808 :=
  OptReplay.advanceRup certDb 41807 [(1261,238), (1249,204), (33804,149), (1234,150), (34437,159), (5783,231), (5345,255), (41279,512)] (by decide +kernel)
private theorem r41808 : OptReplay.Span certDb 41808 41809 :=
  OptReplay.advanceRup certDb 41808 [(1234,148), (7389,166), (17272,228), (34206,512)] (by decide +kernel)
private theorem r41809 : OptReplay.Span certDb 41809 41810 :=
  OptReplay.advanceRup certDb 41809 [(1261,238), (41806,199), (41807,206), (950,175), (915,223), (5809,151), (40795,158), (1243,172), (41808,190), (6102,512)] (by decide +kernel)
private theorem r41810 : OptReplay.Span certDb 41810 41811 :=
  OptReplay.advanceRup certDb 41810 [(41809,236), (828,149), (777,253), (1234,150), (29591,221), (1255,222), (915,207), (5796,239), (34232,512)] (by decide +kernel)
private theorem r41811 : OptReplay.Span certDb 41811 41812 :=
  OptReplay.advanceRup certDb 41811 [(34232,252), (777,512)] (by decide +kernel)
private theorem r41812 : OptReplay.Span certDb 41812 41813 :=
  OptReplay.advanceRup certDb 41812 [(1249,204), (1261,236), (869,173), (868,197), (41811,245), (1264,246), (34610,189), (37606,165), (5629,191), (7387,220), (8889,252), (36449,512)] (by decide +kernel)
private theorem r41813 : OptReplay.Span certDb 41813 41814 :=
  OptReplay.advanceRup certDb 41813 [(37449,177), (37445,305), (41271,512)] (by decide +kernel)
private theorem r41814 : OptReplay.Span certDb 41814 41815 :=
  OptReplay.advanceRup certDb 41814 [(32645,466), (22829,499), (24205,483), (19967,403), (1263,500), (1257,484), (1233,404), (1906,512)] (by decide +kernel)
private theorem r41815 : OptReplay.Span certDb 41815 41816 :=
  OptReplay.advanceRup certDb 41815 [(39267,35), (1184,19), (31814,59), (38659,27), (1183,43), (7297,50), (38716,419), (38742,445), (28597,507), (21532,483), (38718,512)] (by decide +kernel)
private theorem r41816 : OptReplay.Span certDb 41816 41817 :=
  OptReplay.advanceRup certDb 41816 [(21669,421), (1248,460), (34132,477), (7555,452), (36567,485), (25905,437), (8893,512)] (by decide +kernel)
private theorem r41817 : OptReplay.Span certDb 41817 41818 :=
  OptReplay.advanceRup certDb 41817 [(38485,115), (20467,123), (26203,11), (35819,99), (37905,75), (41815,3), (26759,59), (1245,442), (34084,499), (1263,500), (7270,26), (21945,34), (7059,51), (6806,19), (35313,43), (41816,458), (37270,491), (19932,403), (26809,475), (23291,476), (19768,512)] (by decide +kernel)
private theorem r41818 : OptReplay.Span certDb 41818 41819 :=
  OptReplay.advanceRup certDb 41818 [(38485,115), (20467,123), (26203,11), (35819,99), (37905,75), (41815,3), (26759,59), (1245,442), (34084,499), (1263,500), (7270,26), (6806,19), (35313,43), (41817,418), (38360,427), (32613,403), (1242,428), (1233,404), (19933,459), (1969,389), (40157,421), (1417,509), (17127,485), (31062,476), (86,493), (36060,453), (25178,437), (27539,512)] (by decide +kernel)
private theorem r41819 : OptReplay.Span certDb 41819 41820 :=
  OptReplay.advanceRup certDb 41819 [(38485,115), (20467,123), (35819,99), (26203,11), (37905,75), (41815,3), (7270,26), (35313,43), (26759,59), (1245,442), (34084,499), (1263,500), (41818,506), (16942,509), (22389,458), (28597,418), (34005,428), (28727,388), (40440,421), (40559,512)] (by decide +kernel)
private theorem r41820 : OptReplay.Span certDb 41820 41821 :=
  OptReplay.advanceRup certDb 41820 [(41819,444), (20467,123), (35819,99), (26203,11), (37905,75), (38485,115), (41815,3), (7270,26), (21945,34), (7059,51), (6806,19), (35313,43), (21868,467), (22389,458), (22399,402), (31446,395), (38362,427), (23602,491), (1242,428), (19790,469), (40608,499), (25396,493), (37903,477), (1263,500), (37725,405), (1959,397), (16462,512)] (by decide +kernel)
private theorem r41821 : OptReplay.Span certDb 41821 41822 :=
  OptReplay.advanceRup certDb 41821 [(41814,419), (37270,491), (34535,477), (23291,443), (34512,467), (34131,499), (7571,474), (33999,429), (37573,512)] (by decide +kernel)
private theorem r41822 : OptReplay.Span certDb 41822 41823 :=
  OptReplay.advanceRup certDb 41822 [(41814,419), (41821,501), (1263,498), (40608,426), (23509,403), (17168,396), (1233,404), (35665,512)] (by decide +kernel)
private theorem r41823 : OptReplay.Span certDb 41823 41824 :=
  OptReplay.advanceRup certDb 41823 [(1248,460), (39810,389), (17708,453), (39811,429), (32003,508), (1242,426), (40733,437), (39212,469), (27415,467), (21394,512)] (by decide +kernel)
private theorem r41824 : OptReplay.Span certDb 41824 41825 :=
  OptReplay.advanceRup certDb 41824 [(1249,204), (899,229), (929,221), (1258,230), (1255,222), (33715,239), (34428,215), (1261,236), (41269,174), (33772,245), (17227,247), (1264,512)] (by decide +kernel)
private theorem r41825 : OptReplay.Span certDb 41825 41826 :=
  OptReplay.advanceRup certDb 41825 [(1249,204), (41824,157), (1237,158), (33291,247), (1264,244), (33482,221), (34459,149), (33772,237), (1255,222), (1234,150), (1261,238), (21799,512)] (by decide +kernel)
private theorem r41826 : OptReplay.Span certDb 41826 41827 :=
  OptReplay.advanceRup certDb 41826 [(890,231), (918,223), (33291,247), (33090,191), (1258,228), (1255,220), (1246,188), (5963,512)] (by decide +kernel)
private theorem r41827 : OptReplay.Span certDb 41827 41828 :=
  OptReplay.advanceRup certDb 41827 [(915,215), (1252,212), (41285,150), (36808,247), (33061,245), (1264,512)] (by decide +kernel)
private theorem r41828 : OptReplay.Span certDb 41828 41829 :=
  OptReplay.advanceRup certDb 41828 [(40402,143), (1237,156), (41827,223), (1255,220), (934,189), (1246,190), (40516,255), (40418,175), (41279,230), (40421,167), (41292,512)] (by decide +kernel)
private theorem r41829 : OptReplay.Span certDb 41829 41830 :=
  OptReplay.advanceRup certDb 41829 [(33538,31), (1212,39), (1200,63), (1185,79), (37782,14), (1051,111), (40779,119), (37707,95), (37778,103), (37900,23), (30874,199), (41825,206), (41828,158), (890,231), (918,223), (33291,247), (33090,191), (1258,228), (1255,220), (1264,244), (1246,188), (5658,512)] (by decide +kernel)
private theorem r41830 : OptReplay.Span certDb 41830 41831 :=
  OptReplay.advanceRup certDb 41830 [(40402,143), (33483,22), (40818,239), (1261,236), (39560,230), (19105,175), (41292,166), (40421,254), (17516,512)] (by decide +kernel)
private theorem r41831 : OptReplay.Span certDb 41831 41832 :=
  OptReplay.advanceRup certDb 41831 [(40421,254), (17516,512)] (by decide +kernel)
private theorem r41832 : OptReplay.Span certDb 41832 41833 :=
  OptReplay.advanceRup certDb 41832 [(7066,19), (7040,75), (38690,512)] (by decide +kernel)
private theorem r41833 : OptReplay.Span certDb 41833 41834 :=
  OptReplay.advanceRup certDb 41833 [(3273,335), (3280,311), (13981,512)] (by decide +kernel)
private theorem r41834 : OptReplay.Span certDb 41834 41835 :=
  OptReplay.advanceRup certDb 41834 [(1242,426), (27415,467), (1248,460), (21394,468), (21,509), (26226,499), (31982,485), (8893,418), (21821,443), (31996,512)] (by decide +kernel)
private theorem r41835 : OptReplay.Span certDb 41835 41836 :=
  OptReplay.advanceRup certDb 41835 [(1131,103), (23786,55), (1193,63), (1258,228), (1246,188), (19228,512)] (by decide +kernel)
private theorem r41836 : OptReplay.Span certDb 41836 41837 :=
  OptReplay.advanceRup certDb 41836 [(7319,326), (13987,334), (38222,286), (36312,512)] (by decide +kernel)
private theorem r41837 : OptReplay.Span certDb 41837 41838 :=
  OptReplay.advanceRup certDb 41837 [(477,371), (4371,347), (13990,512)] (by decide +kernel)
private theorem r41838 : OptReplay.Span certDb 41838 41839 :=
  OptReplay.advanceRup certDb 41838 [(475,371), (4343,347), (13990,512)] (by decide +kernel)
private theorem r41839 : OptReplay.Span certDb 41839 41840 :=
  OptReplay.advanceRup certDb 41839 [(38778,175), (918,207), (36328,247), (36329,245), (1264,512)] (by decide +kernel)
private theorem r41840 : OptReplay.Span certDb 41840 41841 :=
  OptReplay.advanceRup certDb 41840 [(1131,103), (1258,228), (38700,47), (38699,15), (28945,31), (40846,55), (1151,95), (7330,126), (20440,111), (7281,22), (34975,78), (1193,63), (41280,158), (1246,188), (41835,237), (1261,238), (41839,223), (1255,220), (934,157), (5967,181), (8886,512)] (by decide +kernel)
private theorem r41841 : OptReplay.Span certDb 41841 41842 :=
  OptReplay.advanceRup certDb 41841 [(40516,255), (41279,158), (923,223), (7282,78), (34439,87), (1261,238), (37015,247), (1264,244), (36486,207), (41267,166), (7425,214), (36327,157), (834,141), (5656,205), (8600,143), (16465,512)] (by decide +kernel)
private theorem r41842 : OptReplay.Span certDb 41842 41843 :=
  OptReplay.advanceRup certDb 41842 [(1258,228), (34439,87), (39020,220), (41841,236), (22847,175), (22855,173), (1243,512)] (by decide +kernel)
private theorem r41843 : OptReplay.Span certDb 41843 41844 :=
  OptReplay.advanceRup certDb 41843 [(34439,87), (866,205), (827,245), (38989,221), (5839,157), (5838,165), (5837,181), (1264,246), (1237,158), (41510,512)] (by decide +kernel)
private theorem r41844 : OptReplay.Span certDb 41844 41845 :=
  OptReplay.advanceRup certDb 41844 [(34439,87), (20440,111), (1193,63), (39655,22), (1151,95), (38699,15), (7282,78), (38700,47), (1131,103), (1258,228), (41842,191), (1246,188), (41840,150), (41843,237), (1261,238), (814,247), (35772,175), (35889,207), (1264,244), (36329,512)] (by decide +kernel)
private theorem r41845 : OptReplay.Span certDb 41845 41846 :=
  OptReplay.advanceRup certDb 41845 [(41844,230), (34439,87), (20440,111), (1193,63), (39655,22), (38700,47), (1151,95), (856,199), (34017,247), (38806,151), (41285,214), (1264,244), (41280,158), (5776,223), (33229,221), (1255,512)] (by decide +kernel)
private theorem r41846 : OptReplay.Span certDb 41846 41847 :=
  OptReplay.advanceRup certDb 41846 [(41844,230), (34439,87), (20440,111), (38700,47), (1193,63), (38699,15), (1131,103), (1151,95), (1246,188), (41845,239), (1261,236), (22855,173), (38989,221), (1243,174), (1255,222), (22851,245), (32457,207), (1264,246), (40076,158), (40054,512)] (by decide +kernel)
private theorem r41847 : OptReplay.Span certDb 41847 41848 :=
  OptReplay.advanceRup certDb 41847 [(22855,173), (22847,175), (1243,512)] (by decide +kernel)
private theorem r41848 : OptReplay.Span certDb 41848 41849 :=
  OptReplay.advanceRup certDb 41848 [(38700,47), (1193,63), (38699,15), (1131,103), (1151,95), (34439,87), (40846,55), (20440,111), (41844,230), (41846,190), (39020,220), (41847,237), (1261,238), (862,175), (5786,159), (34017,247), (5785,167), (1243,172), (1237,156), (1264,244), (5681,181), (5659,229), (8895,512)] (by decide +kernel)
private theorem r41849 : OptReplay.Span certDb 41849 41850 :=
  OptReplay.advanceRup certDb 41849 [(3787,359), (3803,351), (3843,311), (7336,354), (7333,346), (7312,306), (24480,259), (41786,512)] (by decide +kernel)
private theorem r41850 : OptReplay.Span certDb 41850 41851 :=
  OptReplay.advanceRup certDb 41850 [(38696,34), (6968,512)] (by decide +kernel)
private theorem r41851 : OptReplay.Span certDb 41851 41852 :=
  OptReplay.advanceRup certDb 41851 [(1251,468), (41778,405), (258,453), (1233,402), (37351,451), (34818,411), (1236,412), (38172,509), (40344,492), (32003,388), (40406,512)] (by decide +kernel)
private theorem r41852 : OptReplay.Span certDb 41852 41853 :=
  OptReplay.advanceRup certDb 41852 [(1254,474), (41851,466), (27415,427), (103,499), (27317,451), (1242,428), (1263,500), (37733,403), (1949,405), (1233,512)] (by decide +kernel)
private theorem r41853 : OptReplay.Span certDb 41853 41854 :=
  OptReplay.advanceRup certDb 41853 [(22389,507), (1248,460), (41852,476), (35907,413), (23544,445), (34369,501), (1236,410), (1245,442), (1263,498), (34852,512)] (by decide +kernel)
private theorem r41854 : OptReplay.Span certDb 41854 41855 :=
  OptReplay.advanceRup certDb 41854 [(17187,427), (1242,428), (40787,421), (1239,418), (24232,493), (31440,483), (21537,443), (18265,485), (1245,444), (24218,501), (35216,512)] (by decide +kernel)
private theorem r41855 : OptReplay.Span certDb 41855 41856 :=
  OptReplay.advanceRup certDb 41855 [(35847,107), (40774,27), (23487,3), (41850,19), (7269,66), (1139,35), (6920,91), (28449,50), (19706,43), (34509,59), (1095,115), (38064,75), (41853,458), (41854,477), (1254,474), (26809,443), (31772,491), (1245,444), (20159,482), (37569,512)] (by decide +kernel)
private theorem r41856 : OptReplay.Span certDb 41856 41857 :=
  OptReplay.advanceRup certDb 41856 [(26809,443), (1245,444), (37927,468), (31518,512)] (by decide +kernel)
private theorem r41857 : OptReplay.Span certDb 41857 41858 :=
  OptReplay.advanceRup certDb 41857 [(23544,461), (25132,421), (23644,501), (22347,512)] (by decide +kernel)
private theorem r41858 : OptReplay.Span certDb 41858 41859 :=
  OptReplay.advanceRup certDb 41858 [(21536,3), (7269,66), (35847,107), (40774,27), (25395,35), (41856,475), (1254,476), (41857,445), (1245,442), (22518,500), (21470,402), (27224,469), (19967,467), (1251,512)] (by decide +kernel)
private theorem r41859 : OptReplay.Span certDb 41859 41860 :=
  OptReplay.advanceRup certDb 41859 [(41857,445), (34369,501), (1245,442), (27717,512)] (by decide +kernel)
private theorem r41860 : OptReplay.Span certDb 41860 41861 :=
  OptReplay.advanceRup certDb 41860 [(21536,3), (7269,66), (35847,107), (40774,27), (25395,35), (41855,99), (36694,451), (37636,42), (41858,459), (1248,460), (41859,477), (1254,474), (41851,466), (27415,427), (103,499), (37733,403), (1263,500), (1233,404), (22122,410), (86,493), (18251,483), (27421,418), (27289,443), (25770,512)] (by decide +kernel)
private theorem r41861 : OptReplay.Span certDb 41861 41862 :=
  OptReplay.advanceRup certDb 41861 [(31282,405), (23650,493), (41450,418), (1233,402), (1260,490), (2366,512)] (by decide +kernel)
private theorem r41862 : OptReplay.Span certDb 41862 41863 :=
  OptReplay.advanceRup certDb 41862 [(21379,432), (21391,424), (295,512)] (by decide +kernel)
private theorem r41863 : OptReplay.Span certDb 41863 41864 :=
  OptReplay.advanceRup certDb 41863 [(475,363), (478,307), (40312,328), (29419,257), (538,361), (40313,465), (40317,512)] (by decide +kernel)
private theorem r41864 : OptReplay.Span certDb 41864 41865 :=
  OptReplay.advanceRup certDb 41864 [(497,369), (25732,273), (7439,240), (7370,144), (5762,512)] (by decide +kernel)
private theorem r41865 : OptReplay.Span certDb 41865 41866 :=
  OptReplay.advanceRup certDb 41865 [(656,297), (996,161), (34420,137), (7381,288), (41297,256), (38038,512)] (by decide +kernel)
private theorem r41866 : OptReplay.Span certDb 41866 41867 :=
  OptReplay.advanceRup certDb 41866 [(3787,359), (3843,311), (41849,379), (7336,354), (7312,306), (571,283), (38306,339), (22839,315), (7315,318), (5255,287), (13946,258), (13961,274), (37827,512)] (by decide +kernel)
private theorem r41867 : OptReplay.Span certDb 41867 41868 :=
  OptReplay.advanceRup certDb 41867 [(7315,314), (4052,323), (39995,283), (35766,379), (23660,299), (13983,512)] (by decide +kernel)
private theorem r41868 : OptReplay.Span certDb 41868 41869 :=
  OptReplay.advanceRup certDb 41868 [(26333,123), (23658,75), (7345,378), (7324,330), (426,283), (3573,339), (3594,259), (32252,347), (32315,512)] (by decide +kernel)
private theorem r41869 : OptReplay.Span certDb 41869 41870 :=
  OptReplay.advanceRup certDb 41869 [(7315,314), (41868,115), (7342,370), (4052,323), (35766,512)] (by decide +kernel)
private theorem r41870 : OptReplay.Span certDb 41870 41871 :=
  OptReplay.advanceRup certDb 41870 [(22389,507), (23230,491), (1260,492), (41421,512)] (by decide +kernel)
private theorem r41871 : OptReplay.Span certDb 41871 41872 :=
  OptReplay.advanceRup certDb 41871 [(21381,402), (41870,458), (25316,501), (32645,506), (18260,485), (1263,498), (38362,427), (40604,512)] (by decide +kernel)
private theorem r41872 : OptReplay.Span certDb 41872 41873 :=
  OptReplay.advanceRup certDb 41872 [(7553,474), (21381,402), (100,491), (36654,411), (22983,412), (1260,492), (224,477), (2322,397), (8880,512)] (by decide +kernel)
private theorem r41873 : OptReplay.Span certDb 41873 41874 :=
  OptReplay.advanceRup certDb 41873 [(1251,468), (41778,405), (1245,444), (41871,419), (7553,474), (31518,459), (21475,437), (41872,499), (1263,500), (25090,477), (23650,493), (32415,421), (36692,453), (16479,512)] (by decide +kernel)
private theorem r41874 : OptReplay.Span certDb 41874 41875 :=
  OptReplay.advanceRup certDb 41874 [(1251,468), (21381,402), (41873,442), (22942,499), (156,491), (1263,500), (1260,492), (27224,477), (87,397), (23043,512)] (by decide +kernel)
private theorem r41875 : OptReplay.Span certDb 41875 41876 :=
  OptReplay.advanceRup certDb 41875 [(22749,395), (27344,498), (23485,507), (28486,483), (21382,410), (31259,444), (34957,419), (232,475), (34250,491), (38942,512)] (by decide +kernel)
private theorem r41876 : OptReplay.Span certDb 41876 41877 :=
  OptReplay.advanceRup certDb 41876 [(1260,492), (38942,474), (38364,501), (34786,437), (34646,396), (22983,412), (2322,512)] (by decide +kernel)
private theorem r41877 : OptReplay.Span certDb 41877 41878 :=
  OptReplay.advanceRup certDb 41877 [(24608,34), (23655,461), (1251,468), (41874,450), (23485,507), (22749,395), (27344,498), (27317,426), (28486,483), (34957,419), (21382,410), (31259,444), (41875,443), (41876,490), (2362,475), (24647,459), (100,403), (1254,476), (22766,437), (224,413), (8885,512)] (by decide +kernel)
private theorem r41878 : OptReplay.Span certDb 41878 41879 :=
  OptReplay.advanceRup certDb 41878 [(27415,427), (27317,451), (21868,507), (24608,34), (23655,461), (27421,411), (21380,394), (37270,459), (1236,412), (21382,482), (158,403), (2338,475), (32123,442), (27717,500), (1254,476), (25091,445), (23576,437), (34473,405), (21392,512)] (by decide +kernel)
private theorem r41879 : OptReplay.Span certDb 41879 41880 :=
  OptReplay.advanceRup certDb 41879 [(32268,377), (618,329), (31210,305), (37518,512)] (by decide +kernel)
private theorem r41880 : OptReplay.Span certDb 41880 41881 :=
  OptReplay.advanceRup certDb 41880 [(26490,257), (31091,305), (3622,377), (21379,432), (26735,328), (41725,512)] (by decide +kernel)
private theorem r41881 : OptReplay.Span certDb 41881 41882 :=
  OptReplay.advanceRup certDb 41881 [(26490,257), (21378,384), (281,425), (66,505), (7488,296), (7524,376), (3725,512)] (by decide +kernel)
private theorem r41882 : OptReplay.Span certDb 41882 41883 :=
  OptReplay.advanceRup certDb 41882 [(41729,444), (36507,512)] (by decide +kernel)
private theorem r41883 : OptReplay.Span certDb 41883 41884 :=
  OptReplay.advanceRup certDb 41883 [(27415,427), (27317,451), (37733,475), (100,499), (2939,443), (1254,476), (1263,500), (25090,512)] (by decide +kernel)
private theorem r41884 : OptReplay.Span certDb 41884 41885 :=
  OptReplay.advanceRup certDb 41884 [(21868,507), (41778,405), (19930,477), (1254,474), (18475,459), (38358,499), (234,443), (2334,483), (1263,500), (1245,444), (41425,512)] (by decide +kernel)
private theorem r41885 : OptReplay.Span certDb 41885 41886 :=
  OptReplay.advanceRup certDb 41885 [(1074,59), (1066,107), (41411,115), (39786,35), (38696,11), (7297,50), (21828,512)] (by decide +kernel)
private theorem r41886 : OptReplay.Span certDb 41886 41887 :=
  OptReplay.advanceRup certDb 41886 [(35782,82), (35792,512)] (by decide +kernel)
private theorem r41887 : OptReplay.Span certDb 41887 41888 :=
  OptReplay.advanceRup certDb 41887 [(35791,91), (36662,107), (40861,512)] (by decide +kernel)
private theorem r41888 : OptReplay.Span certDb 41888 41889 :=
  OptReplay.advanceRup certDb 41888 [(943,217), (5484,241), (14079,512)] (by decide +kernel)
private theorem r41889 : OptReplay.Span certDb 41889 41890 :=
  OptReplay.advanceRup certDb 41889 [(38362,507), (281,425), (66,505), (7524,376), (38340,337), (31752,256), (753,281), (38339,512)] (by decide +kernel)
private theorem r41890 : OptReplay.Span certDb 41890 41891 :=
  OptReplay.advanceRup certDb 41890 [(1068,3), (6392,35), (6393,11), (7268,512)] (by decide +kernel)
private theorem r41891 : OptReplay.Span certDb 41891 41892 :=
  OptReplay.advanceRup certDb 41891 [(26553,307), (733,291), (7312,50), (7481,370), (6409,19), (488,275), (7286,512)] (by decide +kernel)
private theorem r41892 : OptReplay.Span certDb 41892 41893 :=
  OptReplay.advanceRup certDb 41892 [(1182,51), (1101,115), (16597,512)] (by decide +kernel)
private theorem r41893 : OptReplay.Span certDb 41893 41894 :=
  OptReplay.advanceRup certDb 41893 [(281,425), (66,505), (7488,296), (7524,376), (3725,512)] (by decide +kernel)
private theorem r41894 : OptReplay.Span certDb 41894 41895 :=
  OptReplay.advanceRup certDb 41894 [(59,489), (1725,457), (7434,232), (7415,200), (5907,185), (5711,241), (39274,512)] (by decide +kernel)
private theorem r41895 : OptReplay.Span certDb 41895 41896 :=
  OptReplay.advanceRup certDb 41895 [(800,185), (812,153), (5502,177), (41523,145), (7371,512)] (by decide +kernel)
private theorem r41896 : OptReplay.Span certDb 41896 41897 :=
  OptReplay.advanceRup certDb 41896 [(7270,26), (40681,42), (28625,114), (31865,512)] (by decide +kernel)
private theorem r41897 : OptReplay.Span certDb 41897 41898 :=
  OptReplay.advanceRup certDb 41897 [(26675,59), (1123,67), (38668,35), (7298,90), (32391,43), (25332,50), (23565,115), (6806,27), (26203,11), (7268,2), (1182,83), (41455,500), (41452,443), (41456,499), (36694,451), (36686,485), (1245,444), (41453,418), (1257,482), (36663,466), (37857,477), (2604,403), (2590,475), (41435,404), (41448,512)] (by decide +kernel)
private theorem r41898 : OptReplay.Span certDb 41898 41899 :=
  OptReplay.advanceRup certDb 41898 [(41897,74), (1120,43), (6826,3), (6824,27), (1121,11), (26204,512)] (by decide +kernel)
private theorem r41899 : OptReplay.Span certDb 41899 41900 :=
  OptReplay.advanceRup certDb 41899 [(24540,259), (32170,298), (5038,339), (614,291), (4874,323), (27308,307), (3568,379), (4879,315), (535,363), (488,371), (25076,283), (36648,505), (7524,376), (31039,345), (36649,257), (21378,384), (36653,337), (36650,512)] (by decide +kernel)
private theorem r41900 : OptReplay.Span certDb 41900 41901 :=
  OptReplay.advanceRup certDb 41900 [(23528,441), (34728,433), (7359,136), (7404,184), (7400,176), (38612,512)] (by decide +kernel)
private theorem r41901 : OptReplay.Span certDb 41901 41902 :=
  OptReplay.advanceRup certDb 41901 [(34381,504), (22418,432), (2971,409), (2961,417), (7476,280), (7478,288), (33969,512)] (by decide +kernel)
private theorem r41902 : OptReplay.Span certDb 41902 41903 :=
  OptReplay.advanceRup certDb 41902 [(1242,426), (38360,443), (33930,509), (31996,512)] (by decide +kernel)
private theorem r41903 : OptReplay.Span certDb 41903 41904 :=
  OptReplay.advanceRup certDb 41903 [(27489,377), (658,337), (7524,504), (7510,464), (66,512)] (by decide +kernel)
private theorem r41904 : OptReplay.Span certDb 41904 41905 :=
  OptReplay.advanceRup certDb 41904 [(27415,427), (27317,451), (7329,114), (37733,475), (19967,459), (22634,501), (1254,476), (24511,404), (40787,421), (41778,469), (1239,418), (2946,395), (31974,508), (28038,461), (28004,397), (1529,413), (16463,512)] (by decide +kernel)
private theorem r41905 : OptReplay.Span certDb 41905 41906 :=
  OptReplay.advanceRup certDb 41905 [(726,305), (37728,369), (41271,176), (7439,240), (5769,512)] (by decide +kernel)
private theorem r41906 : OptReplay.Span certDb 41906 41907 :=
  OptReplay.advanceRup certDb 41906 [(974,145), (23764,137), (7370,272), (41297,296), (3725,512)] (by decide +kernel)
private theorem r41907 : OptReplay.Span certDb 41907 41908 :=
  OptReplay.advanceRup certDb 41907 [(1033,137), (7362,200), (41895,233), (40382,177), (7435,360), (41271,304), (36761,337), (19541,353), (7448,272), (32291,512)] (by decide +kernel)
private theorem r41908 : OptReplay.Span certDb 41908 41909 :=
  OptReplay.advanceRup certDb 41908 [(1033,137), (996,193), (803,225), (5497,233), (797,241), (7410,200), (7361,144), (8543,512)] (by decide +kernel)
private theorem r41909 : OptReplay.Span certDb 41909 41910 :=
  OptReplay.advanceRup certDb 41909 [(41908,217), (7427,344), (41907,512)] (by decide +kernel)
private theorem r41910 : OptReplay.Span certDb 41910 41911 :=
  OptReplay.advanceRup certDb 41910 [(36878,177), (35208,512)] (by decide +kernel)
private theorem r41911 : OptReplay.Span certDb 41911 41912 :=
  OptReplay.advanceRup certDb 41911 [(35985,305), (32449,345), (41271,176), (7427,216), (38542,512)] (by decide +kernel)
private theorem r41912 : OptReplay.Span certDb 41912 41913 :=
  OptReplay.advanceRup certDb 41912 [(1021,145), (5559,161), (7370,272), (7381,288), (40834,512)] (by decide +kernel)
private theorem r41913 : OptReplay.Span certDb 41913 41914 :=
  OptReplay.advanceRup certDb 41913 [(41895,201), (35739,512)] (by decide +kernel)
private theorem r41914 : OptReplay.Span certDb 41914 41915 :=
  OptReplay.advanceRup certDb 41914 [(803,225), (997,193), (41913,233), (7410,200), (37389,240), (5488,512)] (by decide +kernel)
private theorem r41915 : OptReplay.Span certDb 41915 41916 :=
  OptReplay.advanceRup certDb 41915 [(1070,91), (26491,469), (34031,476), (31569,461), (27621,397), (24503,493), (1260,490), (34471,437), (22979,412), (31551,418), (34473,405), (2342,483), (38473,485), (1257,512)] (by decide +kernel)
private theorem r41916 : OptReplay.Span certDb 41916 41917 :=
  OptReplay.advanceRup certDb 41916 [(719,295), (4556,271), (4187,367), (37942,512)] (by decide +kernel)
private theorem r41917 : OptReplay.Span certDb 41917 41918 :=
  OptReplay.advanceRup certDb 41917 [(800,233), (5525,225), (994,193), (5543,209), (5487,241), (7410,200), (7349,128), (37389,512)] (by decide +kernel)
private theorem r41918 : OptReplay.Span certDb 41918 41919 :=
  OptReplay.advanceRup certDb 41918 [(22942,403), (24256,475), (25311,419), (1233,404), (1254,476), (1239,420), (41778,469), (31660,428), (40787,512)] (by decide +kernel)
private theorem r41919 : OptReplay.Span certDb 41919 41920 :=
  OptReplay.advanceRup certDb 41919 [(753,281), (490,369), (34674,512)] (by decide +kernel)
private theorem r41920 : OptReplay.Span certDb 41920 41921 :=
  OptReplay.advanceRup certDb 41920 [(805,249), (6078,209), (14076,512)] (by decide +kernel)
private theorem r41921 : OptReplay.Span certDb 41921 41922 :=
  OptReplay.advanceRup certDb 41921 [(797,241), (803,225), (41908,161), (7382,512)] (by decide +kernel)
private theorem r41922 : OptReplay.Span certDb 41922 41923 :=
  OptReplay.advanceRup certDb 41922 [(5536,177), (804,209), (41921,129), (41299,256), (13996,320), (36624,368), (34915,296), (4091,512)] (by decide +kernel)
private theorem r41923 : OptReplay.Span certDb 41923 41924 :=
  OptReplay.advanceRup certDb 41923 [(56,465), (1631,401), (1625,449), (7527,512)] (by decide +kernel)
private theorem r41924 : OptReplay.Span certDb 41924 41925 :=
  OptReplay.advanceRup certDb 41924 [(21868,467), (38362,427), (1251,468), (1242,428), (41778,405), (17743,476), (19930,512)] (by decide +kernel)
private theorem r41925 : OptReplay.Span certDb 41925 41926 :=
  OptReplay.advanceRup certDb 41925 [(25941,383), (7459,286), (720,311), (3804,375), (4788,295), (7486,512)] (by decide +kernel)
private theorem r41926 : OptReplay.Span certDb 41926 41927 :=
  OptReplay.advanceRup certDb 41926 [(38508,90), (38485,512)] (by decide +kernel)
private theorem r41927 : OptReplay.Span certDb 41927 41928 :=
  OptReplay.advanceRup certDb 41927 [(510,303), (32522,271), (3749,343), (3744,351), (26671,311), (7496,512)] (by decide +kernel)
private theorem r41928 : OptReplay.Span certDb 41928 41929 :=
  OptReplay.advanceRup certDb 41928 [(24540,275), (751,283), (477,363), (33358,512)] (by decide +kernel)
private theorem r41929 : OptReplay.Span certDb 41929 41930 :=
  OptReplay.advanceRup certDb 41929 [(35735,199), (7389,512)] (by decide +kernel)
private theorem r41930 : OptReplay.Span certDb 41930 41931 :=
  OptReplay.advanceRup certDb 41930 [(41921,176), (5536,145), (797,241), (5496,233), (23759,137), (7361,512)] (by decide +kernel)
private theorem r41931 : OptReplay.Span certDb 41931 41932 :=
  OptReplay.advanceRup certDb 41931 [(4121,369), (618,329), (7439,246), (7416,206), (40725,512)] (by decide +kernel)
private theorem r41932 : OptReplay.Span certDb 41932 41933 :=
  OptReplay.advanceRup certDb 41932 [(36318,383), (21488,295), (29843,343), (28689,512)] (by decide +kernel)
private theorem r41933 : OptReplay.Span certDb 41933 41934 :=
  OptReplay.advanceRup certDb 41933 [(7511,368), (41725,512)] (by decide +kernel)
private theorem r41934 : OptReplay.Span certDb 41934 41935 :=
  OptReplay.advanceRup certDb 41934 [(369,393), (370,385), (68,505), (246,473), (312,449), (36854,465), (19348,497), (7570,512)] (by decide +kernel)
private theorem r41935 : OptReplay.Span certDb 41935 41936 :=
  OptReplay.advanceRup certDb 41935 [(40361,509), (85,485), (7534,512)] (by decide +kernel)
private theorem r41936 : OptReplay.Span certDb 41936 41937 :=
  OptReplay.advanceRup certDb 41936 [(40774,106), (6839,512)] (by decide +kernel)
private theorem r41937 : OptReplay.Span certDb 41937 41938 :=
  OptReplay.advanceRup certDb 41937 [(30858,221), (874,189), (37191,191), (1246,512)] (by decide +kernel)
private theorem r41938 : OptReplay.Span certDb 41938 41939 :=
  OptReplay.advanceRup certDb 41938 [(424,379), (572,355), (7345,126), (7336,102), (1046,512)] (by decide +kernel)
private theorem r41939 : OptReplay.Span certDb 41939 41940 :=
  OptReplay.advanceRup certDb 41939 [(7267,2), (16560,66), (37808,512)] (by decide +kernel)
private theorem r41940 : OptReplay.Span certDb 41940 41941 :=
  OptReplay.advanceRup certDb 41940 [(33470,465), (40278,488), (34728,505), (34794,512)] (by decide +kernel)
private theorem r41941 : OptReplay.Span certDb 41941 41942 :=
  OptReplay.advanceRup certDb 41941 [(26803,307), (652,299), (7464,282), (32631,362), (32098,290), (38969,512)] (by decide +kernel)
private theorem r41942 : OptReplay.Span certDb 41942 41943 :=
  OptReplay.advanceRup certDb 41942 [(41460,482), (2338,491), (40692,512)] (by decide +kernel)
private theorem r41943 : OptReplay.Span certDb 41943 41944 :=
  OptReplay.advanceRup certDb 41943 [(34305,509), (36408,405), (2808,411), (1236,26), (38362,507), (25963,459), (28426,491), (234,443), (38358,499), (1245,58), (7548,436), (1075,123), (1211,19), (41936,11), (19603,35), (31996,42), (32778,75), (19831,99), (23629,83), (1248,460), (21317,512)] (by decide +kernel)
private theorem r41944 : OptReplay.Span certDb 41944 41945 :=
  OptReplay.advanceRup certDb 41944 [(34305,509), (38521,11), (36408,405), (40256,453), (40375,397), (25138,388), (2735,469), (23834,461), (2264,485), (23644,501), (1251,82), (38449,19), (1248,74), (38482,512)] (by decide +kernel)
private theorem r41945 : OptReplay.Span certDb 41945 41946 :=
  OptReplay.advanceRup certDb 41945 [(41944,420), (25132,512)] (by decide +kernel)
private theorem r41946 : OptReplay.Span certDb 41946 41947 :=
  OptReplay.advanceRup certDb 41946 [(38362,507), (2808,411), (21382,482), (27415,467), (38359,402), (25963,459), (41943,444), (41945,512)] (by decide +kernel)
private theorem r41947 : OptReplay.Span certDb 41947 41948 :=
  OptReplay.advanceRup certDb 41947 [(28426,491), (34305,509), (41946,428), (39024,461), (35385,437), (24503,501), (36403,512)] (by decide +kernel)
private theorem r41948 : OptReplay.Span certDb 41948 41949 :=
  OptReplay.advanceRup certDb 41948 [(25396,445), (24,509), (38332,404), (36550,512)] (by decide +kernel)
private theorem r41949 : OptReplay.Span certDb 41949 41950 :=
  OptReplay.advanceRup certDb 41949 [(40008,95), (38355,87), (1045,119), (34743,15), (36206,7), (25251,71), (7272,512)] (by decide +kernel)
private theorem r41950 : OptReplay.Span certDb 41950 41951 :=
  OptReplay.advanceRup certDb 41950 [(27222,58), (27307,512)] (by decide +kernel)
private theorem r41951 : OptReplay.Span certDb 41951 41952 :=
  OptReplay.advanceRup certDb 41951 [(7312,310), (23560,63), (3244,383), (33943,263), (32050,303), (13979,512)] (by decide +kernel)
private theorem r41952 : OptReplay.Span certDb 41952 41953 :=
  OptReplay.advanceRup certDb 41952 [(653,339), (4866,331), (690,323), (7328,342), (7504,354), (3246,383), (4637,315), (13979,512)] (by decide +kernel)
private theorem r41953 : OptReplay.Span certDb 41953 41954 :=
  OptReplay.advanceRup certDb 41953 [(38353,87), (37929,315), (37732,274), (652,339), (5307,307), (7328,342), (41951,512)] (by decide +kernel)
private theorem r41954 : OptReplay.Span certDb 41954 41955 :=
  OptReplay.advanceRup certDb 41954 [(34743,15), (25251,512)] (by decide +kernel)
private theorem r41955 : OptReplay.Span certDb 41955 41956 :=
  OptReplay.advanceRup certDb 41955 [(41952,275), (40813,370), (480,339), (413,379), (7328,342), (7492,314), (4222,311), (4018,307), (7312,512)] (by decide +kernel)
private theorem r41956 : OptReplay.Span certDb 41956 41957 :=
  OptReplay.advanceRup certDb 41956 [(6259,95), (1052,31), (33558,512)] (by decide +kernel)
private theorem r41957 : OptReplay.Span certDb 41957 41958 :=
  OptReplay.advanceRup certDb 41957 [(7336,358), (41932,335), (7469,286), (382,383), (553,311), (13979,314), (7312,306), (610,323), (41790,331), (7504,512)] (by decide +kernel)
private theorem r41958 : OptReplay.Span certDb 41958 41959 :=
  OptReplay.advanceRup certDb 41958 [(23560,63), (17704,267), (41954,111), (38353,87), (41953,299), (7305,46), (34730,15), (41955,271), (7278,10), (41855,99), (41956,103), (41957,354), (24480,379), (4637,315), (7492,512)] (by decide +kernel)
private theorem r41959 : OptReplay.Span certDb 41959 41960 :=
  OptReplay.advanceRup certDb 41959 [(21536,3), (38415,107), (35711,75), (7270,26), (32733,512)] (by decide +kernel)
private theorem r41960 : OptReplay.Span certDb 41960 41961 :=
  OptReplay.advanceRup certDb 41960 [(41956,103), (38353,87), (41829,55), (38694,39), (19061,95), (31786,512)] (by decide +kernel)
private theorem r41961 : OptReplay.Span certDb 41961 41962 :=
  OptReplay.advanceRup certDb 41961 [(7059,91), (1102,115), (1208,59), (1190,75), (38362,507), (35353,499), (38360,443), (28426,491), (37931,474), (25963,459), (2808,411), (1263,500), (1245,444), (1248,460), (31578,396), (18022,429), (1412,509), (31996,512)] (by decide +kernel)
private theorem r41962 : OptReplay.Span certDb 41962 41963 :=
  OptReplay.advanceRup certDb 41962 [(38358,499), (234,443), (1263,500), (1245,444), (1904,485), (22659,460), (1958,405), (1959,397), (1257,482), (38994,477), (1233,402), (17742,512)] (by decide +kernel)
private theorem r41963 : OptReplay.Span certDb 41963 41964 :=
  OptReplay.advanceRup certDb 41963 [(41959,11), (7268,34), (7059,91), (1102,115), (1190,75), (37271,106), (6829,67), (41898,19), (1208,59), (41961,427), (1242,428), (41962,475), (1254,476), (38994,461), (1248,458), (38995,500), (34050,443), (23644,445), (1245,512)] (by decide +kernel)
private theorem r41964 : OptReplay.Span certDb 41964 41965 :=
  OptReplay.advanceRup certDb 41964 [(28597,507), (1254,476), (38994,461), (24503,493), (1248,458), (23644,445), (8897,452), (28110,404), (36060,512)] (by decide +kernel)
private theorem r41965 : OptReplay.Span certDb 41965 41966 :=
  OptReplay.advanceRup certDb 41965 [(28597,507), (1190,75), (37271,106), (6829,67), (1208,59), (21380,394), (1242,428), (37976,466), (38363,411), (41460,482), (27416,442), (24885,499), (23355,500), (41964,474), (231,459), (1248,460), (34370,444), (18022,512)] (by decide +kernel)
private theorem r41966 : OptReplay.Span certDb 41966 41967 :=
  OptReplay.advanceRup certDb 41966 [(25396,493), (37676,477), (37725,405), (1233,402), (17157,460), (37351,451), (39811,500), (26775,397), (17155,459), (34818,411), (8880,512)] (by decide +kernel)
private theorem r41967 : OptReplay.Span certDb 41967 41968 :=
  OptReplay.advanceRup certDb 41967 [(27415,467), (41898,19), (7269,82), (41966,445), (1245,442), (35769,500), (24256,499), (39800,459), (1248,460), (34370,512)] (by decide +kernel)
private theorem r41968 : OptReplay.Span certDb 41968 41969 :=
  OptReplay.advanceRup certDb 41968 [(41898,19), (6829,67), (7269,82), (1208,59), (1190,75), (41967,475), (1254,476), (41964,501), (38994,461), (38995,459), (1248,512)] (by decide +kernel)
private theorem r41969 : OptReplay.Span certDb 41969 41970 :=
  OptReplay.advanceRup certDb 41969 [(37271,106), (41898,19), (1254,476), (7571,498), (34084,443), (1245,444), (17183,459), (38991,512)] (by decide +kernel)
private theorem r41970 : OptReplay.Span certDb 41970 41971 :=
  OptReplay.advanceRup certDb 41970 [(910,225), (996,161), (997,145), (970,209), (7430,228), (7380,164), (7369,148), (7419,212), (5976,512)] (by decide +kernel)
private theorem r41971 : OptReplay.Span certDb 41971 41972 :=
  OptReplay.advanceRup certDb 41971 [(2365,491), (40576,483), (24402,403), (21384,498), (1257,484), (1233,404), (28387,508), (28628,444), (1467,512)] (by decide +kernel)
private theorem r41972 : OptReplay.Span certDb 41972 41973 :=
  OptReplay.advanceRup certDb 41972 [(34084,443), (33979,501), (34368,512)] (by decide +kernel)
private theorem r41973 : OptReplay.Span certDb 41973 41974 :=
  OptReplay.advanceRup certDb 41973 [(32324,267), (7450,298), (25297,379), (32465,346), (4369,512)] (by decide +kernel)
private theorem r41974 : OptReplay.Span certDb 41974 41975 :=
  OptReplay.advanceRup certDb 41974 [(18297,257), (30923,345), (29571,329), (22096,313), (39763,512)] (by decide +kernel)
private theorem r41975 : OptReplay.Span certDb 41975 41976 :=
  OptReplay.advanceRup certDb 41975 [(32297,272), (3696,512)] (by decide +kernel)
private theorem r41976 : OptReplay.Span certDb 41976 41977 :=
  OptReplay.advanceRup certDb 41976 [(475,363), (32799,330), (4656,512)] (by decide +kernel)
private theorem r41977 : OptReplay.Span certDb 41977 41978 :=
  OptReplay.advanceRup certDb 41977 [(3994,339), (41976,259), (39262,347), (22774,274), (22544,512)] (by decide +kernel)
private theorem r41978 : OptReplay.Span certDb 41978 41979 :=
  OptReplay.advanceRup certDb 41978 [(573,283), (41977,315), (37917,512)] (by decide +kernel)
private theorem r41979 : OptReplay.Span certDb 41979 41980 :=
  OptReplay.advanceRup certDb 41979 [(3730,313), (41975,345), (657,321), (23732,329), (39763,512)] (by decide +kernel)
private theorem r41980 : OptReplay.Span certDb 41980 41981 :=
  OptReplay.advanceRup certDb 41980 [(480,347), (24093,275), (3994,299), (23137,323), (21387,512)] (by decide +kernel)
private theorem r41981 : OptReplay.Span certDb 41981 41982 :=
  OptReplay.advanceRup certDb 41981 [(478,307), (412,379), (24075,266), (31010,512)] (by decide +kernel)
private theorem r41982 : OptReplay.Span certDb 41982 41983 :=
  OptReplay.advanceRup certDb 41982 [(7510,464), (31752,385), (2971,393), (37352,448), (279,425), (19138,512)] (by decide +kernel)
private theorem r41983 : OptReplay.Span certDb 41983 41984 :=
  OptReplay.advanceRup certDb 41983 [(37379,437), (36433,397), (260,469), (28038,509), (7307,106), (1245,444), (25282,388), (2575,485), (3164,413), (25292,477), (1257,98), (38414,512)] (by decide +kernel)
private theorem r41984 : OptReplay.Span certDb 41984 41985 :=
  OptReplay.advanceRup certDb 41984 [(37379,437), (36433,397), (31435,421), (260,469), (28038,509), (25282,388), (40786,453), (40162,405), (2575,485), (3164,413), (25292,477), (1257,98), (37843,106), (38414,512)] (by decide +kernel)
private theorem r41985 : OptReplay.Span certDb 41985 41986 :=
  OptReplay.advanceRup certDb 41985 [(27415,427), (1242,428), (27421,418), (21868,507), (28038,509), (39024,493), (41983,58), (41984,445), (16475,106), (26675,19), (19492,115), (35170,35), (1233,404), (1263,500), (25770,90), (25771,512)] (by decide +kernel)
private theorem r41986 : OptReplay.Span certDb 41986 41987 :=
  OptReplay.advanceRup certDb 41986 [(663,303), (628,343), (25333,271), (7305,46), (7328,86), (7278,14), (31019,512)] (by decide +kernel)
private theorem r41987 : OptReplay.Span certDb 41987 41988 :=
  OptReplay.advanceRup certDb 41987 [(719,303), (3253,383), (4250,279), (7305,46), (7345,126), (7286,22), (41960,512)] (by decide +kernel)
private theorem r41988 : OptReplay.Span certDb 41988 41989 :=
  OptReplay.advanceRup certDb 41988 [(7278,14), (7468,278), (38791,87), (4967,343), (7328,512)] (by decide +kernel)
private theorem r41989 : OptReplay.Span certDb 41989 41990 :=
  OptReplay.advanceRup certDb 41989 [(40675,278), (3344,383), (23656,512)] (by decide +kernel)
private theorem r41990 : OptReplay.Span certDb 41990 41991 :=
  OptReplay.advanceRup certDb 41990 [(41988,270), (41989,512)] (by decide +kernel)
private theorem r41991 : OptReplay.Span certDb 41991 41992 :=
  OptReplay.advanceRup certDb 41991 [(20441,375), (41990,512)] (by decide +kernel)
private theorem r41992 : OptReplay.Span certDb 41992 41993 :=
  OptReplay.advanceRup certDb 41992 [(719,311), (41989,271), (7312,54), (7278,14), (37707,512)] (by decide +kernel)
private theorem r41993 : OptReplay.Span certDb 41993 41994 :=
  OptReplay.advanceRup certDb 41993 [(34678,3), (40858,512)] (by decide +kernel)
private theorem r41994 : OptReplay.Span certDb 41994 41995 :=
  OptReplay.advanceRup certDb 41994 [(34928,115), (27345,512)] (by decide +kernel)
private theorem r41995 : OptReplay.Span certDb 41995 41996 :=
  OptReplay.advanceRup certDb 41995 [(41855,99), (34402,3), (34476,512)] (by decide +kernel)
private theorem r41996 : OptReplay.Span certDb 41996 41997 :=
  OptReplay.advanceRup certDb 41996 [(27817,115), (41890,99), (1070,59), (1263,500), (1257,484), (1245,444), (1904,512)] (by decide +kernel)
private theorem r41997 : OptReplay.Span certDb 41997 41998 :=
  OptReplay.advanceRup certDb 41997 [(34911,311), (34919,512)] (by decide +kernel)
private theorem r41998 : OptReplay.Span certDb 41998 41999 :=
  OptReplay.advanceRup certDb 41998 [(1124,107), (27415,427), (27317,451), (37733,403), (32778,27), (1178,83), (32697,19), (27854,99), (41472,35), (1257,484), (25842,512)] (by decide +kernel)
private theorem r41999 : OptReplay.Span certDb 41999 42000 :=
  OptReplay.advanceRup certDb 41999 [(38692,335), (592,295), (22897,382), (593,287), (7296,38), (32529,310), (3294,279), (36784,23), (7286,512)] (by decide +kernel)
private theorem r42000 : OptReplay.Span certDb 42000 42001 :=
  OptReplay.advanceRup certDb 42000 [(592,295), (384,383), (7296,38), (7345,126), (37475,512)] (by decide +kernel)
private theorem r42001 : OptReplay.Span certDb 42001 42002 :=
  OptReplay.advanceRup certDb 42001 [(42000,351), (7333,94), (1053,127), (7345,382), (37208,295), (41434,335), (7296,38), (37787,279), (36784,23), (7286,512)] (by decide +kernel)
private theorem r42002 : OptReplay.Span certDb 42002 42003 :=
  OptReplay.advanceRup certDb 42002 [(38807,7), (33554,31), (1151,71), (1152,63), (7272,22), (33551,78), (33552,55), (6716,111), (7312,310), (7339,366), (4222,512)] (by decide +kernel)
private theorem r42003 : OptReplay.Span certDb 42003 42004 :=
  OptReplay.advanceRup certDb 42003 [(23571,99), (23655,19), (21524,405), (1233,512)] (by decide +kernel)
private theorem r42004 : OptReplay.Span certDb 42004 42005 :=
  OptReplay.advanceRup certDb 42004 [(7328,86), (7296,38), (36784,23), (37475,127), (38803,311), (7286,278), (7345,382), (38802,512)] (by decide +kernel)
private theorem r42005 : OptReplay.Span certDb 42005 42006 :=
  OptReplay.advanceRup certDb 42005 [(38039,6), (40848,512)] (by decide +kernel)
private theorem r42006 : OptReplay.Span certDb 42006 42007 :=
  OptReplay.advanceRup certDb 42006 [(583,335), (384,383), (13981,86), (7345,126), (35793,512)] (by decide +kernel)
private theorem r42007 : OptReplay.Span certDb 42007 42008 :=
  OptReplay.advanceRup certDb 42007 [(1233,404), (86,493), (36060,453), (26540,75), (1248,460), (37377,485), (1257,98), (38632,107), (32532,512)] (by decide +kernel)
private theorem r42008 : OptReplay.Span certDb 42008 42009 :=
  OptReplay.advanceRup certDb 42008 [(739,295), (27365,287), (40745,335), (13956,512)] (by decide +kernel)
private theorem r42009 : OptReplay.Span certDb 42009 42010 :=
  OptReplay.advanceRup certDb 42009 [(25330,326), (23140,512)] (by decide +kernel)
private theorem r42010 : OptReplay.Span certDb 42010 42011 :=
  OptReplay.advanceRup certDb 42010 [(34737,15), (6974,95), (13956,512)] (by decide +kernel)
private theorem r42011 : OptReplay.Span certDb 42011 42012 :=
  OptReplay.advanceRup certDb 42011 [(20440,71), (34823,31), (34743,15), (7319,326), (7291,286), (7278,270), (40454,512)] (by decide +kernel)
private theorem r42012 : OptReplay.Span certDb 42012 42013 :=
  OptReplay.advanceRup certDb 42012 [(37699,103), (1249,204), (33401,246), (33313,191), (1246,188), (1007,181), (6062,221), (33174,512)] (by decide +kernel)
private theorem r42013 : OptReplay.Span certDb 42013 42014 :=
  OptReplay.advanceRup certDb 42013 [(37475,127), (36784,23), (34627,7), (37699,103), (7273,30), (38791,15), (1167,79), (24611,95), (1193,63), (6539,119), (6727,55), (6728,47), (42012,206), (33313,191), (39600,220), (36475,204), (1246,188), (33166,512)] (by decide +kernel)
private theorem r42014 : OptReplay.Span certDb 42014 42015 :=
  OptReplay.advanceRup certDb 42014 [(6216,119), (34277,31), (41848,512)] (by decide +kernel)
private theorem r42015 : OptReplay.Span certDb 42015 42016 :=
  OptReplay.advanceRup certDb 42015 [(41523,233), (40416,161), (5734,241), (37416,512)] (by decide +kernel)
private theorem r42016 : OptReplay.Span certDb 42016 42017 :=
  OptReplay.advanceRup certDb 42016 [(1264,244), (7439,240), (838,181), (840,141), (7400,176), (7359,136), (5769,193), (39029,512)] (by decide +kernel)
private theorem r42017 : OptReplay.Span certDb 42017 42018 :=
  OptReplay.advanceRup certDb 42017 [(814,151), (33357,191), (1246,188), (33431,512)] (by decide +kernel)
private theorem r42018 : OptReplay.Span certDb 42018 42019 :=
  OptReplay.advanceRup certDb 42018 [(39539,118), (23992,78), (37002,512)] (by decide +kernel)
private theorem r42019 : OptReplay.Span certDb 42019 42020 :=
  OptReplay.advanceRup certDb 42019 [(40688,95), (34737,111), (7333,350), (7339,366), (24330,512)] (by decide +kernel)
private theorem r42020 : OptReplay.Span certDb 42020 42021 :=
  OptReplay.advanceRup certDb 42020 [(7312,54), (36157,127), (27462,23), (1172,47), (7345,382), (7286,278), (42019,15), (7278,270), (41437,367), (25252,319), (13983,512)] (by decide +kernel)
private theorem r42021 : OptReplay.Span certDb 42021 42022 :=
  OptReplay.advanceRup certDb 42021 [(552,359), (5294,279), (5093,335), (7286,22), (13987,110), (35467,512)] (by decide +kernel)
private theorem r42022 : OptReplay.Span certDb 42022 42023 :=
  OptReplay.advanceRup certDb 42022 [(7287,26), (21514,115), (18505,99), (7297,512)] (by decide +kernel)
private theorem r42023 : OptReplay.Span certDb 42023 42024 :=
  OptReplay.advanceRup certDb 42023 [(1172,55), (1169,79), (6711,95), (17733,103), (42018,31), (30712,512)] (by decide +kernel)
private theorem r42024 : OptReplay.Span certDb 42024 42025 :=
  OptReplay.advanceRup certDb 42024 [(28467,473), (7570,512)] (by decide +kernel)
private theorem r42025 : OptReplay.Span certDb 42025 42026 :=
  OptReplay.advanceRup certDb 42025 [(3344,271), (40051,327), (7278,14), (7319,70), (38699,512)] (by decide +kernel)
private theorem r42026 : OptReplay.Span certDb 42026 42027 :=
  OptReplay.advanceRup certDb 42026 [(33954,98), (6938,512)] (by decide +kernel)
private theorem r42027 : OptReplay.Span certDb 42027 42028 :=
  OptReplay.advanceRup certDb 42027 [(681,263), (40658,383), (28237,512)] (by decide +kernel)
private theorem r42028 : OptReplay.Span certDb 42028 42029 :=
  OptReplay.advanceRup certDb 42028 [(40661,343), (24362,271), (37331,335), (3231,375), (38709,512)] (by decide +kernel)
private theorem r42029 : OptReplay.Span certDb 42029 42030 :=
  OptReplay.advanceRup certDb 42029 [(35779,122), (41887,512)] (by decide +kernel)
private theorem r42030 : OptReplay.Span certDb 42030 42031 :=
  OptReplay.advanceRup certDb 42030 [(37827,307), (29403,363), (653,339), (24540,267), (24480,379), (7491,330), (32180,347), (3998,371), (32120,512)] (by decide +kernel)
private theorem r42031 : OptReplay.Span certDb 42031 42032 :=
  OptReplay.advanceRup certDb 42031 [(1148,95), (32462,70), (1108,512)] (by decide +kernel)
private theorem r42032 : OptReplay.Span certDb 42032 42033 :=
  OptReplay.advanceRup certDb 42032 [(681,263), (23667,319), (505,367), (36025,375), (35986,310), (7468,270), (5093,512)] (by decide +kernel)
private theorem r42033 : OptReplay.Span certDb 42033 42034 :=
  OptReplay.advanceRup certDb 42033 [(38108,95), (27855,38), (6910,512)] (by decide +kernel)
private theorem r42034 : OptReplay.Span certDb 42034 42035 :=
  OptReplay.advanceRup certDb 42034 [(32022,342), (4218,512)] (by decide +kernel)
private theorem r42035 : OptReplay.Span certDb 42035 42036 :=
  OptReplay.advanceRup certDb 42035 [(27802,500), (7268,10), (21381,402), (35842,509), (31331,491), (8888,428), (1260,492), (40668,477), (1254,474), (41948,412), (37618,512)] (by decide +kernel)
private theorem r42036 : OptReplay.Span certDb 42036 42037 :=
  OptReplay.advanceRup certDb 42036 [(29655,306), (5307,512)] (by decide +kernel)
private theorem r42037 : OptReplay.Span certDb 42037 42038 :=
  OptReplay.advanceRup certDb 42037 [(7278,270), (41989,303), (739,263), (13938,512)] (by decide +kernel)
private theorem r42038 : OptReplay.Span certDb 42038 42039 :=
  OptReplay.advanceRup certDb 42038 [(35883,207), (814,247), (1249,204), (1264,244), (33776,512)] (by decide +kernel)
private theorem r42039 : OptReplay.Span certDb 42039 42040 :=
  OptReplay.advanceRup certDb 42039 [(42038,151), (1234,148), (34435,221), (34458,247), (1255,222), (1264,244), (33776,205), (34432,512)] (by decide +kernel)
private theorem r42040 : OptReplay.Span certDb 42040 42041 :=
  OptReplay.advanceRup certDb 42040 [(828,245), (34458,247), (1264,512)] (by decide +kernel)
private theorem r42041 : OptReplay.Span certDb 42041 42042 :=
  OptReplay.advanceRup certDb 42041 [(25396,493), (1260,490), (1263,498), (18404,453), (24647,459), (99,483), (8900,512)] (by decide +kernel)
private theorem r42042 : OptReplay.Span certDb 42042 42043 :=
  OptReplay.advanceRup certDb 42042 [(870,141), (866,229), (7359,392), (7430,480), (40732,433), (7400,180), (958,213), (5645,245), (5421,253), (7424,512)] (by decide +kernel)
private theorem r42043 : OptReplay.Span certDb 42043 42044 :=
  OptReplay.advanceRup certDb 42043 [(1032,133), (5425,253), (5875,197), (7354,212), (7355,156), (33085,512)] (by decide +kernel)
private theorem r42044 : OptReplay.Span certDb 42044 42045 :=
  OptReplay.advanceRup certDb 42044 [(41797,63), (39872,71), (7300,512)] (by decide +kernel)
private theorem r42045 : OptReplay.Span certDb 42045 42046 :=
  OptReplay.advanceRup certDb 42045 [(5660,205), (5663,157), (7366,512)] (by decide +kernel)
private theorem r42046 : OptReplay.Span certDb 42046 42047 :=
  OptReplay.advanceRup certDb 42046 [(36206,7), (23557,47), (19062,127), (19361,102), (39588,31), (1114,111), (7271,14), (34982,71), (41563,79), (6903,55), (17264,512)] (by decide +kernel)
private theorem r42047 : OptReplay.Span certDb 42047 42048 :=
  OptReplay.advanceRup certDb 42047 [(1246,188), (19114,237), (1261,238), (41319,223), (33597,151), (1255,220), (41280,158), (33229,512)] (by decide +kernel)
private theorem r42048 : OptReplay.Span certDb 42048 42049 :=
  OptReplay.advanceRup certDb 42048 [(7300,70), (1246,188), (1170,87), (39554,111), (32371,31), (7330,126), (41960,47), (27855,103), (24109,79), (1258,230), (41830,207), (1249,204), (42047,245), (34610,237), (1264,246), (1261,238), (34017,512)] (by decide +kernel)
private theorem r42049 : OptReplay.Span certDb 42049 42050 :=
  OptReplay.advanceRup certDb 42049 [(39442,174), (35356,173), (38784,239), (1261,236), (8889,252), (782,512)] (by decide +kernel)
private theorem r42050 : OptReplay.Span certDb 42050 42051 :=
  OptReplay.advanceRup certDb 42050 [(5638,221), (33812,204), (5652,157), (5868,181), (30690,238), (8886,150), (33597,512)] (by decide +kernel)
private theorem r42051 : OptReplay.Span certDb 42051 42052 :=
  OptReplay.advanceRup certDb 42051 [(1261,238), (29578,196), (5805,175), (6164,173), (1243,512)] (by decide +kernel)
private theorem r42052 : OptReplay.Span certDb 42052 42053 :=
  OptReplay.advanceRup certDb 42052 [(41280,158), (35409,207), (33513,213), (42051,223), (1255,220), (35680,230), (5674,173), (5673,181), (32880,512)] (by decide +kernel)
private theorem r42053 : OptReplay.Span certDb 42053 42054 :=
  OptReplay.advanceRup certDb 42053 [(36206,7), (23557,47), (7271,14), (19062,127), (19361,102), (6903,55), (41563,79), (34982,71), (7330,86), (1114,111), (39588,31), (42049,247), (1264,244), (42050,237), (1261,238), (33597,151), (41280,158), (42052,205), (33814,156), (1249,206), (934,221), (918,223), (1255,512)] (by decide +kernel)
private theorem r42054 : OptReplay.Span certDb 42054 42055 :=
  OptReplay.advanceRup certDb 42054 [(41797,119), (7330,86), (39588,31), (1249,206), (33769,151), (858,175), (35742,255), (41280,158), (35642,222), (918,512)] (by decide +kernel)
private theorem r42055 : OptReplay.Span certDb 42055 42056 :=
  OptReplay.advanceRup certDb 42055 [(1261,238), (29578,196), (770,255), (5805,175), (5397,253), (16477,512)] (by decide +kernel)
private theorem r42056 : OptReplay.Span certDb 42056 42057 :=
  OptReplay.advanceRup certDb 42056 [(41797,119), (7330,86), (35947,14), (6903,55), (34982,71), (1114,111), (39588,31), (23557,47), (1261,238), (42054,204), (37146,151), (41280,158), (33778,247), (35409,207), (42055,223), (1255,220), (35680,230), (926,213), (5674,173), (5673,181), (32880,512)] (by decide +kernel)
private theorem r42057 : OptReplay.Span certDb 42057 42058 :=
  OptReplay.advanceRup certDb 42057 [(868,197), (5636,221), (5646,165), (7387,512)] (by decide +kernel)
private theorem r42058 : OptReplay.Span certDb 42058 42059 :=
  OptReplay.advanceRup certDb 42058 [(41797,119), (19062,127), (7330,86), (19361,102), (35947,14), (6903,55), (41563,79), (36206,7), (42053,189), (23557,47), (42056,236), (777,253), (42057,205), (1249,206), (42054,239), (34999,172), (29589,221), (5644,213), (1255,222), (30903,151), (36840,512)] (by decide +kernel)
private theorem r42059 : OptReplay.Span certDb 42059 42060 :=
  OptReplay.advanceRup certDb 42059 [(23557,47), (19062,127), (41797,119), (19361,102), (39588,31), (1114,111), (7330,86), (35947,14), (34982,71), (41563,79), (6903,55), (42058,245), (1264,246), (39442,174), (35356,173), (17274,167), (38784,239), (35422,206), (8889,252), (33863,223), (36480,221), (1255,512)] (by decide +kernel)
private theorem r42060 : OptReplay.Span certDb 42060 42061 :=
  OptReplay.advanceRup certDb 42060 [(42059,63), (7300,70), (39872,30), (1224,15), (1089,55), (6510,103), (40102,79), (1079,111), (1246,188), (1261,236), (41508,230), (34610,205), (41485,221), (1249,206), (36744,512)] (by decide +kernel)
private theorem r42061 : OptReplay.Span certDb 42061 42062 :=
  OptReplay.advanceRup certDb 42061 [(37408,143), (858,175), (5799,167), (41292,512)] (by decide +kernel)
private theorem r42062 : OptReplay.Span certDb 42062 42063 :=
  OptReplay.advanceRup certDb 42062 [(30409,199), (36328,247), (42061,207), (1249,204), (33715,231), (39256,151), (1258,228), (41267,166), (41285,214), (898,181), (5979,165), (34020,512)] (by decide +kernel)
private theorem r42063 : OptReplay.Span certDb 42063 42064 :=
  OptReplay.advanceRup certDb 42063 [(41479,230), (41485,512)] (by decide +kernel)
private theorem r42064 : OptReplay.Span certDb 42064 42065 :=
  OptReplay.advanceRup certDb 42064 [(42059,63), (7300,70), (1170,87), (1195,7), (39872,30), (40102,79), (42063,221), (1255,222), (1089,55), (6510,103), (1246,188), (42060,238), (42062,512)] (by decide +kernel)
private theorem r42065 : OptReplay.Span certDb 42065 42066 :=
  OptReplay.advanceRup certDb 42065 [(42061,207), (33715,205), (1249,512)] (by decide +kernel)
private theorem r42066 : OptReplay.Span certDb 42066 42067 :=
  OptReplay.advanceRup certDb 42066 [(39847,265), (575,353), (24055,297), (7360,270), (7431,358), (7391,302), (39422,351), (41916,512)] (by decide +kernel)
private theorem r42067 : OptReplay.Span certDb 42067 42068 :=
  OptReplay.advanceRup certDb 42067 [(528,363), (647,339), (673,267), (7339,366), (7328,342), (7278,270), (4222,512)] (by decide +kernel)
private theorem r42068 : OptReplay.Span certDb 42068 42069 :=
  OptReplay.advanceRup certDb 42068 [(738,257), (34474,313), (41299,262), (7405,318), (34704,512)] (by decide +kernel)
private theorem r42069 : OptReplay.Span certDb 42069 42070 :=
  OptReplay.advanceRup certDb 42069 [(29419,257), (33575,313), (41299,262), (7405,318), (34704,512)] (by decide +kernel)
private theorem r42070 : OptReplay.Span certDb 42070 42071 :=
  OptReplay.advanceRup certDb 42070 [(24431,263), (4524,343), (7267,258), (7328,338), (649,512)] (by decide +kernel)
private theorem r42071 : OptReplay.Span certDb 42071 42072 :=
  OptReplay.advanceRup certDb 42071 [(7431,352), (7336,354), (575,329), (565,331), (7508,512)] (by decide +kernel)
private theorem r42072 : OptReplay.Span certDb 42072 42073 :=
  OptReplay.advanceRup certDb 42072 [(36624,368), (4157,512)] (by decide +kernel)
private theorem r42073 : OptReplay.Span certDb 42073 42074 :=
  OptReplay.advanceRup certDb 42073 [(645,339), (527,363), (7328,342), (7339,366), (4182,512)] (by decide +kernel)
private theorem r42074 : OptReplay.Span certDb 42074 42075 :=
  OptReplay.advanceRup certDb 42074 [(24431,327), (14068,366), (4182,512)] (by decide +kernel)
private theorem r42075 : OptReplay.Span certDb 42075 42076 :=
  OptReplay.advanceRup certDb 42075 [(631,327), (24342,303), (7409,320), (7391,296), (4721,313), (4723,305), (40797,265), (7405,318), (41271,310), (7360,270), (34704,512)] (by decide +kernel)
private theorem r42076 : OptReplay.Span certDb 42076 42077 :=
  OptReplay.advanceRup certDb 42076 [(1239,418), (102,499), (38776,115), (23249,67), (40685,27), (7298,90), (37905,83), (37210,11), (7041,3), (26580,443), (6798,107), (1251,466), (7268,42), (38732,475), (2604,403), (32392,512)] (by decide +kernel)
private theorem r42077 : OptReplay.Span certDb 42077 42078 :=
  OptReplay.advanceRup certDb 42077 [(2604,467), (2350,491), (1251,82), (1260,106), (34678,3), (39265,512)] (by decide +kernel)
private theorem r42078 : OptReplay.Span certDb 42078 42079 :=
  OptReplay.advanceRup certDb 42078 [(34600,385), (25782,512)] (by decide +kernel)
private theorem r42079 : OptReplay.Span certDb 42079 42080 :=
  OptReplay.advanceRup certDb 42079 [(102,499), (42077,403), (21381,466), (1233,18), (2590,475), (38776,115), (1254,90), (29184,107), (37210,11), (7041,3), (1260,490), (7268,42), (2342,443), (1245,444), (32392,512)] (by decide +kernel)
private theorem r42080 : OptReplay.Span certDb 42080 42081 :=
  OptReplay.advanceRup certDb 42080 [(41450,445), (1239,420), (24901,512)] (by decide +kernel)
private theorem r42081 : OptReplay.Span certDb 42081 42082 :=
  OptReplay.advanceRup certDb 42081 [(42080,418), (42077,403), (21381,466), (2590,475), (42079,476), (1233,18), (24221,421), (20110,411), (20,509), (42076,445), (36076,107), (7541,394), (1260,490), (2351,512)] (by decide +kernel)
private theorem r42082 : OptReplay.Span certDb 42082 42083 :=
  OptReplay.advanceRup certDb 42082 [(42080,418), (102,499), (42077,403), (21381,466), (27415,427), (2590,475), (42081,404), (22634,115), (36060,453), (7568,460), (1949,429), (1242,42), (32373,508), (28625,27), (1120,107), (1411,445), (24562,67), (22980,512)] (by decide +kernel)
private theorem r42083 : OptReplay.Span certDb 42083 42084 :=
  OptReplay.advanceRup certDb 42083 [(102,499), (40172,421), (40784,509), (1245,442), (20086,411), (38360,427), (234,475), (2342,491), (40686,459), (2617,403), (32713,428), (1233,18), (35385,437), (24503,477), (40685,27), (21392,50), (25976,512)] (by decide +kernel)
private theorem r42084 : OptReplay.Span certDb 42084 42085 :=
  OptReplay.advanceRup certDb 42084 [(40172,421), (27720,91), (26569,107), (1239,418), (40784,509), (23650,460), (25282,388), (25396,429), (23834,477), (31300,115), (1254,474), (25768,19), (7279,10), (31568,512)] (by decide +kernel)
private theorem r42085 : OptReplay.Span certDb 42085 42086 :=
  OptReplay.advanceRup certDb 42085 [(42084,445), (23079,461), (40172,421), (27720,91), (7562,436), (31300,115), (1884,413), (32654,476), (25768,19), (31660,123), (1233,402), (7329,82), (38381,512)] (by decide +kernel)
private theorem r42086 : OptReplay.Span certDb 42086 42087 :=
  OptReplay.advanceRup certDb 42086 [(27462,87), (1089,119), (7330,94), (31236,111), (41509,102), (31332,512)] (by decide +kernel)
private theorem r42087 : OptReplay.Span certDb 42087 42088 :=
  OptReplay.advanceRup certDb 42087 [(1249,204), (33786,245), (1261,236), (34610,512)] (by decide +kernel)
private theorem r42088 : OptReplay.Span certDb 42088 42089 :=
  OptReplay.advanceRup certDb 42088 [(25125,267), (4853,347), (22087,282), (14127,370), (5012,331), (41941,512)] (by decide +kernel)
private theorem r42089 : OptReplay.Span certDb 42089 42090 :=
  OptReplay.advanceRup certDb 42089 [(35988,310), (3330,319), (3322,335), (7405,312), (7416,328), (23665,368), (4122,345), (4159,265), (38844,512)] (by decide +kernel)
private theorem r42090 : OptReplay.Span certDb 42090 42091 :=
  OptReplay.advanceRup certDb 42090 [(1178,75), (7279,10), (40774,27), (1248,460), (25432,501), (1263,498), (26327,420), (27828,475), (31439,492), (25424,477), (1254,512)] (by decide +kernel)
private theorem r42091 : OptReplay.Span certDb 42091 42092 :=
  OptReplay.advanceRup certDb 42091 [(7279,10), (22115,3), (40774,27), (1072,123), (7270,98), (1178,75), (38742,445), (42090,458), (27802,500), (31772,475), (24647,499), (1254,476), (24221,421), (20,509), (25409,403), (28427,429), (1233,404), (32607,512)] (by decide +kernel)
private theorem r42092 : OptReplay.Span certDb 42092 42093 :=
  OptReplay.advanceRup certDb 42092 [(7298,58), (22115,3), (7179,75), (1206,43), (34488,99), (7320,512)] (by decide +kernel)
private theorem r42093 : OptReplay.Span certDb 42093 42094 :=
  OptReplay.advanceRup certDb 42093 [(39588,63), (33377,512)] (by decide +kernel)
private theorem r42094 : OptReplay.Span certDb 42094 42095 :=
  OptReplay.advanceRup certDb 42094 [(712,315), (3502,379), (27423,347), (7492,298), (33527,512)] (by decide +kernel)
private theorem r42095 : OptReplay.Span certDb 42095 42096 :=
  OptReplay.advanceRup certDb 42095 [(1075,59), (35791,91), (6430,75), (39007,512)] (by decide +kernel)
private theorem r42096 : OptReplay.Span certDb 42096 42097 :=
  OptReplay.advanceRup certDb 42096 [(7512,346), (7451,322), (36320,291), (23566,267), (607,331), (24180,298), (7463,362), (25250,512)] (by decide +kernel)
private theorem r42097 : OptReplay.Span certDb 42097 42098 :=
  OptReplay.advanceRup certDb 42097 [(38067,51), (23571,43), (6935,19), (18102,512)] (by decide +kernel)
private theorem r42098 : OptReplay.Span certDb 42098 42099 :=
  OptReplay.advanceRup certDb 42098 [(7298,34), (6440,123), (42097,99), (7320,106), (13971,50), (38415,512)] (by decide +kernel)
private theorem r42099 : OptReplay.Span certDb 42099 42100 :=
  OptReplay.advanceRup certDb 42099 [(1040,145), (947,217), (7369,400), (7426,472), (1707,512)] (by decide +kernel)
private theorem r42100 : OptReplay.Span certDb 42100 42101 :=
  OptReplay.advanceRup certDb 42100 [(7330,86), (7300,38), (36206,7), (36784,23), (39655,30), (37949,103), (38596,110), (1249,204), (33393,221), (34236,149), (899,229), (980,181), (1255,222), (1234,150), (34465,247), (8895,166), (1264,244), (922,191), (6035,215), (1246,188), (41316,512)] (by decide +kernel)
private theorem r42101 : OptReplay.Span certDb 42101 42102 :=
  OptReplay.advanceRup certDb 42101 [(7330,86), (7300,38), (36206,7), (36784,23), (39655,30), (37949,103), (38596,110), (33351,14), (42100,206), (33320,220), (38634,246), (934,189), (36482,512)] (by decide +kernel)
private theorem r42102 : OptReplay.Span certDb 42102 42103 :=
  OptReplay.advanceRup certDb 42102 [(7330,86), (7300,38), (36206,7), (36784,23), (39655,30), (37949,103), (38596,110), (42101,46), (38968,15), (33127,213), (39668,207), (1249,204), (35534,150), (899,229), (929,221), (982,141), (980,181), (40017,159), (8882,512)] (by decide +kernel)
private theorem r42103 : OptReplay.Span certDb 42103 42104 :=
  OptReplay.advanceRup certDb 42103 [(7330,86), (7300,38), (36206,7), (36784,23), (39655,30), (37949,103), (38596,110), (42102,54), (23493,47), (34861,15), (38623,207), (33367,247), (1249,204), (1264,244), (929,221), (982,141), (35113,253), (33432,149), (39826,172), (33348,512)] (by decide +kernel)
private theorem r42104 : OptReplay.Span certDb 42104 42105 :=
  OptReplay.advanceRup certDb 42104 [(1255,222), (7330,86), (42103,78), (1169,47), (7300,38), (7070,15), (36206,7), (36784,23), (39655,30), (37949,103), (899,229), (982,141), (35113,253), (1258,230), (39826,172), (8882,158), (5583,247), (6176,149), (33348,512)] (by decide +kernel)
private theorem r42105 : OptReplay.Span certDb 42105 42106 :=
  OptReplay.advanceRup certDb 42105 [(1255,222), (8882,158), (923,191), (1246,188), (792,253), (1006,181), (1009,149), (39826,172), (1234,150), (5988,229), (40017,512)] (by decide +kernel)
private theorem r42106 : OptReplay.Span certDb 42106 42107 :=
  OptReplay.advanceRup certDb 42106 [(875,237), (1037,149), (7413,196), (36928,213), (36839,245), (7424,512)] (by decide +kernel)
private theorem r42107 : OptReplay.Span certDb 42107 42108 :=
  OptReplay.advanceRup certDb 42107 [(1037,149), (42106,228), (5988,189), (36927,512)] (by decide +kernel)
private theorem r42108 : OptReplay.Span certDb 42108 42109 :=
  OptReplay.advanceRup certDb 42108 [(1255,222), (42107,173), (21632,167), (39829,247), (41267,230), (1264,244), (34507,237), (7397,188), (1006,181), (5690,213), (7396,512)] (by decide +kernel)
private theorem r42109 : OptReplay.Span certDb 42109 42110 :=
  OptReplay.advanceRup certDb 42109 [(7330,86), (42103,78), (1169,47), (7300,38), (36784,23), (39655,30), (33606,55), (7070,15), (36206,7), (37949,103), (42104,205), (42105,140), (1037,149), (1234,150), (42108,252), (792,189), (784,229), (1246,190), (1258,230), (33360,247), (5956,167), (1264,244), (8895,180), (5408,512)] (by decide +kernel)
private theorem r42110 : OptReplay.Span certDb 42110 42111 :=
  OptReplay.advanceRup certDb 42110 [(38483,10), (21564,74), (34678,512)] (by decide +kernel)
private theorem r42111 : OptReplay.Span certDb 42111 42112 :=
  OptReplay.advanceRup certDb 42111 [(1077,123), (42110,512)] (by decide +kernel)
private theorem r42112 : OptReplay.Span certDb 42112 42113 :=
  OptReplay.advanceRup certDb 42112 [(3334,279), (3330,311), (20197,327), (13944,512)] (by decide +kernel)
private theorem r42113 : OptReplay.Span certDb 42113 42114 :=
  OptReplay.advanceRup certDb 42113 [(24962,55), (20453,31), (34982,103), (23560,127), (7273,512)] (by decide +kernel)
private theorem r42114 : OptReplay.Span certDb 42114 42115 :=
  OptReplay.advanceRup certDb 42114 [(413,371), (3560,275), (7342,118), (7286,22), (41797,512)] (by decide +kernel)
private theorem r42115 : OptReplay.Span certDb 42115 42116 :=
  OptReplay.advanceRup certDb 42115 [(23542,27), (38400,114), (36966,512)] (by decide +kernel)
private theorem r42116 : OptReplay.Span certDb 42116 42117 :=
  OptReplay.advanceRup certDb 42116 [(606,339), (610,315), (607,331), (7267,258), (4871,299), (569,355), (3561,379), (7491,306), (7492,362), (13940,282), (31771,512)] (by decide +kernel)
private theorem r42117 : OptReplay.Span certDb 42117 42118 :=
  OptReplay.advanceRup certDb 42117 [(606,339), (607,331), (13981,298), (7312,306), (34910,291), (4871,259), (4883,267), (32199,283), (24878,355), (30253,379), (7452,512)] (by decide +kernel)
private theorem r42118 : OptReplay.Span certDb 42118 42119 :=
  OptReplay.advanceRup certDb 42118 [(1242,426), (37532,459), (18155,403), (2365,491), (22465,512)] (by decide +kernel)
private theorem r42119 : OptReplay.Span certDb 42119 42120 :=
  OptReplay.advanceRup certDb 42119 [(42118,428), (25396,445), (41948,476), (38332,404), (24503,501), (38609,512)] (by decide +kernel)
private theorem r42120 : OptReplay.Span certDb 42120 42121 :=
  OptReplay.advanceRup certDb 42120 [(42119,508), (24358,445), (40361,501), (24,429), (40784,420), (1441,437), (1242,426), (34571,469), (7548,404), (27774,512)] (by decide +kernel)
private theorem r42121 : OptReplay.Span certDb 42121 42122 :=
  OptReplay.advanceRup certDb 42121 [(26022,75), (1100,51), (38485,91), (1063,123), (38657,27), (36817,107), (27424,43), (36966,58), (7280,10), (1236,410), (31686,67), (38611,492), (37350,474), (37703,451), (42120,512)] (by decide +kernel)
private theorem r42122 : OptReplay.Span certDb 42122 42123 :=
  OptReplay.advanceRup certDb 42122 [(26022,75), (7324,78), (41926,3), (1100,51), (1063,123), (1101,19), (1167,71), (35813,23), (38550,102), (38423,14), (38800,34), (6648,67), (36311,106), (6600,43), (7319,326), (7305,302), (40051,512)] (by decide +kernel)
private theorem r42123 : OptReplay.Span certDb 42123 42124 :=
  OptReplay.advanceRup certDb 42123 [(26022,75), (7324,78), (35813,23), (38550,102), (38423,14), (6878,39), (37514,7), (20453,31), (1168,55), (37002,119), (1145,95), (24855,375), (22492,59), (41926,3), (1100,51), (1063,123), (1101,19), (42122,322), (38800,34), (6648,67), (36311,106), (6600,43), (7305,302), (391,263), (34972,319), (40051,327), (3337,311), (7267,258), (38982,306), (13973,346), (13971,358), (4868,283), (610,315), (38812,512)] (by decide +kernel)
private theorem r42124 : OptReplay.Span certDb 42124 42125 :=
  OptReplay.advanceRup certDb 42124 [(38485,91), (3337,303), (698,319), (3255,367), (7305,42), (13983,106), (37899,512)] (by decide +kernel)
private theorem r42125 : OptReplay.Span certDb 42125 42126 :=
  OptReplay.advanceRup certDb 42125 [(26022,75), (7324,78), (23663,287), (24855,375), (37787,343), (41926,3), (1063,123), (7270,26), (37706,11), (22492,59), (1100,51), (38485,91), (1101,19), (1168,55), (37514,7), (1167,71), (35813,23), (38550,102), (20453,31), (38423,14), (6316,127), (42124,311), (7312,306), (7496,302), (32529,327), (23292,350), (24330,367), (391,263), (34972,319), (13983,106), (7267,258), (6585,67), (37899,43), (7319,322), (40791,291), (38774,371), (42123,512)] (by decide +kernel)
private theorem r42126 : OptReplay.Span certDb 42126 42127 :=
  OptReplay.advanceRup certDb 42126 [(1201,39), (24102,23), (6526,119), (6714,111), (7281,512)] (by decide +kernel)
private theorem r42127 : OptReplay.Span certDb 42127 42128 :=
  OptReplay.advanceRup certDb 42127 [(709,283), (533,275), (24206,323), (24267,512)] (by decide +kernel)
private theorem r42128 : OptReplay.Span certDb 42128 42129 :=
  OptReplay.advanceRup certDb 42128 [(21948,491), (40576,483), (31299,444), (34877,467), (1257,484), (21381,402), (2253,477), (32760,475), (1254,512)] (by decide +kernel)
private theorem r42129 : OptReplay.Span certDb 42129 42130 :=
  OptReplay.advanceRup certDb 42129 [(1240,166), (19342,191), (1246,188), (787,253), (5963,205), (5658,245), (5967,181), (1249,206), (7365,148), (37030,247), (32964,212), (6053,512)] (by decide +kernel)
private theorem r42130 : OptReplay.Span certDb 42130 42131 :=
  OptReplay.advanceRup certDb 42130 [(42129,164), (933,189), (5961,213), (5432,253), (1246,190), (1252,214), (40024,158), (34164,512)] (by decide +kernel)
private theorem r42131 : OptReplay.Span certDb 42131 42132 :=
  OptReplay.advanceRup certDb 42131 [(5964,205), (5961,213), (40005,190), (1249,206), (1252,214), (40024,158), (6102,512)] (by decide +kernel)
private theorem r42132 : OptReplay.Span certDb 42132 42133 :=
  OptReplay.advanceRup certDb 42132 [(1252,214), (40024,158), (35438,175), (40356,151), (35738,207), (35736,512)] (by decide +kernel)
private theorem r42133 : OptReplay.Span certDb 42133 42134 :=
  OptReplay.advanceRup certDb 42133 [(42130,239), (42131,165), (1240,166), (42132,212), (41429,149), (832,245), (7365,512)] (by decide +kernel)
private theorem r42134 : OptReplay.Span certDb 42134 42135 :=
  OptReplay.advanceRup certDb 42134 [(30858,149), (5830,189), (5832,157), (36449,253), (866,205), (5829,213), (5831,165), (1234,150), (40768,512)] (by decide +kernel)
private theorem r42135 : OptReplay.Span certDb 42135 42136 :=
  OptReplay.advanceRup certDb 42135 [(42133,140), (930,205), (935,165), (834,245), (936,157), (1249,206), (1240,166), (1237,158), (6160,191), (5625,247), (6161,175), (918,223), (1246,188), (19345,181), (1243,172), (931,197), (6052,213), (8641,149), (39812,512)] (by decide +kernel)
private theorem r42136 : OptReplay.Span certDb 42136 42137 :=
  OptReplay.advanceRup certDb 42136 [(42134,237), (42135,512)] (by decide +kernel)
private theorem r42137 : OptReplay.Span certDb 42137 42138 :=
  OptReplay.advanceRup certDb 42137 [(930,205), (936,157), (1249,206), (1237,158), (890,512)] (by decide +kernel)
private theorem r42138 : OptReplay.Span certDb 42138 42139 :=
  OptReplay.advanceRup certDb 42138 [(1249,206), (32833,149), (33199,245), (7365,512)] (by decide +kernel)
private theorem r42139 : OptReplay.Span certDb 42139 42140 :=
  OptReplay.advanceRup certDb 42139 [(929,157), (926,213), (1237,158), (1252,214), (35103,252), (5944,175), (5448,173), (1243,512)] (by decide +kernel)
private theorem r42140 : OptReplay.Span certDb 42140 42141 :=
  OptReplay.advanceRup certDb 42140 [(7309,110), (42136,229), (1258,230), (42137,141), (42139,205), (1249,206), (42138,236), (890,159), (32938,149), (33742,239), (36449,253), (1237,156), (1234,150), (33199,245), (36347,172), (5858,512)] (by decide +kernel)
private theorem r42141 : OptReplay.Span certDb 42141 42142 :=
  OptReplay.advanceRup certDb 42141 [(1088,39), (1081,103), (1086,87), (23457,79), (1089,23), (31333,15), (7273,6), (40023,212), (7282,94), (37852,47), (39406,190), (6523,71), (5948,167), (40418,175), (5931,223), (39407,189), (1243,172), (39409,512)] (by decide +kernel)
private theorem r42142 : OptReplay.Span certDb 42142 42143 :=
  OptReplay.advanceRup certDb 42142 [(708,291), (707,299), (610,323), (4018,371), (4876,267), (7450,258), (29402,355), (36522,331), (7504,512)] (by decide +kernel)
private theorem r42143 : OptReplay.Span certDb 42143 42144 :=
  OptReplay.advanceRup certDb 42143 [(26703,378), (3549,512)] (by decide +kernel)
private theorem r42144 : OptReplay.Span certDb 42144 42145 :=
  OptReplay.advanceRup certDb 42144 [(32562,30), (20410,512)] (by decide +kernel)
private theorem r42145 : OptReplay.Span certDb 42145 42146 :=
  OptReplay.advanceRup certDb 42145 [(7300,70), (36206,118), (6488,111), (34720,103), (22137,15), (37511,79), (1171,87), (19080,127), (33742,239), (1261,236), (40290,191), (1246,188), (934,221), (36744,512)] (by decide +kernel)
private theorem r42146 : OptReplay.Span certDb 42146 42147 :=
  OptReplay.advanceRup certDb 42146 [(7300,70), (36206,118), (6488,111), (34720,103), (1195,23), (22137,15), (37511,79), (1171,87), (42145,207), (1249,204), (39258,223), (929,221), (1255,512)] (by decide +kernel)
private theorem r42147 : OptReplay.Span certDb 42147 42148 :=
  OptReplay.advanceRup certDb 42147 [(7300,70), (36206,118), (6488,111), (34720,103), (1195,23), (22137,15), (37511,79), (1171,87), (19080,127), (39258,223), (1255,220), (926,213), (33482,245), (32970,247), (35127,181), (8904,252), (34390,189), (39297,237), (5429,229), (7374,148), (1261,238), (34200,512)] (by decide +kernel)
private theorem r42148 : OptReplay.Span certDb 42148 42149 :=
  OptReplay.advanceRup certDb 42148 [(7300,70), (36206,118), (6488,111), (34720,103), (22137,15), (37511,79), (1171,87), (19080,127), (42146,157), (42147,205), (1249,206), (890,159), (33742,239), (1261,236), (40290,191), (1246,188), (41280,150), (36744,220), (787,253), (5589,247), (30860,213), (32964,512)] (by decide +kernel)
private theorem r42149 : OptReplay.Span certDb 42149 42150 :=
  OptReplay.advanceRup certDb 42149 [(42148,231), (7300,70), (36206,118), (6488,111), (34720,103), (1195,23), (37511,79), (1171,87), (1258,228), (19113,237), (1261,238), (40697,247), (41267,166), (19080,127), (1249,206), (34014,252), (36750,223), (858,175), (37365,215), (1255,220), (19345,181), (8894,512)] (by decide +kernel)
private theorem r42150 : OptReplay.Span certDb 42150 42151 :=
  OptReplay.advanceRup certDb 42150 [(7300,70), (34720,103), (42148,231), (1258,228), (42149,204), (899,157), (42147,512)] (by decide +kernel)
private theorem r42151 : OptReplay.Span certDb 42151 42152 :=
  OptReplay.advanceRup certDb 42151 [(1166,27), (37834,106), (24489,512)] (by decide +kernel)
private theorem r42152 : OptReplay.Span certDb 42152 42153 :=
  OptReplay.advanceRup certDb 42152 [(1158,75), (20048,98), (6390,512)] (by decide +kernel)
private theorem r42153 : OptReplay.Span certDb 42153 42154 :=
  OptReplay.advanceRup certDb 42153 [(38400,114), (37129,512)] (by decide +kernel)
private theorem r42154 : OptReplay.Span certDb 42154 42155 :=
  OptReplay.advanceRup certDb 42154 [(7278,270), (34252,375), (22428,335), (32341,512)] (by decide +kernel)
private theorem r42155 : OptReplay.Span certDb 42155 42156 :=
  OptReplay.advanceRup certDb 42155 [(40697,247), (33742,207), (42065,223), (1249,204), (1255,220), (33281,189), (37404,166), (1246,190), (5785,512)] (by decide +kernel)
private theorem r42156 : OptReplay.Span certDb 42156 42157 :=
  OptReplay.advanceRup certDb 42156 [(1255,220), (34048,166), (30858,149), (36449,253), (817,247), (1234,150), (8904,212), (30860,512)] (by decide +kernel)
private theorem r42157 : OptReplay.Span certDb 42157 42158 :=
  OptReplay.advanceRup certDb 42157 [(34035,253), (5932,207), (922,191), (37374,212), (1249,204), (1246,188), (5861,512)] (by decide +kernel)
private theorem r42158 : OptReplay.Span certDb 42158 42159 :=
  OptReplay.advanceRup certDb 42158 [(25141,95), (1090,39), (29161,103), (1080,111), (31333,55), (42155,239), (1261,236), (42156,222), (19113,229), (7308,46), (42157,167), (39798,180), (1240,164), (1005,189), (19327,191), (1246,512)] (by decide +kernel)
private theorem r42159 : OptReplay.Span certDb 42159 42160 :=
  OptReplay.advanceRup certDb 42159 [(31333,55), (1090,39), (25141,95), (1080,111), (29161,103), (32408,70), (7273,30), (6553,79), (7198,63), (1224,23), (37373,230), (42155,239), (1261,236), (42156,222), (42158,246), (17227,175), (817,167), (820,143), (41292,512)] (by decide +kernel)
private theorem r42160 : OptReplay.Span certDb 42160 42161 :=
  OptReplay.advanceRup certDb 42160 [(41292,142), (41269,206), (919,512)] (by decide +kernel)
private theorem r42161 : OptReplay.Span certDb 42161 42162 :=
  OptReplay.advanceRup certDb 42161 [(1166,27), (23246,99), (7270,512)] (by decide +kernel)
private theorem r42162 : OptReplay.Span certDb 42162 42163 :=
  OptReplay.advanceRup certDb 42162 [(1158,75), (1157,83), (1161,59), (20467,107), (27817,115), (6390,99), (42152,10), (40774,27), (28630,444), (1165,35), (7045,43), (21531,421), (1239,418), (33933,427), (21534,482), (1242,428), (18275,512)] (by decide +kernel)
private theorem r42163 : OptReplay.Span certDb 42163 42164 :=
  OptReplay.advanceRup certDb 42163 [(7296,290), (7312,306), (38427,283), (29321,355), (723,299), (7452,378), (13942,270), (38040,363), (40746,334), (7339,366), (507,512)] (by decide +kernel)
private theorem r42164 : OptReplay.Span certDb 42164 42165 :=
  OptReplay.advanceRup certDb 42164 [(7296,290), (7271,14), (38277,95), (38791,71), (7300,62), (6480,111), (42163,310), (698,279), (3330,383), (34704,271), (4550,359), (7286,274), (7345,378), (13942,298), (38288,363), (3597,323), (7339,366), (34658,334), (4225,512)] (by decide +kernel)
private theorem r42165 : OptReplay.Span certDb 42165 42166 :=
  OptReplay.advanceRup certDb 42165 [(812,153), (803,225), (7430,480), (14006,504), (60,512)] (by decide +kernel)
private theorem r42166 : OptReplay.Span certDb 42166 42167 :=
  OptReplay.advanceRup certDb 42166 [(1249,204), (5697,157), (5695,173), (5684,213), (837,181), (1237,158), (41098,214), (6033,512)] (by decide +kernel)
private theorem r42167 : OptReplay.Span certDb 42167 42168 :=
  OptReplay.advanceRup certDb 42167 [(40377,140), (1025,512)] (by decide +kernel)
private theorem r42168 : OptReplay.Span certDb 42168 42169 :=
  OptReplay.advanceRup certDb 42168 [(1249,204), (42166,175), (42167,173), (1243,512)] (by decide +kernel)
private theorem r42169 : OptReplay.Span certDb 42169 42170 :=
  OptReplay.advanceRup certDb 42169 [(38794,127), (35467,111), (25385,95), (42059,63), (7309,512)] (by decide +kernel)
private theorem r42170 : OptReplay.Span certDb 42170 42171 :=
  OptReplay.advanceRup certDb 42170 [(42023,111), (39539,118), (25151,70), (36749,220), (6538,63), (933,189), (1246,512)] (by decide +kernel)
private theorem r42171 : OptReplay.Span certDb 42171 42172 :=
  OptReplay.advanceRup certDb 42171 [(34919,351), (631,327), (4221,319), (7487,512)] (by decide +kernel)
private theorem r42172 : OptReplay.Span certDb 42172 42173 :=
  OptReplay.advanceRup certDb 42172 [(25777,374), (3758,512)] (by decide +kernel)
private theorem r42173 : OptReplay.Span certDb 42173 42174 :=
  OptReplay.advanceRup certDb 42173 [(23632,327), (32509,318), (42172,512)] (by decide +kernel)
private theorem r42174 : OptReplay.Span certDb 42174 42175 :=
  OptReplay.advanceRup certDb 42174 [(42144,55), (42150,512)] (by decide +kernel)
private theorem r42175 : OptReplay.Span certDb 42175 42176 :=
  OptReplay.advanceRup certDb 42175 [(42174,94), (6718,111), (26036,512)] (by decide +kernel)
private theorem r42176 : OptReplay.Span certDb 42176 42177 :=
  OptReplay.advanceRup certDb 42176 [(915,215), (918,159), (5932,231), (41500,151), (41285,512)] (by decide +kernel)
private theorem r42177 : OptReplay.Span certDb 42177 42178 :=
  OptReplay.advanceRup certDb 42177 [(5869,237), (5979,229), (1261,238), (1258,230), (42065,512)] (by decide +kernel)
private theorem r42178 : OptReplay.Span certDb 42178 42179 :=
  OptReplay.advanceRup certDb 42178 [(1246,188), (1240,164), (1005,181), (1008,173), (42177,205), (1249,206), (19338,239), (7396,212), (33863,247), (1261,236), (17622,512)] (by decide +kernel)
private theorem r42179 : OptReplay.Span certDb 42179 42180 :=
  OptReplay.advanceRup certDb 42179 [(819,247), (30843,221), (782,253), (5861,213), (34610,244), (1252,214), (37374,238), (32983,512)] (by decide +kernel)
private theorem r42180 : OptReplay.Span certDb 42180 42181 :=
  OptReplay.advanceRup certDb 42180 [(1246,188), (7321,70), (30409,199), (42178,166), (42176,207), (1249,204), (42179,237), (1261,238), (42065,231), (5340,255), (36747,159), (41279,512)] (by decide +kernel)
private theorem r42181 : OptReplay.Span certDb 42181 42182 :=
  OptReplay.advanceRup certDb 42181 [(1258,228), (898,181), (5979,165), (5436,253), (5980,149), (1234,150), (814,247), (41272,244), (8904,212), (5660,512)] (by decide +kernel)
private theorem r42182 : OptReplay.Span certDb 42182 42183 :=
  OptReplay.advanceRup certDb 42182 [(21380,426), (27415,467), (34915,296), (38747,280), (40690,512)] (by decide +kernel)
private theorem r42183 : OptReplay.Span certDb 42183 42184 :=
  OptReplay.advanceRup certDb 42183 [(27415,467), (21381,402), (32760,459), (34808,477), (1248,460), (34818,512)] (by decide +kernel)
private theorem r42184 : OptReplay.Span certDb 42184 42185 :=
  OptReplay.advanceRup certDb 42184 [(25272,459), (27717,500), (34530,512)] (by decide +kernel)
private theorem r42185 : OptReplay.Span certDb 42185 42186 :=
  OptReplay.advanceRup certDb 42185 [(19060,505), (7460,264), (7524,376), (35131,361), (36606,512)] (by decide +kernel)
private theorem r42186 : OptReplay.Span certDb 42186 42187 :=
  OptReplay.advanceRup certDb 42186 [(37827,259), (31147,512)] (by decide +kernel)
private theorem r42187 : OptReplay.Span certDb 42187 42188 :=
  OptReplay.advanceRup certDb 42187 [(7296,294), (5094,311), (4229,367), (5102,287), (7312,54), (7339,110), (7291,30), (39402,6), (34916,94), (6718,512)] (by decide +kernel)
private theorem r42188 : OptReplay.Span certDb 42188 42189 :=
  OptReplay.advanceRup certDb 42188 [(1151,95), (1088,119), (38058,512)] (by decide +kernel)
private theorem r42189 : OptReplay.Span certDb 42189 42190 :=
  OptReplay.advanceRup certDb 42189 [(1151,95), (1108,111), (1167,87), (6551,119), (42014,127), (7330,512)] (by decide +kernel)
private theorem r42190 : OptReplay.Span certDb 42190 42191 :=
  OptReplay.advanceRup certDb 42190 [(41898,98), (6774,512)] (by decide +kernel)
private theorem r42191 : OptReplay.Span certDb 42191 42192 :=
  OptReplay.advanceRup certDb 42191 [(19510,90), (42115,10), (6771,512)] (by decide +kernel)
private theorem r42192 : OptReplay.Span certDb 42192 42193 :=
  OptReplay.advanceRup certDb 42192 [(35810,78), (34843,7), (22561,15), (22562,95), (37460,512)] (by decide +kernel)
private theorem r42193 : OptReplay.Span certDb 42193 42194 :=
  OptReplay.advanceRup certDb 42193 [(24431,359), (41704,271), (7345,378), (7278,266), (674,283), (3594,259), (32338,291), (32584,371), (13971,310), (7342,374), (33942,512)] (by decide +kernel)
private theorem r42194 : OptReplay.Span certDb 42194 42195 :=
  OptReplay.advanceRup certDb 42194 [(3481,323), (416,363), (13987,512)] (by decide +kernel)
private theorem r42195 : OptReplay.Span certDb 42195 42196 :=
  OptReplay.advanceRup certDb 42195 [(7315,314), (13987,322), (16609,298), (5136,512)] (by decide +kernel)
private theorem r42196 : OptReplay.Span certDb 42196 42197 :=
  OptReplay.advanceRup certDb 42196 [(24431,359), (42193,382), (391,303), (35988,310), (38708,270), (40423,375), (3322,335), (3330,319), (3261,367), (7342,370), (7315,314), (42194,379), (42195,362), (4372,347), (25700,283), (24265,307), (13959,512)] (by decide +kernel)
private theorem r42197 : OptReplay.Span certDb 42197 42198 :=
  OptReplay.advanceRup certDb 42197 [(532,299), (3969,339), (3978,307), (7491,512)] (by decide +kernel)
private theorem r42198 : OptReplay.Span certDb 42198 42199 :=
  OptReplay.advanceRup certDb 42198 [(681,295), (24431,359), (35988,310), (40423,375), (3322,335), (3330,319), (7342,370), (7315,314), (42197,363), (13987,322), (39180,291), (4051,307), (4000,355), (16600,38), (7336,102), (41374,512)] (by decide +kernel)
private theorem r42199 : OptReplay.Span certDb 42199 42200 :=
  OptReplay.advanceRup certDb 42199 [(477,363), (631,343), (682,279), (4052,323), (39867,307), (39873,351), (7312,310), (7515,374), (33942,512)] (by decide +kernel)
private theorem r42200 : OptReplay.Span certDb 42200 42201 :=
  OptReplay.advanceRup certDb 42200 [(477,363), (42199,315), (13979,302), (7315,318), (510,367), (36255,512)] (by decide +kernel)
private theorem r42201 : OptReplay.Span certDb 42201 42202 :=
  OptReplay.advanceRup certDb 42201 [(13979,302), (7315,318), (5255,287), (38222,335), (31051,512)] (by decide +kernel)
private theorem r42202 : OptReplay.Span certDb 42202 42203 :=
  OptReplay.advanceRup certDb 42202 [(24431,359), (42201,314), (708,291), (707,299), (13971,38), (41374,103), (38291,47), (7336,354), (7305,302), (4661,323), (41836,512)] (by decide +kernel)
private theorem r42203 : OptReplay.Span certDb 42203 42204 :=
  OptReplay.advanceRup certDb 42203 [(24431,359), (6988,55), (40102,119), (39519,63), (32530,15), (6716,111), (1147,71), (41704,271), (7278,266), (42200,371), (7342,374), (33942,311), (31869,351), (7312,306), (23632,367), (42202,362), (4412,315), (26894,299), (7315,318), (36255,303), (7305,46), (41368,39), (24109,127), (13971,290), (7345,378), (38040,512)] (by decide +kernel)
private theorem r42204 : OptReplay.Span certDb 42204 42205 :=
  OptReplay.advanceRup certDb 42204 [(6988,55), (40102,119), (39519,63), (32530,15), (6716,111), (1147,71), (1148,31), (682,279), (24431,359), (42203,382), (391,303), (35988,310), (38708,270), (40423,375), (42198,330), (3322,335), (3330,319), (3261,367), (7342,370), (38663,102), (7315,314), (41374,39), (42194,379), (24109,127), (42195,362), (476,275), (4383,339), (42196,512)] (by decide +kernel)
private theorem r42205 : OptReplay.Span certDb 42205 42206 :=
  OptReplay.advanceRup certDb 42205 [(37885,47), (7305,512)] (by decide +kernel)
private theorem r42206 : OptReplay.Span certDb 42206 42207 :=
  OptReplay.advanceRup certDb 42206 [(37959,7), (7267,258), (4399,291), (527,323), (528,299), (6988,55), (32530,15), (1147,71), (35813,87), (36521,370), (4383,339), (533,275), (477,267), (3978,307), (7278,270), (7312,310), (42205,302), (632,343), (16542,278), (40051,383), (23641,512)] (by decide +kernel)
private theorem r42207 : OptReplay.Span certDb 42207 42208 :=
  OptReplay.advanceRup certDb 42207 [(37959,7), (7267,258), (40102,119), (39519,63), (32530,15), (525,355), (527,323), (4399,291), (42206,315), (7315,318), (7482,346), (3962,371), (7342,374), (7481,306), (34968,271), (22751,267), (7278,512)] (by decide +kernel)
private theorem r42208 : OptReplay.Span certDb 42208 42209 :=
  OptReplay.advanceRup certDb 42208 [(36522,315), (7342,374), (32700,267), (7315,318), (34968,271), (7278,512)] (by decide +kernel)
private theorem r42209 : OptReplay.Span certDb 42209 42210 :=
  OptReplay.advanceRup certDb 42209 [(24966,299), (31839,323), (28769,306), (23562,291), (7492,378), (31789,512)] (by decide +kernel)
private theorem r42210 : OptReplay.Span certDb 42210 42211 :=
  OptReplay.advanceRup certDb 42210 [(37959,7), (7267,258), (42209,314), (6716,111), (1147,71), (671,299), (4051,323), (42205,302), (665,335), (13987,358), (36668,383), (37265,512)] (by decide +kernel)
private theorem r42211 : OptReplay.Span certDb 42211 42212 :=
  OptReplay.advanceRup certDb 42211 [(665,335), (4556,359), (13987,512)] (by decide +kernel)
private theorem r42212 : OptReplay.Span certDb 42212 42213 :=
  OptReplay.advanceRup certDb 42212 [(37959,7), (7267,258), (32530,15), (6716,111), (1147,71), (1148,31), (35813,87), (42211,303), (13938,38), (42205,298), (41374,103), (647,339), (4656,355), (5165,275), (5164,283), (7336,358), (13940,382), (39008,279), (41668,343), (16542,512)] (by decide +kernel)
private theorem r42213 : OptReplay.Span certDb 42213 42214 :=
  OptReplay.advanceRup certDb 42213 [(37959,7), (7267,258), (42209,314), (6988,55), (1148,31), (42210,307), (7312,310), (42212,322), (5136,299), (5148,283), (42205,302), (695,319), (5288,287), (33780,382), (13959,278), (40051,512)] (by decide +kernel)
private theorem r42214 : OptReplay.Span certDb 42214 42215 :=
  OptReplay.advanceRup certDb 42214 [(37959,7), (7267,258), (42209,314), (6988,55), (40102,119), (39519,63), (32530,15), (6716,111), (1147,71), (1148,31), (7278,270), (42213,290), (708,307), (711,299), (19548,339), (4043,323), (3501,379), (23561,283), (7312,310), (42211,303), (7305,46), (41368,39), (24876,102), (23783,127), (7345,382), (34969,319), (13959,278), (16609,366), (509,512)] (by decide +kernel)
private theorem r42215 : OptReplay.Span certDb 42215 42216 :=
  OptReplay.advanceRup certDb 42215 [(37959,7), (42204,263), (7267,258), (6988,55), (40102,119), (39519,63), (32530,15), (6716,111), (1147,71), (1148,31), (42207,363), (42208,370), (42209,314), (42214,266), (673,299), (674,283), (32336,307), (4052,323), (3594,379), (7312,310), (34214,287), (17728,270), (42211,303), (7305,46), (41368,39), (24876,102), (23783,127), (7345,382), (34969,319), (13959,278), (16609,366), (509,512)] (by decide +kernel)
private theorem r42216 : OptReplay.Span certDb 42216 42217 :=
  OptReplay.advanceRup certDb 42216 [(34968,319), (27624,279), (13959,512)] (by decide +kernel)
private theorem r42217 : OptReplay.Span certDb 42217 42218 :=
  OptReplay.advanceRup certDb 42217 [(7504,354), (34214,287), (573,283), (17728,270), (42216,375), (7342,370), (32632,298), (41978,512)] (by decide +kernel)
private theorem r42218 : OptReplay.Span certDb 42218 42219 :=
  OptReplay.advanceRup certDb 42218 [(7312,310), (42217,322), (649,339), (37735,379), (31072,370), (29148,267), (569,355), (7491,298), (32799,315), (7278,270), (31215,291), (7315,318), (695,303), (13938,38), (13979,382), (41374,103), (23766,359), (7336,512)] (by decide +kernel)
private theorem r42219 : OptReplay.Span certDb 42219 42220 :=
  OptReplay.advanceRup certDb 42219 [(32632,298), (4062,512)] (by decide +kernel)
private theorem r42220 : OptReplay.Span certDb 42220 42221 :=
  OptReplay.advanceRup certDb 42220 [(709,283), (5271,267), (42142,347), (7464,512)] (by decide +kernel)
private theorem r42221 : OptReplay.Span certDb 42221 42222 :=
  OptReplay.advanceRup certDb 42221 [(32530,15), (1147,71), (1148,31), (42218,306), (42219,371), (7342,374), (42220,315), (7315,318), (23667,335), (34968,271), (36310,359), (34955,311), (13987,322), (7278,266), (649,339), (37926,299), (25125,291), (24440,39), (13971,512)] (by decide +kernel)
private theorem r42222 : OptReplay.Span certDb 42222 42223 :=
  OptReplay.advanceRup certDb 42222 [(477,371), (25125,291), (22674,346), (4371,339), (26894,299), (7342,374), (36310,359), (34955,311), (13971,38), (24440,512)] (by decide +kernel)
private theorem r42223 : OptReplay.Span certDb 42223 42224 :=
  OptReplay.advanceRup certDb 42223 [(37959,7), (7267,258), (32530,15), (1147,71), (35813,87), (40102,119), (23667,335), (42222,267), (7278,270), (34968,375), (7342,370), (34773,279), (3977,323), (38969,291), (476,275), (483,339), (4062,299), (16542,342), (42205,302), (4525,359), (41551,512)] (by decide +kernel)
private theorem r42224 : OptReplay.Span certDb 42224 42225 :=
  OptReplay.advanceRup certDb 42224 [(37959,7), (7267,258), (40102,119), (39519,63), (32530,15), (1147,71), (35813,87), (42223,319), (7315,314), (42197,371), (533,275), (4390,339), (4412,267), (24206,323), (7342,374), (7278,270), (26876,343), (460,279), (16542,512)] (by decide +kernel)
private theorem r42225 : OptReplay.Span certDb 42225 42226 :=
  OptReplay.advanceRup certDb 42225 [(6988,55), (37959,7), (40102,119), (39519,63), (6716,111), (42204,263), (7267,258), (42215,331), (42221,362), (42224,307), (7312,310), (29403,355), (29655,299), (7491,338), (4390,315), (41376,267), (29629,290), (7315,318), (38969,371), (34955,375), (7342,512)] (by decide +kernel)
private theorem r42226 : OptReplay.Span certDb 42226 42227 :=
  OptReplay.advanceRup certDb 42226 [(37959,7), (7267,258), (6988,55), (40102,119), (39519,63), (32530,15), (6716,111), (7312,310), (37735,379), (31072,370), (29148,267), (3977,363), (7278,270), (25333,335), (25330,287), (32388,295), (38837,367), (33504,303), (38746,383), (13979,314), (5231,299), (39187,291), (42205,512)] (by decide +kernel)
private theorem r42227 : OptReplay.Span certDb 42227 42228 :=
  OptReplay.advanceRup certDb 42227 [(450,359), (23554,383), (38458,287), (7459,512)] (by decide +kernel)
private theorem r42228 : OptReplay.Span certDb 42228 42229 :=
  OptReplay.advanceRup certDb 42228 [(3837,279), (3813,343), (7458,512)] (by decide +kernel)
private theorem r42229 : OptReplay.Span certDb 42229 42230 :=
  OptReplay.advanceRup certDb 42229 [(42220,315), (7315,318), (42228,303), (13979,382), (3222,295), (3224,271), (7457,512)] (by decide +kernel)
private theorem r42230 : OptReplay.Span certDb 42230 42231 :=
  OptReplay.advanceRup certDb 42230 [(37959,7), (40102,119), (39519,63), (32530,15), (6716,111), (7267,258), (649,339), (42226,306), (37926,299), (38774,371), (37922,331), (7342,374), (42229,362), (38080,291), (24206,315), (4411,267), (42205,302), (7315,318), (7278,270), (34120,512)] (by decide +kernel)
private theorem r42231 : OptReplay.Span certDb 42231 42232 :=
  OptReplay.advanceRup certDb 42231 [(527,331), (3843,311), (729,271), (3837,279), (7312,306), (7278,266), (29041,283), (4411,259), (13944,338), (32324,290), (38128,512)] (by decide +kernel)
private theorem r42232 : OptReplay.Span certDb 42232 42233 :=
  OptReplay.advanceRup certDb 42232 [(7452,378), (41781,339), (38040,291), (13944,278), (37781,512)] (by decide +kernel)
private theorem r42233 : OptReplay.Span certDb 42233 42234 :=
  OptReplay.advanceRup certDb 42233 [(4411,267), (3521,379), (7278,270), (7345,382), (3224,512)] (by decide +kernel)
private theorem r42234 : OptReplay.Span certDb 42234 42235 :=
  OptReplay.advanceRup certDb 42234 [(526,355), (31771,283), (42232,512)] (by decide +kernel)
private theorem r42235 : OptReplay.Span certDb 42235 42236 :=
  OptReplay.advanceRup certDb 42235 [(40102,119), (7342,374), (1147,71), (7319,322), (6988,55), (37959,7), (32530,15), (6716,111), (35813,87), (25250,299), (42231,303), (7305,46), (41368,39), (24876,102), (23783,127), (42233,259), (42234,307), (7312,310), (31785,379), (23554,383), (7345,512)] (by decide +kernel)
private theorem r42236 : OptReplay.Span certDb 42236 42237 :=
  OptReplay.advanceRup certDb 42236 [(23554,383), (695,303), (13979,512)] (by decide +kernel)
private theorem r42237 : OptReplay.Span certDb 42237 42238 :=
  OptReplay.advanceRup certDb 42237 [(3582,291), (41373,39), (13971,512)] (by decide +kernel)
private theorem r42238 : OptReplay.Span certDb 42238 42239 :=
  OptReplay.advanceRup certDb 42238 [(729,271), (3837,279), (3783,359), (7278,266), (25619,378), (42237,339), (13944,258), (569,355), (25125,291), (7336,102), (13971,38), (41374,512)] (by decide +kernel)
private theorem r42239 : OptReplay.Span certDb 42239 42240 :=
  OptReplay.advanceRup certDb 42239 [(40102,119), (7342,374), (1147,71), (7319,322), (6988,55), (37959,7), (39519,63), (32530,15), (6716,111), (1148,31), (35813,87), (7315,318), (42235,363), (42236,311), (7312,306), (42238,303), (13979,382), (392,287), (383,359), (3224,271), (26669,367), (3235,279), (7278,266), (25619,378), (42237,339), (13944,258), (25125,291), (4875,347), (35312,46), (13971,38), (41368,512)] (by decide +kernel)
private theorem r42240 : OptReplay.Span certDb 42240 42241 :=
  OptReplay.advanceRup certDb 42240 [(610,347), (24206,363), (708,291), (707,299), (709,283), (25995,331), (7464,266), (42220,259), (25619,378), (3574,339), (13944,278), (37781,38), (5257,303), (38291,47), (7305,512)] (by decide +kernel)
private theorem r42241 : OptReplay.Span certDb 42241 42242 :=
  OptReplay.advanceRup certDb 42241 [(1147,71), (7319,322), (610,347), (7342,374), (32530,15), (1148,31), (42240,307), (7312,310), (31072,259), (3836,271), (27624,279), (450,359), (3845,287), (23554,383), (7278,266), (13944,338), (28708,379), (38693,283), (16545,102), (7345,126), (41374,39), (32527,512)] (by decide +kernel)
private theorem r42242 : OptReplay.Span certDb 42242 42243 :=
  OptReplay.advanceRup certDb 42242 [(24206,363), (31072,259), (13959,282), (13944,338), (31769,290), (23817,512)] (by decide +kernel)
private theorem r42243 : OptReplay.Span certDb 42243 42244 :=
  OptReplay.advanceRup certDb 42243 [(42242,306), (5271,259), (25619,378), (13944,338), (3574,512)] (by decide +kernel)
private theorem r42244 : OptReplay.Span certDb 42244 42245 :=
  OptReplay.advanceRup certDb 42244 [(1147,71), (7319,322), (42230,262), (6988,55), (37959,7), (32530,15), (1148,31), (35813,87), (40102,119), (7342,374), (42239,314), (42241,319), (19512,279), (23568,295), (7487,350), (454,271), (7278,266), (42243,512)] (by decide +kernel)
private theorem r42245 : OptReplay.Span certDb 42245 42246 :=
  OptReplay.advanceRup certDb 42245 [(4052,267), (4051,307), (7278,270), (7312,310), (755,279), (739,295), (34704,319), (13959,282), (7487,350), (23912,298), (5017,339), (34505,258), (21313,330), (5136,512)] (by decide +kernel)
private theorem r42246 : OptReplay.Span certDb 42246 42247 :=
  OptReplay.advanceRup certDb 42246 [(755,279), (34704,311), (7312,306), (38774,259), (483,339), (13944,512)] (by decide +kernel)
private theorem r42247 : OptReplay.Span certDb 42247 42248 :=
  OptReplay.advanceRup certDb 42247 [(6988,55), (37959,7), (40102,119), (39519,63), (32530,15), (6716,111), (1147,71), (1148,31), (35813,87), (1157,67), (37905,75), (35791,123), (38485,115), (20403,106), (41819,444), (42190,19), (26203,11), (38742,26), (41815,3), (21945,34), (27307,59), (34971,43), (7059,51), (42225,327), (7319,322), (42230,262), (42244,370), (42245,315), (7315,318), (42246,271), (7278,266), (477,363), (42236,311), (7312,306), (38774,259), (483,339), (13944,278), (42112,383), (5257,303), (13979,512)] (by decide +kernel)
private theorem r42248 : OptReplay.Span certDb 42248 42249 :=
  OptReplay.advanceRup certDb 42248 [(42236,311), (7312,306), (38774,259), (483,339), (7267,262), (13944,278), (42112,383), (5257,303), (13979,512)] (by decide +kernel)
private theorem r42249 : OptReplay.Span certDb 42249 42250 :=
  OptReplay.advanceRup certDb 42249 [(3977,259), (477,267), (7267,262), (7278,270), (42246,512)] (by decide +kernel)
private theorem r42250 : OptReplay.Span certDb 42250 42251 :=
  OptReplay.advanceRup certDb 42250 [(1147,71), (7319,322), (42246,263), (7267,258), (569,355), (31839,331), (38774,307), (3489,379), (7312,310), (23554,383), (4242,367), (25333,335), (7345,126), (16618,102), (32527,38), (41374,512)] (by decide +kernel)
private theorem r42251 : OptReplay.Span certDb 42251 42252 :=
  OptReplay.advanceRup certDb 42251 [(29148,378), (3489,512)] (by decide +kernel)
private theorem r42252 : OptReplay.Span certDb 42252 42253 :=
  OptReplay.advanceRup certDb 42252 [(7476,280), (21388,376), (24149,360), (23883,512)] (by decide +kernel)
private theorem r42253 : OptReplay.Span certDb 42253 42254 :=
  OptReplay.advanceRup certDb 42253 [(246,473), (32043,496), (14110,312), (38030,280), (38031,288), (31926,512)] (by decide +kernel)
private theorem r42254 : OptReplay.Span certDb 42254 42255 :=
  OptReplay.advanceRup certDb 42254 [(41724,369), (36069,305), (21378,384), (370,401), (42253,441), (7500,312), (21389,280), (37259,512)] (by decide +kernel)
private theorem r42255 : OptReplay.Span certDb 42255 42256 :=
  OptReplay.advanceRup certDb 42255 [(41724,369), (7476,280), (42252,480), (678,265), (37259,313), (24092,441), (7500,512)] (by decide +kernel)
private theorem r42256 : OptReplay.Span certDb 42256 42257 :=
  OptReplay.advanceRup certDb 42256 [(7500,312), (21389,280), (37259,512)] (by decide +kernel)
private theorem r42257 : OptReplay.Span certDb 42257 42258 :=
  OptReplay.advanceRup certDb 42257 [(21378,384), (40692,395), (22389,507), (36069,305), (42255,408), (370,401), (42254,416), (42256,440), (32043,496), (2154,512)] (by decide +kernel)
private theorem r42258 : OptReplay.Span certDb 42258 42259 :=
  OptReplay.advanceRup certDb 42258 [(24397,505), (241,473), (36637,489), (3082,425), (3084,417), (14110,312), (24159,465), (7520,360), (21391,304), (22888,352), (19541,512)] (by decide +kernel)
private theorem r42259 : OptReplay.Span certDb 42259 42260 :=
  OptReplay.advanceRup certDb 42259 [(40616,265), (24092,481), (27347,377), (21388,512)] (by decide +kernel)
private theorem r42260 : OptReplay.Span certDb 42260 42261 :=
  OptReplay.advanceRup certDb 42260 [(7508,456), (21378,384), (40692,395), (22389,507), (42258,409), (7476,280), (31833,369), (42259,305), (31154,417), (31157,481), (30491,473), (21388,376), (14110,312), (444,512)] (by decide +kernel)
private theorem r42261 : OptReplay.Span certDb 42261 42262 :=
  OptReplay.advanceRup certDb 42261 [(21378,384), (22389,507), (42257,329), (7508,456), (42260,441), (19090,481), (7500,312), (25260,409), (21388,376), (7476,280), (444,512)] (by decide +kernel)
private theorem r42262 : OptReplay.Span certDb 42262 42263 :=
  OptReplay.advanceRup certDb 42262 [(7500,312), (25260,409), (5050,281), (7476,512)] (by decide +kernel)
private theorem r42263 : OptReplay.Span certDb 42263 42264 :=
  OptReplay.advanceRup certDb 42263 [(21378,384), (32084,329), (7508,456), (42262,440), (28574,345), (40692,395), (34512,467), (22389,507), (7476,280), (31833,369), (36695,265), (5052,305), (24092,481), (27420,377), (21388,512)] (by decide +kernel)
private theorem r42264 : OptReplay.Span certDb 42264 42265 :=
  OptReplay.advanceRup certDb 42264 [(21378,384), (40692,395), (42261,320), (32084,329), (7508,456), (42262,440), (42263,408), (24397,505), (370,401), (36637,489), (3082,425), (38965,377), (24159,465), (7520,360), (21391,304), (26478,512)] (by decide +kernel)
private theorem r42265 : OptReplay.Span certDb 42265 42266 :=
  OptReplay.advanceRup certDb 42265 [(27696,401), (66,505), (22389,507), (24159,409), (7520,360), (38965,377), (7476,280), (21388,480), (2641,457), (7508,328), (35222,296), (539,512)] (by decide +kernel)
private theorem r42266 : OptReplay.Span certDb 42266 42267 :=
  OptReplay.advanceRup certDb 42266 [(40692,395), (34512,467), (21378,384), (42264,337), (7510,464), (278,449), (42265,488), (2434,441), (33988,393), (34461,497), (7500,312), (37473,481), (24286,457), (7508,328), (20054,353), (33575,321), (37259,281), (26472,288), (14123,360), (23617,512)] (by decide +kernel)
private theorem r42267 : OptReplay.Span certDb 42267 42268 :=
  OptReplay.advanceRup certDb 42267 [(34562,321), (66,505), (278,449), (281,425), (27696,401), (7559,488), (33988,393), (34461,497), (37473,481), (24286,457), (7508,328), (14123,360), (23674,368), (41666,281), (4086,305), (21389,512)] (by decide +kernel)
private theorem r42268 : OptReplay.Span certDb 42268 42269 :=
  OptReplay.advanceRup certDb 42268 [(23674,368), (41666,281), (38966,265), (4086,305), (4073,345), (7476,408), (21389,400), (369,393), (2821,473), (16771,512)] (by decide +kernel)
private theorem r42269 : OptReplay.Span certDb 42269 42270 :=
  OptReplay.advanceRup certDb 42269 [(23674,368), (7510,464), (42267,385), (34562,321), (42268,361), (7520,488), (14123,480), (28579,473), (23434,449), (27843,505), (25782,393), (2401,425), (22997,401), (21404,272), (753,281), (24653,265), (4120,345), (16771,512)] (by decide +kernel)
private theorem r42270 : OptReplay.Span certDb 42270 42271 :=
  OptReplay.advanceRup certDb 42270 [(21404,272), (753,281), (31091,305), (21389,512)] (by decide +kernel)
private theorem r42271 : OptReplay.Span certDb 42271 42272 :=
  OptReplay.advanceRup certDb 42271 [(7510,464), (42267,385), (34562,321), (23674,368), (42269,456), (24984,449), (42270,400), (2429,489), (2951,409), (7520,360), (7476,280), (41666,512)] (by decide +kernel)
private theorem r42272 : OptReplay.Span certDb 42272 42273 :=
  OptReplay.advanceRup certDb 42272 [(34512,467), (7510,464), (40692,395), (7500,312), (34562,321), (42267,385), (42271,329), (31172,377), (34639,369), (7508,456), (31711,281), (7511,344), (24984,449), (7476,408), (4927,273), (2951,401), (21404,512)] (by decide +kernel)
private theorem r42273 : OptReplay.Span certDb 42273 42274 :=
  OptReplay.advanceRup certDb 42273 [(2948,401), (40738,393), (2440,489), (2130,497), (7538,512)] (by decide +kernel)
private theorem r42274 : OptReplay.Span certDb 42274 42275 :=
  OptReplay.advanceRup certDb 42274 [(754,265), (7520,360), (14095,368), (4091,297), (4167,305), (7489,512)] (by decide +kernel)
private theorem r42275 : OptReplay.Span certDb 42275 42276 :=
  OptReplay.advanceRup certDb 42275 [(7508,456), (2948,401), (1710,505), (42273,409), (7476,280), (42274,488), (2434,385), (163,393), (24501,512)] (by decide +kernel)
private theorem r42276 : OptReplay.Span certDb 42276 42277 :=
  OptReplay.advanceRup certDb 42276 [(29419,321), (34512,467), (7510,464), (31148,473), (2947,417), (24984,449), (2948,401), (42273,409), (14110,312), (7476,280), (31711,368), (23878,361), (753,273), (7520,488), (21404,384), (2434,512)] (by decide +kernel)
private theorem r42277 : OptReplay.Span certDb 42277 42278 :=
  OptReplay.advanceRup certDb 42277 [(29419,321), (7510,464), (753,273), (41666,361), (7520,488), (14123,480), (23434,449), (2401,425), (22997,401), (2434,385), (21404,512)] (by decide +kernel)
private theorem r42278 : OptReplay.Span certDb 42278 42279 :=
  OptReplay.advanceRup certDb 42278 [(40692,395), (34512,467), (7510,464), (42272,440), (42275,328), (29419,321), (42276,457), (42277,281), (7476,408), (246,473), (41934,401), (2130,497), (2956,449), (32043,385), (21404,272), (24653,265), (4915,345), (16771,392), (3181,417), (2459,489), (14110,312), (7520,360), (544,512)] (by decide +kernel)
private theorem r42279 : OptReplay.Span certDb 42279 42280 :=
  OptReplay.advanceRup certDb 42279 [(36069,305), (616,345), (38038,289), (31834,368), (40833,281), (25761,312), (23733,265), (22555,361), (7476,408), (7520,488), (246,473), (2440,457), (2459,393), (16771,512)] (by decide +kernel)
private theorem r42280 : OptReplay.Span certDb 42280 42281 :=
  OptReplay.advanceRup certDb 42280 [(41934,401), (42273,465), (3082,425), (2440,489), (21391,304), (14095,264), (25752,512)] (by decide +kernel)
private theorem r42281 : OptReplay.Span certDb 42281 42282 :=
  OptReplay.advanceRup certDb 42281 [(3083,425), (2948,465), (21391,512)] (by decide +kernel)
private theorem r42282 : OptReplay.Span certDb 42282 42283 :=
  OptReplay.advanceRup certDb 42282 [(42279,329), (23662,369), (7508,456), (42280,409), (7476,280), (754,265), (5065,305), (42281,401), (14095,488), (58,505), (163,393), (31153,385), (24501,512)] (by decide +kernel)
private theorem r42283 : OptReplay.Span certDb 42283 42284 :=
  OptReplay.advanceRup certDb 42283 [(40692,395), (42266,256), (42278,336), (658,321), (42282,441), (7500,312), (5061,281), (4473,361), (7476,408), (7520,488), (38934,305), (21389,400), (2415,481), (2444,457), (14123,512)] (by decide +kernel)
private theorem r42284 : OptReplay.Span certDb 42284 42285 :=
  OptReplay.advanceRup certDb 42284 [(658,321), (7500,312), (5061,281), (4473,361), (7476,408), (38043,289), (7520,488), (38934,305), (7478,416), (21389,400), (2679,481), (2444,457), (14123,512)] (by decide +kernel)
private theorem r42285 : OptReplay.Span certDb 42285 42286 :=
  OptReplay.advanceRup certDb 42285 [(7476,408), (38043,289), (3084,417), (7478,512)] (by decide +kernel)
private theorem r42286 : OptReplay.Span certDb 42286 42287 :=
  OptReplay.advanceRup certDb 42286 [(246,473), (3084,417), (14110,512)] (by decide +kernel)
private theorem r42287 : OptReplay.Span certDb 42287 42288 :=
  OptReplay.advanceRup certDb 42287 [(14110,472), (30491,385), (242,393), (24979,449), (33540,512)] (by decide +kernel)
private theorem r42288 : OptReplay.Span certDb 42288 42289 :=
  OptReplay.advanceRup certDb 42288 [(40692,395), (658,321), (42284,440), (42279,329), (7508,456), (42285,280), (5065,305), (5061,313), (42281,401), (42286,409), (42287,416), (23597,505), (2651,481), (31154,385), (7528,512)] (by decide +kernel)
private theorem r42289 : OptReplay.Span certDb 42289 42290 :=
  OptReplay.advanceRup certDb 42289 [(42273,409), (2947,417), (7476,280), (7478,288), (33969,512)] (by decide +kernel)
private theorem r42290 : OptReplay.Span certDb 42290 42291 :=
  OptReplay.advanceRup certDb 42290 [(22389,507), (42283,498), (34564,419), (40692,395), (34512,467), (42288,337), (7510,464), (42272,440), (42289,457), (7508,328), (42277,281), (29419,321), (7476,408), (246,473), (41934,401), (2964,425), (2956,449), (2130,497), (32043,385), (21404,272), (23193,361), (24653,265), (4915,345), (7520,488), (16771,392), (2459,512)] (by decide +kernel)
private theorem r42291 : OptReplay.Span certDb 42291 42292 :=
  OptReplay.advanceRup certDb 42291 [(21378,384), (34512,467), (7510,464), (66,505), (22389,507), (2434,489), (24159,409), (39032,417), (7476,280), (7478,288), (31727,377), (19162,345), (40570,313), (21388,480), (7511,368), (2091,497), (38026,512)] (by decide +kernel)
private theorem r42292 : OptReplay.Span certDb 42292 42293 :=
  OptReplay.advanceRup certDb 42292 [(21378,384), (34512,467), (7510,464), (66,505), (278,449), (281,425), (27696,401), (42291,441), (7500,312), (7559,488), (33988,393), (34461,497), (37473,481), (24286,457), (20054,353), (7508,328), (33575,321), (42256,304), (7448,272), (37259,281), (14123,360), (26472,288), (4931,345), (34693,512)] (by decide +kernel)
private theorem r42293 : OptReplay.Span certDb 42293 42294 :=
  OptReplay.advanceRup certDb 42293 [(7476,408), (25260,457), (370,401), (7508,328), (21389,304), (36069,512)] (by decide +kernel)
private theorem r42294 : OptReplay.Span certDb 42294 42295 :=
  OptReplay.advanceRup certDb 42294 [(22389,507), (7500,312), (42293,280), (444,377), (5050,321), (37259,329), (7508,456), (19090,481), (25260,409), (21388,512)] (by decide +kernel)
private theorem r42295 : OptReplay.Span certDb 42295 42296 :=
  OptReplay.advanceRup certDb 42295 [(22389,507), (444,377), (715,305), (21388,480), (31157,512)] (by decide +kernel)
private theorem r42296 : OptReplay.Span certDb 42296 42297 :=
  OptReplay.advanceRup certDb 42296 [(34896,425), (27481,473), (2651,417), (31157,304), (14110,320), (5052,512)] (by decide +kernel)
private theorem r42297 : OptReplay.Span certDb 42297 42298 :=
  OptReplay.advanceRup certDb 42297 [(22389,507), (42295,313), (42296,481), (21388,376), (26664,345), (34632,288), (36652,321), (3708,305), (42287,416), (31154,512)] (by decide +kernel)
private theorem r42298 : OptReplay.Span certDb 42298 42299 :=
  OptReplay.advanceRup certDb 42298 [(42297,408), (42273,465), (3082,425), (42258,320), (21391,304), (5052,512)] (by decide +kernel)
private theorem r42299 : OptReplay.Span certDb 42299 42300 :=
  OptReplay.advanceRup certDb 42299 [(22389,507), (42298,328), (32084,321), (24149,360), (37259,313), (23883,377), (42286,409), (31167,473), (21388,480), (14110,416), (2651,512)] (by decide +kernel)
private theorem r42300 : OptReplay.Span certDb 42300 42301 :=
  OptReplay.advanceRup certDb 42300 [(42252,480), (7539,472), (19037,496), (2084,512)] (by decide +kernel)
private theorem r42301 : OptReplay.Span certDb 42301 42302 :=
  OptReplay.advanceRup certDb 42301 [(42300,408), (204,481), (36566,512)] (by decide +kernel)
private theorem r42302 : OptReplay.Span certDb 42302 42303 :=
  OptReplay.advanceRup certDb 42302 [(22389,507), (42299,457), (7508,328), (32084,321), (37259,313), (36786,393), (42301,512)] (by decide +kernel)
private theorem r42303 : OptReplay.Span certDb 42303 42304 :=
  OptReplay.advanceRup certDb 42303 [(42251,259), (32584,331), (488,275), (33406,291), (34512,467), (22389,507), (413,347), (412,355), (414,339), (29138,306), (3494,299), (23703,283), (42283,498), (34564,419), (42290,257), (21378,384), (42292,336), (42294,440), (42302,281), (7476,408), (204,481), (32043,496), (36566,456), (2144,417), (38030,329), (7478,288), (38037,512)] (by decide +kernel)
private theorem r42304 : OptReplay.Span certDb 42304 42305 :=
  OptReplay.advanceRup certDb 42304 [(1147,71), (7319,322), (38508,3), (7270,26), (32530,15), (42249,363), (42248,42), (1178,75), (23629,59), (37819,106), (7298,34), (37899,115), (36723,459), (1248,460), (36725,443), (34368,500), (40287,491), (40284,451), (7567,482), (40576,411), (42250,271), (7278,266), (33406,291), (488,275), (42251,259), (42303,379), (25619,307), (23566,347), (32068,339), (7312,310), (13944,278), (698,512)] (by decide +kernel)
private theorem r42305 : OptReplay.Span certDb 42305 42306 :=
  OptReplay.advanceRup certDb 42305 [(3977,259), (477,267), (23496,379), (7267,262), (7278,270), (27479,298), (755,279), (4387,339), (13944,512)] (by decide +kernel)
private theorem r42306 : OptReplay.Span certDb 42306 42307 :=
  OptReplay.advanceRup certDb 42306 [(5291,303), (3340,383), (13979,512)] (by decide +kernel)
private theorem r42307 : OptReplay.Span certDb 42307 42308 :=
  OptReplay.advanceRup certDb 42307 [(951,151), (5942,159), (40803,254), (40800,512)] (by decide +kernel)
private theorem r42308 : OptReplay.Span certDb 42308 42309 :=
  OptReplay.advanceRup certDb 42308 [(812,249), (39282,233), (38537,177), (7442,252), (7434,236), (7400,180), (5425,512)] (by decide +kernel)
private theorem r42309 : OptReplay.Span certDb 42309 42310 :=
  OptReplay.advanceRup certDb 42309 [(40102,119), (921,223), (891,231), (857,207), (861,151), (5573,247), (5822,175), (39521,512)] (by decide +kernel)
private theorem r42310 : OptReplay.Span certDb 42310 42311 :=
  OptReplay.advanceRup certDb 42310 [(5065,281), (38934,360), (34693,512)] (by decide +kernel)
private theorem r42311 : OptReplay.Span certDb 42311 42312 :=
  OptReplay.advanceRup certDb 42311 [(7518,352), (21388,376), (33560,512)] (by decide +kernel)
private theorem r42312 : OptReplay.Span certDb 42312 42313 :=
  OptReplay.advanceRup certDb 42312 [(21378,384), (371,393), (204,481), (42273,465), (3082,425), (3084,417), (7518,352), (21391,304), (7488,296), (25790,265), (725,289), (21397,512)] (by decide +kernel)
private theorem r42313 : OptReplay.Span certDb 42313 42314 :=
  OptReplay.advanceRup certDb 42313 [(2652,401), (2651,417), (2650,425), (7470,272), (7488,296), (27481,473), (5283,313), (14110,512)] (by decide +kernel)
private theorem r42314 : OptReplay.Span certDb 42314 42315 :=
  OptReplay.advanceRup certDb 42314 [(42313,481), (7518,352), (4719,273), (39287,345), (7470,400), (7516,472), (2827,512)] (by decide +kernel)
private theorem r42315 : OptReplay.Span certDb 42315 42316 :=
  OptReplay.advanceRup certDb 42315 [(19090,481), (25260,409), (21388,512)] (by decide +kernel)
private theorem r42316 : OptReplay.Span certDb 42316 42317 :=
  OptReplay.advanceRup certDb 42316 [(37477,425), (36696,393), (246,409), (7558,432), (21388,480), (36503,512)] (by decide +kernel)
private theorem r42317 : OptReplay.Span certDb 42317 42318 :=
  OptReplay.advanceRup certDb 42317 [(817,231), (5686,197), (5643,237), (5690,157), (832,221), (5688,173), (8901,206), (37053,512)] (by decide +kernel)
private theorem r42318 : OptReplay.Span certDb 42318 42319 :=
  OptReplay.advanceRup certDb 42318 [(29542,199), (1261,238), (32980,206), (814,151), (40725,215), (41285,512)] (by decide +kernel)
private theorem r42319 : OptReplay.Span certDb 42319 42320 :=
  OptReplay.advanceRup certDb 42319 [(5909,209), (5496,217), (13995,128), (36878,512)] (by decide +kernel)
private theorem r42320 : OptReplay.Span certDb 42320 42321 :=
  OptReplay.advanceRup certDb 42320 [(635,343), (31875,334), (4232,512)] (by decide +kernel)
private theorem r42321 : OptReplay.Span certDb 42321 42322 :=
  OptReplay.advanceRup certDb 42321 [(31430,73), (9130,49), (32067,41), (9039,81), (7303,512)] (by decide +kernel)
private theorem r42322 : OptReplay.Span certDb 42322 42323 :=
  OptReplay.advanceRup certDb 42322 [(11471,73), (11553,41), (11549,49), (11398,81), (7303,512)] (by decide +kernel)
private theorem r42323 : OptReplay.Span certDb 42323 42324 :=
  OptReplay.advanceRup certDb 42323 [(2570,397), (36060,501), (17168,512)] (by decide +kernel)
private theorem r42324 : OptReplay.Span certDb 42324 42325 :=
  OptReplay.advanceRup certDb 42324 [(7478,416), (337,425), (14086,384), (39032,488), (2434,512)] (by decide +kernel)
private theorem r42325 : OptReplay.Span certDb 42325 42326 :=
  OptReplay.advanceRup certDb 42325 [(42057,188), (5861,213), (33029,215), (1252,512)] (by decide +kernel)
private theorem r42326 : OptReplay.Span certDb 42326 42327 :=
  OptReplay.advanceRup certDb 42326 [(984,153), (967,209), (6177,185), (7377,158), (7420,214), (7405,190), (5618,512)] (by decide +kernel)
private theorem r42327 : OptReplay.Span certDb 42327 42328 :=
  OptReplay.advanceRup certDb 42327 [(27702,489), (312,449), (34703,481), (7566,512)] (by decide +kernel)
private theorem r42328 : OptReplay.Span certDb 42328 42329 :=
  OptReplay.advanceRup certDb 42328 [(32043,496), (36566,480), (2099,512)] (by decide +kernel)
private theorem r42329 : OptReplay.Span certDb 42329 42330 :=
  OptReplay.advanceRup certDb 42329 [(876,149), (902,229), (42043,512)] (by decide +kernel)
private theorem r42330 : OptReplay.Span certDb 42330 42331 :=
  OptReplay.advanceRup certDb 42330 [(837,245), (1005,189), (1264,246), (1246,190), (5617,215), (40516,255), (1002,175), (40422,207), (41269,512)] (by decide +kernel)
private theorem r42331 : OptReplay.Span certDb 42331 42332 :=
  OptReplay.advanceRup certDb 42331 [(817,231), (40516,255), (5631,159), (41279,512)] (by decide +kernel)
private theorem r42332 : OptReplay.Span certDb 42332 42333 :=
  OptReplay.advanceRup certDb 42332 [(5869,237), (990,197), (42318,512)] (by decide +kernel)
private theorem r42333 : OptReplay.Span certDb 42333 42334 :=
  OptReplay.advanceRup certDb 42333 [(814,151), (34017,231), (5576,159), (39555,512)] (by decide +kernel)
private theorem r42334 : OptReplay.Span certDb 42334 42335 :=
  OptReplay.advanceRup certDb 42334 [(28468,321), (31220,296), (30931,512)] (by decide +kernel)
private theorem r42335 : OptReplay.Span certDb 42335 42336 :=
  OptReplay.advanceRup certDb 42335 [(6648,115), (6830,107), (7279,512)] (by decide +kernel)
private theorem r42336 : OptReplay.Span certDb 42336 42337 :=
  OptReplay.advanceRup certDb 42336 [(477,267), (475,355), (41793,379), (7452,512)] (by decide +kernel)
private theorem r42337 : OptReplay.Span certDb 42337 42338 :=
  OptReplay.advanceRup certDb 42337 [(42115,58), (38400,114), (23629,43), (1096,35), (41926,3), (7268,512)] (by decide +kernel)
private theorem r42338 : OptReplay.Span certDb 42338 42339 :=
  OptReplay.advanceRup certDb 42338 [(1147,71), (7319,322), (1145,87), (37959,7), (6988,55), (40102,119), (6716,111), (39519,63), (7315,318), (42248,512)] (by decide +kernel)
private theorem r42339 : OptReplay.Span certDb 42339 42340 :=
  OptReplay.advanceRup certDb 42339 [(39800,443), (24592,445), (1245,512)] (by decide +kernel)
private theorem r42340 : OptReplay.Span certDb 42340 42341 :=
  OptReplay.advanceRup certDb 42340 [(1248,460), (38991,445), (28628,512)] (by decide +kernel)
private theorem r42341 : OptReplay.Span certDb 42341 42342 :=
  OptReplay.advanceRup certDb 42341 [(486,307), (488,267), (26709,339), (4001,355), (7491,298), (7464,346), (7452,378), (24283,512)] (by decide +kernel)
private theorem r42342 : OptReplay.Span certDb 42342 42343 :=
  OptReplay.advanceRup certDb 42342 [(698,311), (24172,334), (4534,512)] (by decide +kernel)
private theorem r42343 : OptReplay.Span certDb 42343 42344 :=
  OptReplay.advanceRup certDb 42343 [(42336,363), (1148,31), (1147,71), (1145,87), (32530,15), (7319,322), (42338,23), (7272,6), (24027,103), (42341,275), (7472,306), (32600,266), (7286,278), (483,339), (478,355), (23660,299), (7336,358), (42342,319), (39008,311), (7315,62), (24172,334), (42126,55), (29666,287), (16585,512)] (by decide +kernel)
private theorem r42344 : OptReplay.Span certDb 42344 42345 :=
  OptReplay.advanceRup certDb 42344 [(4746,343), (32341,334), (587,512)] (by decide +kernel)
private theorem r42345 : OptReplay.Span certDb 42345 42346 :=
  OptReplay.advanceRup certDb 42345 [(7305,42), (13942,34), (6648,67), (37816,512)] (by decide +kernel)
private theorem r42346 : OptReplay.Span certDb 42346 42347 :=
  OptReplay.advanceRup certDb 42346 [(38485,91), (413,347), (7333,350), (590,295), (41926,3), (1063,123), (7270,26), (37706,11), (35372,259), (3494,299), (7267,262), (4779,303), (4517,359), (42344,271), (7336,102), (42345,46), (37900,15), (24963,79), (23557,63), (34845,39), (35947,87), (38292,118), (7282,30), (33494,70), (39253,512)] (by decide +kernel)
private theorem r42347 : OptReplay.Span certDb 42347 42348 :=
  OptReplay.advanceRup certDb 42347 [(37850,55), (37900,15), (7312,310), (7278,270), (21315,366), (4242,512)] (by decide +kernel)
private theorem r42348 : OptReplay.Span certDb 42348 42349 :=
  OptReplay.advanceRup certDb 42348 [(414,339), (413,347), (587,335), (42344,263), (7267,258), (38967,367), (3489,323), (427,299), (3501,291), (21315,311), (33502,275), (7312,54), (13981,86), (27462,23), (7286,278), (4745,343), (25252,512)] (by decide +kernel)
private theorem r42349 : OptReplay.Span certDb 42349 42350 :=
  OptReplay.advanceRup certDb 42349 [(588,327), (414,339), (413,347), (7491,330), (7305,302), (3481,323), (38070,335), (4744,343), (7319,70), (25942,86), (34439,512)] (by decide +kernel)
private theorem r42350 : OptReplay.Span certDb 42350 42351 :=
  OptReplay.advanceRup certDb 42350 [(413,347), (427,259), (7267,262), (4781,279), (7286,274), (24152,290), (4066,512)] (by decide +kernel)
private theorem r42351 : OptReplay.Span certDb 42351 42352 :=
  OptReplay.advanceRup certDb 42351 [(22816,367), (1100,51), (7312,54), (29138,267), (41793,363), (38485,91), (33951,31), (34737,111), (7339,106), (6586,59), (6585,67), (37899,43), (42349,512)] (by decide +kernel)
private theorem r42352 : OptReplay.Span certDb 42352 42353 :=
  OptReplay.advanceRup certDb 42352 [(22816,367), (25949,383), (588,327), (26022,75), (41926,3), (1063,123), (1100,51), (40846,71), (7319,66), (28439,11), (6585,107), (7278,270), (7339,110), (587,335), (42344,263), (23432,103), (13940,512)] (by decide +kernel)
private theorem r42353 : OptReplay.Span certDb 42353 42354 :=
  OptReplay.advanceRup certDb 42353 [(414,339), (587,335), (42348,6), (13981,86), (33939,512)] (by decide +kernel)
private theorem r42354 : OptReplay.Span certDb 42354 42355 :=
  OptReplay.advanceRup certDb 42354 [(1100,51), (7312,54), (29138,267), (41793,363), (588,327), (414,339), (412,355), (26022,75), (41926,3), (1101,19), (7491,330), (3481,323), (37962,283), (42351,15), (42352,30), (34111,63), (37698,127), (7309,110), (42353,271), (7278,10), (28439,67), (7319,70), (6727,87), (6486,119), (6718,95), (7330,512)] (by decide +kernel)
private theorem r42355 : OptReplay.Span certDb 42355 42356 :=
  OptReplay.advanceRup certDb 42355 [(38485,91), (28439,67), (35067,107), (34978,512)] (by decide +kernel)
private theorem r42356 : OptReplay.Span certDb 42356 42357 :=
  OptReplay.advanceRup certDb 42356 [(427,259), (22816,367), (588,327), (414,339), (26022,75), (41926,3), (1100,51), (1101,19), (33606,79), (42093,23), (1133,103), (42350,6), (33939,87), (42355,11), (7278,270), (587,335), (23448,275), (7324,330), (7451,322), (37925,512)] (by decide +kernel)
private theorem r42357 : OptReplay.Span certDb 42357 42358 :=
  OptReplay.advanceRup certDb 42357 [(414,339), (26022,75), (41926,3), (1101,19), (3502,275), (37962,331), (23445,291), (7324,78), (7296,34), (24102,23), (6648,67), (36311,106), (6600,43), (7286,278), (37743,512)] (by decide +kernel)
private theorem r42358 : OptReplay.Span certDb 42358 42359 :=
  OptReplay.advanceRup certDb 42358 [(413,347), (24152,290), (4066,512)] (by decide +kernel)
private theorem r42359 : OptReplay.Span certDb 42359 42360 :=
  OptReplay.advanceRup certDb 42359 [(29138,267), (41793,363), (42354,298), (427,259), (42358,275), (32600,282), (23445,291), (1100,51), (7312,54), (590,295), (26022,75), (41926,3), (1063,123), (1101,19), (587,335), (42344,263), (42348,6), (38356,39), (7296,34), (42357,10), (27814,512)] (by decide +kernel)
private theorem r42360 : OptReplay.Span certDb 42360 42361 :=
  OptReplay.advanceRup certDb 42360 [(42354,298), (42358,275), (23445,291), (22816,367), (1100,51), (7312,54), (29138,267), (41793,363), (590,295), (41926,3), (1063,123), (38485,91), (1101,19), (42356,31), (42359,271), (7278,10), (35067,107), (27814,35), (7339,110), (7296,38), (34330,512)] (by decide +kernel)
private theorem r42361 : OptReplay.Span certDb 42361 42362 :=
  OptReplay.advanceRup certDb 42361 [(29138,267), (41793,363), (25949,383), (414,339), (41926,3), (1063,123), (38485,91), (1100,51), (1101,19), (7312,54), (22816,367), (42354,298), (427,259), (42358,275), (7451,322), (38928,315), (42360,14), (25129,7), (34737,111), (42350,22), (7267,262), (7339,106), (32569,63), (4779,303), (6586,59), (37899,43), (13979,512)] (by decide +kernel)
private theorem r42362 : OptReplay.Span certDb 42362 42363 :=
  OptReplay.advanceRup certDb 42362 [(29138,267), (41793,363), (3501,291), (28769,314), (20117,275), (7296,38), (7286,22), (6910,512)] (by decide +kernel)
private theorem r42363 : OptReplay.Span certDb 42363 42364 :=
  OptReplay.advanceRup certDb 42363 [(38277,95), (29138,267), (41793,363), (414,339), (412,355), (26022,75), (41926,3), (38485,91), (1101,19), (7491,330), (7305,42), (3481,323), (37200,26), (38657,99), (37706,11), (27426,59), (7336,102), (37899,107), (7320,66), (6648,35), (42362,259), (42345,6), (23486,78), (31849,127), (25742,111), (17282,118), (34365,512)] (by decide +kernel)
private theorem r42364 : OptReplay.Span certDb 42364 42365 :=
  OptReplay.advanceRup certDb 42364 [(414,339), (412,355), (26022,75), (1101,19), (42363,298), (427,259), (42358,275), (7451,322), (7286,22), (3481,331), (24538,7), (7324,78), (35813,87), (6883,103), (13944,66), (7336,98), (28439,11), (42337,512)] (by decide +kernel)
private theorem r42365 : OptReplay.Span certDb 42365 42366 :=
  OptReplay.advanceRup certDb 42365 [(25949,383), (590,295), (588,327), (414,339), (26022,75), (41926,3), (1063,123), (38485,91), (1101,19), (29138,267), (41793,363), (42361,310), (695,303), (698,279), (38458,287), (21315,366), (4516,359), (4759,335), (4242,271), (42364,15), (7278,10), (37706,27), (27814,35), (37200,43), (31710,94), (7305,298), (427,259), (42358,275), (23445,291), (7451,322), (7286,22), (7296,38), (38928,315), (35810,78), (1152,63), (37786,111), (13979,512)] (by decide +kernel)
private theorem r42366 : OptReplay.Span certDb 42366 42367 :=
  OptReplay.advanceRup certDb 42366 [(590,295), (31812,291), (7296,38), (412,355), (28713,6), (7457,262), (27225,103), (4517,359), (7336,512)] (by decide +kernel)
private theorem r42367 : OptReplay.Span certDb 42367 42368 :=
  OptReplay.advanceRup certDb 42367 [(31812,291), (31789,322), (3481,331), (486,275), (413,347), (28651,363), (590,295), (26022,75), (41926,3), (38485,91), (7305,42), (37200,26), (38657,99), (37706,11), (27426,59), (37899,107), (7320,66), (6648,35), (7296,38), (42366,270), (587,335), (42344,263), (7324,78), (7267,6), (38967,367), (6738,111), (7339,512)] (by decide +kernel)
private theorem r42368 : OptReplay.Span certDb 42368 42369 :=
  OptReplay.advanceRup certDb 42368 [(31812,291), (31789,322), (3481,331), (414,339), (26022,75), (41926,3), (1100,51), (42367,302), (695,311), (4760,335), (4779,263), (13981,86), (7324,78), (7267,6), (37514,512)] (by decide +kernel)
private theorem r42369 : OptReplay.Span certDb 42369 42370 :=
  OptReplay.advanceRup certDb 42369 [(25949,383), (4760,335), (4779,263), (26604,278), (41925,358), (7324,78), (7267,6), (42342,95), (37514,87), (38397,15), (1217,39), (38292,118), (28600,103), (23810,31), (13940,512)] (by decide +kernel)
private theorem r42370 : OptReplay.Span certDb 42370 42371 :=
  OptReplay.advanceRup certDb 42370 [(26561,87), (590,295), (588,327), (7457,270), (587,335), (38967,367), (7324,78), (21315,311), (37511,71), (1109,111), (24172,95), (28600,103), (16618,512)] (by decide +kernel)
private theorem r42371 : OptReplay.Span certDb 42371 42372 :=
  OptReplay.advanceRup certDb 42371 [(25949,383), (590,295), (26022,75), (1063,123), (1100,51), (1217,39), (7296,34), (6648,67), (1096,99), (37816,43), (42370,262), (4517,359), (7336,102), (6897,63), (6705,111), (13979,512)] (by decide +kernel)
private theorem r42372 : OptReplay.Span certDb 42372 42373 :=
  OptReplay.advanceRup certDb 42372 [(1101,19), (486,275), (41926,3), (35372,259), (412,355), (414,339), (31812,291), (413,347), (28651,363), (3490,315), (3494,299), (42368,46), (31789,322), (3481,331), (1100,51), (1063,123), (26022,75), (33363,283), (42369,303), (42371,7), (7267,262), (4781,279), (7286,22), (25949,383), (590,295), (588,327), (7296,34), (6648,67), (1096,99), (37816,43), (13944,86), (42346,94), (42023,111), (37117,63), (13979,512)] (by decide +kernel)
private theorem r42373 : OptReplay.Span certDb 42373 42374 :=
  OptReplay.advanceRup certDb 42373 [(588,327), (414,339), (412,355), (413,347), (26022,75), (41926,3), (1063,123), (1100,51), (1101,19), (486,275), (31812,291), (28651,363), (3490,315), (35372,259), (3494,299), (31789,322), (42368,46), (33363,283), (3481,331), (42369,303), (42371,7), (7267,262), (4781,279), (7286,22), (42372,38), (37878,95), (36784,87), (42346,98), (13944,66), (42337,10), (28439,512)] (by decide +kernel)
private theorem r42374 : OptReplay.Span certDb 42374 42375 :=
  OptReplay.advanceRup certDb 42374 [(41926,3), (7267,262), (4781,279), (42373,307), (42365,46), (29138,267), (588,327), (414,339), (413,347), (26022,75), (1100,51), (1101,19), (42337,10), (38657,27), (28439,67), (13944,86), (1172,55), (1169,79), (7312,310), (38458,287), (4759,335), (7324,330), (3481,323), (7319,70), (38791,15), (24611,95), (13956,512)] (by decide +kernel)
private theorem r42375 : OptReplay.Span certDb 42375 42376 :=
  OptReplay.advanceRup certDb 42375 [(42373,307), (29138,267), (41793,363), (42365,46), (412,355), (26022,75), (41926,3), (1063,123), (1100,51), (7267,262), (4517,359), (42344,271), (42374,99), (7270,26), (7336,102), (37706,11), (7278,14), (38968,111), (38397,79), (37778,55), (6891,71), (7312,310), (4759,335), (7324,330), (13987,322), (3481,512)] (by decide +kernel)
private theorem r42376 : OptReplay.Span certDb 42376 42377 :=
  OptReplay.advanceRup certDb 42376 [(698,279), (21315,366), (4516,359), (7286,22), (4242,271), (42347,94), (7278,14), (27699,512)] (by decide +kernel)
private theorem r42377 : OptReplay.Span certDb 42377 42378 :=
  OptReplay.advanceRup certDb 42377 [(41926,3), (1063,123), (7270,26), (37706,11), (27426,59), (588,327), (26022,75), (38485,91), (1100,51), (1101,19), (42376,311), (7312,54), (22816,367), (1212,39), (23493,111), (1172,87), (7507,358), (7339,106), (41829,127), (4517,263), (6585,67), (37899,43), (7319,70), (42086,23), (7286,278), (38057,95), (37743,14), (7330,118), (42159,512)] (by decide +kernel)
private theorem r42378 : OptReplay.Span certDb 42378 42379 :=
  OptReplay.advanceRup certDb 42378 [(41926,3), (1063,123), (1100,51), (7270,26), (37706,11), (42377,334), (4759,311), (587,271), (4510,359), (7312,54), (7278,14), (7336,102), (37778,512)] (by decide +kernel)
private theorem r42379 : OptReplay.Span certDb 42379 42380 :=
  OptReplay.advanceRup certDb 42379 [(42373,307), (29138,267), (41793,363), (42365,46), (590,295), (588,327), (412,355), (1100,51), (1101,19), (42375,258), (3489,323), (427,299), (3501,291), (28769,314), (20117,275), (42378,98), (42337,10), (1096,35), (28439,67), (7296,38), (7319,70), (38694,23), (1212,55), (7286,278), (7312,310), (698,512)] (by decide +kernel)
private theorem r42380 : OptReplay.Span certDb 42380 42381 :=
  OptReplay.advanceRup certDb 42380 [(1217,39), (40678,63), (6997,95), (42174,512)] (by decide +kernel)
private theorem r42381 : OptReplay.Span certDb 42381 42382 :=
  OptReplay.advanceRup certDb 42381 [(42380,71), (1217,39), (36206,118), (7300,62), (37852,55), (6897,103), (7312,310), (7336,358), (4516,512)] (by decide +kernel)
private theorem r42382 : OptReplay.Span certDb 42382 42383 :=
  OptReplay.advanceRup certDb 42382 [(42373,307), (42365,46), (42379,6), (42380,71), (29138,267), (41793,363), (25949,383), (588,327), (414,339), (412,355), (41926,3), (1063,123), (1100,51), (1101,19), (7504,330), (7319,66), (37962,283), (28439,11), (6585,107), (42337,99), (42381,94), (26555,15), (7014,31), (7278,270), (42344,263), (38967,367), (13940,102), (7339,110), (6705,512)] (by decide +kernel)
private theorem r42383 : OptReplay.Span certDb 42383 42384 :=
  OptReplay.advanceRup certDb 42383 [(412,355), (26022,75), (41926,3), (1063,123), (1100,51), (1101,19), (588,327), (590,295), (42373,307), (29138,267), (42365,46), (42379,6), (1217,39), (42382,322), (3481,331), (3487,291), (7296,34), (6648,67), (27814,11), (1096,99), (37816,43), (42381,94), (26555,15), (6531,119), (7278,270), (587,335), (42344,263), (7324,78), (42226,23), (23484,512)] (by decide +kernel)
private theorem r42384 : OptReplay.Span certDb 42384 42385 :=
  OptReplay.advanceRup certDb 42384 [(29138,267), (3487,291), (41926,3), (42037,295), (413,347), (3481,331), (7464,282), (7278,270), (1100,51), (13938,302), (695,311), (665,335), (7312,54), (42357,512)] (by decide +kernel)
private theorem r42385 : OptReplay.Span certDb 42385 42386 :=
  OptReplay.advanceRup certDb 42385 [(34704,311), (755,279), (7312,54), (7286,22), (37881,512)] (by decide +kernel)
private theorem r42386 : OptReplay.Span certDb 42386 42387 :=
  OptReplay.advanceRup certDb 42386 [(29138,267), (38485,91), (413,347), (42383,351), (7333,94), (26555,15), (41926,3), (1063,123), (7270,26), (37706,11), (7278,270), (27426,59), (26561,87), (1217,39), (414,339), (412,355), (26022,75), (1100,51), (1101,19), (3481,331), (3487,291), (24076,275), (42385,263), (42384,42), (37899,107), (7320,66), (6648,35), (7296,294), (696,311), (7312,54), (37881,23), (1185,79), (37779,103), (37777,512)] (by decide +kernel)
private theorem r42387 : OptReplay.Span certDb 42387 42388 :=
  OptReplay.advanceRup certDb 42387 [(7333,94), (7014,31), (26555,15), (37881,23), (1185,79), (37779,103), (7336,358), (13940,382), (3272,335), (38466,287), (16572,512)] (by decide +kernel)
private theorem r42388 : OptReplay.Span certDb 42388 42389 :=
  OptReplay.advanceRup certDb 42388 [(38485,91), (7333,94), (26555,15), (41926,3), (1063,123), (7270,26), (37706,11), (7278,270), (7014,31), (6531,119), (42380,71), (1217,39), (26022,75), (1100,51), (42387,55), (7312,310), (7299,102), (38458,287), (4242,367), (6897,63), (6705,111), (7339,106), (7288,22), (6585,67), (37959,79), (7319,326), (16572,334), (23667,512)] (by decide +kernel)
private theorem r42389 : OptReplay.Span certDb 42389 42390 :=
  OptReplay.advanceRup certDb 42389 [(38485,91), (413,347), (42383,351), (7333,94), (26555,15), (42380,71), (29138,267), (41793,363), (414,339), (412,355), (41926,3), (1063,123), (1100,51), (1101,19), (7270,26), (37706,11), (7278,270), (42386,323), (7504,330), (37962,283), (42388,262), (34704,311), (739,295), (42385,274), (7312,54), (3492,315), (1200,63), (37881,23), (13969,34), (37779,103), (6648,67), (7336,358), (7319,326), (24431,512)] (by decide +kernel)
private theorem r42390 : OptReplay.Span certDb 42390 42391 :=
  OptReplay.advanceRup certDb 42390 [(414,339), (412,355), (3481,323), (37962,283), (7319,326), (7291,286), (38068,303), (40694,512)] (by decide +kernel)
private theorem r42391 : OptReplay.Span certDb 42391 42392 :=
  OptReplay.advanceRup certDb 42391 [(42380,71), (29138,267), (41793,363), (414,339), (412,355), (413,347), (7312,54), (1200,63), (37881,23), (37779,103), (42390,331), (7504,322), (7491,298), (24076,275), (38928,315), (7286,278), (13961,286), (25388,512)] (by decide +kernel)
private theorem r42392 : OptReplay.Span certDb 42392 42393 :=
  OptReplay.advanceRup certDb 42392 [(38458,287), (696,295), (7291,282), (7296,290), (3502,275), (23445,512)] (by decide +kernel)
private theorem r42393 : OptReplay.Span certDb 42393 42394 :=
  OptReplay.advanceRup certDb 42393 [(7291,282), (426,315), (3502,275), (13961,512)] (by decide +kernel)
private theorem r42394 : OptReplay.Span certDb 42394 42395 :=
  OptReplay.advanceRup certDb 42394 [(38485,91), (413,347), (42383,351), (7333,94), (412,355), (26022,75), (41926,3), (1063,123), (1100,51), (1101,19), (1217,39), (7014,31), (42389,98), (42337,10), (1096,35), (38657,27), (28439,67), (42392,311), (7312,54), (42391,263), (1200,63), (37881,23), (37779,103), (42393,286), (38466,383), (34772,279), (13940,282), (7286,274), (3502,512)] (by decide +kernel)
private theorem r42395 : OptReplay.Span certDb 42395 42396 :=
  OptReplay.advanceRup certDb 42395 [(7267,258), (13938,290), (3501,512)] (by decide +kernel)
private theorem r42396 : OptReplay.Span certDb 42396 42397 :=
  OptReplay.advanceRup certDb 42396 [(41793,363), (42383,351), (41926,3), (1101,19), (42337,10), (1096,35), (36817,107), (28439,67), (6623,43), (7339,366), (510,303), (42395,262), (4244,295), (23632,327), (7296,290), (7319,322), (3487,512)] (by decide +kernel)
private theorem r42397 : OptReplay.Span certDb 42397 42398 :=
  OptReplay.advanceRup certDb 42397 [(41793,363), (38485,91), (413,347), (42383,351), (7333,94), (414,339), (412,355), (1063,123), (1101,19), (3487,323), (3501,259), (40806,315), (28378,34), (6648,67), (37816,43), (42112,383), (13979,512)] (by decide +kernel)
private theorem r42398 : OptReplay.Span certDb 42398 42399 :=
  OptReplay.advanceRup certDb 42398 [(35988,383), (41704,512)] (by decide +kernel)
private theorem r42399 : OptReplay.Span certDb 42399 42400 :=
  OptReplay.advanceRup certDb 42399 [(38485,91), (413,347), (42383,351), (7333,94), (37707,15), (41926,3), (1063,123), (42396,99), (7270,26), (37706,11), (7278,270), (414,339), (1101,19), (755,279), (729,303), (739,295), (42397,291), (7296,34), (6648,67), (42398,327), (7319,322), (13944,258), (3489,512)] (by decide +kernel)
private theorem r42400 : OptReplay.Span certDb 42400 42401 :=
  OptReplay.advanceRup certDb 42400 [(37707,15), (37706,11), (7278,270), (38055,119), (23493,111), (7281,22), (1172,87), (41829,127), (42086,71), (1212,39), (32039,34), (37816,43), (38057,279), (16542,342), (7319,326), (37209,512)] (by decide +kernel)
private theorem r42401 : OptReplay.Span certDb 42401 42402 :=
  OptReplay.advanceRup certDb 42401 [(42394,7), (29138,267), (41793,363), (38485,91), (413,347), (42383,351), (7333,94), (414,339), (41926,3), (1063,123), (1100,51), (1101,19), (7312,54), (1200,63), (1212,39), (23493,111), (1172,87), (41829,127), (37707,15), (38055,119), (7281,22), (42086,71), (23654,102), (42396,99), (27426,59), (7270,26), (37706,11), (7278,270), (42399,263), (7267,258), (3489,323), (3501,291), (24153,275), (42400,66), (6585,107), (6648,35), (7339,366), (7296,294), (511,279), (20210,286), (24362,342), (23774,512)] (by decide +kernel)
private theorem r42402 : OptReplay.Span certDb 42402 42403 :=
  OptReplay.advanceRup certDb 42402 [(696,295), (698,279), (695,303), (38485,91), (413,347), (42383,351), (7333,94), (414,339), (41926,3), (1101,19), (7267,258), (7457,270), (3489,323), (3501,291), (24153,275), (7286,22), (37878,39), (7296,34), (6648,67), (37816,43), (42395,14), (7207,71), (40688,87), (16542,342), (7319,326), (4524,359), (23657,512)] (by decide +kernel)
private theorem r42403 : OptReplay.Span certDb 42403 42404 :=
  OptReplay.advanceRup certDb 42403 [(29138,267), (41793,363), (414,339), (412,355), (7504,330), (7319,70), (37962,283), (1151,39), (39725,15), (24611,87), (7278,10), (13944,258), (35067,107), (37706,27), (27814,35), (3501,291), (42187,512)] (by decide +kernel)
private theorem r42404 : OptReplay.Span certDb 42404 42405 :=
  OptReplay.advanceRup certDb 42404 [(42401,310), (698,279), (42383,351), (29138,267), (42394,7), (42402,262), (42173,367), (34704,271), (7468,374), (695,303), (23212,334), (3822,327), (3330,383), (696,295), (41793,363), (38485,91), (413,347), (7333,94), (414,339), (41926,3), (1063,123), (1100,51), (1101,19), (42403,322), (3481,331), (3489,259), (3487,291), (7491,298), (24076,275), (13944,86), (38928,315), (7286,22), (40688,15), (36784,39), (35467,111), (24611,71), (37117,63), (13979,42), (7296,34), (7339,106), (42396,99), (36790,59), (37899,512)] (by decide +kernel)
private theorem r42405 : OptReplay.Span certDb 42405 42406 :=
  OptReplay.advanceRup certDb 42405 [(29138,267), (41793,363), (42383,351), (42394,7), (42401,310), (42402,262), (42173,367), (34704,271), (42404,66), (28439,11), (6585,107), (7278,14), (7339,110), (38968,512)] (by decide +kernel)
private theorem r42406 : OptReplay.Span certDb 42406 42407 :=
  OptReplay.advanceRup certDb 42406 [(42005,127), (38277,15), (7271,38), (28591,86), (33582,30), (6974,512)] (by decide +kernel)
private theorem r42407 : OptReplay.Span certDb 42407 42408 :=
  OptReplay.advanceRup certDb 42407 [(38485,91), (413,347), (42383,351), (7333,94), (42405,47), (38277,15), (29138,267), (41793,363), (414,339), (412,355), (26022,75), (1063,123), (1100,51), (1101,19), (31686,59), (28439,11), (6585,107), (6648,35), (42337,99), (7278,270), (34704,311), (729,303), (739,295), (7312,54), (42005,127), (42406,6), (38304,39), (7296,290), (3487,323), (3501,259), (23445,274), (40806,315), (42358,299), (28378,103), (7336,358), (4186,367), (383,383), (34123,375), (16612,62), (22428,335), (24036,512)] (by decide +kernel)
private theorem r42408 : OptReplay.Span certDb 42408 42409 :=
  OptReplay.advanceRup certDb 42408 [(26022,75), (41926,3), (1101,19), (7320,98), (36311,35), (42337,10), (6623,43), (7296,290), (7305,298), (23445,274), (42358,512)] (by decide +kernel)
private theorem r42409 : OptReplay.Span certDb 42409 42410 :=
  OptReplay.advanceRup certDb 42409 [(1100,51), (7312,54), (38304,39), (414,339), (412,355), (26022,75), (38485,91), (1101,19), (755,279), (729,303), (739,295), (42408,106), (6586,59), (37899,43), (19510,99), (7305,298), (427,259), (42358,275), (7451,322), (7286,22), (3481,331), (1175,87), (37959,79), (6904,103), (7324,334), (16604,342), (7336,358), (4523,512)] (by decide +kernel)
private theorem r42410 : OptReplay.Span certDb 42410 42411 :=
  OptReplay.advanceRup certDb 42410 [(38485,91), (413,347), (42383,351), (7333,94), (38304,39), (414,339), (412,355), (1101,19), (42408,294), (7305,298), (681,327), (4244,367), (5261,279), (427,259), (42358,275), (7451,322), (7286,22), (3481,331), (37959,79), (6904,103), (13985,512)] (by decide +kernel)
private theorem r42411 : OptReplay.Span certDb 42411 42412 :=
  OptReplay.advanceRup certDb 42411 [(38485,91), (413,347), (42383,351), (7333,94), (38304,39), (42407,67), (42405,47), (38277,15), (29138,267), (41793,363), (26022,75), (41926,3), (1063,123), (1100,51), (1101,19), (7312,54), (42409,271), (7278,10), (35067,107), (37706,27), (27814,35), (37200,43), (7287,58), (42410,302), (32175,295), (510,367), (5255,287), (7296,290), (36255,327), (3487,323), (23445,274), (38486,282), (3502,512)] (by decide +kernel)
private theorem r42412 : OptReplay.Span certDb 42412 42413 :=
  OptReplay.advanceRup certDb 42412 [(42407,67), (38485,91), (413,347), (42383,351), (7333,94), (42405,47), (38277,15), (29138,267), (38304,39), (42411,310), (695,303), (696,295), (34704,271), (42408,106), (7278,10), (35067,512)] (by decide +kernel)
private theorem r42413 : OptReplay.Span certDb 42413 42414 :=
  OptReplay.advanceRup certDb 42413 [(38485,91), (413,347), (42383,351), (7333,94), (42405,47), (38277,15), (29138,267), (41793,363), (412,355), (41926,3), (1063,123), (1100,51), (1101,19), (42407,67), (42412,7), (7271,38), (42406,55), (41374,103), (7312,310), (698,279), (38458,287), (42173,367), (34704,271), (7469,334), (7468,374), (7278,10), (3822,327), (42403,322), (35067,107), (3481,331), (7339,110), (13985,78), (23639,512)] (by decide +kernel)
private theorem r42414 : OptReplay.Span certDb 42414 42415 :=
  OptReplay.advanceRup certDb 42414 [(42413,263), (42405,47), (29138,267), (41793,363), (38485,91), (413,347), (42383,351), (7333,94), (26022,75), (41926,3), (1100,51), (42406,55), (7267,258), (7312,310), (427,299), (28769,314), (695,303), (696,295), (7305,42), (7457,270), (37200,26), (4242,367), (38657,99), (37706,11), (27426,59), (40860,106), (37899,512)] (by decide +kernel)
private theorem r42415 : OptReplay.Span certDb 42415 42416 :=
  OptReplay.advanceRup certDb 42415 [(13938,290), (7305,298), (23445,274), (42358,512)] (by decide +kernel)
private theorem r42416 : OptReplay.Span certDb 42416 42417 :=
  OptReplay.advanceRup certDb 42416 [(38485,91), (413,347), (42383,351), (7333,94), (42414,6), (38304,39), (42413,263), (42405,47), (38277,15), (29138,267), (41926,3), (1100,51), (6586,59), (6585,67), (35067,11), (37899,43), (7278,270), (42384,323), (42415,302), (695,311), (23649,342), (34120,375), (7312,54), (36291,327), (7319,70), (40678,63), (42175,31), (40846,512)] (by decide +kernel)
private theorem r42417 : OptReplay.Span certDb 42417 42418 :=
  OptReplay.advanceRup certDb 42417 [(699,295), (413,347), (7333,94), (38304,39), (412,355), (7307,58), (37271,27), (23289,35), (7296,290), (3487,323), (3501,259), (23445,274), (33400,315), (3502,283), (28378,103), (38068,30), (34111,63), (42175,71), (13969,512)] (by decide +kernel)
private theorem r42418 : OptReplay.Span certDb 42418 42419 :=
  OptReplay.advanceRup certDb 42418 [(1100,51), (7312,54), (42416,107), (38485,91), (413,347), (42383,351), (7333,94), (42414,6), (38304,39), (42405,47), (38277,15), (29138,267), (41793,363), (414,339), (26022,75), (41926,3), (1063,123), (510,367), (699,295), (7339,110), (42417,42), (37200,26), (38657,99), (37706,11), (7320,66), (7278,270), (6648,35), (665,335), (7296,290), (3487,323), (3501,259), (23445,274), (33400,315), (42358,299), (28366,87), (13981,512)] (by decide +kernel)
private theorem r42419 : OptReplay.Span certDb 42419 42420 :=
  OptReplay.advanceRup certDb 42419 [(7339,110), (28366,87), (13981,334), (28685,383), (16612,62), (13940,30), (32550,512)] (by decide +kernel)
private theorem r42420 : OptReplay.Span certDb 42420 42421 :=
  OptReplay.advanceRup certDb 42420 [(40848,127), (28378,103), (7336,358), (42419,366), (507,335), (41437,383), (13981,86), (13940,30), (33939,512)] (by decide +kernel)
private theorem r42421 : OptReplay.Span certDb 42421 42422 :=
  OptReplay.advanceRup certDb 42421 [(20210,286), (23773,512)] (by decide +kernel)
private theorem r42422 : OptReplay.Span certDb 42422 42423 :=
  OptReplay.advanceRup certDb 42422 [(7496,342), (23432,103), (13981,86), (37822,30), (33939,512)] (by decide +kernel)
private theorem r42423 : OptReplay.Span certDb 42423 42424 :=
  OptReplay.advanceRup certDb 42423 [(414,339), (412,355), (7504,330), (37962,283), (413,347), (7333,94), (3492,315), (42358,299), (42420,294), (42421,367), (7339,110), (42422,334), (5092,279), (27371,343), (28382,512)] (by decide +kernel)
private theorem r42424 : OptReplay.Span certDb 42424 42425 :=
  OptReplay.advanceRup certDb 42424 [(413,347), (7333,94), (38304,39), (414,339), (412,355), (7504,330), (37962,283), (42423,275), (23445,291), (7451,258), (7296,294), (427,299), (42421,367), (7339,110), (42422,334), (5092,279), (27371,343), (28382,512)] (by decide +kernel)
private theorem r42425 : OptReplay.Span certDb 42425 42426 :=
  OptReplay.advanceRup certDb 42425 [(42421,367), (5092,279), (27371,343), (28382,512)] (by decide +kernel)
private theorem r42426 : OptReplay.Span certDb 42426 42427 :=
  OptReplay.advanceRup certDb 42426 [(42416,107), (38485,91), (413,347), (42383,351), (7333,94), (42414,6), (38304,39), (42413,263), (42405,47), (38277,15), (29138,267), (41793,363), (414,339), (26022,75), (41926,3), (1063,123), (1100,51), (1101,19), (7312,54), (42418,303), (42415,42), (37200,26), (38657,99), (37706,11), (27426,59), (7320,66), (7278,270), (6648,35), (42424,322), (3481,331), (3487,291), (24076,275), (7296,294), (42421,367), (7339,110), (42425,335), (32351,279), (7324,78), (7286,22), (6716,512)] (by decide +kernel)
private theorem r42427 : OptReplay.Span certDb 42427 42428 :=
  OptReplay.advanceRup certDb 42427 [(695,303), (696,295), (7457,270), (4242,367), (7336,358), (3277,383), (16612,62), (13940,30), (32550,512)] (by decide +kernel)
private theorem r42428 : OptReplay.Span certDb 42428 42429 :=
  OptReplay.advanceRup certDb 42428 [(38485,91), (413,347), (42383,351), (7333,94), (412,355), (26022,75), (41926,3), (1063,123), (29138,267), (41793,363), (42405,47), (38277,15), (42413,263), (42414,6), (38304,39), (40848,127), (42416,107), (42426,310), (695,303), (696,295), (42415,42), (42408,66), (7457,270), (37200,26), (31686,59), (28439,11), (6648,35), (4242,367), (38657,99), (40860,315), (7296,290), (7339,110), (3487,323), (23445,274), (3502,283), (42358,299), (42427,102), (1135,31), (23547,63), (28378,55), (38488,512)] (by decide +kernel)
private theorem r42429 : OptReplay.Span certDb 42429 42430 :=
  OptReplay.advanceRup certDb 42429 [(695,303), (26022,75), (41926,3), (38485,91), (34843,7), (41374,103), (37878,47), (7267,262), (7305,42), (4550,359), (37200,26), (7336,98), (38657,512)] (by decide +kernel)
private theorem r42430 : OptReplay.Span certDb 42430 42431 :=
  OptReplay.advanceRup certDb 42430 [(38458,287), (698,279), (42173,367), (34704,271), (7469,334), (7468,374), (13952,78), (3822,327), (42338,512)] (by decide +kernel)
private theorem r42431 : OptReplay.Span certDb 42431 42432 :=
  OptReplay.advanceRup certDb 42431 [(42428,306), (31812,291), (31789,322), (3481,331), (35372,259), (486,275), (413,347), (28651,363), (3494,299), (33363,283), (3490,315), (38485,91), (42383,351), (7333,94), (412,355), (26022,75), (41926,3), (1063,123), (1100,51), (1101,19), (695,303), (698,279), (696,295), (7286,22), (42429,39), (7296,34), (6648,67), (27814,11), (1096,99), (23289,59), (37816,43), (36152,383), (7305,46), (31823,31), (42430,263), (7267,6), (7006,63), (23809,111), (13979,512)] (by decide +kernel)
private theorem r42432 : OptReplay.Span certDb 42432 42433 :=
  OptReplay.advanceRup certDb 42432 [(7014,31), (37959,79), (7006,63), (23809,111), (7324,334), (13952,270), (13979,382), (41461,512)] (by decide +kernel)
private theorem r42433 : OptReplay.Span certDb 42433 42434 :=
  OptReplay.advanceRup certDb 42433 [(7305,46), (6531,119), (7014,31), (42432,23), (23484,79), (7286,278), (7324,334), (13952,270), (5092,512)] (by decide +kernel)
private theorem r42434 : OptReplay.Span certDb 42434 42435 :=
  OptReplay.advanceRup certDb 42434 [(34772,287), (5256,271), (5089,335), (7469,512)] (by decide +kernel)
private theorem r42435 : OptReplay.Span certDb 42435 42436 :=
  OptReplay.advanceRup certDb 42435 [(42433,302), (42434,279), (7286,22), (1225,31), (37959,79), (7324,334), (13952,270), (665,512)] (by decide +kernel)
private theorem r42436 : OptReplay.Span certDb 42436 42437 :=
  OptReplay.advanceRup certDb 42436 [(7267,262), (510,367), (42434,279), (4552,359), (729,271), (36255,327), (7286,22), (7336,102), (42338,79), (13944,86), (6876,31), (13952,512)] (by decide +kernel)
private theorem r42437 : OptReplay.Span certDb 42437 42438 :=
  OptReplay.advanceRup certDb 42437 [(35813,87), (1109,111), (40102,119), (39519,63), (42112,383), (13979,512)] (by decide +kernel)
private theorem r42438 : OptReplay.Span certDb 42438 42439 :=
  OptReplay.advanceRup certDb 42438 [(20164,87), (31823,382), (42112,512)] (by decide +kernel)
private theorem r42439 : OptReplay.Span certDb 42439 42440 :=
  OptReplay.advanceRup certDb 42439 [(7305,46), (42435,7), (7286,22), (37878,39), (42437,79), (7324,334), (42438,31), (13952,270), (42398,327), (32220,383), (13944,86), (35467,111), (37117,63), (13979,512)] (by decide +kernel)
private theorem r42440 : OptReplay.Span certDb 42440 42441 :=
  OptReplay.advanceRup certDb 42440 [(42431,311), (42428,306), (31812,291), (31789,322), (3481,331), (35372,259), (486,275), (413,347), (28651,363), (3494,299), (33363,283), (3490,315), (38485,91), (42383,351), (7333,94), (414,339), (412,355), (26022,75), (41926,3), (1063,123), (1100,51), (1101,19), (6648,67), (27814,11), (1096,99), (23289,59), (37816,43), (42435,7), (7267,262), (42436,303), (42439,278), (755,271), (3334,383), (682,327), (31823,31), (42343,79), (13952,512)] (by decide +kernel)
private theorem r42441 : OptReplay.Span certDb 42441 42442 :=
  OptReplay.advanceRup certDb 42441 [(25388,279), (18506,334), (5090,295), (7286,22), (7296,38), (37878,512)] (by decide +kernel)
private theorem r42442 : OptReplay.Span certDb 42442 42443 :=
  OptReplay.advanceRup certDb 42442 [(41926,3), (7267,262), (1063,123), (1100,51), (1101,19), (7268,10), (7305,46), (28439,67), (37706,27), (42441,287), (7291,30), (32550,63), (42438,38), (13961,22), (37878,512)] (by decide +kernel)
private theorem r42443 : OptReplay.Span certDb 42443 42444 :=
  OptReplay.advanceRup certDb 42443 [(40357,111), (35810,39), (7339,366), (7296,294), (4244,512)] (by decide +kernel)
private theorem r42444 : OptReplay.Span certDb 42444 42445 :=
  OptReplay.advanceRup certDb 42444 [(7286,278), (755,271), (5261,295), (40021,39), (7296,512)] (by decide +kernel)
private theorem r42445 : OptReplay.Span certDb 42445 42446 :=
  OptReplay.advanceRup certDb 42445 [(1148,79), (42443,512)] (by decide +kernel)
private theorem r42446 : OptReplay.Span certDb 42446 42447 :=
  OptReplay.advanceRup certDb 42446 [(13952,270), (35810,39), (739,295), (7296,512)] (by decide +kernel)
private theorem r42447 : OptReplay.Span certDb 42447 42448 :=
  OptReplay.advanceRup certDb 42447 [(26022,75), (41926,3), (38485,91), (1101,19), (37200,26), (38657,99), (37706,11), (27426,59), (37899,107), (42444,22), (42445,31), (42446,78), (6716,111), (7339,366), (4244,295), (4186,359), (7296,38), (7336,102), (41374,512)] (by decide +kernel)
private theorem r42448 : OptReplay.Span certDb 42448 42449 :=
  OptReplay.advanceRup certDb 42448 [(41926,3), (38485,91), (1101,19), (7267,262), (42447,43), (7268,10), (42442,302), (35067,107), (37706,27), (510,367), (42434,279), (5255,287), (7339,110), (7286,22), (7291,30), (40357,512)] (by decide +kernel)
private theorem r42449 : OptReplay.Span certDb 42449 42450 :=
  OptReplay.advanceRup certDb 42449 [(1148,79), (7014,47), (1135,103), (33939,87), (1225,23), (7324,334), (7305,42), (7286,278), (37775,27), (37200,512)] (by decide +kernel)
private theorem r42450 : OptReplay.Span certDb 42450 42451 :=
  OptReplay.advanceRup certDb 42450 [(26022,75), (38485,91), (34772,287), (4554,359), (4959,343), (7291,26), (25252,271), (38657,99), (37706,11), (31082,103), (7336,512)] (by decide +kernel)
private theorem r42451 : OptReplay.Span certDb 42451 42452 :=
  OptReplay.advanceRup certDb 42451 [(26022,75), (41926,3), (38485,91), (1101,19), (413,347), (412,355), (414,339), (42383,351), (7333,94), (42428,306), (486,275), (31812,291), (28651,363), (3490,315), (35372,259), (3494,299), (31789,322), (33363,283), (3481,331), (42431,311), (42440,35), (42448,6), (38304,39), (7296,294), (699,303), (42449,31), (42450,279), (7286,22), (37959,79), (7324,334), (42425,271), (5090,287), (13952,10), (7291,26), (37706,512)] (by decide +kernel)
private theorem r42452 : OptReplay.Span certDb 42452 42453 :=
  OptReplay.advanceRup certDb 42452 [(696,311), (699,303), (3308,343), (7496,334), (38466,287), (32578,266), (33363,283), (32584,331), (7291,26), (38813,10), (37706,512)] (by decide +kernel)
private theorem r42453 : OptReplay.Span certDb 42453 42454 :=
  OptReplay.advanceRup certDb 42453 [(26022,75), (1100,51), (38657,99), (37706,11), (7278,266), (36068,307), (37809,355), (7312,54), (7336,102), (6904,512)] (by decide +kernel)
private theorem r42454 : OptReplay.Span certDb 42454 42455 :=
  OptReplay.advanceRup certDb 42454 [(26022,75), (41926,3), (38485,91), (1100,51), (1101,19), (37200,43), (7287,58), (7291,282), (13938,266), (31686,67), (6586,107), (25079,307), (674,331), (39995,315), (25706,355), (13985,102), (7312,54), (6904,512)] (by decide +kernel)
private theorem r42455 : OptReplay.Span certDb 42455 42456 :=
  OptReplay.advanceRup certDb 42455 [(37959,79), (42451,379), (1063,123), (40848,127), (7345,382), (38466,287), (38304,39), (26555,15), (38485,91), (7296,294), (696,311), (699,303), (3332,263), (3278,359), (3308,343), (20210,367), (20197,327), (7496,334), (42425,271), (42454,26), (37706,11), (42453,299), (7278,266), (42452,362), (477,512)] (by decide +kernel)
private theorem r42456 : OptReplay.Span certDb 42456 42457 :=
  OptReplay.advanceRup certDb 42456 [(42451,379), (36797,355), (7452,282), (24654,267), (33400,315), (26022,75), (38485,91), (32578,362), (25702,338), (23116,323), (3967,331), (13969,294), (7324,334), (696,311), (28617,327), (42425,271), (7319,66), (7278,10), (28439,512)] (by decide +kernel)
private theorem r42457 : OptReplay.Span certDb 42457 42458 :=
  OptReplay.advanceRup certDb 42457 [(42451,379), (1063,123), (40848,127), (7345,382), (25949,351), (38466,287), (26555,15), (26022,75), (41926,3), (38485,91), (1100,51), (1175,87), (1195,71), (37959,79), (7006,63), (42455,290), (36797,355), (31812,307), (33400,315), (7452,282), (42456,298), (38041,322), (23802,339), (4043,331), (7324,334), (3320,311), (41461,271), (3301,343), (3272,359), (7312,54), (42453,27), (6904,103), (37881,47), (37200,43), (16554,262), (16604,302), (391,512)] (by decide +kernel)
private theorem r42458 : OptReplay.Span certDb 42458 42459 :=
  OptReplay.advanceRup certDb 42458 [(38485,91), (1100,51), (36797,355), (33400,315), (733,267), (38041,322), (7278,10), (4043,331), (28439,67), (35067,107), (37706,27), (13985,102), (13961,62), (36313,512)] (by decide +kernel)
private theorem r42459 : OptReplay.Span certDb 42459 42460 :=
  OptReplay.advanceRup certDb 42459 [(37200,43), (7291,282), (16554,354), (13938,266), (25706,512)] (by decide +kernel)
private theorem r42460 : OptReplay.Span certDb 42460 42461 :=
  OptReplay.advanceRup certDb 42460 [(1063,123), (7345,382), (38466,287), (26022,75), (41926,3), (38485,91), (42459,26), (38657,99), (37706,11), (7336,354), (7278,266), (38813,282), (25706,512)] (by decide +kernel)
private theorem r42461 : OptReplay.Span certDb 42461 42462 :=
  OptReplay.advanceRup certDb 42461 [(7268,42), (34944,451), (42128,411), (26809,443), (37179,402), (1245,444), (20260,421), (24358,509), (1239,418), (2593,483), (1257,484), (8876,388), (2264,512)] (by decide +kernel)
private theorem r42462 : OptReplay.Span certDb 42462 42463 :=
  OptReplay.advanceRup certDb 42462 [(1033,137), (1029,169), (7359,140), (7390,172), (1025,512)] (by decide +kernel)
private theorem r42463 : OptReplay.Span certDb 42463 42464 :=
  OptReplay.advanceRup certDb 42463 [(42167,205), (1008,189), (1249,206), (1246,190), (40418,512)] (by decide +kernel)
private theorem r42464 : OptReplay.Span certDb 42464 42465 :=
  OptReplay.advanceRup certDb 42464 [(1249,206), (7415,200), (950,215), (968,209), (7420,512)] (by decide +kernel)
private theorem r42465 : OptReplay.Span certDb 42465 42466 :=
  OptReplay.advanceRup certDb 42465 [(40418,191), (950,215), (1246,188), (1252,212), (6117,512)] (by decide +kernel)
private theorem r42466 : OptReplay.Span certDb 42466 42467 :=
  OptReplay.advanceRup certDb 42466 [(957,197), (6117,189), (5684,245), (33359,247), (1264,512)] (by decide +kernel)
private theorem r42467 : OptReplay.Span certDb 42467 42468 :=
  OptReplay.advanceRup certDb 42467 [(278,449), (37473,481), (7566,512)] (by decide +kernel)
private theorem r42468 : OptReplay.Span certDb 42468 42469 :=
  OptReplay.advanceRup certDb 42468 [(1243,174), (40418,191), (950,215), (1246,188), (34999,252), (1252,212), (5461,512)] (by decide +kernel)
private theorem r42469 : OptReplay.Span certDb 42469 42470 :=
  OptReplay.advanceRup certDb 42469 [(1002,191), (17517,238), (21632,223), (37319,512)] (by decide +kernel)
private theorem r42470 : OptReplay.Span certDb 42470 42471 :=
  OptReplay.advanceRup certDb 42470 [(958,181), (926,221), (6119,149), (5455,253), (6118,157), (1234,150), (42469,172), (959,512)] (by decide +kernel)
private theorem r42471 : OptReplay.Span certDb 42471 42472 :=
  OptReplay.advanceRup certDb 42471 [(1252,214), (5619,247), (6115,151), (6032,223), (1264,244), (8904,252), (1234,148), (5406,512)] (by decide +kernel)
private theorem r42472 : OptReplay.Span certDb 42472 42473 :=
  OptReplay.advanceRup certDb 42472 [(1002,191), (1246,188), (42471,212), (39406,157), (42470,205), (1237,158), (1249,206), (6161,512)] (by decide +kernel)
private theorem r42473 : OptReplay.Span certDb 42473 42474 :=
  OptReplay.advanceRup certDb 42473 [(42472,175), (1243,172), (37544,229), (7288,54), (1249,206), (40354,156), (41396,199), (39419,158), (40094,247), (918,223), (6160,191), (1264,244), (1246,188), (39406,213), (33782,512)] (by decide +kernel)
private theorem r42474 : OptReplay.Span certDb 42474 42475 :=
  OptReplay.advanceRup certDb 42474 [(37544,229), (1240,166), (42472,175), (1243,172), (17251,231), (42473,204), (959,213), (979,181), (869,237), (7386,244), (5696,149), (5399,253), (1234,150), (34198,238), (35055,512)] (by decide +kernel)
private theorem r42475 : OptReplay.Span certDb 42475 42476 :=
  OptReplay.advanceRup certDb 42475 [(37544,229), (7288,54), (1243,172), (42167,205), (1249,206), (40354,156), (42473,167), (39419,158), (41292,142), (978,512)] (by decide +kernel)
private theorem r42476 : OptReplay.Span certDb 42476 42477 :=
  OptReplay.advanceRup certDb 42476 [(40848,127), (38304,39), (20463,87), (34720,71), (38509,119), (36313,63), (24965,47), (42474,164), (42475,174), (42463,173), (42472,167), (42468,207), (1249,204), (42466,213), (1252,214), (35112,231), (37433,151), (41267,246), (1234,148), (818,223), (5616,191), (5569,239), (1246,188), (41536,244), (5702,512)] (by decide +kernel)
private theorem r42477 : OptReplay.Span certDb 42477 42478 :=
  OptReplay.advanceRup certDb 42477 [(26022,75), (41926,3), (1063,123), (7336,98), (16554,26), (38657,512)] (by decide +kernel)
private theorem r42478 : OptReplay.Span certDb 42478 42479 :=
  OptReplay.advanceRup certDb 42478 [(42451,379), (1063,123), (40848,127), (7345,382), (1101,19), (7286,278), (698,311), (20197,327), (38789,294), (4959,343), (25252,271), (25949,351), (23292,334), (4554,359), (42434,303), (5261,263), (511,367), (38466,287), (38304,39), (26555,15), (42458,291), (42476,103), (42477,354), (478,307), (41977,315), (7472,282), (42460,330), (567,512)] (by decide +kernel)
private theorem r42479 : OptReplay.Span certDb 42479 42480 :=
  OptReplay.advanceRup certDb 42479 [(1101,19), (7286,278), (698,311), (42451,379), (1063,123), (40848,127), (7345,382), (38789,294), (4959,343), (25252,271), (4554,359), (25949,351), (42434,303), (5261,263), (38466,287), (38304,39), (26555,15), (26022,75), (41926,3), (38485,91), (42478,78), (24027,103), (42477,354), (36797,291), (41977,315), (37809,267), (42459,26), (7278,10), (37706,512)] (by decide +kernel)
private theorem r42480 : OptReplay.Span certDb 42480 42481 :=
  OptReplay.advanceRup certDb 42480 [(831,229), (17241,231), (1258,512)] (by decide +kernel)
private theorem r42481 : OptReplay.Span certDb 42481 42482 :=
  OptReplay.advanceRup certDb 42481 [(42167,173), (42465,207), (42466,213), (42480,245), (1264,246), (17252,231), (17247,229), (1258,512)] (by decide +kernel)
private theorem r42482 : OptReplay.Span certDb 42482 42483 :=
  OptReplay.advanceRup certDb 42482 [(7396,180), (42480,245), (902,229), (1264,246), (1258,230), (17252,512)] (by decide +kernel)
private theorem r42483 : OptReplay.Span certDb 42483 42484 :=
  OptReplay.advanceRup certDb 42483 [(1264,246), (17252,231), (1258,228), (5976,149), (5961,221), (5434,253), (1234,150), (39829,223), (822,215), (5335,255), (16486,512)] (by decide +kernel)
private theorem r42484 : OptReplay.Span certDb 42484 42485 :=
  OptReplay.advanceRup certDb 42484 [(7420,208), (7448,256), (970,129), (969,145), (34913,297), (7369,400), (277,465), (26481,385), (7346,388), (39031,421), (1239,418), (37931,427), (7488,424), (3073,457), (1735,505), (14115,432), (40277,512)] (by decide +kernel)
private theorem r42485 : OptReplay.Span certDb 42485 42486 :=
  OptReplay.advanceRup certDb 42485 [(25752,265), (497,369), (5065,281), (7360,136), (7439,240), (7377,152), (854,145), (40226,177), (41740,248), (21818,512)] (by decide +kernel)
private theorem r42486 : OptReplay.Span certDb 42486 42487 :=
  OptReplay.advanceRup certDb 42486 [(42485,305), (21379,432), (31121,345), (41431,473), (7516,512)] (by decide +kernel)
private theorem r42487 : OptReplay.Span certDb 42487 42488 :=
  OptReplay.advanceRup certDb 42487 [(21378,384), (41299,128), (26481,401), (997,145), (7369,512)] (by decide +kernel)
private theorem r42488 : OptReplay.Span certDb 42488 42489 :=
  OptReplay.advanceRup certDb 42488 [(39800,443), (40318,512)] (by decide +kernel)
private theorem r42489 : OptReplay.Span certDb 42489 42490 :=
  OptReplay.advanceRup certDb 42489 [(7502,448), (7409,192), (42487,256), (34913,297), (7488,424), (42486,337), (7420,208), (42484,272), (969,145), (753,281), (41740,248), (7377,152), (5541,512)] (by decide +kernel)
private theorem r42490 : OptReplay.Span certDb 42490 42491 :=
  OptReplay.advanceRup certDb 42490 [(21378,384), (41299,128), (35701,505), (7442,248), (812,153), (808,209), (803,225), (7377,280), (7420,336), (41282,376), (5052,305), (27420,512)] (by decide +kernel)
private theorem r42491 : OptReplay.Span certDb 42491 42492 :=
  OptReplay.advanceRup certDb 42491 [(658,337), (36624,368), (28492,265), (27315,305), (34915,296), (7420,208), (7360,136), (41271,176), (4091,361), (39802,233), (7435,512)] (by decide +kernel)
private theorem r42492 : OptReplay.Span certDb 42492 42493 :=
  OptReplay.advanceRup certDb 42492 [(42481,205), (42468,207), (42482,212), (42483,244), (831,229), (839,141), (5689,189), (39803,197), (836,149), (832,221), (780,253), (1258,230), (7366,156), (1246,190), (8898,222), (33359,247), (5954,159), (35051,133), (40516,255), (862,239), (5951,199), (6028,215), (6045,143), (42489,320), (42491,257), (41299,128), (42490,425), (7488,296), (7390,168), (1030,137), (973,209), (7360,264), (7420,336), (4136,369), (40797,353), (736,289), (659,305), (7479,512)] (by decide +kernel)
private theorem r42493 : OptReplay.Span certDb 42493 42494 :=
  OptReplay.advanceRup certDb 42493 [(1234,150), (33373,246), (5629,512)] (by decide +kernel)
private theorem r42494 : OptReplay.Span certDb 42494 42495 :=
  OptReplay.advanceRup certDb 42494 [(31835,237), (1025,141), (1008,189), (1246,190), (40418,207), (42493,148), (5703,245), (6198,197), (1264,246), (33359,512)] (by decide +kernel)
private theorem r42495 : OptReplay.Span certDb 42495 42496 :=
  OptReplay.advanceRup certDb 42495 [(42492,166), (1002,191), (1246,188), (42471,212), (5689,245), (42483,512)] (by decide +kernel)
private theorem r42496 : OptReplay.Span certDb 42496 42497 :=
  OptReplay.advanceRup certDb 42496 [(42494,173), (42495,512)] (by decide +kernel)
private theorem r42497 : OptReplay.Span certDb 42497 42498 :=
  OptReplay.advanceRup certDb 42497 [(17250,231), (33287,159), (41279,512)] (by decide +kernel)
private theorem r42498 : OptReplay.Span certDb 42498 42499 :=
  OptReplay.advanceRup certDb 42498 [(32668,119), (42496,175), (1243,172), (31835,237), (1008,189), (1246,190), (40516,255), (42497,247), (1264,244), (831,229), (5703,149), (5409,253), (5691,213), (17266,221), (8904,222), (1252,214), (39240,512)] (by decide +kernel)
private theorem r42499 : OptReplay.Span certDb 42499 42500 :=
  OptReplay.advanceRup certDb 42499 [(40516,255), (922,223), (42331,247), (7425,214), (1264,244), (6114,151), (1234,148), (836,213), (5410,253), (8904,512)] (by decide +kernel)
private theorem r42500 : OptReplay.Span certDb 42500 42501 :=
  OptReplay.advanceRup certDb 42500 [(5700,149), (5688,213), (5668,229), (1234,150), (1252,214), (1258,230), (5945,512)] (by decide +kernel)
private theorem r42501 : OptReplay.Span certDb 42501 42502 :=
  OptReplay.advanceRup certDb 42501 [(658,257), (28574,345), (40635,353), (659,305), (5053,289), (41299,128), (7516,472), (7431,224), (21379,432), (7479,368), (803,249), (4136,265), (7442,504), (31117,512)] (by decide +kernel)
private theorem r42502 : OptReplay.Span certDb 42502 42503 :=
  OptReplay.advanceRup certDb 42502 [(1030,169), (38612,185), (803,249), (36391,233), (7393,512)] (by decide +kernel)
private theorem r42503 : OptReplay.Span certDb 42503 42504 :=
  OptReplay.advanceRup certDb 42503 [(1042,153), (42502,225), (7431,352), (41282,376), (35472,512)] (by decide +kernel)
private theorem r42504 : OptReplay.Span certDb 42504 42505 :=
  OptReplay.advanceRup certDb 42504 [(31752,465), (545,361), (40797,353), (7520,488), (7431,224), (36301,505), (803,249), (7442,512)] (by decide +kernel)
private theorem r42505 : OptReplay.Span certDb 42505 42506 :=
  OptReplay.advanceRup certDb 42505 [(7431,224), (910,193), (42502,177), (41271,304), (23537,233), (28524,329), (14068,512)] (by decide +kernel)
private theorem r42506 : OptReplay.Span certDb 42506 42507 :=
  OptReplay.advanceRup certDb 42506 [(21378,384), (41299,128), (42504,265), (7360,136), (42505,352), (4723,305), (41271,176), (42503,512)] (by decide +kernel)
private theorem r42507 : OptReplay.Span certDb 42507 42508 :=
  OptReplay.advanceRup certDb 42507 [(39856,128), (42502,512)] (by decide +kernel)
private theorem r42508 : OptReplay.Span certDb 42508 42509 :=
  OptReplay.advanceRup certDb 42508 [(42501,337), (42506,256), (28468,345), (578,353), (28492,265), (27315,305), (7427,216), (7431,224), (7360,136), (41271,176), (42507,512)] (by decide +kernel)
private theorem r42509 : OptReplay.Span certDb 42509 42510 :=
  OptReplay.advanceRup certDb 42509 [(6004,209), (5999,217), (910,129), (6020,169), (7427,344), (41299,256), (13996,272), (32449,377), (4915,329), (41336,353), (5315,305), (41919,361), (7503,512)] (by decide +kernel)
private theorem r42510 : OptReplay.Span certDb 42510 42511 :=
  OptReplay.advanceRup certDb 42510 [(21890,281), (4098,369), (23895,305), (7476,408), (34674,361), (21379,432), (32086,489), (7520,512)] (by decide +kernel)
private theorem r42511 : OptReplay.Span certDb 42511 42512 :=
  OptReplay.advanceRup certDb 42511 [(41299,128), (1030,169), (970,209), (1042,153), (41337,377), (41282,512)] (by decide +kernel)
private theorem r42512 : OptReplay.Span certDb 42512 42513 :=
  OptReplay.advanceRup certDb 42512 [(7431,352), (42511,256), (40331,377), (661,337), (21890,281), (42510,345), (40333,273), (40332,512)] (by decide +kernel)
private theorem r42513 : OptReplay.Span certDb 42513 42514 :=
  OptReplay.advanceRup certDb 42513 [(7409,192), (42512,224), (40360,217), (910,129), (6020,169), (42509,177), (7427,344), (41299,256), (36842,241), (41271,304), (4925,313), (661,337), (42510,353), (23900,208), (37444,153), (22895,273), (14036,512)] (by decide +kernel)
private theorem r42514 : OptReplay.Span certDb 42514 42515 :=
  OptReplay.advanceRup certDb 42514 [(7488,296), (42508,321), (7502,448), (7409,192), (42513,137), (7360,264), (738,257), (545,361), (21378,384), (41299,128), (7520,488), (33529,417), (996,161), (2455,393), (7380,420), (7359,396), (225,512)] (by decide +kernel)
private theorem r42515 : OptReplay.Span certDb 42515 42516 :=
  OptReplay.advanceRup certDb 42515 [(21378,384), (41299,128), (35701,505), (7442,248), (812,153), (811,169), (808,209), (803,225), (41282,376), (7431,352), (41337,512)] (by decide +kernel)
private theorem r42516 : OptReplay.Span certDb 42516 42517 :=
  OptReplay.advanceRup certDb 42516 [(811,169), (808,209), (803,225), (7391,296), (7431,352), (445,377), (41336,512)] (by decide +kernel)
private theorem r42517 : OptReplay.Span certDb 42517 42518 :=
  OptReplay.advanceRup certDb 42517 [(42516,249), (7442,504), (34723,465), (35701,385), (59,489), (7520,360), (38966,265), (7360,136), (1044,145), (14004,192), (970,209), (21689,241), (23604,217), (7421,512)] (by decide +kernel)
private theorem r42518 : OptReplay.Span certDb 42518 42519 :=
  OptReplay.advanceRup certDb 42518 [(39031,421), (38485,91), (1100,51), (1101,19), (24130,461), (39030,436), (37610,512)] (by decide +kernel)
private theorem r42519 : OptReplay.Span certDb 42519 42520 :=
  OptReplay.advanceRup certDb 42519 [(7419,464), (276,457), (279,433), (14052,168), (21379,304), (25752,265), (27315,321), (7360,136), (7409,192), (13996,272), (6020,225), (4736,353), (7431,512)] (by decide +kernel)
private theorem r42520 : OptReplay.Span certDb 42520 42521 :=
  OptReplay.advanceRup certDb 42520 [(26022,75), (41926,3), (1063,123), (1100,51), (25259,445), (42518,389), (1245,442), (28727,512)] (by decide +kernel)
private theorem r42521 : OptReplay.Span certDb 42521 42522 :=
  OptReplay.advanceRup certDb 42521 [(7408,448), (7409,320), (28468,345), (28492,265), (27315,305), (7516,472), (21379,432), (41431,512)] (by decide +kernel)
private theorem r42522 : OptReplay.Span certDb 42522 42523 :=
  OptReplay.advanceRup certDb 42522 [(1240,166), (1243,172), (42499,191), (1246,188), (791,253), (1004,181), (42500,245), (1264,246), (7386,228), (825,143), (17250,231), (819,223), (5988,157), (5984,197), (5978,205), (1237,158), (5337,255), (5625,207), (5634,151), (7399,238), (1234,148), (5573,199), (6128,213), (5991,133), (32943,220), (8641,141), (42514,424), (42515,256), (42517,129), (42519,208), (42521,192), (938,217), (7427,344), (41312,448), (28468,321), (24790,265), (7360,136), (6141,153), (42513,297), (7391,168), (6005,225), (807,249), (7350,512)] (by decide +kernel)
private theorem r42523 : OptReplay.Span certDb 42523 42524 :=
  OptReplay.advanceRup certDb 42523 [(1002,191), (836,245), (5462,253), (6128,173), (1264,246), (8889,238), (5578,512)] (by decide +kernel)
private theorem r42524 : OptReplay.Span certDb 42524 42525 :=
  OptReplay.advanceRup certDb 42524 [(42457,23), (42479,299), (42451,379), (1063,123), (40848,127), (7345,382), (1101,19), (7286,278), (698,311), (20197,327), (38789,294), (4959,343), (25252,271), (3840,375), (4554,359), (25949,351), (42434,303), (5261,263), (511,367), (38466,287), (38304,39), (26555,15), (26022,75), (41926,3), (38485,91), (1100,51), (42477,354), (41981,338), (475,363), (478,307), (25750,266), (23137,323), (480,347), (42452,78), (33363,283), (7312,54), (32584,331), (38486,59), (37511,71), (37514,87), (7291,26), (1185,47), (42126,63), (7298,66), (38657,99), (37706,11), (7305,42), (32668,119), (6585,107), (25944,492), (21950,458), (34944,451), (21948,491), (42128,411), (42461,475), (22634,501), (1254,476), (38609,405), (34305,509), (40256,453), (26044,402), (24511,429), (19967,467), (32678,395), (42488,427), (21380,418), (42498,165), (1240,166), (42520,469), (42522,174), (1002,191), (1246,188), (42471,212), (42523,149), (1234,150), (6207,159), (5633,247), (1237,156), (1264,244), (5690,512)] (by decide +kernel)
private theorem r42525 : OptReplay.Span certDb 42525 42526 :=
  OptReplay.advanceRup certDb 42525 [(42457,23), (42524,102), (24027,79), (42476,512)] (by decide +kernel)
private theorem r42526 : OptReplay.Span certDb 42526 42527 :=
  OptReplay.advanceRup certDb 42526 [(32550,63), (40418,191), (950,215), (5624,247), (1246,188), (1252,212), (38642,165), (40502,230), (1240,166), (5950,512)] (by decide +kernel)
private theorem r42527 : OptReplay.Span certDb 42527 42528 :=
  OptReplay.advanceRup certDb 42527 [(7360,136), (6020,225), (886,233), (1028,161), (7431,352), (7435,360), (7380,416), (489,369), (2450,489), (3148,401), (14095,512)] (by decide +kernel)
private theorem r42528 : OptReplay.Span certDb 42528 42529 :=
  OptReplay.advanceRup certDb 42528 [(42491,321), (7502,448), (7409,192), (34913,297), (7391,168), (7488,424), (42527,264), (25752,305), (24790,345), (41271,176), (7427,216), (6091,512)] (by decide +kernel)
private theorem r42529 : OptReplay.Span certDb 42529 42530 :=
  OptReplay.advanceRup certDb 42529 [(35701,505), (357,417), (7442,248), (7380,160), (812,153), (811,169), (808,209), (41908,217), (7377,280), (7391,296), (7420,336), (7427,344), (40385,512)] (by decide +kernel)
private theorem r42530 : OptReplay.Span certDb 42530 42531 :=
  OptReplay.advanceRup certDb 42530 [(996,193), (1033,137), (7409,320), (7360,264), (42504,336), (28574,512)] (by decide +kernel)
private theorem r42531 : OptReplay.Span certDb 42531 42532 :=
  OptReplay.advanceRup certDb 42531 [(41299,128), (42530,161), (7380,416), (33529,449), (7502,320), (41312,209), (28574,337), (7420,512)] (by decide +kernel)
private theorem r42532 : OptReplay.Span certDb 42532 42533 :=
  OptReplay.advanceRup certDb 42532 [(26022,75), (41926,3), (1063,123), (38485,91), (1100,51), (1101,19), (32600,266), (7452,354), (33406,291), (23660,299), (29172,338), (32475,347), (7305,42), (23137,323), (37200,26), (25944,492), (38486,59), (38657,99), (37706,11), (21950,458), (37899,107), (34944,451), (21948,491), (42128,411), (42461,475), (22634,501), (1254,476), (42488,427), (38609,405), (34305,509), (40256,453), (26044,402), (40608,499), (19967,467), (32678,395), (21380,418), (42520,469), (40173,388), (40172,421), (40406,413), (42528,257), (21378,384), (41299,128), (42529,425), (7488,296), (42531,345), (7516,472), (7427,216), (36614,409), (7376,152), (812,249), (1041,145), (7442,504), (7369,400), (35702,512)] (by decide +kernel)
private theorem r42533 : OptReplay.Span certDb 42533 42534 :=
  OptReplay.advanceRup certDb 42533 [(38041,314), (7451,338), (39995,267), (28490,512)] (by decide +kernel)
private theorem r42534 : OptReplay.Span certDb 42534 42535 :=
  OptReplay.advanceRup certDb 42534 [(26022,75), (1100,51), (5017,315), (3994,355), (13961,26), (7336,98), (38657,512)] (by decide +kernel)
private theorem r42535 : OptReplay.Span certDb 42535 42536 :=
  OptReplay.advanceRup certDb 42535 [(26022,75), (38657,99), (37706,11), (7336,354), (7278,266), (37809,512)] (by decide +kernel)
private theorem r42536 : OptReplay.Span certDb 42536 42537 :=
  OptReplay.advanceRup certDb 42536 [(26022,75), (41926,3), (38485,91), (1100,51), (42532,282), (33363,298), (42458,291), (42533,322), (42534,339), (42535,27), (37200,43), (13961,314), (20457,307), (16604,330), (39262,347), (32525,512)] (by decide +kernel)
private theorem r42537 : OptReplay.Span certDb 42537 42538 :=
  OptReplay.advanceRup certDb 42537 [(42451,379), (1063,123), (40848,127), (7345,382), (25949,351), (38466,287), (38304,39), (26555,15), (38485,91), (1101,19), (42525,30), (1148,79), (7014,47), (1135,103), (33939,87), (32550,63), (1225,23), (26036,110), (42175,71), (33494,119), (7286,278), (33395,205), (698,311), (511,367), (38789,294), (5261,263), (42434,303), (4554,359), (4959,343), (25252,271), (1249,206), (20197,327), (32930,221), (33394,149), (1234,150), (35876,239), (32868,159), (42526,175), (1243,172), (17251,231), (1258,228), (41279,254), (32947,245), (40509,191), (40393,143), (1264,246), (1246,188), (40005,165), (41292,166), (819,223), (40725,215), (5620,199), (791,253), (5984,197), (5988,157), (42536,362), (477,267), (7278,10), (28439,67), (35067,107), (7319,322), (26652,512)] (by decide +kernel)
private theorem r42538 : OptReplay.Span certDb 42538 42539 :=
  OptReplay.advanceRup certDb 42538 [(38969,291), (477,267), (7296,294), (696,311), (699,303), (3332,263), (7496,334), (40680,42), (41461,271), (37200,26), (7278,10), (37706,512)] (by decide +kernel)
private theorem r42539 : OptReplay.Span certDb 42539 42540 :=
  OptReplay.advanceRup certDb 42539 [(38304,39), (26555,15), (26022,75), (41926,3), (38485,91), (7278,10), (28439,67), (37706,27), (37200,43), (13938,290), (24041,299), (19548,339), (7305,46), (40832,323), (42380,71), (7319,512)] (by decide +kernel)
private theorem r42540 : OptReplay.Span certDb 42540 42541 :=
  OptReplay.advanceRup certDb 42540 [(42451,379), (1063,123), (40848,127), (7345,382), (38466,287), (25949,351), (7469,334), (3320,311), (20197,327), (26022,75), (1100,51), (1101,19), (699,303), (3332,263), (20210,367), (42539,266), (29148,323), (17704,347), (751,283), (4011,355), (32094,307), (38486,59), (7312,54), (7287,26), (38657,99), (7336,102), (1135,31), (6904,23), (24027,79), (42476,512)] (by decide +kernel)
private theorem r42541 : OptReplay.Span certDb 42541 42542 :=
  OptReplay.advanceRup certDb 42541 [(38485,91), (41926,3), (26022,75), (26555,15), (38304,39), (42451,379), (1063,123), (40848,127), (7345,382), (42537,258), (42538,363), (20122,359), (25949,351), (38466,287), (1101,19), (7469,334), (3320,311), (42540,295), (7296,290), (38789,279), (25125,267), (19548,339), (7286,22), (7278,10), (23561,283), (1225,31), (37706,27), (7291,512)] (by decide +kernel)
private theorem r42542 : OptReplay.Span certDb 42542 42543 :=
  OptReplay.advanceRup certDb 42542 [(42537,258), (42451,379), (1063,123), (40848,127), (7345,382), (25949,351), (38466,287), (38304,39), (26555,15), (26022,75), (41926,3), (38485,91), (1101,19), (42538,363), (42541,270), (23649,303), (41461,335), (25252,279), (7496,310), (7286,22), (696,295), (1225,31), (37959,79), (7296,290), (7324,330), (25125,267), (31812,307), (23637,347), (32739,283), (16572,10), (7291,26), (37706,512)] (by decide +kernel)
private theorem r42543 : OptReplay.Span certDb 42543 42544 :=
  OptReplay.advanceRup certDb 42543 [(42451,379), (1063,123), (40848,127), (7345,382), (38304,39), (26022,75), (1100,51), (1101,19), (42537,258), (42542,342), (3301,335), (3309,279), (3307,311), (3308,295), (7286,22), (7296,290), (1175,87), (38969,363), (31812,307), (24041,299), (19548,339), (7312,54), (13981,46), (37881,512)] (by decide +kernel)
private theorem r42544 : OptReplay.Span certDb 42544 42545 :=
  OptReplay.advanceRup certDb 42544 [(25949,351), (38304,39), (26555,15), (36020,263), (3301,335), (3309,279), (20124,358), (23765,327), (38480,303), (7286,22), (1195,71), (37959,79), (7319,322), (7324,330), (4043,291), (13938,266), (32584,258), (29148,512)] (by decide +kernel)
private theorem r42545 : OptReplay.Span certDb 42545 42546 :=
  OptReplay.advanceRup certDb 42545 [(1195,71), (38304,39), (26555,15), (7469,270), (32341,263), (23649,303), (13938,266), (40680,363), (29148,323), (28555,299), (13987,110), (7305,46), (23809,512)] (by decide +kernel)
private theorem r42546 : OptReplay.Span certDb 42546 42547 :=
  OptReplay.advanceRup certDb 42546 [(3320,311), (41461,271), (20197,327), (7278,266), (7319,322), (29148,512)] (by decide +kernel)
private theorem r42547 : OptReplay.Span certDb 42547 42548 :=
  OptReplay.advanceRup certDb 42547 [(20122,359), (25949,351), (38466,287), (26555,15), (1225,31), (1195,71), (37959,79), (42546,335), (7324,330), (42545,290), (23803,339), (25125,267), (31812,307), (23637,347), (23561,283), (16572,512)] (by decide +kernel)
private theorem r42548 : OptReplay.Span certDb 42548 42549 :=
  OptReplay.advanceRup certDb 42548 [(42451,379), (1063,123), (40848,127), (7345,382), (1101,19), (41926,3), (26022,75), (42543,34), (6648,67), (37816,43), (42544,343), (20122,359), (1096,99), (27814,11), (25949,351), (38304,39), (26555,15), (38485,91), (42547,23), (7286,278), (698,311), (38789,294), (5261,263), (42434,303), (25252,271), (42540,362), (40680,512)] (by decide +kernel)
private theorem r42549 : OptReplay.Span certDb 42549 42550 :=
  OptReplay.advanceRup certDb 42549 [(42548,259), (42451,379), (1063,123), (40848,127), (7345,382), (1101,19), (41926,3), (26022,75), (42543,34), (6648,67), (37816,43), (42544,343), (20122,359), (38485,91), (27814,11), (7280,26), (25949,351), (26555,15), (7286,278), (698,311), (42434,303), (25252,271), (20197,327), (7278,266), (38419,298), (42479,30), (42535,102), (1135,512)] (by decide +kernel)
private theorem r42550 : OptReplay.Span certDb 42550 42551 :=
  OptReplay.advanceRup certDb 42550 [(42549,22), (37959,79), (1225,31), (42548,259), (42451,379), (1063,123), (40848,127), (7345,382), (1101,19), (41926,3), (26022,75), (42543,34), (6648,67), (37816,43), (42544,343), (20122,359), (38485,91), (27814,11), (7280,26), (25949,351), (38466,287), (26555,15), (7469,334), (7278,266), (3320,311), (477,363), (32584,331), (42453,299), (13952,282), (33363,512)] (by decide +kernel)
private theorem r42551 : OptReplay.Span certDb 42551 42552 :=
  OptReplay.advanceRup certDb 42551 [(42451,379), (26022,75), (41926,3), (1063,123), (1101,19), (26555,15), (38304,39), (40848,127), (7345,382), (42543,34), (6648,67), (37816,43), (42544,343), (42548,259), (42549,22), (37959,79), (42550,270), (23649,303), (41461,335), (32341,263), (7324,330), (39234,347), (32584,267), (32109,282), (13938,290), (32739,362), (38290,338), (3967,512)] (by decide +kernel)
private theorem r42552 : OptReplay.Span certDb 42552 42553 :=
  OptReplay.advanceRup certDb 42552 [(36206,118), (1225,31), (34843,39), (42044,512)] (by decide +kernel)
private theorem r42553 : OptReplay.Span certDb 42553 42554 :=
  OptReplay.advanceRup certDb 42553 [(1101,19), (42551,95), (42552,23), (7286,278), (698,311), (36206,118), (42451,379), (38485,91), (1100,51), (38466,287), (25949,351), (7333,346), (480,339), (7451,322), (36320,291), (23566,267), (3988,355), (25433,282), (32199,307), (38789,294), (5261,263), (4554,359), (7312,54), (20410,31), (1081,103), (38387,127), (42477,512)] (by decide +kernel)
private theorem r42554 : OptReplay.Span certDb 42554 42555 :=
  OptReplay.advanceRup certDb 42554 [(1101,19), (42551,95), (42552,23), (7286,278), (511,367), (698,311), (36206,118), (42451,379), (41926,3), (1063,123), (38485,91), (1100,51), (42553,383), (7345,126), (41949,111), (1059,31), (36984,39), (31849,15), (38387,55), (7312,306), (483,339), (478,355), (31812,291), (28730,322), (24063,298), (31147,267), (7452,282), (3981,363), (32199,347), (7339,106), (7333,350), (6586,59), (35067,11), (37899,43), (4781,263), (37743,512)] (by decide +kernel)
private theorem r42555 : OptReplay.Span certDb 42555 42556 :=
  OptReplay.advanceRup certDb 42555 [(42554,258), (1101,19), (42551,95), (42552,23), (7286,278), (34772,287), (698,311), (36206,118), (38393,87), (26022,75), (1100,51), (34721,103), (40779,47), (38387,55), (7312,306), (483,339), (478,355), (38774,323), (4062,299), (27417,283), (13981,334), (7291,26), (4534,359), (38657,99), (7336,512)] (by decide +kernel)
private theorem r42556 : OptReplay.Span certDb 42556 42557 :=
  OptReplay.advanceRup certDb 42556 [(42554,258), (1101,19), (42551,95), (42552,23), (7286,278), (34772,287), (698,311), (36206,118), (42451,379), (26022,75), (1063,123), (38485,91), (1100,51), (24374,78), (34606,62), (42555,127), (7345,382), (25949,351), (38789,294), (3279,359), (7333,346), (23292,334), (42425,271), (37815,267), (4025,283), (7291,26), (38657,99), (37706,11), (7278,14), (25129,55), (23785,103), (7312,306), (7336,354), (478,512)] (by decide +kernel)
private theorem r42557 : OptReplay.Span certDb 42557 42558 :=
  OptReplay.advanceRup certDb 42557 [(42451,379), (1063,123), (1100,51), (1101,19), (42551,95), (42552,23), (7286,278), (698,311), (42554,258), (42556,30), (20410,55), (1135,103), (34831,39), (1059,127), (7312,306), (42150,62), (7345,382), (478,355), (38774,323), (40678,71), (3279,359), (20197,327), (7336,98), (7319,66), (42337,10), (28439,512)] (by decide +kernel)
private theorem r42558 : OptReplay.Span certDb 42558 42559 :=
  OptReplay.advanceRup certDb 42558 [(41926,3), (695,303), (696,295), (3330,263), (13938,42), (7296,34), (37816,66), (6648,512)] (by decide +kernel)
private theorem r42559 : OptReplay.Span certDb 42559 42560 :=
  OptReplay.advanceRup certDb 42559 [(42451,379), (42557,274), (23671,291), (488,267), (486,307), (26022,75), (41926,3), (1063,123), (38485,91), (1100,51), (1101,19), (29335,15), (34831,39), (33939,87), (1059,127), (7345,382), (38466,287), (42558,311), (7312,54), (20197,327), (20410,94), (38003,119), (33606,79), (31045,110), (7014,47), (28972,71), (23448,334), (41461,271), (7278,10), (28439,67), (35067,107), (27814,35), (7319,322), (7296,294), (4044,331), (4001,355), (20210,367), (25996,512)] (by decide +kernel)
private theorem r42560 : OptReplay.Span certDb 42560 42561 :=
  OptReplay.advanceRup certDb 42560 [(6904,23), (24027,79), (42476,512)] (by decide +kernel)
private theorem r42561 : OptReplay.Span certDb 42561 42562 :=
  OptReplay.advanceRup certDb 42561 [(20197,327), (3332,295), (3334,279), (36020,343), (34951,334), (32220,271), (7296,34), (31296,10), (27814,512)] (by decide +kernel)
private theorem r42562 : OptReplay.Span certDb 42562 42563 :=
  OptReplay.advanceRup certDb 42562 [(38466,287), (41926,3), (1063,123), (1100,51), (1101,19), (42561,263), (42477,358), (3278,295), (3279,279), (7296,34), (37472,303), (37816,43), (13938,512)] (by decide +kernel)
private theorem r42563 : OptReplay.Span certDb 42563 42564 :=
  OptReplay.advanceRup certDb 42563 [(42559,31), (1100,51), (42557,274), (486,307), (7312,54), (33950,39), (25129,15), (25949,351), (42451,379), (23671,291), (488,267), (38485,91), (1101,19), (690,259), (4044,331), (4001,355), (42341,282), (4024,347), (7333,94), (42560,103), (42562,66), (28439,11), (6648,35), (42337,99), (7296,294), (7336,358), (3278,512)] (by decide +kernel)
private theorem r42564 : OptReplay.Span certDb 42564 42565 :=
  OptReplay.advanceRup certDb 42564 [(20197,327), (28439,11), (6648,35), (7278,270), (7296,294), (41461,335), (41437,367), (3278,359), (7507,512)] (by decide +kernel)
private theorem r42565 : OptReplay.Span certDb 42565 42566 :=
  OptReplay.advanceRup certDb 42565 [(42559,31), (42451,379), (42557,274), (23671,291), (488,267), (486,307), (1100,51), (7312,54), (20197,327), (25129,15), (33950,39), (42563,323), (42564,67), (7319,70), (42380,47), (40846,512)] (by decide +kernel)
private theorem r42566 : OptReplay.Span certDb 42566 42567 :=
  OptReplay.advanceRup certDb 42566 [(3320,335), (3277,359), (696,295), (42451,379), (42557,274), (23671,291), (488,267), (26022,75), (42558,14), (7296,34), (25742,111), (25334,87), (22137,71), (17282,118), (29161,103), (1096,99), (17593,355), (7336,512)] (by decide +kernel)
private theorem r42567 : OptReplay.Span certDb 42567 42568 :=
  OptReplay.advanceRup certDb 42567 [(25949,351), (42559,31), (42557,274), (476,363), (42451,379), (26022,75), (38485,91), (23554,326), (3277,359), (3320,335), (26725,367), (42566,38), (38304,95), (30111,71), (38625,78), (6738,111), (7333,346), (7339,106), (4024,283), (4026,259), (6586,59), (19510,99), (7452,354), (17593,512)] (by decide +kernel)
private theorem r42568 : OptReplay.Span certDb 42568 42569 :=
  OptReplay.advanceRup certDb 42568 [(42559,31), (42557,274), (486,307), (1100,51), (42567,311), (7312,54), (42565,126), (42005,95), (38387,119), (36206,512)] (by decide +kernel)
private theorem r42569 : OptReplay.Span certDb 42569 42570 :=
  OptReplay.advanceRup certDb 42569 [(42451,379), (41926,3), (1063,123), (1100,51), (1101,19), (42557,274), (486,307), (488,267), (23671,291), (42559,31), (42568,383), (7345,126), (40848,95), (40003,23), (31849,15), (27221,39), (36206,118), (38387,55), (7312,310), (695,303), (696,295), (7296,34), (6648,67), (27814,11), (37816,43), (7278,270), (13938,262), (34704,512)] (by decide +kernel)
private theorem r42570 : OptReplay.Span certDb 42570 42571 :=
  OptReplay.advanceRup certDb 42570 [(1048,87), (40779,47), (31328,15), (7308,78), (7271,38), (40102,23), (34606,62), (38981,512)] (by decide +kernel)
private theorem r42571 : OptReplay.Span certDb 42571 42572 :=
  OptReplay.advanceRup certDb 42571 [(42451,379), (1063,123), (7345,126), (696,295), (698,279), (695,303), (42569,7), (1101,19), (1045,111), (40779,47), (42570,54), (1088,39), (1089,23), (7271,14), (7286,274), (23798,63), (476,363), (23671,291), (7296,34), (6648,67), (37816,43), (13979,314), (7305,298), (712,283), (41977,355), (7452,258), (38619,512)] (by decide +kernel)
private theorem r42572 : OptReplay.Span certDb 42572 42573 :=
  OptReplay.advanceRup certDb 42572 [(712,283), (41977,355), (7452,258), (38619,512)] (by decide +kernel)
private theorem r42573 : OptReplay.Span certDb 42573 42574 :=
  OptReplay.advanceRup certDb 42573 [(38619,259), (7336,358), (7267,262), (4550,512)] (by decide +kernel)
private theorem r42574 : OptReplay.Span certDb 42574 42575 :=
  OptReplay.advanceRup certDb 42574 [(696,295), (38458,287), (695,303), (42569,7), (42451,379), (41926,3), (1063,123), (476,363), (23671,291), (7296,34), (6648,67), (1096,99), (37816,43), (7305,298), (42572,315), (13979,62), (34982,103), (42573,354), (41978,259), (37810,283), (7267,262), (16545,358), (4550,512)] (by decide +kernel)
private theorem r42575 : OptReplay.Span certDb 42575 42576 :=
  OptReplay.advanceRup certDb 42575 [(475,363), (41977,315), (13979,512)] (by decide +kernel)
private theorem r42576 : OptReplay.Span certDb 42576 42577 :=
  OptReplay.advanceRup certDb 42576 [(696,295), (711,291), (7296,34), (1096,99), (7336,358), (4550,263), (4516,351), (7267,258), (7333,346), (37929,512)] (by decide +kernel)
private theorem r42577 : OptReplay.Span certDb 42577 42578 :=
  OptReplay.advanceRup certDb 42577 [(695,303), (7305,298), (42575,355), (42576,315), (13979,362), (528,331), (3981,307), (7324,334), (29655,259), (4759,351), (38041,322), (7333,346), (3963,512)] (by decide +kernel)
private theorem r42578 : OptReplay.Span certDb 42578 42579 :=
  OptReplay.advanceRup certDb 42578 [(42451,379), (1063,123), (7345,126), (36157,87), (41829,47), (696,295), (698,279), (42569,7), (26022,75), (41926,3), (38485,91), (1101,19), (32408,70), (39402,111), (42574,275), (7286,22), (24102,79), (19062,63), (27855,103), (42577,42), (37200,26), (38657,99), (27426,59), (37899,107), (7320,66), (6648,35), (7296,290), (36797,355), (7336,358), (4550,263), (4183,367), (7267,258), (7339,362), (38969,512)] (by decide +kernel)
private theorem r42579 : OptReplay.Span certDb 42579 42580 :=
  OptReplay.advanceRup certDb 42579 [(7336,358), (4550,263), (4516,351), (7267,258), (13940,282), (7333,346), (4025,512)] (by decide +kernel)
private theorem r42580 : OptReplay.Span certDb 42580 42581 :=
  OptReplay.advanceRup certDb 42580 [(42578,38), (34122,15), (34330,111), (42451,379), (1063,123), (7345,126), (42014,71), (1132,103), (42569,7), (26022,75), (41926,3), (38485,91), (37200,26), (38657,99), (37706,11), (27426,59), (37899,107), (42579,354), (475,363), (36797,291), (7339,366), (4183,359), (4225,335), (4242,271), (13987,322), (17593,275), (7278,266), (3988,347), (4000,315), (29172,338), (32068,512)] (by decide +kernel)
private theorem r42581 : OptReplay.Span certDb 42581 42582 :=
  OptReplay.advanceRup certDb 42581 [(38458,287), (698,279), (7333,350), (588,327), (4759,335), (7319,322), (13956,266), (5021,339), (29148,259), (13944,512)] (by decide +kernel)
private theorem r42582 : OptReplay.Span certDb 42582 42583 :=
  OptReplay.advanceRup certDb 42582 [(42451,379), (1063,123), (7345,126), (38458,287), (695,303), (42569,7), (26022,75), (41926,3), (38485,91), (1101,19), (36157,87), (41829,47), (42578,38), (1132,103), (1201,63), (34330,111), (42014,71), (34122,15), (42580,43), (7305,298), (42575,355), (42579,98), (42337,10), (38657,27), (28439,67), (7291,282), (42581,346), (27423,322), (613,315), (3963,363), (13979,512)] (by decide +kernel)
private theorem r42583 : OptReplay.Span certDb 42583 42584 :=
  OptReplay.advanceRup certDb 42583 [(696,295), (698,279), (4024,275), (4025,259), (480,339), (7286,22), (7267,262), (38794,87), (34704,271), (4550,359), (4956,343), (13944,326), (588,351), (33942,375), (23632,367), (31868,512)] (by decide +kernel)
private theorem r42584 : OptReplay.Span certDb 42584 42585 :=
  OptReplay.advanceRup certDb 42584 [(696,295), (38458,287), (698,279), (695,303), (13944,258), (751,267), (31351,275), (23561,291), (13956,14), (7286,22), (7296,38), (27738,111), (38699,71), (37900,47), (6910,103), (21520,63), (7319,322), (7305,298), (5231,315), (3977,363), (42248,512)] (by decide +kernel)
private theorem r42585 : OptReplay.Span certDb 42585 42586 :=
  OptReplay.advanceRup certDb 42585 [(38458,287), (698,279), (695,303), (24093,275), (4039,267), (7286,22), (13956,14), (31786,38), (27738,111), (38699,71), (37900,47), (6910,103), (21520,63), (7319,322), (7305,298), (4387,363), (5017,315), (42236,512)] (by decide +kernel)
private theorem r42586 : OptReplay.Span certDb 42586 42587 :=
  OptReplay.advanceRup certDb 42586 [(42582,55), (42451,379), (1063,123), (7345,126), (696,295), (38458,287), (698,279), (695,303), (42569,7), (26022,75), (41926,3), (38485,91), (1100,51), (1101,19), (42337,10), (1096,35), (38657,27), (28439,67), (6623,43), (7291,282), (42583,347), (7333,350), (588,327), (4759,335), (42585,339), (42584,86), (37475,39), (28372,15), (38353,71), (32419,512)] (by decide +kernel)
private theorem r42587 : OptReplay.Span certDb 42587 42588 :=
  OptReplay.advanceRup certDb 42587 [(38355,111), (37475,39), (38794,23), (38353,71), (32419,14), (35793,62), (7286,274), (6316,79), (476,363), (7324,330), (13987,322), (4044,512)] (by decide +kernel)
private theorem r42588 : OptReplay.Span certDb 42588 42589 :=
  OptReplay.advanceRup certDb 42588 [(1008,189), (1246,190), (39018,221), (5655,245), (5843,229), (1255,222), (1264,246), (1258,230), (5582,512)] (by decide +kernel)
private theorem r42589 : OptReplay.Span certDb 42589 42590 :=
  OptReplay.advanceRup certDb 42589 [(1008,189), (1246,190), (40516,255), (42588,237), (1261,238), (22858,223), (42333,247), (1255,220), (1264,244), (17266,228), (831,512)] (by decide +kernel)
private theorem r42590 : OptReplay.Span certDb 42590 42591 :=
  OptReplay.advanceRup certDb 42590 [(1243,172), (38780,223), (1255,220), (32453,207), (39018,237), (38990,189), (41269,214), (22860,196), (39016,190), (5568,247), (6066,181), (863,151), (1264,244), (40069,158), (38815,229), (5786,231), (1258,512)] (by decide +kernel)
private theorem r42591 : OptReplay.Span certDb 42591 42592 :=
  OptReplay.advanceRup certDb 42591 [(1243,172), (42590,239), (1261,236), (873,189), (39018,221), (1246,190), (1255,222), (37191,215), (922,167), (42160,512)] (by decide +kernel)
private theorem r42592 : OptReplay.Span certDb 42592 42593 :=
  OptReplay.advanceRup certDb 42592 [(7443,376), (7442,504), (441,337), (66,465), (7510,512)] (by decide +kernel)
private theorem r42593 : OptReplay.Span certDb 42593 42594 :=
  OptReplay.advanceRup certDb 42593 [(21378,384), (42592,248), (807,209), (7420,336), (656,329), (441,377), (7416,200), (5552,153), (5520,225), (41282,512)] (by decide +kernel)
private theorem r42594 : OptReplay.Span certDb 42594 42595 :=
  OptReplay.advanceRup certDb 42594 [(42593,256), (738,265), (737,289), (7360,136), (7381,160), (1028,512)] (by decide +kernel)
private theorem r42595 : OptReplay.Span certDb 42595 42596 :=
  OptReplay.advanceRup certDb 42595 [(1028,137), (40368,240), (909,225), (7360,264), (5764,201), (38966,361), (14073,512)] (by decide +kernel)
private theorem r42596 : OptReplay.Span certDb 42596 42597 :=
  OptReplay.advanceRup certDb 42596 [(34633,336), (38038,512)] (by decide +kernel)
private theorem r42597 : OptReplay.Span certDb 42597 42598 :=
  OptReplay.advanceRup certDb 42597 [(14073,360), (7416,328), (4092,369), (42596,512)] (by decide +kernel)
private theorem r42598 : OptReplay.Span certDb 42598 42599 :=
  OptReplay.advanceRup certDb 42598 [(34915,321), (7409,192), (42595,161), (7381,288), (742,265), (7360,136), (6020,225), (42597,200), (983,177), (17539,512)] (by decide +kernel)
private theorem r42599 : OptReplay.Span certDb 42599 42600 :=
  OptReplay.advanceRup certDb 42599 [(983,177), (941,217), (17539,193), (7383,512)] (by decide +kernel)
private theorem r42600 : OptReplay.Span certDb 42600 42601 :=
  OptReplay.advanceRup certDb 42600 [(886,233), (34305,509), (39424,185), (42599,201), (7416,328), (7410,192), (37445,305), (34925,481), (21379,432), (7430,484), (2253,445), (26412,461), (7415,456), (3088,417), (32260,393), (21386,512)] (by decide +kernel)
private theorem r42601 : OptReplay.Span certDb 42601 42602 :=
  OptReplay.advanceRup certDb 42601 [(7408,448), (7409,320), (33529,417), (622,345), (21386,392), (7516,472), (2842,512)] (by decide +kernel)
private theorem r42602 : OptReplay.Span certDb 42602 42603 :=
  OptReplay.advanceRup certDb 42602 [(42600,224), (6020,512)] (by decide +kernel)
private theorem r42603 : OptReplay.Span certDb 42603 42604 :=
  OptReplay.advanceRup certDb 42603 [(40256,453), (7381,288), (42601,192), (42602,137), (7360,264), (7359,392), (625,345), (26790,369), (38853,512)] (by decide +kernel)
private theorem r42604 : OptReplay.Span certDb 42604 42605 :=
  OptReplay.advanceRup certDb 42604 [(24511,429), (40256,453), (34305,509), (7390,168), (42594,297), (42598,257), (21378,384), (42603,160), (1028,137), (7359,392), (27380,401), (7369,144), (6203,193), (5774,241), (7408,448), (7438,496), (38852,512)] (by decide +kernel)
private theorem r42605 : OptReplay.Span certDb 42605 42606 :=
  OptReplay.advanceRup certDb 42605 [(7360,264), (7359,392), (168,489), (358,385), (7520,360), (21378,256), (38966,512)] (by decide +kernel)
private theorem r42606 : OptReplay.Span certDb 42606 42607 :=
  OptReplay.advanceRup certDb 42606 [(1033,129), (42521,192), (909,225), (36416,145), (36417,153), (6184,201), (7350,248), (36419,209), (7377,280), (7416,328), (7420,336), (40833,288), (38038,512)] (by decide +kernel)
private theorem r42607 : OptReplay.Span certDb 42607 42608 :=
  OptReplay.advanceRup certDb 42607 [(853,241), (7438,496), (42606,257), (21378,384), (281,465), (358,393), (357,417), (38346,473), (7510,336), (7460,264), (21386,296), (7516,344), (24306,272), (4906,512)] (by decide +kernel)
private theorem r42608 : OptReplay.Span certDb 42608 42609 :=
  OptReplay.advanceRup certDb 42608 [(21378,384), (358,393), (357,417), (7460,264), (21386,296), (736,512)] (by decide +kernel)
private theorem r42609 : OptReplay.Span certDb 42609 42610 :=
  OptReplay.advanceRup certDb 42609 [(1246,188), (871,197), (874,149), (782,253), (873,173), (32678,395), (19967,467), (40256,453), (42488,427), (1252,212), (38605,143), (5861,205), (41596,245), (1264,246), (40053,230), (819,167), (761,255), (33867,150), (5599,159), (5581,199), (1237,156), (16480,164), (5989,229), (8612,141), (42604,424), (42605,136), (42607,161), (7381,288), (42608,256), (742,265), (7460,392), (168,489), (40840,504), (34723,465), (1752,401), (38880,448), (39984,512)] (by decide +kernel)
private theorem r42610 : OptReplay.Span certDb 42610 42611 :=
  OptReplay.advanceRup certDb 42610 [(42609,214), (6032,167), (818,247), (6033,159), (1264,244), (17629,157), (1237,512)] (by decide +kernel)
private theorem r42611 : OptReplay.Span certDb 42611 42612 :=
  OptReplay.advanceRup certDb 42611 [(27738,111), (37900,47), (42591,174), (22849,236), (38781,239), (32457,207), (38988,191), (1246,188), (41785,221), (42610,512)] (by decide +kernel)
private theorem r42612 : OptReplay.Span certDb 42612 42613 :=
  OptReplay.advanceRup certDb 42612 [(42569,7), (1101,19), (26022,75), (698,279), (42451,379), (1063,123), (7345,126), (42586,99), (38485,91), (7333,350), (4516,359), (4759,335), (42587,87), (32408,38), (7272,22), (35810,78), (38458,287), (21315,366), (695,303), (22181,262), (42344,271), (4743,343), (588,327), (41926,3), (7270,26), (37706,11), (27426,59), (42582,55), (42571,119), (696,295), (1100,51), (27738,111), (37900,47), (6910,103), (21520,63), (42579,354), (475,363), (478,307), (36797,291), (22544,275), (13987,322), (569,259), (4000,315), (16545,282), (42345,298), (37981,339), (13979,42), (25706,267), (13944,66), (25944,492), (37899,107), (6648,35), (21950,458), (34944,451), (21948,491), (42128,411), (42461,475), (22634,501), (1254,476), (42488,427), (38609,405), (34305,509), (26044,402), (40608,499), (19967,467), (32678,395), (21380,418), (42520,469), (40173,388), (41723,397), (42591,174), (38781,239), (22849,236), (42611,223), (1255,220), (32453,207), (32452,213), (38990,189), (1252,214), (35438,167), (38986,197), (8898,512)] (by decide +kernel)
private theorem r42613 : OptReplay.Span certDb 42613 42614 :=
  OptReplay.advanceRup certDb 42613 [(40819,173), (1243,174), (39023,213), (39019,215), (1252,512)] (by decide +kernel)
private theorem r42614 : OptReplay.Span certDb 42614 42615 :=
  OptReplay.advanceRup certDb 42614 [(1261,236), (40819,173), (36480,253), (42613,191), (1246,188), (933,165), (934,157), (5852,205), (5638,245), (5830,229), (5849,213), (36945,151), (7396,180), (7355,132), (8883,140), (8609,512)] (by decide +kernel)
private theorem r42615 : OptReplay.Span certDb 42615 42616 :=
  OptReplay.advanceRup certDb 42615 [(32408,38), (7272,22), (35810,78), (28600,47), (24309,63), (37699,111), (1261,236), (40819,173), (1243,174), (42614,221), (1255,222), (39020,191), (1246,188), (40076,158), (6033,215), (1252,212), (41596,245), (1264,246), (40054,231), (5610,151), (41568,165), (41569,512)] (by decide +kernel)
private theorem r42616 : OptReplay.Span certDb 42616 42617 :=
  OptReplay.advanceRup certDb 42616 [(38458,287), (21315,366), (695,303), (22181,262), (42344,271), (41926,3), (1063,123), (42586,99), (7270,26), (37706,11), (7278,266), (488,275), (477,363), (4516,359), (42569,7), (42451,379), (38485,91), (42579,354), (42535,299), (4011,259), (33363,283), (16545,512)] (by decide +kernel)
private theorem r42617 : OptReplay.Span certDb 42617 42618 :=
  OptReplay.advanceRup certDb 42617 [(32408,38), (37699,111), (24309,63), (7272,22), (35810,78), (28600,47), (42615,206), (1261,236), (42614,221), (40819,173), (1255,222), (1243,174), (32457,512)] (by decide +kernel)
private theorem r42618 : OptReplay.Span certDb 42618 42619 :=
  OptReplay.advanceRup certDb 42618 [(40402,143), (40818,512)] (by decide +kernel)
private theorem r42619 : OptReplay.Span certDb 42619 42620 :=
  OptReplay.advanceRup certDb 42619 [(37699,111), (35810,78), (28600,47), (40819,173), (39246,223), (1243,174), (862,191), (38784,247), (38610,512)] (by decide +kernel)
private theorem r42620 : OptReplay.Span certDb 42620 42621 :=
  OptReplay.advanceRup certDb 42620 [(345,433), (337,441), (37920,473), (124,497), (36855,465), (34736,505), (7570,512)] (by decide +kernel)
private theorem r42621 : OptReplay.Span certDb 42621 42622 :=
  OptReplay.advanceRup certDb 42621 [(7510,336), (7419,208), (661,297), (807,169), (7391,512)] (by decide +kernel)
private theorem r42622 : OptReplay.Span certDb 42622 42623 :=
  OptReplay.advanceRup certDb 42622 [(7380,416), (345,433), (21379,304), (35985,377), (40630,248), (42621,464), (2646,481), (2974,401), (35377,240), (7369,144), (854,512)] (by decide +kernel)
private theorem r42623 : OptReplay.Span certDb 42623 42624 :=
  OptReplay.advanceRup certDb 42623 [(42605,136), (42622,160), (1028,169), (853,241), (7391,296), (7439,368), (661,337), (39996,345), (4091,361), (7510,464), (7516,472), (7520,488), (2419,512)] (by decide +kernel)
private theorem r42624 : OptReplay.Span certDb 42624 42625 :=
  OptReplay.advanceRup certDb 42624 [(1028,169), (853,241), (7391,296), (7439,368), (738,265), (445,377), (39996,345), (4091,361), (40630,248), (7516,472), (28579,320), (34725,401), (29419,329), (27315,305), (7369,144), (7416,200), (41270,208), (8545,512)] (by decide +kernel)
private theorem r42625 : OptReplay.Span certDb 42625 42626 :=
  OptReplay.advanceRup certDb 42625 [(28492,321), (38966,361), (24790,345), (28579,473), (7516,512)] (by decide +kernel)
private theorem r42626 : OptReplay.Span certDb 42626 42627 :=
  OptReplay.advanceRup certDb 42626 [(5763,201), (854,145), (21818,176), (7416,328), (7370,272), (5489,169), (39049,153), (36491,512)] (by decide +kernel)
private theorem r42627 : OptReplay.Span certDb 42627 42628 :=
  OptReplay.advanceRup certDb 42627 [(41292,166), (7368,158), (5631,247), (41269,214), (6107,199), (28468,321), (32449,377), (7409,192), (40630,248), (42626,241), (7439,368), (39996,297), (4098,353), (7391,168), (7431,224), (6020,512)] (by decide +kernel)
private theorem r42628 : OptReplay.Span certDb 42628 42629 :=
  OptReplay.advanceRup certDb 42628 [(41292,166), (7368,158), (5631,247), (42625,265), (7360,136), (42624,161), (7380,416), (42627,345), (7516,472), (34725,401), (2820,385), (2626,481), (7369,144), (41581,433), (854,241), (14037,512)] (by decide +kernel)
private theorem r42629 : OptReplay.Span certDb 42629 42630 :=
  OptReplay.advanceRup certDb 42629 [(41292,166), (7368,158), (5631,247), (42623,425), (42628,465), (7510,336), (42621,249), (26552,377), (7443,512)] (by decide +kernel)
private theorem r42630 : OptReplay.Span certDb 42630 42631 :=
  OptReplay.advanceRup certDb 42630 [(40630,248), (807,169), (798,241), (7391,296), (7439,368), (656,329), (494,345), (39917,313), (7416,200), (40386,353), (5514,225), (7431,512)] (by decide +kernel)
private theorem r42631 : OptReplay.Span certDb 42631 42632 :=
  OptReplay.advanceRup certDb 42631 [(7510,336), (7419,208), (42630,376), (441,297), (438,345), (31122,369), (7391,168), (7516,472), (7439,240), (807,249), (968,201), (5759,161), (41571,512)] (by decide +kernel)
private theorem r42632 : OptReplay.Span certDb 42632 42633 :=
  OptReplay.advanceRup certDb 42632 [(27696,401), (278,449), (38965,488), (33988,393), (7359,136), (854,241), (41673,225), (7439,368), (7431,352), (430,512)] (by decide +kernel)
private theorem r42633 : OptReplay.Span certDb 42633 42634 :=
  OptReplay.advanceRup certDb 42633 [(1040,153), (41673,225), (41282,512)] (by decide +kernel)
private theorem r42634 : OptReplay.Span certDb 42634 42635 :=
  OptReplay.advanceRup certDb 42634 [(22849,175), (41292,166), (42618,207), (41269,214), (1243,172), (1255,220), (7368,158), (36480,253), (32450,213), (39016,190), (5786,231), (6107,199), (5631,247), (40516,255), (863,151), (8901,196), (1264,244), (928,205), (6066,181), (38815,229), (834,141), (5677,149), (17266,165), (42629,257), (21378,384), (42631,464), (66,505), (278,449), (27696,401), (7442,248), (7369,144), (42632,377), (42633,137), (7360,264), (7359,392), (362,417), (33988,489), (7380,160), (7520,360), (41360,193), (36684,321), (7409,512)] (by decide +kernel)
private theorem r42635 : OptReplay.Span certDb 42635 42636 :=
  OptReplay.advanceRup certDb 42635 [(21378,384), (278,449), (27696,401), (7369,144), (42633,137), (7360,264), (7359,392), (362,417), (33988,489), (7380,160), (7520,360), (41360,193), (36684,321), (7409,512)] (by decide +kernel)
private theorem r42636 : OptReplay.Span certDb 42636 42637 :=
  OptReplay.advanceRup certDb 42636 [(854,241), (41673,225), (7439,368), (7431,352), (578,321), (489,361), (4098,345), (28579,473), (7516,512)] (by decide +kernel)
private theorem r42637 : OptReplay.Span certDb 42637 42638 :=
  OptReplay.advanceRup certDb 42637 [(7443,248), (42635,256), (42625,265), (7360,136), (42636,145), (7370,272), (7369,400), (662,337), (26490,321), (25735,304), (7409,192), (5315,297), (4736,353), (7391,168), (7431,224), (5522,512)] (by decide +kernel)
private theorem r42638 : OptReplay.Span certDb 42638 42639 :=
  OptReplay.advanceRup certDb 42638 [(27489,321), (7409,192), (40331,512)] (by decide +kernel)
private theorem r42639 : OptReplay.Span certDb 42639 42640 :=
  OptReplay.advanceRup certDb 42639 [(42637,376), (42638,257), (21378,384), (66,505), (27696,401), (7369,144), (7442,248), (42632,512)] (by decide +kernel)
private theorem r42640 : OptReplay.Span certDb 42640 42641 :=
  OptReplay.advanceRup certDb 42640 [(42638,257), (441,297), (438,345), (31122,369), (21378,384), (7391,168), (7516,472), (7439,240), (807,249), (968,201), (5759,161), (41571,512)] (by decide +kernel)
private theorem r42641 : OptReplay.Span certDb 42641 42642 :=
  OptReplay.advanceRup certDb 42641 [(42618,207), (22849,175), (41269,214), (1243,172), (41292,166), (42634,222), (36328,247), (5340,255), (37182,191), (5778,231), (5806,151), (916,199), (1264,244), (1246,188), (41279,158), (8901,196), (5700,149), (5688,213), (1008,165), (791,253), (42051,205), (36905,156), (8573,141), (42639,465), (7510,336), (7419,208), (42640,377), (7443,248), (807,169), (798,241), (7391,296), (7439,368), (656,329), (494,345), (39917,313), (7416,200), (40386,353), (5514,225), (7431,512)] (by decide +kernel)
private theorem r42642 : OptReplay.Span certDb 42642 42643 :=
  OptReplay.advanceRup certDb 42642 [(1101,19), (26022,75), (42569,7), (698,279), (42451,379), (1063,123), (7345,126), (42586,99), (38485,91), (7333,350), (4516,359), (4759,335), (42587,87), (38458,287), (21315,366), (695,303), (22181,262), (42344,271), (4743,343), (3798,375), (588,327), (41926,3), (7270,26), (37706,11), (27426,59), (42582,55), (42571,119), (696,295), (1100,51), (32408,38), (7272,22), (35810,78), (42612,15), (7278,266), (477,363), (488,275), (32094,307), (33406,291), (42616,102), (28600,47), (24309,63), (37699,111), (13987,322), (29148,259), (4052,315), (42345,298), (32584,331), (7472,282), (13979,42), (32068,339), (42617,238), (37809,355), (25944,492), (37899,107), (13944,66), (6648,35), (21950,458), (34944,451), (21948,491), (42128,411), (42461,475), (22634,501), (1254,476), (42488,427), (38609,405), (34305,509), (26044,402), (40608,499), (19967,467), (32678,395), (21380,418), (42520,469), (40173,388), (40172,421), (41723,397), (42618,207), (42619,237), (22849,175), (1243,172), (41269,214), (42641,142), (815,247), (37408,223), (865,151), (1264,244), (1255,220), (5679,189), (5681,181), (39016,190), (22860,196), (38836,167), (40069,158), (41267,230), (5786,512)] (by decide +kernel)
private theorem r42643 : OptReplay.Span certDb 42643 42644 :=
  OptReplay.advanceRup certDb 42643 [(41848,39), (41954,111), (31786,23), (33590,15), (7281,512)] (by decide +kernel)
private theorem r42644 : OptReplay.Span certDb 42644 42645 :=
  OptReplay.advanceRup certDb 42644 [(38458,287), (695,303), (21315,366), (4516,359), (4759,335), (22181,262), (42344,271), (7278,266), (477,363), (23566,323), (13987,512)] (by decide +kernel)
private theorem r42645 : OptReplay.Span certDb 42645 42646 :=
  OptReplay.advanceRup certDb 42645 [(614,291), (37815,259), (32480,299), (32475,512)] (by decide +kernel)
private theorem r42646 : OptReplay.Span certDb 42646 42647 :=
  OptReplay.advanceRup certDb 42646 [(38458,287), (41926,3), (1063,123), (42586,99), (7270,26), (37706,11), (42451,379), (7345,126), (42571,119), (42582,55), (42643,71), (42642,346), (42645,267), (7278,270), (34704,263), (7459,358), (24432,327), (4242,367), (26022,75), (42644,351), (7281,22), (31786,38), (696,295), (42569,7), (38485,91), (7319,66), (6585,107), (6648,35), (7339,362), (475,355), (3962,331), (42579,102), (42197,315), (24309,63), (13969,512)] (by decide +kernel)
private theorem r42647 : OptReplay.Span certDb 42647 42648 :=
  OptReplay.advanceRup certDb 42647 [(42451,379), (1063,123), (7345,126), (42571,119), (42582,55), (42643,71), (42642,346), (42645,267), (41926,3), (42586,99), (7270,26), (37706,11), (42569,7), (7278,270), (34704,263), (7267,258), (4025,283), (4026,275), (42646,322), (38774,307), (610,315), (7472,512)] (by decide +kernel)
private theorem r42648 : OptReplay.Span certDb 42648 42649 :=
  OptReplay.advanceRup certDb 42648 [(7345,126), (698,279), (3963,363), (3988,355), (610,315), (42579,102), (7492,298), (42033,23), (4871,259), (7286,274), (7452,282), (4024,512)] (by decide +kernel)
private theorem r42649 : OptReplay.Span certDb 42649 42650 :=
  OptReplay.advanceRup certDb 42649 [(27423,283), (480,339), (7345,126), (38458,287), (7267,262), (7451,274), (39234,331), (7452,354), (34704,271), (4550,359), (17593,334), (16545,102), (4759,351), (42033,23), (13952,78), (7288,62), (6316,512)] (by decide +kernel)
private theorem r42650 : OptReplay.Span certDb 42650 42651 :=
  OptReplay.advanceRup certDb 42650 [(42451,379), (1063,123), (7345,126), (42571,119), (42582,55), (42643,71), (42642,346), (41926,3), (42586,99), (7270,26), (37706,11), (698,279), (42569,7), (26022,75), (38485,91), (1101,19), (42647,14), (42648,323), (42649,258), (4026,275), (7286,22), (42033,103), (42579,354), (478,307), (39250,512)] (by decide +kernel)
private theorem r42651 : OptReplay.Span certDb 42651 42652 :=
  OptReplay.advanceRup certDb 42651 [(42571,119), (42451,379), (1063,123), (7345,126), (42569,7), (41926,3), (38485,91), (42582,55), (42586,99), (7270,26), (37706,11), (42643,71), (42642,346), (42645,267), (42650,110), (34743,15), (34827,38), (37699,103), (7278,270), (42579,354), (34704,263), (478,307), (7267,258), (39250,274), (4026,512)] (by decide +kernel)
private theorem r42652 : OptReplay.Span certDb 42652 42653 :=
  OptReplay.advanceRup certDb 42652 [(35024,63), (42005,55), (34827,38), (23639,79), (33442,512)] (by decide +kernel)
private theorem r42653 : OptReplay.Span certDb 42653 42654 :=
  OptReplay.advanceRup certDb 42653 [(42645,267), (38458,287), (4025,283), (4026,275), (7291,26), (37706,11), (7278,270), (34704,263), (13940,354), (478,307), (39250,512)] (by decide +kernel)
private theorem r42654 : OptReplay.Span certDb 42654 42655 :=
  OptReplay.advanceRup certDb 42654 [(42451,379), (1063,123), (7345,126), (38458,287), (42569,7), (41926,3), (1101,19), (28439,67), (37706,27), (42583,283), (7291,512)] (by decide +kernel)
private theorem r42655 : OptReplay.Span certDb 42655 42656 :=
  OptReplay.advanceRup certDb 42655 [(42451,379), (1063,123), (7345,126), (42651,94), (38108,15), (40008,22), (696,295), (38458,287), (698,279), (42569,7), (26022,75), (41926,3), (1101,19), (480,339), (42645,267), (42654,11), (7278,270), (3836,375), (4242,367), (34704,263), (21315,351), (7267,258), (7459,358), (7515,342), (4026,275), (42653,102), (24432,327), (628,335), (41374,39), (6259,71), (24109,79), (7324,330), (607,323), (37964,34), (7319,66), (6648,512)] (by decide +kernel)
private theorem r42656 : OptReplay.Span certDb 42656 42657 :=
  OptReplay.advanceRup certDb 42656 [(41926,3), (1063,123), (6585,107), (6648,35), (7339,362), (476,275), (475,355), (31838,307), (38969,291), (3977,323), (29655,299), (7296,38), (7482,314), (29629,339), (41374,103), (38957,283), (13940,512)] (by decide +kernel)
private theorem r42657 : OptReplay.Span certDb 42657 42658 :=
  OptReplay.advanceRup certDb 42657 [(38485,91), (1101,19), (42337,99), (27426,59), (26022,75), (7320,106), (37899,43), (42569,7), (1063,123), (1100,51), (1151,71), (37878,47), (33442,78), (7319,322), (7305,298), (42304,314), (5231,512)] (by decide +kernel)
private theorem r42658 : OptReplay.Span certDb 42658 42659 :=
  OptReplay.advanceRup certDb 42658 [(3836,375), (4242,367), (21315,351), (7515,342), (628,335), (38458,287), (34704,263), (7459,358), (24432,327), (41926,3), (42569,7), (7267,258), (1101,19), (42337,99), (27426,59), (42655,347), (42451,379), (1063,123), (7345,126), (42571,119), (42651,94), (42652,111), (1053,87), (38108,15), (40008,22), (35024,63), (42005,55), (696,295), (695,303), (26022,75), (38485,91), (42656,67), (7320,106), (37899,43), (42657,39), (24109,79), (13938,290), (7324,330), (16572,282), (23803,339), (23561,512)] (by decide +kernel)
private theorem r42659 : OptReplay.Span certDb 42659 42660 :=
  OptReplay.advanceRup certDb 42659 [(42569,7), (42451,379), (1063,123), (7345,126), (42571,119), (42651,94), (42652,111), (38458,287), (41926,3), (4242,367), (34704,263), (7267,258), (7459,358), (24432,327), (42658,266), (477,363), (4011,355), (751,283), (29148,323), (7339,106), (13940,102), (6585,67), (6259,71), (7319,512)] (by decide +kernel)
private theorem r42660 : OptReplay.Span certDb 42660 42661 :=
  OptReplay.advanceRup certDb 42660 [(477,363), (27426,59), (26022,75), (1063,123), (38485,91), (1100,51), (7320,106), (37899,43), (13979,314), (4052,323), (39995,283), (23660,299), (7305,46), (41960,71), (7319,326), (42200,512)] (by decide +kernel)
private theorem r42661 : OptReplay.Span certDb 42661 42662 :=
  OptReplay.advanceRup certDb 42661 [(42569,7), (42451,379), (1063,123), (7345,126), (42571,119), (42651,94), (42652,111), (38108,15), (40008,22), (35024,63), (42005,55), (696,295), (695,303), (26022,75), (38485,91), (1101,19), (42337,99), (7280,26), (42659,271), (7457,262), (7278,266), (4550,359), (477,363), (33406,291), (42660,66), (6585,107), (6648,35), (7339,366), (7296,38), (4225,335), (41374,103), (1151,71), (37878,47), (38663,331), (42535,299), (42345,258), (41928,512)] (by decide +kernel)
private theorem r42662 : OptReplay.Span certDb 42662 42663 :=
  OptReplay.advanceRup certDb 42662 [(23912,298), (5017,339), (5231,259), (13944,512)] (by decide +kernel)
private theorem r42663 : OptReplay.Span certDb 42663 42664 :=
  OptReplay.advanceRup certDb 42663 [(40008,22), (1151,39), (39510,512)] (by decide +kernel)
private theorem r42664 : OptReplay.Span certDb 42664 42665 :=
  OptReplay.advanceRup certDb 42664 [(698,279), (7319,322), (42662,315), (42236,362), (3977,259), (23116,298), (13944,338), (4387,512)] (by decide +kernel)
private theorem r42665 : OptReplay.Span certDb 42665 42666 :=
  OptReplay.advanceRup certDb 42665 [(38458,287), (588,351), (34955,375), (24432,359), (7515,342), (7459,262), (4956,512)] (by decide +kernel)
private theorem r42666 : OptReplay.Span certDb 42666 42667 :=
  OptReplay.advanceRup certDb 42666 [(26022,75), (41926,3), (38485,91), (37200,26), (37816,35), (38657,99), (7298,58), (27426,512)] (by decide +kernel)
private theorem r42667 : OptReplay.Span certDb 42667 42668 :=
  OptReplay.advanceRup certDb 42667 [(1101,19), (1063,123), (42569,7), (42666,43), (42665,327), (42451,379), (7345,126), (35793,87), (42664,283), (7272,22), (7319,322), (695,303), (41926,3), (42661,30), (1224,15), (1052,103), (42305,363), (7321,78), (13979,314), (7160,47), (4052,267), (610,347), (7305,298), (7464,330), (5136,512)] (by decide +kernel)
private theorem r42668 : OptReplay.Span certDb 42668 42669 :=
  OptReplay.advanceRup certDb 42668 [(42665,327), (7319,322), (42666,43), (42451,379), (1063,123), (7345,126), (38458,287), (698,279), (695,303), (42569,7), (26022,75), (38485,91), (1101,19), (35793,87), (7272,22), (42664,283), (42667,10), (37706,27), (7291,30), (1224,15), (1052,103), (1055,95), (7321,78), (7160,47), (7305,298), (42581,346), (4871,259), (23196,339), (13944,512)] (by decide +kernel)
private theorem r42669 : OptReplay.Span certDb 42669 42670 :=
  OptReplay.advanceRup certDb 42669 [(42451,379), (1063,123), (7345,126), (42569,7), (35024,95), (42651,30), (33537,87), (39588,23), (7272,512)] (by decide +kernel)
private theorem r42670 : OptReplay.Span certDb 42670 42671 :=
  OptReplay.advanceRup certDb 42670 [(42451,379), (1063,123), (7345,126), (42569,7), (36319,31), (1045,119), (42652,95), (42651,512)] (by decide +kernel)
private theorem r42671 : OptReplay.Span certDb 42671 42672 :=
  OptReplay.advanceRup certDb 42671 [(42670,111), (42669,63), (42668,512)] (by decide +kernel)
private theorem r42672 : OptReplay.Span certDb 42672 42673 :=
  OptReplay.advanceRup certDb 42672 [(42670,111), (42451,379), (1063,123), (7345,126), (696,295), (698,279), (695,303), (41926,3), (1101,19), (42666,43), (42671,70), (42014,39), (42663,95), (42651,30), (37698,55), (35075,15), (31786,23), (7286,274), (488,267), (23671,291), (13938,262), (7296,34), (34704,271), (27814,11), (7278,512)] (by decide +kernel)
private theorem r42673 : OptReplay.Span certDb 42673 42674 :=
  OptReplay.advanceRup certDb 42673 [(7296,290), (31786,23), (23671,275), (7286,512)] (by decide +kernel)
private theorem r42674 : OptReplay.Span certDb 42674 42675 :=
  OptReplay.advanceRup certDb 42674 [(42665,327), (696,295), (38458,287), (7267,258), (7459,358), (38837,367), (4516,351), (7339,362), (7333,346), (3977,323), (3962,331), (13969,314), (42197,512)] (by decide +kernel)
private theorem r42675 : OptReplay.Span certDb 42675 42676 :=
  OptReplay.advanceRup certDb 42675 [(696,295), (698,279), (42569,7), (42451,379), (41926,3), (1063,123), (38485,91), (1100,51), (1101,19), (7345,126), (42670,111), (42672,66), (31686,59), (28439,11), (6585,107), (6648,35), (7287,26), (42337,99), (42661,30), (33537,87), (37698,55), (35075,15), (1052,103), (1055,95), (42673,38), (34525,78), (42014,71), (41377,47), (20453,63), (42674,262), (34704,271), (4550,359), (7278,266), (7336,354), (42535,299), (4011,259), (13942,512)] (by decide +kernel)
private theorem r42676 : OptReplay.Span certDb 42676 42677 :=
  OptReplay.advanceRup certDb 42676 [(7339,362), (476,275), (475,355), (3977,323), (38969,291), (7286,22), (7336,102), (7296,38), (41374,95), (42192,126), (6910,15), (24309,63), (42014,71), (7333,346), (13969,314), (4372,331), (42197,512)] (by decide +kernel)
private theorem r42677 : OptReplay.Span certDb 42677 42678 :=
  OptReplay.advanceRup certDb 42677 [(36319,31), (1045,119), (41949,22), (42652,95), (23555,55), (31786,38), (7333,346), (37699,103), (4026,275), (7336,354), (478,307), (39250,512)] (by decide +kernel)
private theorem r42678 : OptReplay.Span certDb 42678 42679 :=
  OptReplay.advanceRup certDb 42678 [(7333,346), (4026,275), (7286,22), (40357,31), (27738,15), (18587,512)] (by decide +kernel)
private theorem r42679 : OptReplay.Span certDb 42679 42680 :=
  OptReplay.advanceRup certDb 42679 [(37517,339), (4026,275), (37964,512)] (by decide +kernel)
private theorem r42680 : OptReplay.Span certDb 42680 42681 :=
  OptReplay.advanceRup certDb 42680 [(40357,31), (42192,39), (7296,290), (25125,267), (23561,283), (16572,512)] (by decide +kernel)
private theorem r42681 : OptReplay.Span certDb 42681 42682 :=
  OptReplay.advanceRup certDb 42681 [(41926,3), (42569,7), (42675,382), (3330,263), (7267,258), (23554,326), (26725,367), (3320,335), (3277,359), (25949,351), (696,295), (38458,287), (698,279), (42451,379), (26022,75), (38485,91), (1101,19), (28439,11), (6585,107), (6648,35), (42337,99), (42676,110), (42677,127), (42678,94), (26750,15), (23639,79), (7324,330), (37517,339), (42679,347), (42680,23), (7286,274), (23671,291), (3998,355), (7296,38), (7336,102), (41374,512)] (by decide +kernel)
private theorem r42682 : OptReplay.Span certDb 42682 42683 :=
  OptReplay.advanceRup certDb 42682 [(488,267), (23671,291), (35318,299), (13938,38), (7305,46), (36599,119), (38291,512)] (by decide +kernel)
private theorem r42683 : OptReplay.Span certDb 42683 42684 :=
  OptReplay.advanceRup certDb 42683 [(26750,15), (7268,10), (37517,339), (42679,347), (37706,27), (42682,275), (7286,22), (40357,31), (35810,39), (7291,282), (7296,290), (23561,512)] (by decide +kernel)
private theorem r42684 : OptReplay.Span certDb 42684 42685 :=
  OptReplay.advanceRup certDb 42684 [(7324,330), (25125,267), (32739,283), (16572,512)] (by decide +kernel)
private theorem r42685 : OptReplay.Span certDb 42685 42686 :=
  OptReplay.advanceRup certDb 42685 [(41926,3), (1063,123), (1101,19), (42451,379), (695,303), (698,279), (38458,287), (696,295), (42675,382), (3330,263), (42569,7), (7267,258), (42681,67), (42666,43), (23639,79), (26022,75), (3320,335), (7324,330), (42683,34), (27814,11), (26750,15), (3307,343), (25949,351), (38485,91), (42682,275), (7286,22), (40357,31), (1079,119), (35467,87), (35810,39), (40680,363), (39554,71), (42684,291), (42558,266), (29148,323), (41378,339), (16542,512)] (by decide +kernel)
private theorem r42686 : OptReplay.Span certDb 42686 42687 :=
  OptReplay.advanceRup certDb 42686 [(42681,67), (42666,43), (41926,3), (42569,7), (42675,382), (3330,263), (7267,258), (3320,335), (3307,343), (3277,359), (696,295), (38458,287), (698,279), (695,303), (42451,379), (26022,75), (1101,19), (23639,79), (7324,330), (42683,34), (1096,99), (42685,346), (480,339), (4026,275), (607,323), (4864,299), (17734,355), (7286,22), (7336,102), (35467,87), (1107,71), (16542,512)] (by decide +kernel)
private theorem r42687 : OptReplay.Span certDb 42687 42688 :=
  OptReplay.advanceRup certDb 42687 [(41926,3), (42569,7), (42675,382), (3330,263), (7267,258), (3277,359), (25949,351), (38458,287), (698,279), (26022,75), (38485,91), (1101,19), (42686,95), (7333,346), (42678,126), (4025,283), (36319,31), (42677,98), (7291,26), (38657,512)] (by decide +kernel)
private theorem r42688 : OptReplay.Span certDb 42688 42689 :=
  OptReplay.advanceRup certDb 42688 [(815,247), (864,175), (859,207), (865,151), (1264,244), (41269,214), (1249,204), (35264,157), (1237,158), (34884,231), (41267,166), (39513,190), (8600,512)] (by decide +kernel)
private theorem r42689 : OptReplay.Span certDb 42689 42690 :=
  OptReplay.advanceRup certDb 42689 [(1261,236), (1264,244), (33255,221), (33832,205), (1249,206), (33820,512)] (by decide +kernel)
private theorem r42690 : OptReplay.Span certDb 42690 42691 :=
  OptReplay.advanceRup certDb 42690 [(42688,239), (1261,236), (42689,246), (825,167), (1240,164), (19356,205), (1249,206), (977,175), (978,159), (40725,215), (39550,512)] (by decide +kernel)
private theorem r42691 : OptReplay.Span certDb 42691 42692 :=
  OptReplay.advanceRup certDb 42691 [(1240,164), (41292,174), (19356,205), (1249,206), (40725,215), (5325,255), (33476,245), (40418,191), (1246,188), (933,221), (782,253), (16486,512)] (by decide +kernel)
private theorem r42692 : OptReplay.Span certDb 42692 42693 :=
  OptReplay.advanceRup certDb 42692 [(1261,236), (42689,246), (42691,166), (19318,229), (42331,191), (817,231), (1246,188), (871,197), (42087,206), (40328,205), (5620,199), (16483,512)] (by decide +kernel)
private theorem r42693 : OptReplay.Span certDb 42693 42694 :=
  OptReplay.advanceRup certDb 42693 [(38784,175), (5571,207), (34017,231), (41269,214), (41364,512)] (by decide +kernel)
private theorem r42694 : OptReplay.Span certDb 42694 42695 :=
  OptReplay.advanceRup certDb 42694 [(777,253), (5641,213), (8904,512)] (by decide +kernel)
private theorem r42695 : OptReplay.Span certDb 42695 42696 :=
  OptReplay.advanceRup certDb 42695 [(1249,204), (7368,158), (33822,197), (42694,237), (8901,230), (22860,188), (33253,151), (41486,191), (40325,212), (33513,512)] (by decide +kernel)
private theorem r42696 : OptReplay.Span certDb 42696 42697 :=
  OptReplay.advanceRup certDb 42696 [(42695,206), (33833,214), (33518,213), (36486,191), (5809,151), (8904,252), (1246,188), (5404,181), (792,157), (8886,512)] (by decide +kernel)
private theorem r42697 : OptReplay.Span certDb 42697 42698 :=
  OptReplay.advanceRup certDb 42697 [(42693,247), (1264,244), (42696,512)] (by decide +kernel)
private theorem r42698 : OptReplay.Span certDb 42698 42699 :=
  OptReplay.advanceRup certDb 42698 [(42697,167), (41292,174), (858,207), (21804,151), (862,191), (38784,247), (38558,214), (5782,231), (39513,512)] (by decide +kernel)
private theorem r42699 : OptReplay.Span certDb 42699 42700 :=
  OptReplay.advanceRup certDb 42699 [(42690,143), (42692,238), (42698,512)] (by decide +kernel)
private theorem r42700 : OptReplay.Span certDb 42700 42701 :=
  OptReplay.advanceRup certDb 42700 [(36328,247), (42065,231), (42061,207), (37182,191), (41267,166), (1249,204), (1246,188), (5806,151), (40321,237), (33513,213), (40325,512)] (by decide +kernel)
private theorem r42701 : OptReplay.Span certDb 42701 42702 :=
  OptReplay.advanceRup certDb 42701 [(42699,222), (30409,199), (42700,239), (42689,246), (819,167), (820,143), (818,215), (1240,164), (41292,174), (1252,212), (41285,150), (33054,205), (33829,512)] (by decide +kernel)
private theorem r42702 : OptReplay.Span certDb 42702 42703 :=
  OptReplay.advanceRup certDb 42702 [(30409,199), (820,143), (818,215), (41292,174), (1252,212), (41285,150), (33054,205), (32459,181), (33195,512)] (by decide +kernel)
private theorem r42703 : OptReplay.Span certDb 42703 42704 :=
  OptReplay.advanceRup certDb 42703 [(1261,236), (1240,164), (42702,247), (1264,244), (33832,205), (5651,189), (1249,206), (1246,190), (33472,512)] (by decide +kernel)
private theorem r42704 : OptReplay.Span certDb 42704 42705 :=
  OptReplay.advanceRup certDb 42704 [(1261,236), (42703,166), (922,191), (819,247), (1246,188), (40321,205), (1264,244), (5638,221), (33812,512)] (by decide +kernel)
private theorem r42705 : OptReplay.Span certDb 42705 42706 :=
  OptReplay.advanceRup certDb 42705 [(42330,181), (5697,157), (8886,512)] (by decide +kernel)
private theorem r42706 : OptReplay.Span certDb 42706 42707 :=
  OptReplay.advanceRup certDb 42706 [(973,169), (970,193), (974,145), (41753,449), (7408,512)] (by decide +kernel)
private theorem r42707 : OptReplay.Span certDb 42707 42708 :=
  OptReplay.advanceRup certDb 42707 [(7502,448), (41901,393), (23598,512)] (by decide +kernel)
private theorem r42708 : OptReplay.Span certDb 42708 42709 :=
  OptReplay.advanceRup certDb 42708 [(66,385), (34366,449), (28492,265), (27315,305), (24844,433), (21379,512)] (by decide +kernel)
private theorem r42709 : OptReplay.Span certDb 42709 42710 :=
  OptReplay.advanceRup certDb 42709 [(42708,321), (7502,448), (42707,336), (277,401), (23598,392), (1651,489), (34315,265), (34453,369), (14095,512)] (by decide +kernel)
private theorem r42710 : OptReplay.Span certDb 42710 42711 :=
  OptReplay.advanceRup certDb 42710 [(811,169), (808,209), (803,225), (41337,353), (7431,512)] (by decide +kernel)
private theorem r42711 : OptReplay.Span certDb 42711 42712 :=
  OptReplay.advanceRup certDb 42711 [(37976,426), (7524,376), (42183,411), (26552,337), (446,281), (35985,305), (27489,321), (7510,464), (7476,408), (21379,432), (7502,448), (31701,393), (279,425), (2972,385), (19138,512)] (by decide +kernel)
private theorem r42712 : OptReplay.Span certDb 42712 42713 :=
  OptReplay.advanceRup certDb 42712 [(7391,296), (737,289), (445,377), (41336,353), (13996,272), (22895,305), (7479,368), (34306,312), (5283,512)] (by decide +kernel)
private theorem r42713 : OptReplay.Span certDb 42713 42714 :=
  OptReplay.advanceRup certDb 42713 [(23534,305), (37351,451), (7502,448), (433,361), (37521,281), (37733,467), (40663,337), (3678,313), (7510,464), (41982,409), (7476,410), (33470,392), (332,443), (2367,491), (21875,512)] (by decide +kernel)
private theorem r42714 : OptReplay.Span certDb 42714 42715 :=
  OptReplay.advanceRup certDb 42714 [(7442,508), (7524,506), (16942,512)] (by decide +kernel)
private theorem r42715 : OptReplay.Span certDb 42715 42716 :=
  OptReplay.advanceRup certDb 42715 [(910,193), (1030,137), (1029,161), (41415,304), (28524,329), (7416,200), (5733,241), (877,233), (37416,512)] (by decide +kernel)
private theorem r42716 : OptReplay.Span certDb 42716 42717 :=
  OptReplay.advanceRup certDb 42716 [(25132,445), (24535,492), (41574,389), (24320,437), (1245,442), (24593,485), (21720,512)] (by decide +kernel)
private theorem r42717 : OptReplay.Span certDb 42717 42718 :=
  OptReplay.advanceRup certDb 42717 [(20260,445), (20263,443), (1245,512)] (by decide +kernel)
private theorem r42718 : OptReplay.Span certDb 42718 42719 :=
  OptReplay.advanceRup certDb 42718 [(26022,75), (31451,461), (1248,458), (26809,443), (37351,451), (1063,123), (1242,426), (42183,411), (32782,508), (18095,512)] (by decide +kernel)
private theorem r42719 : OptReplay.Span certDb 42719 42720 :=
  OptReplay.advanceRup certDb 42719 [(40140,460), (25436,445), (37932,389), (40161,397), (7532,512)] (by decide +kernel)
private theorem r42720 : OptReplay.Span certDb 42720 42721 :=
  OptReplay.advanceRup certDb 42720 [(441,377), (659,305), (656,329), (37518,512)] (by decide +kernel)
private theorem r42721 : OptReplay.Span certDb 42721 42722 :=
  OptReplay.advanceRup certDb 42721 [(1658,449), (36810,433), (7502,320), (21379,304), (27315,512)] (by decide +kernel)
private theorem r42722 : OptReplay.Span certDb 42722 42723 :=
  OptReplay.advanceRup certDb 42722 [(34723,505), (279,433), (7524,376), (21379,304), (35985,512)] (by decide +kernel)
private theorem r42723 : OptReplay.Span certDb 42723 42724 :=
  OptReplay.advanceRup certDb 42723 [(435,361), (3725,321), (37726,281), (7520,488), (7476,408), (1659,512)] (by decide +kernel)
private theorem r42724 : OptReplay.Span certDb 42724 42725 :=
  OptReplay.advanceRup certDb 42724 [(27843,481), (1659,409), (21388,512)] (by decide +kernel)
private theorem r42725 : OptReplay.Span certDb 42725 42726 :=
  OptReplay.advanceRup certDb 42725 [(3725,321), (435,361), (430,353), (34719,329), (7503,512)] (by decide +kernel)
private theorem r42726 : OptReplay.Span certDb 42726 42727 :=
  OptReplay.advanceRup certDb 42726 [(843,233), (41359,512)] (by decide +kernel)
private theorem r42727 : OptReplay.Span certDb 42727 42728 :=
  OptReplay.advanceRup certDb 42727 [(23883,337), (25627,512)] (by decide +kernel)
private theorem r42728 : OptReplay.Span certDb 42728 42729 :=
  OptReplay.advanceRup certDb 42728 [(62,473), (34723,425), (477,363), (488,275), (42645,347), (33406,291), (28555,299), (42251,323), (41928,330), (22751,307), (7516,474), (7488,426), (21379,432), (31369,392), (280,401), (35658,489), (7470,402), (37351,451), (37346,395), (31800,442), (14095,498), (24256,512)] (by decide +kernel)
private theorem r42729 : OptReplay.Span certDb 42729 42730 :=
  OptReplay.advanceRup certDb 42729 [(62,473), (7460,392), (31725,441), (1721,417), (32534,449), (7551,512)] (by decide +kernel)
private theorem r42730 : OptReplay.Span certDb 42730 42731 :=
  OptReplay.advanceRup certDb 42730 [(22942,499), (62,473), (34723,425), (33358,330), (42209,314), (42729,394), (3171,427), (2805,475), (7488,298), (7516,346), (41977,355), (25780,512)] (by decide +kernel)
private theorem r42731 : OptReplay.Span certDb 42731 42732 :=
  OptReplay.advanceRup certDb 42731 [(66,385), (21378,258), (62,473), (34723,425), (22942,499), (27344,451), (42730,362), (475,355), (3977,323), (38969,291), (7502,448), (1714,417), (34987,481), (24984,457), (7518,482), (2608,459), (2617,419), (7508,330), (3962,347), (528,299), (7516,474), (21400,394), (2805,512)] (by decide +kernel)
private theorem r42732 : OptReplay.Span certDb 42732 42733 :=
  OptReplay.advanceRup certDb 42732 [(62,473), (7502,448), (1714,417), (1713,441), (14110,346), (7500,314), (3962,331), (42197,512)] (by decide +kernel)
private theorem r42733 : OptReplay.Span certDb 42733 42734 :=
  OptReplay.advanceRup certDb 42733 [(62,473), (3977,323), (38969,291), (42732,450), (22749,395), (37351,475), (7460,392), (7516,346), (1723,409), (1712,457), (4025,283), (3962,331), (14096,512)] (by decide +kernel)
private theorem r42734 : OptReplay.Span certDb 42734 42735 :=
  OptReplay.advanceRup certDb 42734 [(413,379), (4025,283), (37732,299), (33358,330), (7492,314), (17734,355), (4018,307), (21379,432), (31369,392), (23869,441), (24844,448), (280,401), (2971,409), (28581,481), (21406,410), (7518,482), (38363,395), (2013,499), (42729,512)] (by decide +kernel)
private theorem r42735 : OptReplay.Span certDb 42735 42736 :=
  OptReplay.advanceRup certDb 42735 [(62,473), (42733,363), (42734,347), (7516,474), (37351,451), (41942,395), (7460,392), (42729,498), (1712,457), (1654,489), (40289,355), (31800,290), (27828,491), (2016,459), (7508,330), (4043,323), (16824,480), (7502,448), (1676,512)] (by decide +kernel)
private theorem r42736 : OptReplay.Span certDb 42736 42737 :=
  OptReplay.advanceRup certDb 42736 [(66,385), (21378,258), (42728,267), (62,473), (42735,442), (22942,499), (42731,282), (4025,347), (7516,474), (26809,459), (2805,395), (7460,392), (42729,362), (1712,457), (4401,331), (7508,512)] (by decide +kernel)
private theorem r42737 : OptReplay.Span certDb 42737 42738 :=
  OptReplay.advanceRup certDb 42737 [(66,385), (21378,258), (42728,267), (62,473), (34723,425), (42736,274), (486,307), (4026,347), (31351,283), (22544,355), (21379,432), (7516,474), (7464,330), (38619,299), (31369,392), (37351,451), (23807,291), (7488,426), (1721,417), (31800,442), (38360,419), (3171,395), (21400,512)] (by decide +kernel)
private theorem r42738 : OptReplay.Span certDb 42738 42739 :=
  OptReplay.advanceRup certDb 42738 [(24256,499), (36555,305), (41653,257), (66,385), (21378,258), (34723,425), (434,313), (429,369), (34481,321), (26665,345), (435,297), (433,353), (35131,265), (7448,336), (19323,329), (42737,403), (26811,427), (7488,298), (38850,307), (5165,275), (21379,432), (7470,400), (280,512)] (by decide +kernel)
private theorem r42739 : OptReplay.Span certDb 42739 42740 :=
  OptReplay.advanceRup certDb 42739 [(5165,275), (5164,283), (528,363), (673,267), (42730,512)] (by decide +kernel)
private theorem r42740 : OptReplay.Span certDb 42740 42741 :=
  OptReplay.advanceRup certDb 42740 [(1715,449), (1723,393), (7502,322), (7460,266), (3481,379), (29148,512)] (by decide +kernel)
private theorem r42741 : OptReplay.Span certDb 42741 42742 :=
  OptReplay.advanceRup certDb 42741 [(36555,305), (41653,257), (66,385), (21378,258), (56,497), (34723,425), (429,369), (34481,321), (26665,345), (435,297), (35131,265), (22942,499), (332,411), (27344,451), (7522,370), (42739,299), (7488,426), (27415,467), (38362,507), (3171,395), (7571,474), (42738,272), (3648,337), (25627,281), (42740,409), (7476,282), (31351,275), (751,267), (4401,363), (42729,512)] (by decide +kernel)
private theorem r42742 : OptReplay.Span certDb 42742 42743 :=
  OptReplay.advanceRup certDb 42742 [(27415,467), (22364,451), (21381,512)] (by decide +kernel)
private theorem r42743 : OptReplay.Span certDb 42743 42744 :=
  OptReplay.advanceRup certDb 42743 [(36555,305), (41653,257), (66,385), (21378,258), (62,473), (34723,425), (34481,321), (26665,345), (435,297), (433,353), (42741,403), (22399,507), (42742,427), (27317,451), (37976,466), (7488,298), (5164,283), (40829,323), (4864,347), (528,363), (4656,355), (7502,448), (7516,474), (1651,489), (34987,481), (1715,409), (24984,457), (26607,491), (26809,459), (27289,411), (16824,328), (7476,280), (42727,512)] (by decide +kernel)
private theorem r42744 : OptReplay.Span certDb 42744 42745 :=
  OptReplay.advanceRup certDb 42744 [(36555,305), (41653,257), (66,385), (21378,258), (21313,315), (56,497), (429,369), (34481,321), (26665,345), (35131,265), (40829,323), (37917,371), (7502,448), (7522,498), (1715,409), (24984,457), (19984,459), (24256,475), (38552,280), (7508,328), (42727,512)] (by decide +kernel)
private theorem r42745 : OptReplay.Span certDb 42745 42746 :=
  OptReplay.advanceRup certDb 42745 [(42743,331), (36555,305), (41653,257), (66,385), (21378,258), (62,473), (34723,425), (26665,345), (435,297), (22399,507), (42742,427), (27317,451), (37976,466), (7488,298), (427,379), (21313,315), (652,339), (42744,282), (4888,347), (32165,275), (7516,474), (7512,370), (26809,459), (27289,411), (4062,307), (21379,432), (27429,272), (31369,392), (23869,441), (280,401), (3648,337), (21389,280), (25627,512)] (by decide +kernel)
private theorem r42746 : OptReplay.Span certDb 42746 42747 :=
  OptReplay.advanceRup certDb 42746 [(56,497), (22942,499), (7522,370), (41928,267), (62,473), (34723,425), (7488,298), (38850,307), (21313,315), (41978,355), (29655,363), (37917,282), (38619,275), (42729,394), (4888,347), (2805,475), (7516,512)] (by decide +kernel)
private theorem r42747 : OptReplay.Span certDb 42747 42748 :=
  OptReplay.advanceRup certDb 42747 [(36555,305), (41653,257), (66,385), (21378,258), (56,497), (429,369), (26665,345), (435,297), (35131,265), (42743,331), (42745,402), (22942,499), (332,411), (7522,370), (41928,267), (42746,426), (39800,459), (3171,395), (7460,392), (1723,409), (1712,457), (7508,328), (42727,281), (7476,282), (4025,347), (31351,275), (41941,339), (42729,362), (38957,315), (23561,291), (3977,323), (7482,512)] (by decide +kernel)
private theorem r42748 : OptReplay.Span certDb 42748 42749 :=
  OptReplay.advanceRup certDb 42748 [(66,385), (21378,258), (573,355), (751,267), (62,473), (34723,425), (4025,347), (7516,474), (41941,339), (41942,395), (23561,291), (7460,392), (1721,417), (31800,450), (28486,483), (34957,419), (7518,480), (21400,298), (1676,449), (4062,307), (24844,433), (21379,512)] (by decide +kernel)
private theorem r42749 : OptReplay.Span certDb 42749 42750 :=
  OptReplay.advanceRup certDb 42749 [(751,267), (34781,379), (7512,338), (26815,307), (32165,275), (32720,362), (4390,315), (21379,432), (7500,440), (23869,512)] (by decide +kernel)
private theorem r42750 : OptReplay.Span certDb 42750 42751 :=
  OptReplay.advanceRup certDb 42750 [(38362,507), (27415,467), (66,385), (21378,258), (56,497), (34723,425), (751,267), (42748,371), (7522,498), (27850,395), (34647,419), (7460,392), (1721,417), (42749,346), (4855,339), (4888,299), (23561,291), (21400,512)] (by decide +kernel)
private theorem r42751 : OptReplay.Span certDb 42751 42752 :=
  OptReplay.advanceRup certDb 42751 [(27415,467), (56,497), (429,369), (7522,498), (27850,395), (36555,305), (41653,257), (66,385), (21378,258), (434,313), (26665,345), (34481,321), (7480,288), (433,353), (35131,265), (1721,417), (1723,409), (1712,457), (14096,474), (2015,459), (7508,328), (31674,272), (42727,281), (3648,337), (7476,410), (1998,483), (21390,290), (36314,379), (572,355), (32202,299), (23637,306), (22087,339), (7518,480), (4885,275), (40832,323), (31171,512)] (by decide +kernel)
private theorem r42752 : OptReplay.Span certDb 42752 42753 :=
  OptReplay.advanceRup certDb 42752 [(27415,467), (56,497), (429,369), (7522,498), (27850,395), (35131,265), (433,353), (435,297), (26665,345), (34481,321), (36555,305), (434,313), (41653,257), (42750,283), (66,385), (21378,258), (42751,393), (7460,266), (25526,416), (17704,362), (23636,306), (1717,441), (4412,315), (7500,512)] (by decide +kernel)
private theorem r42753 : OptReplay.Span certDb 42753 42754 :=
  OptReplay.advanceRup certDb 42753 [(25526,416), (31369,433), (1717,441), (21379,306), (7500,314), (5271,512)] (by decide +kernel)
private theorem r42754 : OptReplay.Span certDb 42754 42755 :=
  OptReplay.advanceRup certDb 42754 [(35131,265), (433,353), (435,297), (26665,345), (34481,321), (429,369), (36555,305), (434,313), (41653,257), (42750,283), (66,385), (21378,258), (56,497), (42752,347), (7464,266), (25125,291), (42753,392), (1721,417), (31800,450), (21390,482), (28486,512)] (by decide +kernel)
private theorem r42755 : OptReplay.Span certDb 42755 42756 :=
  OptReplay.advanceRup certDb 42755 [(36555,305), (41653,257), (66,385), (21378,258), (34723,425), (434,313), (429,369), (34481,321), (26665,345), (435,297), (433,353), (35131,265), (27415,467), (42750,283), (42754,370), (41928,267), (7464,346), (4026,275), (33358,362), (3977,323), (38969,291), (42733,403), (42197,315), (42732,450), (38359,419), (7500,440), (37917,299), (22749,395), (1718,401), (23597,417), (21400,512)] (by decide +kernel)
private theorem r42756 : OptReplay.Span certDb 42756 42757 :=
  OptReplay.advanceRup certDb 42756 [(36555,305), (41653,257), (66,385), (21378,258), (34723,425), (434,313), (34481,321), (435,297), (42755,427), (27317,451), (7488,298), (21313,315), (7500,440), (1713,449), (24844,433), (7502,322), (21379,306), (37926,512)] (by decide +kernel)
private theorem r42757 : OptReplay.Span certDb 42757 42758 :=
  OptReplay.advanceRup certDb 42757 [(62,473), (34723,425), (27317,451), (7488,298), (4864,347), (24966,314), (5136,323), (711,291), (7502,448), (14110,416), (1714,512)] (by decide +kernel)
private theorem r42758 : OptReplay.Span certDb 42758 42759 :=
  OptReplay.advanceRup certDb 42758 [(4864,347), (673,267), (711,291), (7460,392), (31800,512)] (by decide +kernel)
private theorem r42759 : OptReplay.Span certDb 42759 42760 :=
  OptReplay.advanceRup certDb 42759 [(7460,266), (42753,512)] (by decide +kernel)
private theorem r42760 : OptReplay.Span certDb 42760 42761 :=
  OptReplay.advanceRup certDb 42760 [(35131,265), (34481,321), (36555,305), (41653,257), (66,385), (21378,258), (42756,330), (435,297), (434,313), (42757,426), (40318,474), (41942,395), (42740,409), (42759,392), (1654,489), (1712,457), (429,369), (433,353), (31800,290), (40289,355), (25125,267), (38969,363), (23807,275), (32739,283), (4043,323), (42729,498), (7502,448), (34958,482), (28547,411), (27828,491), (2015,459), (34987,481), (7476,280), (16824,328), (42727,512)] (by decide +kernel)
private theorem r42761 : OptReplay.Span certDb 42761 42762 :=
  OptReplay.advanceRup certDb 42761 [(35131,265), (36555,305), (434,313), (41653,257), (66,385), (21378,258), (435,297), (34481,321), (42756,330), (42757,426), (40318,474), (41942,395), (42759,392), (1721,417), (38362,507), (27415,467), (34723,425), (429,369), (36522,370), (42758,299), (42760,346), (42645,267), (4026,275), (3962,363), (612,291), (42729,498), (21400,418), (34647,512)] (by decide +kernel)
private theorem r42762 : OptReplay.Span certDb 42762 42763 :=
  OptReplay.advanceRup certDb 42762 [(42756,330), (36555,305), (41653,257), (66,385), (21378,258), (434,313), (34481,321), (42761,315), (7500,440), (1713,449), (7502,322), (527,363), (31839,512)] (by decide +kernel)
private theorem r42763 : OptReplay.Span certDb 42763 42764 :=
  OptReplay.advanceRup certDb 42763 [(66,385), (21378,258), (42759,392), (1721,417), (34723,425), (24966,299), (7500,440), (23869,433), (21379,306), (37923,291), (5161,267), (21400,512)] (by decide +kernel)
private theorem r42764 : OptReplay.Span certDb 42764 42765 :=
  OptReplay.advanceRup certDb 42764 [(21378,258), (36522,370), (708,291), (4062,299), (32336,267), (21400,512)] (by decide +kernel)
private theorem r42765 : OptReplay.Span certDb 42765 42766 :=
  OptReplay.advanceRup certDb 42765 [(36555,305), (41653,257), (434,313), (435,297), (433,353), (35131,265), (34723,425), (66,385), (21378,258), (42747,443), (42756,330), (42762,450), (22749,395), (28486,483), (34957,419), (42759,392), (1721,417), (42763,314), (36522,370), (42764,307), (21379,432), (23869,441), (24844,448), (28581,481), (7518,354), (36797,291), (4011,267), (41978,299), (21400,512)] (by decide +kernel)
private theorem r42766 : OptReplay.Span certDb 42766 42767 :=
  OptReplay.advanceRup certDb 42766 [(2961,449), (36331,441), (34933,512)] (by decide +kernel)
private theorem r42767 : OptReplay.Span certDb 42767 42768 :=
  OptReplay.advanceRup certDb 42767 [(36522,370), (27317,426), (27415,467), (36555,305), (41653,257), (26665,345), (2961,449), (2978,401), (37920,473), (42766,433), (21379,306), (41790,347), (4051,323), (486,275), (7516,474), (21387,336), (37351,403), (3648,273), (7470,512)] (by decide +kernel)
private theorem r42768 : OptReplay.Span certDb 42768 42769 :=
  OptReplay.advanceRup certDb 42768 [(36522,370), (27317,426), (27415,467), (36555,305), (41653,257), (26665,345), (279,433), (2960,449), (2977,401), (2818,473), (21379,306), (41790,347), (4051,323), (486,275), (7516,474), (21387,336), (37351,403), (3648,273), (7470,512)] (by decide +kernel)
private theorem r42769 : OptReplay.Span certDb 42769 42770 :=
  OptReplay.advanceRup certDb 42769 [(22749,395), (35131,265), (7460,392), (42768,425), (27317,426), (27415,467), (34957,419), (36555,305), (41653,257), (26665,345), (435,297), (42767,417), (21400,298), (42764,307), (5165,275), (4864,347), (5136,323), (21379,432), (280,401), (33818,449), (37919,473), (21387,336), (7516,474), (3648,273), (37351,403), (7470,512)] (by decide +kernel)
private theorem r42770 : OptReplay.Span certDb 42770 42771 :=
  OptReplay.advanceRup certDb 42770 [(36522,370), (23485,507), (28486,483), (21382,410), (27317,426), (27415,467), (22749,395), (36555,305), (26665,345), (35131,265), (7460,392), (42768,425), (42769,384), (278,449), (27696,401), (33988,489), (7559,440), (34298,433), (36696,473), (21379,306), (37338,379), (4062,299), (41790,347), (4051,323), (486,275), (7516,474), (41889,273), (37351,403), (7470,512)] (by decide +kernel)
private theorem r42771 : OptReplay.Span certDb 42771 42772 :=
  OptReplay.advanceRup certDb 42771 [(27317,426), (27415,467), (28486,483), (36555,305), (41653,257), (26665,345), (433,353), (477,363), (488,275), (42645,347), (42251,323), (4011,355), (22751,307), (7518,480), (21379,432), (22420,449), (280,401), (21387,336), (3648,273), (19323,329), (7470,402), (37351,475), (23492,459), (7516,472), (14124,488), (2395,512)] (by decide +kernel)
private theorem r42772 : OptReplay.Span certDb 42772 42773 :=
  OptReplay.advanceRup certDb 42772 [(27317,426), (27415,467), (28486,483), (22749,395), (36555,305), (41653,257), (26665,345), (433,353), (35131,265), (36522,370), (42771,267), (7460,392), (42770,290), (36797,355), (31812,307), (23807,275), (612,347), (4043,323), (7518,480), (21379,432), (22420,449), (34935,401), (40732,473), (21387,336), (7516,474), (3648,273), (37351,403), (7470,512)] (by decide +kernel)
private theorem r42773 : OptReplay.Span certDb 42773 42774 :=
  OptReplay.advanceRup certDb 42773 [(842,145), (843,137), (41532,153), (41290,192), (21815,217), (879,201), (7362,512)] (by decide +kernel)
private theorem r42774 : OptReplay.Span certDb 42774 42775 :=
  OptReplay.advanceRup certDb 42774 [(38605,175), (41495,255), (41269,206), (7425,222), (919,512)] (by decide +kernel)
private theorem r42775 : OptReplay.Span certDb 42775 42776 :=
  OptReplay.advanceRup certDb 42775 [(37125,148), (5870,189), (37122,512)] (by decide +kernel)
private theorem r42776 : OptReplay.Span certDb 42776 42777 :=
  OptReplay.advanceRup certDb 42776 [(24368,396), (41723,512)] (by decide +kernel)
private theorem r42777 : OptReplay.Span certDb 42777 42778 :=
  OptReplay.advanceRup certDb 42777 [(40861,106), (41887,123), (6774,99), (41898,512)] (by decide +kernel)
private theorem r42778 : OptReplay.Span certDb 42778 42779 :=
  OptReplay.advanceRup certDb 42778 [(31219,323), (4399,363), (7319,70), (7339,110), (1107,103), (41954,127), (28772,63), (6718,31), (7273,6), (40679,512)] (by decide +kernel)
private theorem r42779 : OptReplay.Span certDb 42779 42780 :=
  OptReplay.advanceRup certDb 42779 [(27426,115), (7320,74), (34573,512)] (by decide +kernel)
private theorem r42780 : OptReplay.Span certDb 42780 42781 :=
  OptReplay.advanceRup certDb 42780 [(40008,127), (26696,63), (35084,103), (40679,7), (7273,512)] (by decide +kernel)
private theorem r42781 : OptReplay.Span certDb 42781 42782 :=
  OptReplay.advanceRup certDb 42781 [(768,255), (923,191), (6033,175), (36747,239), (7399,512)] (by decide +kernel)
private theorem r42782 : OptReplay.Span certDb 42782 42783 :=
  OptReplay.advanceRup certDb 42782 [(959,173), (36806,245), (7390,168), (7438,240), (5749,512)] (by decide +kernel)
private theorem r42783 : OptReplay.Span certDb 42783 42784 :=
  OptReplay.advanceRup certDb 42783 [(33839,39), (1252,214), (40024,158), (40725,247), (950,175), (915,223), (33090,191), (8904,252), (1243,172), (1246,188), (791,512)] (by decide +kernel)
private theorem r42784 : OptReplay.Span certDb 42784 42785 :=
  OptReplay.advanceRup certDb 42784 [(42780,71), (24854,6), (6531,47), (24062,103), (40008,127), (34619,87), (37031,63), (33839,39), (34847,247), (40028,156), (40031,512)] (by decide +kernel)
private theorem r42785 : OptReplay.Span certDb 42785 42786 :=
  OptReplay.advanceRup certDb 42785 [(40008,127), (34619,87), (6473,79), (37031,63), (24062,103), (24854,6), (6531,47), (42783,212), (7288,54), (950,175), (42784,159), (1237,156), (35395,230), (42141,512)] (by decide +kernel)
private theorem r42786 : OptReplay.Span certDb 42786 42787 :=
  OptReplay.advanceRup certDb 42786 [(32528,318), (42665,512)] (by decide +kernel)
private theorem r42787 : OptReplay.Span certDb 42787 42788 :=
  OptReplay.advanceRup certDb 42787 [(770,159), (769,191), (41280,150), (5341,239), (768,215), (1252,212), (5368,207), (5372,167), (1249,204), (38565,512)] (by decide +kernel)
private theorem r42788 : OptReplay.Span certDb 42788 42789 :=
  OptReplay.advanceRup certDb 42788 [(677,329), (545,361), (7503,352), (29773,344), (626,281), (4906,337), (7377,152), (7420,208), (6006,225), (5753,201), (14073,512)] (by decide +kernel)
private theorem r42789 : OptReplay.Span certDb 42789 42790 :=
  OptReplay.advanceRup certDb 42789 [(5736,225), (5762,201), (14073,512)] (by decide +kernel)
private theorem r42790 : OptReplay.Span certDb 42790 42791 :=
  OptReplay.advanceRup certDb 42790 [(42774,143), (7360,264), (677,329), (545,361), (736,289), (7503,352), (42788,273), (7448,336), (24306,345), (7480,312), (5281,281), (42789,145), (24300,369), (16665,512)] (by decide +kernel)
private theorem r42791 : OptReplay.Span certDb 42791 42792 :=
  OptReplay.advanceRup certDb 42791 [(42774,143), (7360,264), (545,361), (42790,320), (40797,353), (34474,313), (7431,224), (14055,168), (5731,209), (5736,145), (7420,336), (4136,369), (657,273), (16665,512)] (by decide +kernel)
private theorem r42792 : OptReplay.Span certDb 42792 42793 :=
  OptReplay.advanceRup certDb 42792 [(42774,143), (7360,264), (545,361), (736,289), (42791,193), (7409,320), (40797,353), (34474,313), (7431,224), (14055,168), (5731,209), (7420,336), (4136,369), (659,305), (7479,512)] (by decide +kernel)
private theorem r42793 : OptReplay.Span certDb 42793 42794 :=
  OptReplay.advanceRup certDb 42793 [(695,303), (7457,262), (4550,359), (4956,343), (698,279), (42665,327), (38458,287), (42774,143), (7360,264), (545,361), (7435,366), (3758,375), (4225,335), (42792,241), (7439,368), (496,345), (4164,305), (502,273), (41268,352), (26826,336), (4109,313), (40386,512)] (by decide +kernel)
private theorem r42794 : OptReplay.Span certDb 42794 42795 :=
  OptReplay.advanceRup certDb 42794 [(496,345), (25357,336), (4109,313), (40386,512)] (by decide +kernel)
private theorem r42795 : OptReplay.Span certDb 42795 42796 :=
  OptReplay.advanceRup certDb 42795 [(545,361), (42794,353), (7431,224), (25701,313), (36609,337), (799,249), (14055,168), (7420,208), (5895,161), (40766,512)] (by decide +kernel)
private theorem r42796 : OptReplay.Span certDb 42796 42797 :=
  OptReplay.advanceRup certDb 42796 [(38458,287), (695,303), (696,295), (698,279), (7377,152), (7457,262), (4956,343), (4550,359), (3330,383), (7420,208), (7431,224), (42665,327), (6010,145), (6006,193), (41290,512)] (by decide +kernel)
private theorem r42797 : OptReplay.Span certDb 42797 42798 :=
  OptReplay.advanceRup certDb 42797 [(810,249), (6022,169), (14055,512)] (by decide +kernel)
private theorem r42798 : OptReplay.Span certDb 42798 42799 :=
  OptReplay.advanceRup certDb 42798 [(7405,184), (7497,366), (42797,153), (7377,286), (720,279), (3762,375), (7439,240), (841,233), (5739,145), (16665,512)] (by decide +kernel)
private theorem r42799 : OptReplay.Span certDb 42799 42800 :=
  OptReplay.advanceRup certDb 42799 [(7405,184), (42798,302), (632,343), (7420,208), (41746,241), (7439,374), (3761,367), (3843,263), (7435,232), (35919,512)] (by decide +kernel)
private theorem r42800 : OptReplay.Span certDb 42800 42801 :=
  OptReplay.advanceRup certDb 42800 [(42796,319), (7405,184), (42799,382), (38708,327), (23625,375), (7439,240), (841,233), (5735,193), (5739,145), (7435,366), (41290,278), (3255,512)] (by decide +kernel)
private theorem r42801 : OptReplay.Span certDb 42801 42802 :=
  OptReplay.advanceRup certDb 42801 [(42796,319), (7405,184), (42800,225), (7431,358), (39427,343), (450,375), (553,287), (7420,208), (7439,240), (7377,152), (5758,512)] (by decide +kernel)
private theorem r42802 : OptReplay.Span certDb 42802 42803 :=
  OptReplay.advanceRup certDb 42802 [(42774,143), (7420,208), (850,145), (5713,233), (5758,153), (16665,278), (7435,366), (7377,286), (22132,512)] (by decide +kernel)
private theorem r42803 : OptReplay.Span certDb 42803 42804 :=
  OptReplay.advanceRup certDb 42803 [(24292,327), (7405,184), (42774,143), (7435,366), (4180,303), (31190,294), (4182,263), (4181,279), (3270,383), (41299,128), (41327,169), (16665,144), (41914,249), (14055,512)] (by decide +kernel)
private theorem r42804 : OptReplay.Span certDb 42804 42805 :=
  OptReplay.advanceRup certDb 42804 [(7405,184), (42802,342), (24292,327), (42803,232), (5722,153), (882,193), (885,145), (7377,286), (41290,278), (4531,512)] (by decide +kernel)
private theorem r42805 : OptReplay.Span certDb 42805 42806 :=
  OptReplay.advanceRup certDb 42805 [(7405,184), (42804,374), (447,367), (18403,343), (7435,232), (7420,208), (5713,512)] (by decide +kernel)
private theorem r42806 : OptReplay.Span certDb 42806 42807 :=
  OptReplay.advanceRup certDb 42806 [(447,367), (18403,343), (7435,232), (7420,208), (39271,129), (41299,262), (555,287), (19512,279), (7475,512)] (by decide +kernel)
private theorem r42807 : OptReplay.Span certDb 42807 42808 :=
  OptReplay.advanceRup certDb 42807 [(7405,184), (42805,136), (854,145), (843,233), (21807,193), (21787,153), (7435,366), (7377,286), (504,327), (4195,279), (41290,512)] (by decide +kernel)
private theorem r42808 : OptReplay.Span certDb 42808 42809 :=
  OptReplay.advanceRup certDb 42808 [(7405,184), (42807,241), (7439,374), (450,311), (42806,512)] (by decide +kernel)
private theorem r42809 : OptReplay.Span certDb 42809 42810 :=
  OptReplay.advanceRup certDb 42809 [(32522,367), (460,279), (26876,343), (7435,232), (7420,208), (882,193), (885,145), (39271,129), (41290,326), (41299,262), (40476,512)] (by decide +kernel)
private theorem r42810 : OptReplay.Span certDb 42810 42811 :=
  OptReplay.advanceRup certDb 42810 [(769,191), (7405,184), (770,159), (41280,150), (5341,239), (768,215), (841,225), (884,169), (800,249), (843,137), (5722,153), (5708,217), (5713,209), (5721,161), (7362,200), (7420,342), (26875,303), (14055,382), (39095,287), (41434,335), (41489,166), (384,351), (3246,367), (37208,295), (7377,280), (31256,310), (921,199), (5355,231), (14040,320), (19876,353), (39427,359), (7431,512)] (by decide +kernel)
private theorem r42811 : OptReplay.Span certDb 42811 42812 :=
  OptReplay.advanceRup certDb 42811 [(512,303), (4222,311), (3246,383), (34710,263), (40776,286), (34364,327), (41299,128), (743,279), (41327,169), (14055,248), (23607,193), (5488,145), (41290,512)] (by decide +kernel)
private theorem r42812 : OptReplay.Span certDb 42812 42813 :=
  OptReplay.advanceRup certDb 42812 [(769,191), (7405,184), (770,159), (41280,150), (5341,239), (768,215), (761,247), (545,361), (736,289), (738,257), (42809,375), (7439,240), (42810,233), (7435,366), (512,303), (19460,359), (42811,343), (7420,208), (798,249), (5758,153), (5756,169), (14055,382), (38976,287), (7377,280), (626,345), (23901,320), (21893,305), (40797,353), (7479,512)] (by decide +kernel)
private theorem r42813 : OptReplay.Span certDb 42813 42814 :=
  OptReplay.advanceRup certDb 42813 [(736,289), (42812,336), (659,305), (7479,352), (40797,321), (40386,344), (4906,273), (30931,512)] (by decide +kernel)
private theorem r42814 : OptReplay.Span certDb 42814 42815 :=
  OptReplay.advanceRup certDb 42814 [(768,215), (770,159), (769,191), (41280,150), (5341,239), (7405,184), (42809,375), (512,303), (19460,359), (507,335), (42811,343), (7420,208), (7496,310), (5757,161), (798,249), (5756,169), (14055,382), (3261,263), (3253,295), (41299,128), (7381,166), (21791,137), (5355,231), (41746,225), (7431,512)] (by decide +kernel)
private theorem r42815 : OptReplay.Span certDb 42815 42816 :=
  OptReplay.advanceRup certDb 42815 [(769,191), (7405,184), (770,159), (41280,150), (5341,239), (768,215), (42814,367), (7435,232), (841,225), (843,137), (5722,153), (5708,217), (5713,209), (5720,177), (7362,200), (7420,342), (41271,310), (40424,382), (39427,359), (41489,166), (7431,230), (5355,512)] (by decide +kernel)
private theorem r42816 : OptReplay.Span certDb 42816 42817 :=
  OptReplay.advanceRup certDb 42816 [(40424,382), (34709,263), (37208,295), (41299,128), (5922,161), (7381,166), (41268,230), (5355,512)] (by decide +kernel)
private theorem r42817 : OptReplay.Span certDb 42817 42818 :=
  OptReplay.advanceRup certDb 42817 [(768,215), (42816,343), (7420,208), (39271,129), (5907,201), (5910,177), (41299,262), (41271,310), (739,295), (22428,335), (23553,359), (7416,206), (5352,231), (7431,224), (41268,160), (5891,512)] (by decide +kernel)
private theorem r42818 : OptReplay.Span certDb 42818 42819 :=
  OptReplay.advanceRup certDb 42818 [(42815,241), (768,215), (770,159), (769,191), (41280,150), (5341,239), (7405,184), (42809,375), (884,169), (800,249), (42817,366), (512,303), (14055,382), (3246,343), (3261,263), (7420,208), (41299,128), (39271,512)] (by decide +kernel)
private theorem r42819 : OptReplay.Span certDb 42819 42820 :=
  OptReplay.advanceRup certDb 42819 [(512,303), (507,335), (7496,310), (768,215), (7420,208), (41299,128), (36788,279), (38842,193), (37389,201), (974,145), (41290,326), (7410,224), (7416,206), (38454,287), (32517,295), (40416,161), (5352,231), (41268,512)] (by decide +kernel)
private theorem r42820 : OptReplay.Span certDb 42820 42821 :=
  OptReplay.advanceRup certDb 42820 [(38842,193), (974,145), (41290,512)] (by decide +kernel)
private theorem r42821 : OptReplay.Span certDb 42821 42822 :=
  OptReplay.advanceRup certDb 42821 [(769,191), (33985,166), (994,161), (5355,231), (41268,512)] (by decide +kernel)
private theorem r42822 : OptReplay.Span certDb 42822 42823 :=
  OptReplay.advanceRup certDb 42822 [(770,159), (769,191), (41280,150), (5341,239), (545,361), (738,257), (736,289), (677,329), (42813,368), (4164,305), (42794,353), (36609,337), (42818,233), (7435,366), (512,303), (42815,241), (768,215), (7405,184), (42809,375), (496,345), (7480,320), (7420,208), (42819,262), (755,279), (739,295), (3261,383), (32375,327), (42821,193), (41290,144), (5544,249), (6144,169), (14055,512)] (by decide +kernel)
private theorem r42823 : OptReplay.Span certDb 42823 42824 :=
  OptReplay.advanceRup certDb 42823 [(769,191), (7405,184), (770,159), (41280,150), (5341,239), (677,329), (545,361), (736,289), (738,257), (42813,368), (4164,305), (42794,353), (36609,337), (42815,241), (42818,233), (7435,366), (42822,342), (4222,311), (34710,263), (41271,176), (41299,128), (1013,145), (38612,137), (7361,512)] (by decide +kernel)
private theorem r42824 : OptReplay.Span certDb 42824 42825 :=
  OptReplay.advanceRup certDb 42824 [(38842,193), (37389,201), (7361,136), (7410,224), (1030,169), (38612,177), (803,249), (41271,310), (3244,383), (632,303), (14055,512)] (by decide +kernel)
private theorem r42825 : OptReplay.Span certDb 42825 42826 :=
  OptReplay.advanceRup certDb 42825 [(3244,383), (632,303), (14055,512)] (by decide +kernel)
private theorem r42826 : OptReplay.Span certDb 42826 42827 :=
  OptReplay.advanceRup certDb 42826 [(4218,327), (4223,279), (41290,512)] (by decide +kernel)
private theorem r42827 : OptReplay.Span certDb 42827 42828 :=
  OptReplay.advanceRup certDb 42827 [(41299,128), (38842,193), (42824,232), (884,169), (800,249), (42825,311), (42826,303), (7457,294), (14055,382), (3239,351), (40661,327), (34278,286), (3313,279), (41290,512)] (by decide +kernel)
private theorem r42828 : OptReplay.Span certDb 42828 42829 :=
  OptReplay.advanceRup certDb 42828 [(41299,128), (42827,343), (7420,208), (6142,177), (41271,310), (41727,327), (38837,286), (28593,512)] (by decide +kernel)
private theorem r42829 : OptReplay.Span certDb 42829 42830 :=
  OptReplay.advanceRup certDb 42829 [(4531,359), (4943,335), (7507,512)] (by decide +kernel)
private theorem r42830 : OptReplay.Span certDb 42830 42831 :=
  OptReplay.advanceRup certDb 42830 [(1240,164), (5869,237), (6174,157), (1261,110), (1237,30), (40359,512)] (by decide +kernel)
private theorem r42831 : OptReplay.Span certDb 42831 42832 :=
  OptReplay.advanceRup certDb 42831 [(6117,213), (1005,181), (35934,141), (933,221), (5979,229), (8895,54), (40374,512)] (by decide +kernel)
private theorem r42832 : OptReplay.Span certDb 42832 42833 :=
  OptReplay.advanceRup certDb 42832 [(39655,30), (35793,127), (37983,7), (37949,103), (38596,110), (1246,188), (33951,15), (1086,119), (23493,47), (6974,95), (42188,71), (1264,244), (33432,149), (33923,221), (33375,512)] (by decide +kernel)
private theorem r42833 : OptReplay.Span certDb 42833 42834 :=
  OptReplay.advanceRup certDb 42833 [(1246,188), (1249,204), (42830,38), (35810,23), (39655,30), (35793,127), (37983,7), (37949,103), (38596,110), (37318,197), (6711,95), (35587,119), (38968,15), (39341,220), (1264,244), (38597,512)] (by decide +kernel)
private theorem r42834 : OptReplay.Span certDb 42834 42835 :=
  OptReplay.advanceRup certDb 42834 [(769,191), (1246,188), (768,215), (5352,207), (41269,174), (5355,167), (5353,199), (770,159), (41280,150), (5341,239), (761,247), (1249,204), (42787,86), (35793,127), (42830,38), (37983,7), (35810,23), (39655,30), (37949,103), (38596,110), (42831,165), (42832,55), (42833,47), (33419,228), (5978,173), (34016,253), (8889,512)] (by decide +kernel)
private theorem r42835 : OptReplay.Span certDb 42835 42836 :=
  OptReplay.advanceRup certDb 42835 [(1246,188), (35793,127), (37514,7), (1168,55), (1169,47), (1145,95), (37002,119), (1167,71), (24483,103), (7309,110), (1264,244), (38597,221), (33139,181), (33922,229), (8895,512)] (by decide +kernel)
private theorem r42836 : OptReplay.Span certDb 42836 42837 :=
  OptReplay.advanceRup certDb 42836 [(7273,30), (1148,95), (7330,118), (39264,46), (41629,157), (41624,512)] (by decide +kernel)
private theorem r42837 : OptReplay.Span certDb 42837 42838 :=
  OptReplay.advanceRup certDb 42837 [(20454,31), (37983,39), (1237,156), (32668,119), (39338,512)] (by decide +kernel)
private theorem r42838 : OptReplay.Span certDb 42838 42839 :=
  OptReplay.advanceRup certDb 42838 [(42837,7), (42836,102), (1106,111), (37792,31), (1129,55), (36317,15), (7309,46), (7288,22), (1237,156), (37460,94), (41631,119), (39338,512)] (by decide +kernel)
private theorem r42839 : OptReplay.Span certDb 42839 42840 :=
  OptReplay.advanceRup certDb 42839 [(1052,31), (1046,119), (1237,156), (39338,512)] (by decide +kernel)
private theorem r42840 : OptReplay.Span certDb 42840 42841 :=
  OptReplay.advanceRup certDb 42840 [(1252,212), (1264,244), (39761,22), (39338,157), (5643,237), (24109,38), (1237,30), (1261,110), (34823,512)] (by decide +kernel)
private theorem r42841 : OptReplay.Span certDb 42841 42842 :=
  OptReplay.advanceRup certDb 42841 [(768,215), (5352,207), (41269,174), (5355,167), (5353,199), (770,159), (769,191), (41280,150), (5341,239), (761,247), (1246,188), (42834,78), (42835,87), (42838,126), (42840,118), (40102,23), (37391,39), (23457,55), (1047,95), (31328,15), (38977,47), (7288,30), (33702,512)] (by decide +kernel)
private theorem r42842 : OptReplay.Span certDb 42842 42843 :=
  OptReplay.advanceRup certDb 42842 [(40848,95), (31849,15), (23622,55), (34056,205), (37396,512)] (by decide +kernel)
private theorem r42843 : OptReplay.Span certDb 42843 42844 :=
  OptReplay.advanceRup certDb 42843 [(39760,118), (38710,71), (1240,164), (40102,23), (37002,87), (7272,6), (41280,150), (37059,111), (1261,236), (38649,31), (1237,156), (38590,103), (42842,127), (39348,55), (39349,47), (17595,512)] (by decide +kernel)
private theorem r42844 : OptReplay.Span certDb 42844 42845 :=
  OptReplay.advanceRup certDb 42844 [(41269,174), (41280,150), (39760,118), (40102,23), (37391,39), (37002,87), (38710,71), (37059,111), (1252,212), (38649,31), (1237,156), (38590,103), (42843,94), (41631,47), (38684,512)] (by decide +kernel)
private theorem r42845 : OptReplay.Span certDb 42845 42846 :=
  OptReplay.advanceRup certDb 42845 [(5352,207), (770,159), (769,191), (761,247), (768,215), (41280,150), (5341,239), (5353,199), (5355,167), (42841,62), (42844,79), (1249,204), (41269,174), (1252,212), (42787,189), (35773,245), (957,197), (926,221), (1264,118), (7387,164), (37031,30), (40583,141), (35588,47), (37281,512)] (by decide +kernel)
private theorem r42846 : OptReplay.Span certDb 42846 42847 :=
  OptReplay.advanceRup certDb 42846 [(39354,46), (35587,512)] (by decide +kernel)
private theorem r42847 : OptReplay.Span certDb 42847 42848 :=
  OptReplay.advanceRup certDb 42847 [(770,159), (769,191), (41280,150), (5341,239), (768,215), (761,247), (5353,199), (5352,207), (5355,167), (42841,62), (42844,79), (1249,204), (42845,86), (37117,95), (42846,119), (36206,7), (1264,244), (39339,31), (1237,156), (34439,71), (38588,103), (39336,39), (38662,512)] (by decide +kernel)
private theorem r42848 : OptReplay.Span certDb 42848 42849 :=
  OptReplay.advanceRup certDb 42848 [(7435,232), (39271,209), (5922,161), (7420,342), (41534,225), (7431,358), (18403,375), (7468,278), (41268,294), (4530,512)] (by decide +kernel)
private theorem r42849 : OptReplay.Span certDb 42849 42850 :=
  OptReplay.advanceRup certDb 42849 [(41299,128), (42848,366), (42828,144), (974,209), (21599,217), (41914,249), (7421,512)] (by decide +kernel)
private theorem r42850 : OptReplay.Span certDb 42850 42851 :=
  OptReplay.advanceRup certDb 42850 [(1013,177), (41271,310), (3751,375), (4182,359), (4965,287), (33613,295), (7431,224), (41268,160), (6024,512)] (by decide +kernel)
private theorem r42851 : OptReplay.Span certDb 42851 42852 :=
  OptReplay.advanceRup certDb 42851 [(3761,303), (26669,383), (14055,512)] (by decide +kernel)
private theorem r42852 : OptReplay.Span certDb 42852 42853 :=
  OptReplay.advanceRup certDb 42852 [(7405,184), (1013,177), (41271,310), (32509,350), (42850,343), (7420,208), (5544,249), (6144,169), (6145,161), (42851,375), (41268,294), (3253,383), (4210,303), (14055,512)] (by decide +kernel)
private theorem r42853 : OptReplay.Span certDb 42853 42854 :=
  OptReplay.advanceRup certDb 42853 [(3257,383), (32175,303), (681,327), (554,359), (4257,279), (7431,224), (41290,192), (6005,169), (5521,249), (14055,512)] (by decide +kernel)
private theorem r42854 : OptReplay.Span certDb 42854 42855 :=
  OptReplay.advanceRup certDb 42854 [(14055,168), (973,129), (6143,153), (41095,374), (7350,224), (26668,279), (19279,327), (6005,193), (41290,512)] (by decide +kernel)
private theorem r42855 : OptReplay.Span certDb 42855 42856 :=
  OptReplay.advanceRup certDb 42855 [(738,257), (545,361), (769,191), (768,215), (770,159), (41280,150), (5341,239), (42847,231), (7405,184), (42823,271), (42849,262), (42852,145), (42853,295), (677,329), (7503,320), (42854,302), (4192,359), (31047,310), (34755,279), (3843,375), (32140,327), (41290,192), (42821,512)] (by decide +kernel)
private theorem r42856 : OptReplay.Span certDb 42856 42857 :=
  OptReplay.advanceRup certDb 42856 [(545,361), (769,191), (768,215), (770,159), (41280,150), (5341,239), (42847,231), (738,257), (7405,184), (42823,271), (42849,262), (42852,145), (677,329), (7503,320), (26669,375), (34634,327), (3260,279), (42821,193), (41290,512)] (by decide +kernel)
private theorem r42857 : OptReplay.Span certDb 42857 42858 :=
  OptReplay.advanceRup certDb 42857 [(545,361), (769,191), (768,215), (770,159), (41280,150), (5341,239), (42847,231), (738,257), (7405,184), (42823,271), (42849,262), (42852,145), (42853,295), (42856,383), (42855,248), (5542,177), (5543,161), (41271,310), (7382,224), (41268,374), (5521,193), (3761,303), (26668,279), (19279,327), (41290,512)] (by decide +kernel)
private theorem r42858 : OptReplay.Span certDb 42858 42859 :=
  OptReplay.advanceRup certDb 42858 [(738,257), (545,361), (769,191), (768,215), (770,159), (41280,150), (5341,239), (42847,231), (7405,184), (42823,271), (42849,262), (42852,145), (42857,209), (7420,342), (4182,359), (635,279), (631,327), (7431,224), (41290,192), (942,217), (5521,249), (7421,512)] (by decide +kernel)
private theorem r42859 : OptReplay.Span certDb 42859 42860 :=
  OptReplay.advanceRup certDb 42859 [(42823,271), (769,191), (7405,184), (42847,231), (770,159), (41280,150), (5341,239), (768,215), (545,361), (738,257), (42849,262), (42858,367), (7435,232), (34709,343), (7420,208), (5910,177), (41271,310), (23553,359), (17588,326), (681,295), (33942,375), (34634,383), (31868,512)] (by decide +kernel)
private theorem r42860 : OptReplay.Span certDb 42860 42861 :=
  OptReplay.advanceRup certDb 42860 [(7431,224), (7439,374), (41534,208), (5892,153), (5890,177), (5891,161), (39271,129), (7377,286), (41299,262), (3850,295), (3845,311), (35920,512)] (by decide +kernel)
private theorem r42861 : OptReplay.Span certDb 42861 42862 :=
  OptReplay.advanceRup certDb 42861 [(26669,383), (3766,287), (3764,303), (7377,152), (42797,512)] (by decide +kernel)
private theorem r42862 : OptReplay.Span certDb 42862 42863 :=
  OptReplay.advanceRup certDb 42862 [(7439,374), (26669,383), (26668,279), (6142,177), (973,169), (42820,326), (14055,302), (40468,512)] (by decide +kernel)
private theorem r42863 : OptReplay.Span certDb 42863 42864 :=
  OptReplay.advanceRup certDb 42863 [(42823,271), (769,191), (7405,184), (42847,231), (770,159), (41280,150), (5341,239), (768,215), (761,247), (545,361), (736,289), (738,257), (42859,304), (22895,273), (25755,376), (4164,369), (3732,281), (7439,374), (42808,359), (7431,224), (42860,233), (7435,366), (26669,383), (42861,263), (41299,128), (7459,286), (37389,201), (40416,161), (803,249), (3762,311), (42862,209), (7421,216), (21599,145), (39217,177), (17541,512)] (by decide +kernel)
private theorem r42864 : OptReplay.Span certDb 42864 42865 :=
  OptReplay.advanceRup certDb 42864 [(7431,224), (5738,153), (7377,286), (5739,145), (5737,169), (5735,193), (796,249), (841,233), (42774,143), (41299,128), (41752,137), (41746,209), (42801,311), (7420,342), (42826,303), (31248,294), (14055,382), (40661,327), (23771,279), (41290,512)] (by decide +kernel)
private theorem r42865 : OptReplay.Span certDb 42865 42866 :=
  OptReplay.advanceRup certDb 42865 [(7405,184), (545,361), (738,257), (22895,273), (25755,376), (4164,369), (3732,281), (42808,359), (7431,224), (5738,153), (5735,193), (5739,145), (7377,286), (42864,262), (3766,375), (25388,279), (39045,327), (41290,512)] (by decide +kernel)
private theorem r42866 : OptReplay.Span certDb 42866 42867 :=
  OptReplay.advanceRup certDb 42866 [(42853,295), (5291,303), (3340,383), (42854,512)] (by decide +kernel)
private theorem r42867 : OptReplay.Span certDb 42867 42868 :=
  OptReplay.advanceRup certDb 42867 [(844,177), (796,249), (5735,193), (5737,169), (5739,145), (41271,310), (42851,375), (42825,343), (7420,208), (42866,279), (41290,326), (34634,383), (32140,303), (14055,512)] (by decide +kernel)
private theorem r42868 : OptReplay.Span certDb 42868 42869 :=
  OptReplay.advanceRup certDb 42868 [(42867,225), (7431,358), (383,383), (554,295), (4182,343), (4192,303), (7420,208), (798,249), (850,145), (42854,512)] (by decide +kernel)
private theorem r42869 : OptReplay.Span certDb 42869 42870 :=
  OptReplay.advanceRup certDb 42869 [(37136,383), (21481,311), (41271,176), (849,209), (852,145), (5768,193), (5486,249), (1010,169), (7420,342), (14055,302), (42826,512)] (by decide +kernel)
private theorem r42870 : OptReplay.Span certDb 42870 42871 :=
  OptReplay.advanceRup certDb 42870 [(42868,263), (41299,128), (42869,359), (7431,224), (841,233), (844,177), (796,249), (5737,169), (41752,137), (41271,310), (41746,209), (42825,343), (7420,512)] (by decide +kernel)
private theorem r42871 : OptReplay.Span certDb 42871 42872 :=
  OptReplay.advanceRup certDb 42871 [(7405,184), (545,361), (738,257), (42865,305), (42870,512)] (by decide +kernel)
private theorem r42872 : OptReplay.Span certDb 42872 42873 :=
  OptReplay.advanceRup certDb 42872 [(42823,271), (769,191), (7405,184), (42847,231), (770,159), (41280,150), (5341,239), (768,215), (761,247), (545,361), (738,257), (42863,240), (42871,367), (7435,232), (841,225), (884,169), (843,137), (5722,153), (5713,209), (5720,177), (5721,161), (7431,358), (7348,128), (7420,342), (24292,327), (42773,278), (39427,311), (42829,287), (41271,304), (7377,280), (4164,369), (21893,512)] (by decide +kernel)
private theorem r42873 : OptReplay.Span certDb 42873 42874 :=
  OptReplay.advanceRup certDb 42873 [(882,193), (5722,153), (5713,209), (5720,177), (7409,326), (7377,286), (7420,342), (41271,310), (32561,295), (38460,512)] (by decide +kernel)
private theorem r42874 : OptReplay.Span certDb 42874 42875 :=
  OptReplay.advanceRup certDb 42874 [(7405,184), (39427,359), (628,335), (4217,327), (7409,192), (5735,225), (5483,249), (14073,200), (42825,168), (6178,512)] (by decide +kernel)
private theorem r42875 : OptReplay.Span certDb 42875 42876 :=
  OptReplay.advanceRup certDb 42875 [(7405,184), (42873,233), (7435,366), (42874,311), (41271,176), (844,225), (852,145), (5768,193), (5486,249), (1010,169), (7410,200), (42826,303), (7409,326), (14055,382), (41669,512)] (by decide +kernel)
private theorem r42876 : OptReplay.Span certDb 42876 42877 :=
  OptReplay.advanceRup certDb 42876 [(31370,305), (7405,184), (42873,233), (7435,366), (42875,343), (7420,208), (798,249), (849,177), (5758,153), (5754,193), (5756,169), (40114,383), (41271,310), (7377,286), (14055,302), (4248,512)] (by decide +kernel)
private theorem r42877 : OptReplay.Span certDb 42877 42878 :=
  OptReplay.advanceRup certDb 42877 [(3762,287), (31892,327), (7377,152), (7409,192), (6137,512)] (by decide +kernel)
private theorem r42878 : OptReplay.Span certDb 42878 42879 :=
  OptReplay.advanceRup certDb 42878 [(26668,279), (42877,311), (41271,176), (7475,286), (6142,129), (41299,262), (3766,512)] (by decide +kernel)
private theorem r42879 : OptReplay.Span certDb 42879 42880 :=
  OptReplay.advanceRup certDb 42879 [(42878,209), (7420,342), (3750,303), (3751,263), (19279,327), (41299,128), (7409,192), (38842,512)] (by decide +kernel)
private theorem r42880 : OptReplay.Span certDb 42880 42881 :=
  OptReplay.advanceRup certDb 42880 [(7435,232), (800,249), (7420,342), (41534,225), (7421,216), (34709,263), (18403,359), (34628,383), (5901,201), (7459,286), (14073,334), (3808,512)] (by decide +kernel)
private theorem r42881 : OptReplay.Span certDb 42881 42882 :=
  OptReplay.advanceRup certDb 42881 [(42823,271), (769,191), (7405,184), (761,247), (42847,231), (41267,166), (921,199), (770,159), (41280,150), (5341,239), (768,215), (545,361), (736,289), (738,257), (42872,352), (40797,321), (25357,369), (26826,272), (7480,344), (31370,305), (40115,377), (626,281), (42876,241), (7439,374), (42879,367), (7435,232), (882,193), (7409,326), (42880,208), (39271,129), (5910,177), (41299,262), (41271,310), (33942,512)] (by decide +kernel)
private theorem r42882 : OptReplay.Span certDb 42882 42883 :=
  OptReplay.advanceRup certDb 42882 [(659,305), (40797,321), (40386,344), (4906,273), (30931,512)] (by decide +kernel)
private theorem r42883 : OptReplay.Span certDb 42883 42884 :=
  OptReplay.advanceRup certDb 42883 [(545,361), (736,289), (42881,336), (659,305), (42882,353), (36609,369), (7479,512)] (by decide +kernel)
private theorem r42884 : OptReplay.Span certDb 42884 42885 :=
  OptReplay.advanceRup certDb 42884 [(39271,129), (5910,177), (41299,262), (41271,310), (33942,512)] (by decide +kernel)
private theorem r42885 : OptReplay.Span certDb 42885 42886 :=
  OptReplay.advanceRup certDb 42885 [(24431,359), (36312,335), (14073,512)] (by decide +kernel)
private theorem r42886 : OptReplay.Span certDb 42886 42887 :=
  OptReplay.advanceRup certDb 42886 [(1264,244), (37117,95), (36206,7), (1237,156), (41802,14), (5647,237), (36463,102), (1261,110), (28592,55), (17733,47), (35409,512)] (by decide +kernel)
private theorem r42887 : OptReplay.Span certDb 42887 42888 :=
  OptReplay.advanceRup certDb 42887 [(1264,244), (37117,95), (42886,30), (39588,23), (35775,15), (35774,512)] (by decide +kernel)
private theorem r42888 : OptReplay.Span certDb 42888 42889 :=
  OptReplay.advanceRup certDb 42888 [(42887,205), (1264,244), (37117,95), (36206,7), (42774,143), (39588,23), (40536,221), (37949,103), (33537,127), (34111,55), (35775,15), (41804,47), (1258,228), (32817,149), (1243,172), (33858,237), (38628,512)] (by decide +kernel)
private theorem r42889 : OptReplay.Span certDb 42889 42890 :=
  OptReplay.advanceRup certDb 42889 [(5474,253), (5654,237), (8877,126), (1261,110), (1050,512)] (by decide +kernel)
private theorem r42890 : OptReplay.Span certDb 42890 42891 :=
  OptReplay.advanceRup certDb 42890 [(35018,133), (42889,181), (8894,54), (36157,127), (28592,111), (35244,237), (1261,512)] (by decide +kernel)
private theorem r42891 : OptReplay.Span certDb 42891 42892 :=
  OptReplay.advanceRup certDb 42891 [(37117,95), (42847,231), (770,159), (769,191), (41280,150), (5341,239), (761,247), (41267,166), (921,199), (7414,206), (5372,175), (768,215), (36206,7), (1264,244), (42887,205), (42888,31), (1237,156), (41802,14), (36463,102), (42890,173), (1243,46), (17733,111), (1172,55), (1216,39), (8894,180), (34263,512)] (by decide +kernel)
private theorem r42892 : OptReplay.Span certDb 42892 42893 :=
  OptReplay.advanceRup certDb 42892 [(42847,231), (770,159), (769,191), (41280,150), (5341,239), (761,247), (41267,166), (921,199), (7414,206), (5372,175), (42891,118), (6538,71), (6480,111), (1048,127), (38393,7), (7321,102), (1261,236), (30312,31), (40667,47), (1237,156), (1243,172), (35244,512)] (by decide +kernel)
private theorem r42893 : OptReplay.Span certDb 42893 42894 :=
  OptReplay.advanceRup certDb 42893 [(41797,23), (23559,95), (37031,30), (34111,55), (7308,46), (1057,127), (6565,15), (23558,70), (38602,7), (25084,103), (1193,39), (28772,111), (34039,237), (1261,512)] (by decide +kernel)
private theorem r42894 : OptReplay.Span certDb 42894 42895 :=
  OptReplay.advanceRup certDb 42894 [(32550,95), (34111,55), (7330,126), (7308,46), (1057,512)] (by decide +kernel)
private theorem r42895 : OptReplay.Span certDb 42895 42896 :=
  OptReplay.advanceRup certDb 42895 [(761,247), (42847,231), (41267,166), (5372,175), (770,159), (769,191), (41280,150), (5341,239), (768,215), (42892,87), (1252,212), (42893,119), (1264,244), (42894,31), (1237,156), (5685,205), (5663,229), (33781,54), (1258,102), (28828,512)] (by decide +kernel)
private theorem r42896 : OptReplay.Span certDb 42896 42897 :=
  OptReplay.advanceRup certDb 42896 [(1252,212), (28826,103), (5663,229), (1258,512)] (by decide +kernel)
private theorem r42897 : OptReplay.Span certDb 42897 42898 :=
  OptReplay.advanceRup certDb 42897 [(1237,156), (42896,86), (37514,7), (38550,102), (1169,47), (41802,14), (1106,111), (1243,172), (6316,127), (1261,236), (35244,512)] (by decide +kernel)
private theorem r42898 : OptReplay.Span certDb 42898 42899 :=
  OptReplay.advanceRup certDb 42898 [(42897,30), (1148,95), (20453,6), (36206,512)] (by decide +kernel)
private theorem r42899 : OptReplay.Span certDb 42899 42900 :=
  OptReplay.advanceRup certDb 42899 [(1264,244), (42898,512)] (by decide +kernel)
private theorem r42900 : OptReplay.Span certDb 42900 42901 :=
  OptReplay.advanceRup certDb 42900 [(770,159), (769,191), (761,247), (768,215), (41280,150), (5341,239), (42847,231), (41267,166), (5372,175), (921,199), (7414,206), (42895,78), (42899,118), (37002,87), (40102,23), (37437,39), (38710,71), (37059,111), (38649,31), (1237,156), (1252,212), (40429,221), (1261,236), (34263,181), (41596,46), (5641,205), (33812,189), (827,229), (38397,15), (39821,512)] (by decide +kernel)
private theorem r42901 : OptReplay.Span certDb 42901 42902 :=
  OptReplay.advanceRup certDb 42901 [(39811,461), (35376,397), (34779,413), (7543,512)] (by decide +kernel)
private theorem r42902 : OptReplay.Span certDb 42902 42903 :=
  OptReplay.advanceRup certDb 42902 [(7415,456), (14024,472), (2108,512)] (by decide +kernel)
private theorem r42903 : OptReplay.Span certDb 42903 42904 :=
  OptReplay.advanceRup certDb 42903 [(41750,477), (7408,452), (42901,429), (7390,424), (38954,393), (7359,396), (35991,413), (42902,460), (258,469), (40161,405), (7369,400), (123,433), (2143,457), (14052,512)] (by decide +kernel)
private theorem r42904 : OptReplay.Span certDb 42904 42905 :=
  OptReplay.advanceRup certDb 42904 [(31451,421), (40161,405), (7369,400), (26481,385), (3149,393), (2162,417), (16647,512)] (by decide +kernel)
private theorem r42905 : OptReplay.Span certDb 42905 42906 :=
  OptReplay.advanceRup certDb 42905 [(7415,456), (3066,441), (3073,401), (40490,393), (7369,404), (7359,396), (42902,412), (366,512)] (by decide +kernel)
private theorem r42906 : OptReplay.Span certDb 42906 42907 :=
  OptReplay.advanceRup certDb 42906 [(42904,388), (41723,493), (39810,445), (41729,512)] (by decide +kernel)
private theorem r42907 : OptReplay.Span certDb 42907 42908 :=
  OptReplay.advanceRup certDb 42907 [(42906,397), (7359,392), (2140,457), (125,401), (1638,505), (33818,433), (7369,404), (14052,468), (41778,512)] (by decide +kernel)
private theorem r42908 : OptReplay.Span certDb 42908 42909 :=
  OptReplay.advanceRup certDb 42908 [(42905,460), (42907,428), (28038,509), (37379,437), (18924,445), (7442,504), (36433,397), (41900,392), (41427,433), (34736,512)] (by decide +kernel)
private theorem r42909 : OptReplay.Span certDb 42909 42910 :=
  OptReplay.advanceRup certDb 42909 [(31435,421), (28038,509), (37379,437), (7442,504), (36433,397), (32254,385), (14002,512)] (by decide +kernel)
private theorem r42910 : OptReplay.Span certDb 42910 42911 :=
  OptReplay.advanceRup certDb 42910 [(42908,425), (7390,428), (42909,461), (7415,456), (1620,505), (24979,473), (2139,401), (2140,393), (7442,508), (14024,412), (7369,404), (1529,512)] (by decide +kernel)
private theorem r42911 : OptReplay.Span certDb 42911 42912 :=
  OptReplay.advanceRup certDb 42911 [(7349,128), (7438,496), (42903,448), (42910,512)] (by decide +kernel)
private theorem r42912 : OptReplay.Span certDb 42912 42913 :=
  OptReplay.advanceRup certDb 42912 [(7415,456), (1620,505), (24979,473), (2139,401), (2140,393), (7442,508), (14024,412), (7369,404), (1421,512)] (by decide +kernel)
private theorem r42913 : OptReplay.Span certDb 42913 42914 :=
  OptReplay.advanceRup certDb 42913 [(7390,428), (42909,512)] (by decide +kernel)
private theorem r42914 : OptReplay.Span certDb 42914 42915 :=
  OptReplay.advanceRup certDb 42914 [(7497,302), (31435,421), (28038,509), (260,469), (18924,445), (26533,477), (1949,405), (26194,493), (26775,397), (38331,484), (26412,512)] (by decide +kernel)
private theorem r42915 : OptReplay.Span certDb 42915 42916 :=
  OptReplay.advanceRup certDb 42915 [(7442,504), (32717,444), (1622,457), (41427,433), (1638,393), (37375,477), (14052,468), (7359,396), (32036,512)] (by decide +kernel)
private theorem r42916 : OptReplay.Span certDb 42916 42917 :=
  OptReplay.advanceRup certDb 42916 [(42904,388), (38382,512)] (by decide +kernel)
private theorem r42917 : OptReplay.Span certDb 42917 42918 :=
  OptReplay.advanceRup certDb 42917 [(42912,460), (37378,437), (42913,424), (42914,429), (42915,508), (21,469), (42916,397), (7359,392), (2140,457), (1638,505), (33818,433), (14052,512)] (by decide +kernel)
private theorem r42918 : OptReplay.Span certDb 42918 42919 :=
  OptReplay.advanceRup certDb 42918 [(18582,465), (7359,392), (42024,504), (35909,473), (40763,457), (1751,409), (16663,512)] (by decide +kernel)
private theorem r42919 : OptReplay.Span certDb 42919 42920 :=
  OptReplay.advanceRup certDb 42919 [(20,477), (38172,413), (42918,396), (1412,445), (31451,421), (38421,453), (7555,512)] (by decide +kernel)
private theorem r42920 : OptReplay.Span certDb 42920 42921 :=
  OptReplay.advanceRup certDb 42920 [(37378,437), (42914,429), (7390,424), (42919,509), (7442,504), (37383,472), (1698,512)] (by decide +kernel)
private theorem r42921 : OptReplay.Span certDb 42921 42922 :=
  OptReplay.advanceRup certDb 42921 [(28635,421), (14002,396), (23508,493), (1907,485), (2908,453), (7568,512)] (by decide +kernel)
private theorem r42922 : OptReplay.Span certDb 42922 42923 :=
  OptReplay.advanceRup certDb 42922 [(800,249), (7421,216), (5901,201), (882,193), (885,145), (7349,128), (5923,137), (36575,153), (5922,161), (884,169), (42917,497), (42920,461), (7415,456), (24291,504), (24979,473), (1725,425), (33731,385), (7390,428), (42921,469), (14075,508), (35187,397), (1416,421), (14002,512)] (by decide +kernel)
private theorem r42923 : OptReplay.Span certDb 42923 42924 :=
  OptReplay.advanceRup certDb 42923 [(16942,507), (1418,397), (19,485), (7359,392), (28126,123), (2656,481), (40738,409), (27380,385), (7345,378), (21421,512)] (by decide +kernel)
private theorem r42924 : OptReplay.Span certDb 42924 42925 :=
  OptReplay.advanceRup certDb 42924 [(27380,385), (242,473), (38880,425), (42921,469), (14075,512)] (by decide +kernel)
private theorem r42925 : OptReplay.Span certDb 42925 42926 :=
  OptReplay.advanceRup certDb 42925 [(7415,456), (42923,509), (7442,504), (42924,393), (7359,396), (37763,437), (2908,469), (14075,472), (62,465), (39226,433), (1696,425), (16701,512)] (by decide +kernel)
private theorem r42926 : OptReplay.Span certDb 42926 42927 :=
  OptReplay.advanceRup certDb 42926 [(32579,493), (7442,504), (7563,444), (40763,393), (1953,397), (7359,512)] (by decide +kernel)
private theorem r42927 : OptReplay.Span certDb 42927 42928 :=
  OptReplay.advanceRup certDb 42927 [(443,377), (7415,456), (42925,429), (7390,424), (295,433), (23296,385), (21379,306), (21378,258), (42926,508), (21284,499), (27344,451), (40596,512)] (by decide +kernel)
private theorem r42928 : OptReplay.Span certDb 42928 42929 :=
  OptReplay.advanceRup certDb 42928 [(36567,485), (25905,437), (36060,405), (38172,413), (1405,445), (7548,512)] (by decide +kernel)
private theorem r42929 : OptReplay.Span certDb 42929 42930 :=
  OptReplay.advanceRup certDb 42929 [(36567,485), (25905,437), (42914,429), (7390,424), (42928,509), (7442,504), (21492,397), (1752,393), (7359,512)] (by decide +kernel)
private theorem r42930 : OptReplay.Span certDb 42930 42931 :=
  OptReplay.advanceRup certDb 42930 [(1261,236), (37002,87), (7497,302), (800,249), (7421,216), (5901,201), (882,193), (885,145), (7349,128), (5923,137), (36575,153), (5922,161), (884,169), (41631,95), (38977,127), (28600,103), (1258,228), (41506,189), (866,205), (39865,181), (34351,133), (5844,173), (867,197), (781,253), (5848,141), (42911,500), (42922,449), (7408,452), (36060,405), (7369,400), (42929,461), (7415,456), (42927,496), (2109,473), (2143,425), (121,465), (123,433), (125,393), (14024,412), (7359,396), (1965,437), (2910,469), (16701,512)] (by decide +kernel)
private theorem r42931 : OptReplay.Span certDb 42931 42932 :=
  OptReplay.advanceRup certDb 42931 [(125,393), (2093,481), (7359,396), (7430,484), (25932,512)] (by decide +kernel)
private theorem r42932 : OptReplay.Span certDb 42932 42933 :=
  OptReplay.advanceRup certDb 42932 [(2910,469), (31434,509), (7442,504), (14075,472), (23862,512)] (by decide +kernel)
private theorem r42933 : OptReplay.Span certDb 42933 42934 :=
  OptReplay.advanceRup certDb 42933 [(25932,485), (7430,480), (32221,385), (2656,393), (42932,413), (14024,472), (14006,504), (1670,512)] (by decide +kernel)
private theorem r42934 : OptReplay.Span certDb 42934 42935 :=
  OptReplay.advanceRup certDb 42934 [(36060,405), (42931,497), (42933,397), (7359,392), (2656,481), (242,473), (7430,484), (19,509), (183,389), (1902,445), (14075,468), (36866,412), (25094,512)] (by decide +kernel)
private theorem r42935 : OptReplay.Span certDb 42935 42936 :=
  OptReplay.advanceRup certDb 42935 [(42934,453), (7408,448), (196,481), (24979,473), (3079,393), (7430,484), (14024,412), (7359,396), (1910,512)] (by decide +kernel)
private theorem r42936 : OptReplay.Span certDb 42936 42937 :=
  OptReplay.advanceRup certDb 42936 [(7415,456), (42935,401), (7369,404), (41778,469), (36060,453), (26247,437), (7562,428), (7408,448), (1417,509), (42912,497), (24979,473), (14075,512)] (by decide +kernel)
private theorem r42937 : OptReplay.Span certDb 42937 42938 :=
  OptReplay.advanceRup certDb 42937 [(41778,469), (40120,413), (36060,453), (98,397), (37377,485), (7408,448), (7359,392), (7430,480), (2097,497), (2633,473), (2665,409), (196,457), (14075,508), (16663,476), (20,512)] (by decide +kernel)
private theorem r42938 : OptReplay.Span certDb 42938 42939 :=
  OptReplay.advanceRup certDb 42938 [(1685,481), (1737,409), (7430,484), (1901,397), (181,413), (26412,444), (16663,476), (1891,512)] (by decide +kernel)
private theorem r42939 : OptReplay.Span certDb 42939 42940 :=
  OptReplay.advanceRup certDb 42939 [(277,465), (42938,505), (7570,496), (7442,508), (2096,481), (19,485), (7430,512)] (by decide +kernel)
private theorem r42940 : OptReplay.Span certDb 42940 42941 :=
  OptReplay.advanceRup certDb 42940 [(1699,505), (2111,497), (2836,433), (7442,508), (42714,378), (21379,306), (21284,499), (35372,371), (7522,512)] (by decide +kernel)
private theorem r42941 : OptReplay.Span certDb 42941 42942 :=
  OptReplay.advanceRup certDb 42941 [(42939,456), (196,481), (3079,393), (7430,484), (7359,396), (1901,512)] (by decide +kernel)
private theorem r42942 : OptReplay.Span certDb 42942 42943 :=
  OptReplay.advanceRup certDb 42942 [(26481,385), (21378,258), (42940,473), (42941,512)] (by decide +kernel)
private theorem r42943 : OptReplay.Span certDb 42943 42944 :=
  OptReplay.advanceRup certDb 42943 [(42936,460), (42937,405), (7369,400), (42942,449), (7408,452), (36567,485), (42928,509), (7430,480), (7442,504), (21492,397), (1694,393), (7359,512)] (by decide +kernel)
private theorem r42944 : OptReplay.Span certDb 42944 42945 :=
  OptReplay.advanceRup certDb 42944 [(123,433), (125,393), (7359,396), (31451,421), (290,413), (14037,480), (2096,449), (40363,385), (54,505), (7408,452), (14006,484), (36567,512)] (by decide +kernel)
private theorem r42945 : OptReplay.Span certDb 42945 42946 :=
  OptReplay.advanceRup certDb 42945 [(26557,420), (36567,485), (3025,397), (7430,480), (7359,392), (2104,409), (2094,457), (119,473), (37096,512)] (by decide +kernel)
private theorem r42946 : OptReplay.Span certDb 42946 42947 :=
  OptReplay.advanceRup certDb 42946 [(7430,480), (54,505), (200,385), (14006,512)] (by decide +kernel)
private theorem r42947 : OptReplay.Span certDb 42947 42948 :=
  OptReplay.advanceRup certDb 42947 [(7442,508), (33818,433), (28038,429), (14052,512)] (by decide +kernel)
private theorem r42948 : OptReplay.Span certDb 42948 42949 :=
  OptReplay.advanceRup certDb 42948 [(34849,506), (24480,355), (37338,331), (34245,491), (14123,512)] (by decide +kernel)
private theorem r42949 : OptReplay.Span certDb 42949 42950 :=
  OptReplay.advanceRup certDb 42949 [(42948,379), (7345,122), (1063,83), (7328,338), (1251,466), (40518,506), (21868,512)] (by decide +kernel)
private theorem r42950 : OptReplay.Span certDb 42950 42951 :=
  OptReplay.advanceRup certDb 42950 [(27344,451), (1263,114), (42949,307), (7312,50), (1100,83), (1095,99), (1102,35), (7328,338), (7296,290), (31574,275), (649,323), (41938,122), (7286,18), (35781,512)] (by decide +kernel)
private theorem r42951 : OptReplay.Span certDb 42951 42952 :=
  OptReplay.advanceRup certDb 42951 [(1100,83), (1095,99), (1102,35), (7328,338), (7296,290), (653,275), (649,323), (41938,122), (7286,18), (35781,512)] (by decide +kernel)
private theorem r42952 : OptReplay.Span certDb 42952 42953 :=
  OptReplay.advanceRup certDb 42952 [(21378,258), (42951,115), (28338,459), (31654,443), (22389,507), (1245,58), (21421,379), (7345,122), (6457,3), (6448,75), (35837,82), (31506,512)] (by decide +kernel)
private theorem r42953 : OptReplay.Span certDb 42953 42954 :=
  OptReplay.advanceRup certDb 42953 [(22389,507), (7508,330), (40518,339), (671,299), (21391,512)] (by decide +kernel)
private theorem r42954 : OptReplay.Span certDb 42954 42955 :=
  OptReplay.advanceRup certDb 42954 [(42944,401), (7369,404), (41778,469), (40120,413), (42945,453), (7408,448), (42946,484), (180,437), (2564,397), (7359,392), (2097,481), (2140,457), (2127,465), (119,473), (38852,385), (21378,258), (42947,504), (1638,425), (1642,409), (16663,476), (20104,445), (27298,493), (23690,421), (21449,509), (42950,498), (42952,51), (7312,306), (42953,458), (23491,443), (19984,467), (28338,114), (36012,83), (1251,512)] (by decide +kernel)
private theorem r42955 : OptReplay.Span certDb 42955 42956 :=
  OptReplay.advanceRup certDb 42955 [(7415,456), (42905,425), (2140,393), (2138,417), (7526,512)] (by decide +kernel)
private theorem r42956 : OptReplay.Span certDb 42956 42957 :=
  OptReplay.advanceRup certDb 42956 [(7415,456), (23608,481), (7430,484), (42955,449), (7408,452), (182,421), (14037,432), (275,465), (123,401), (7527,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 40077 42957 :=
  (OptReplay.join certDb 40077 41517 42957 (OptReplay.join certDb 40077 40797 41517 (OptReplay.join certDb 40077 40437 40797 (OptReplay.join certDb 40077 40257 40437 (OptReplay.join certDb 40077 40167 40257 (OptReplay.join certDb 40077 40122 40167 (OptReplay.join certDb 40077 40099 40122 (OptReplay.join certDb 40077 40088 40099 (OptReplay.join certDb 40077 40082 40088 (OptReplay.join certDb 40077 40079 40082 (OptReplay.join certDb 40077 40078 40079 r40077 r40078) (OptReplay.join certDb 40079 40080 40082 r40079 (OptReplay.join certDb 40080 40081 40082 r40080 r40081))) (OptReplay.join certDb 40082 40085 40088 (OptReplay.join certDb 40082 40083 40085 r40082 (OptReplay.join certDb 40083 40084 40085 r40083 r40084)) (OptReplay.join certDb 40085 40086 40088 r40085 (OptReplay.join certDb 40086 40087 40088 r40086 r40087)))) (OptReplay.join certDb 40088 40093 40099 (OptReplay.join certDb 40088 40090 40093 (OptReplay.join certDb 40088 40089 40090 r40088 r40089) (OptReplay.join certDb 40090 40091 40093 r40090 (OptReplay.join certDb 40091 40092 40093 r40091 r40092))) (OptReplay.join certDb 40093 40096 40099 (OptReplay.join certDb 40093 40094 40096 r40093 (OptReplay.join certDb 40094 40095 40096 r40094 r40095)) (OptReplay.join certDb 40096 40097 40099 r40096 (OptReplay.join certDb 40097 40098 40099 r40097 r40098))))) (OptReplay.join certDb 40099 40110 40122 (OptReplay.join certDb 40099 40104 40110 (OptReplay.join certDb 40099 40101 40104 (OptReplay.join certDb 40099 40100 40101 r40099 r40100) (OptReplay.join certDb 40101 40102 40104 r40101 (OptReplay.join certDb 40102 40103 40104 r40102 r40103))) (OptReplay.join certDb 40104 40107 40110 (OptReplay.join certDb 40104 40105 40107 r40104 (OptReplay.join certDb 40105 40106 40107 r40105 r40106)) (OptReplay.join certDb 40107 40108 40110 r40107 (OptReplay.join certDb 40108 40109 40110 r40108 r40109)))) (OptReplay.join certDb 40110 40116 40122 (OptReplay.join certDb 40110 40113 40116 (OptReplay.join certDb 40110 40111 40113 r40110 (OptReplay.join certDb 40111 40112 40113 r40111 r40112)) (OptReplay.join certDb 40113 40114 40116 r40113 (OptReplay.join certDb 40114 40115 40116 r40114 r40115))) (OptReplay.join certDb 40116 40119 40122 (OptReplay.join certDb 40116 40117 40119 r40116 (OptReplay.join certDb 40117 40118 40119 r40117 r40118)) (OptReplay.join certDb 40119 40120 40122 r40119 (OptReplay.join certDb 40120 40121 40122 r40120 r40121)))))) (OptReplay.join certDb 40122 40144 40167 (OptReplay.join certDb 40122 40133 40144 (OptReplay.join certDb 40122 40127 40133 (OptReplay.join certDb 40122 40124 40127 (OptReplay.join certDb 40122 40123 40124 r40122 r40123) (OptReplay.join certDb 40124 40125 40127 r40124 (OptReplay.join certDb 40125 40126 40127 r40125 r40126))) (OptReplay.join certDb 40127 40130 40133 (OptReplay.join certDb 40127 40128 40130 r40127 (OptReplay.join certDb 40128 40129 40130 r40128 r40129)) (OptReplay.join certDb 40130 40131 40133 r40130 (OptReplay.join certDb 40131 40132 40133 r40131 r40132)))) (OptReplay.join certDb 40133 40138 40144 (OptReplay.join certDb 40133 40135 40138 (OptReplay.join certDb 40133 40134 40135 r40133 r40134) (OptReplay.join certDb 40135 40136 40138 r40135 (OptReplay.join certDb 40136 40137 40138 r40136 r40137))) (OptReplay.join certDb 40138 40141 40144 (OptReplay.join certDb 40138 40139 40141 r40138 (OptReplay.join certDb 40139 40140 40141 r40139 r40140)) (OptReplay.join certDb 40141 40142 40144 r40141 (OptReplay.join certDb 40142 40143 40144 r40142 r40143))))) (OptReplay.join certDb 40144 40155 40167 (OptReplay.join certDb 40144 40149 40155 (OptReplay.join certDb 40144 40146 40149 (OptReplay.join certDb 40144 40145 40146 r40144 r40145) (OptReplay.join certDb 40146 40147 40149 r40146 (OptReplay.join certDb 40147 40148 40149 r40147 r40148))) (OptReplay.join certDb 40149 40152 40155 (OptReplay.join certDb 40149 40150 40152 r40149 (OptReplay.join certDb 40150 40151 40152 r40150 r40151)) (OptReplay.join certDb 40152 40153 40155 r40152 (OptReplay.join certDb 40153 40154 40155 r40153 r40154)))) (OptReplay.join certDb 40155 40161 40167 (OptReplay.join certDb 40155 40158 40161 (OptReplay.join certDb 40155 40156 40158 r40155 (OptReplay.join certDb 40156 40157 40158 r40156 r40157)) (OptReplay.join certDb 40158 40159 40161 r40158 (OptReplay.join certDb 40159 40160 40161 r40159 r40160))) (OptReplay.join certDb 40161 40164 40167 (OptReplay.join certDb 40161 40162 40164 r40161 (OptReplay.join certDb 40162 40163 40164 r40162 r40163)) (OptReplay.join certDb 40164 40165 40167 r40164 (OptReplay.join certDb 40165 40166 40167 r40165 r40166))))))) (OptReplay.join certDb 40167 40212 40257 (OptReplay.join certDb 40167 40189 40212 (OptReplay.join certDb 40167 40178 40189 (OptReplay.join certDb 40167 40172 40178 (OptReplay.join certDb 40167 40169 40172 (OptReplay.join certDb 40167 40168 40169 r40167 r40168) (OptReplay.join certDb 40169 40170 40172 r40169 (OptReplay.join certDb 40170 40171 40172 r40170 r40171))) (OptReplay.join certDb 40172 40175 40178 (OptReplay.join certDb 40172 40173 40175 r40172 (OptReplay.join certDb 40173 40174 40175 r40173 r40174)) (OptReplay.join certDb 40175 40176 40178 r40175 (OptReplay.join certDb 40176 40177 40178 r40176 r40177)))) (OptReplay.join certDb 40178 40183 40189 (OptReplay.join certDb 40178 40180 40183 (OptReplay.join certDb 40178 40179 40180 r40178 r40179) (OptReplay.join certDb 40180 40181 40183 r40180 (OptReplay.join certDb 40181 40182 40183 r40181 r40182))) (OptReplay.join certDb 40183 40186 40189 (OptReplay.join certDb 40183 40184 40186 r40183 (OptReplay.join certDb 40184 40185 40186 r40184 r40185)) (OptReplay.join certDb 40186 40187 40189 r40186 (OptReplay.join certDb 40187 40188 40189 r40187 r40188))))) (OptReplay.join certDb 40189 40200 40212 (OptReplay.join certDb 40189 40194 40200 (OptReplay.join certDb 40189 40191 40194 (OptReplay.join certDb 40189 40190 40191 r40189 r40190) (OptReplay.join certDb 40191 40192 40194 r40191 (OptReplay.join certDb 40192 40193 40194 r40192 r40193))) (OptReplay.join certDb 40194 40197 40200 (OptReplay.join certDb 40194 40195 40197 r40194 (OptReplay.join certDb 40195 40196 40197 r40195 r40196)) (OptReplay.join certDb 40197 40198 40200 r40197 (OptReplay.join certDb 40198 40199 40200 r40198 r40199)))) (OptReplay.join certDb 40200 40206 40212 (OptReplay.join certDb 40200 40203 40206 (OptReplay.join certDb 40200 40201 40203 r40200 (OptReplay.join certDb 40201 40202 40203 r40201 r40202)) (OptReplay.join certDb 40203 40204 40206 r40203 (OptReplay.join certDb 40204 40205 40206 r40204 r40205))) (OptReplay.join certDb 40206 40209 40212 (OptReplay.join certDb 40206 40207 40209 r40206 (OptReplay.join certDb 40207 40208 40209 r40207 r40208)) (OptReplay.join certDb 40209 40210 40212 r40209 (OptReplay.join certDb 40210 40211 40212 r40210 r40211)))))) (OptReplay.join certDb 40212 40234 40257 (OptReplay.join certDb 40212 40223 40234 (OptReplay.join certDb 40212 40217 40223 (OptReplay.join certDb 40212 40214 40217 (OptReplay.join certDb 40212 40213 40214 r40212 r40213) (OptReplay.join certDb 40214 40215 40217 r40214 (OptReplay.join certDb 40215 40216 40217 r40215 r40216))) (OptReplay.join certDb 40217 40220 40223 (OptReplay.join certDb 40217 40218 40220 r40217 (OptReplay.join certDb 40218 40219 40220 r40218 r40219)) (OptReplay.join certDb 40220 40221 40223 r40220 (OptReplay.join certDb 40221 40222 40223 r40221 r40222)))) (OptReplay.join certDb 40223 40228 40234 (OptReplay.join certDb 40223 40225 40228 (OptReplay.join certDb 40223 40224 40225 r40223 r40224) (OptReplay.join certDb 40225 40226 40228 r40225 (OptReplay.join certDb 40226 40227 40228 r40226 r40227))) (OptReplay.join certDb 40228 40231 40234 (OptReplay.join certDb 40228 40229 40231 r40228 (OptReplay.join certDb 40229 40230 40231 r40229 r40230)) (OptReplay.join certDb 40231 40232 40234 r40231 (OptReplay.join certDb 40232 40233 40234 r40232 r40233))))) (OptReplay.join certDb 40234 40245 40257 (OptReplay.join certDb 40234 40239 40245 (OptReplay.join certDb 40234 40236 40239 (OptReplay.join certDb 40234 40235 40236 r40234 r40235) (OptReplay.join certDb 40236 40237 40239 r40236 (OptReplay.join certDb 40237 40238 40239 r40237 r40238))) (OptReplay.join certDb 40239 40242 40245 (OptReplay.join certDb 40239 40240 40242 r40239 (OptReplay.join certDb 40240 40241 40242 r40240 r40241)) (OptReplay.join certDb 40242 40243 40245 r40242 (OptReplay.join certDb 40243 40244 40245 r40243 r40244)))) (OptReplay.join certDb 40245 40251 40257 (OptReplay.join certDb 40245 40248 40251 (OptReplay.join certDb 40245 40246 40248 r40245 (OptReplay.join certDb 40246 40247 40248 r40246 r40247)) (OptReplay.join certDb 40248 40249 40251 r40248 (OptReplay.join certDb 40249 40250 40251 r40249 r40250))) (OptReplay.join certDb 40251 40254 40257 (OptReplay.join certDb 40251 40252 40254 r40251 (OptReplay.join certDb 40252 40253 40254 r40252 r40253)) (OptReplay.join certDb 40254 40255 40257 r40254 (OptReplay.join certDb 40255 40256 40257 r40255 r40256)))))))) (OptReplay.join certDb 40257 40347 40437 (OptReplay.join certDb 40257 40302 40347 (OptReplay.join certDb 40257 40279 40302 (OptReplay.join certDb 40257 40268 40279 (OptReplay.join certDb 40257 40262 40268 (OptReplay.join certDb 40257 40259 40262 (OptReplay.join certDb 40257 40258 40259 r40257 r40258) (OptReplay.join certDb 40259 40260 40262 r40259 (OptReplay.join certDb 40260 40261 40262 r40260 r40261))) (OptReplay.join certDb 40262 40265 40268 (OptReplay.join certDb 40262 40263 40265 r40262 (OptReplay.join certDb 40263 40264 40265 r40263 r40264)) (OptReplay.join certDb 40265 40266 40268 r40265 (OptReplay.join certDb 40266 40267 40268 r40266 r40267)))) (OptReplay.join certDb 40268 40273 40279 (OptReplay.join certDb 40268 40270 40273 (OptReplay.join certDb 40268 40269 40270 r40268 r40269) (OptReplay.join certDb 40270 40271 40273 r40270 (OptReplay.join certDb 40271 40272 40273 r40271 r40272))) (OptReplay.join certDb 40273 40276 40279 (OptReplay.join certDb 40273 40274 40276 r40273 (OptReplay.join certDb 40274 40275 40276 r40274 r40275)) (OptReplay.join certDb 40276 40277 40279 r40276 (OptReplay.join certDb 40277 40278 40279 r40277 r40278))))) (OptReplay.join certDb 40279 40290 40302 (OptReplay.join certDb 40279 40284 40290 (OptReplay.join certDb 40279 40281 40284 (OptReplay.join certDb 40279 40280 40281 r40279 r40280) (OptReplay.join certDb 40281 40282 40284 r40281 (OptReplay.join certDb 40282 40283 40284 r40282 r40283))) (OptReplay.join certDb 40284 40287 40290 (OptReplay.join certDb 40284 40285 40287 r40284 (OptReplay.join certDb 40285 40286 40287 r40285 r40286)) (OptReplay.join certDb 40287 40288 40290 r40287 (OptReplay.join certDb 40288 40289 40290 r40288 r40289)))) (OptReplay.join certDb 40290 40296 40302 (OptReplay.join certDb 40290 40293 40296 (OptReplay.join certDb 40290 40291 40293 r40290 (OptReplay.join certDb 40291 40292 40293 r40291 r40292)) (OptReplay.join certDb 40293 40294 40296 r40293 (OptReplay.join certDb 40294 40295 40296 r40294 r40295))) (OptReplay.join certDb 40296 40299 40302 (OptReplay.join certDb 40296 40297 40299 r40296 (OptReplay.join certDb 40297 40298 40299 r40297 r40298)) (OptReplay.join certDb 40299 40300 40302 r40299 (OptReplay.join certDb 40300 40301 40302 r40300 r40301)))))) (OptReplay.join certDb 40302 40324 40347 (OptReplay.join certDb 40302 40313 40324 (OptReplay.join certDb 40302 40307 40313 (OptReplay.join certDb 40302 40304 40307 (OptReplay.join certDb 40302 40303 40304 r40302 r40303) (OptReplay.join certDb 40304 40305 40307 r40304 (OptReplay.join certDb 40305 40306 40307 r40305 r40306))) (OptReplay.join certDb 40307 40310 40313 (OptReplay.join certDb 40307 40308 40310 r40307 (OptReplay.join certDb 40308 40309 40310 r40308 r40309)) (OptReplay.join certDb 40310 40311 40313 r40310 (OptReplay.join certDb 40311 40312 40313 r40311 r40312)))) (OptReplay.join certDb 40313 40318 40324 (OptReplay.join certDb 40313 40315 40318 (OptReplay.join certDb 40313 40314 40315 r40313 r40314) (OptReplay.join certDb 40315 40316 40318 r40315 (OptReplay.join certDb 40316 40317 40318 r40316 r40317))) (OptReplay.join certDb 40318 40321 40324 (OptReplay.join certDb 40318 40319 40321 r40318 (OptReplay.join certDb 40319 40320 40321 r40319 r40320)) (OptReplay.join certDb 40321 40322 40324 r40321 (OptReplay.join certDb 40322 40323 40324 r40322 r40323))))) (OptReplay.join certDb 40324 40335 40347 (OptReplay.join certDb 40324 40329 40335 (OptReplay.join certDb 40324 40326 40329 (OptReplay.join certDb 40324 40325 40326 r40324 r40325) (OptReplay.join certDb 40326 40327 40329 r40326 (OptReplay.join certDb 40327 40328 40329 r40327 r40328))) (OptReplay.join certDb 40329 40332 40335 (OptReplay.join certDb 40329 40330 40332 r40329 (OptReplay.join certDb 40330 40331 40332 r40330 r40331)) (OptReplay.join certDb 40332 40333 40335 r40332 (OptReplay.join certDb 40333 40334 40335 r40333 r40334)))) (OptReplay.join certDb 40335 40341 40347 (OptReplay.join certDb 40335 40338 40341 (OptReplay.join certDb 40335 40336 40338 r40335 (OptReplay.join certDb 40336 40337 40338 r40336 r40337)) (OptReplay.join certDb 40338 40339 40341 r40338 (OptReplay.join certDb 40339 40340 40341 r40339 r40340))) (OptReplay.join certDb 40341 40344 40347 (OptReplay.join certDb 40341 40342 40344 r40341 (OptReplay.join certDb 40342 40343 40344 r40342 r40343)) (OptReplay.join certDb 40344 40345 40347 r40344 (OptReplay.join certDb 40345 40346 40347 r40345 r40346))))))) (OptReplay.join certDb 40347 40392 40437 (OptReplay.join certDb 40347 40369 40392 (OptReplay.join certDb 40347 40358 40369 (OptReplay.join certDb 40347 40352 40358 (OptReplay.join certDb 40347 40349 40352 (OptReplay.join certDb 40347 40348 40349 r40347 r40348) (OptReplay.join certDb 40349 40350 40352 r40349 (OptReplay.join certDb 40350 40351 40352 r40350 r40351))) (OptReplay.join certDb 40352 40355 40358 (OptReplay.join certDb 40352 40353 40355 r40352 (OptReplay.join certDb 40353 40354 40355 r40353 r40354)) (OptReplay.join certDb 40355 40356 40358 r40355 (OptReplay.join certDb 40356 40357 40358 r40356 r40357)))) (OptReplay.join certDb 40358 40363 40369 (OptReplay.join certDb 40358 40360 40363 (OptReplay.join certDb 40358 40359 40360 r40358 r40359) (OptReplay.join certDb 40360 40361 40363 r40360 (OptReplay.join certDb 40361 40362 40363 r40361 r40362))) (OptReplay.join certDb 40363 40366 40369 (OptReplay.join certDb 40363 40364 40366 r40363 (OptReplay.join certDb 40364 40365 40366 r40364 r40365)) (OptReplay.join certDb 40366 40367 40369 r40366 (OptReplay.join certDb 40367 40368 40369 r40367 r40368))))) (OptReplay.join certDb 40369 40380 40392 (OptReplay.join certDb 40369 40374 40380 (OptReplay.join certDb 40369 40371 40374 (OptReplay.join certDb 40369 40370 40371 r40369 r40370) (OptReplay.join certDb 40371 40372 40374 r40371 (OptReplay.join certDb 40372 40373 40374 r40372 r40373))) (OptReplay.join certDb 40374 40377 40380 (OptReplay.join certDb 40374 40375 40377 r40374 (OptReplay.join certDb 40375 40376 40377 r40375 r40376)) (OptReplay.join certDb 40377 40378 40380 r40377 (OptReplay.join certDb 40378 40379 40380 r40378 r40379)))) (OptReplay.join certDb 40380 40386 40392 (OptReplay.join certDb 40380 40383 40386 (OptReplay.join certDb 40380 40381 40383 r40380 (OptReplay.join certDb 40381 40382 40383 r40381 r40382)) (OptReplay.join certDb 40383 40384 40386 r40383 (OptReplay.join certDb 40384 40385 40386 r40384 r40385))) (OptReplay.join certDb 40386 40389 40392 (OptReplay.join certDb 40386 40387 40389 r40386 (OptReplay.join certDb 40387 40388 40389 r40387 r40388)) (OptReplay.join certDb 40389 40390 40392 r40389 (OptReplay.join certDb 40390 40391 40392 r40390 r40391)))))) (OptReplay.join certDb 40392 40414 40437 (OptReplay.join certDb 40392 40403 40414 (OptReplay.join certDb 40392 40397 40403 (OptReplay.join certDb 40392 40394 40397 (OptReplay.join certDb 40392 40393 40394 r40392 r40393) (OptReplay.join certDb 40394 40395 40397 r40394 (OptReplay.join certDb 40395 40396 40397 r40395 r40396))) (OptReplay.join certDb 40397 40400 40403 (OptReplay.join certDb 40397 40398 40400 r40397 (OptReplay.join certDb 40398 40399 40400 r40398 r40399)) (OptReplay.join certDb 40400 40401 40403 r40400 (OptReplay.join certDb 40401 40402 40403 r40401 r40402)))) (OptReplay.join certDb 40403 40408 40414 (OptReplay.join certDb 40403 40405 40408 (OptReplay.join certDb 40403 40404 40405 r40403 r40404) (OptReplay.join certDb 40405 40406 40408 r40405 (OptReplay.join certDb 40406 40407 40408 r40406 r40407))) (OptReplay.join certDb 40408 40411 40414 (OptReplay.join certDb 40408 40409 40411 r40408 (OptReplay.join certDb 40409 40410 40411 r40409 r40410)) (OptReplay.join certDb 40411 40412 40414 r40411 (OptReplay.join certDb 40412 40413 40414 r40412 r40413))))) (OptReplay.join certDb 40414 40425 40437 (OptReplay.join certDb 40414 40419 40425 (OptReplay.join certDb 40414 40416 40419 (OptReplay.join certDb 40414 40415 40416 r40414 r40415) (OptReplay.join certDb 40416 40417 40419 r40416 (OptReplay.join certDb 40417 40418 40419 r40417 r40418))) (OptReplay.join certDb 40419 40422 40425 (OptReplay.join certDb 40419 40420 40422 r40419 (OptReplay.join certDb 40420 40421 40422 r40420 r40421)) (OptReplay.join certDb 40422 40423 40425 r40422 (OptReplay.join certDb 40423 40424 40425 r40423 r40424)))) (OptReplay.join certDb 40425 40431 40437 (OptReplay.join certDb 40425 40428 40431 (OptReplay.join certDb 40425 40426 40428 r40425 (OptReplay.join certDb 40426 40427 40428 r40426 r40427)) (OptReplay.join certDb 40428 40429 40431 r40428 (OptReplay.join certDb 40429 40430 40431 r40429 r40430))) (OptReplay.join certDb 40431 40434 40437 (OptReplay.join certDb 40431 40432 40434 r40431 (OptReplay.join certDb 40432 40433 40434 r40432 r40433)) (OptReplay.join certDb 40434 40435 40437 r40434 (OptReplay.join certDb 40435 40436 40437 r40435 r40436))))))))) (OptReplay.join certDb 40437 40617 40797 (OptReplay.join certDb 40437 40527 40617 (OptReplay.join certDb 40437 40482 40527 (OptReplay.join certDb 40437 40459 40482 (OptReplay.join certDb 40437 40448 40459 (OptReplay.join certDb 40437 40442 40448 (OptReplay.join certDb 40437 40439 40442 (OptReplay.join certDb 40437 40438 40439 r40437 r40438) (OptReplay.join certDb 40439 40440 40442 r40439 (OptReplay.join certDb 40440 40441 40442 r40440 r40441))) (OptReplay.join certDb 40442 40445 40448 (OptReplay.join certDb 40442 40443 40445 r40442 (OptReplay.join certDb 40443 40444 40445 r40443 r40444)) (OptReplay.join certDb 40445 40446 40448 r40445 (OptReplay.join certDb 40446 40447 40448 r40446 r40447)))) (OptReplay.join certDb 40448 40453 40459 (OptReplay.join certDb 40448 40450 40453 (OptReplay.join certDb 40448 40449 40450 r40448 r40449) (OptReplay.join certDb 40450 40451 40453 r40450 (OptReplay.join certDb 40451 40452 40453 r40451 r40452))) (OptReplay.join certDb 40453 40456 40459 (OptReplay.join certDb 40453 40454 40456 r40453 (OptReplay.join certDb 40454 40455 40456 r40454 r40455)) (OptReplay.join certDb 40456 40457 40459 r40456 (OptReplay.join certDb 40457 40458 40459 r40457 r40458))))) (OptReplay.join certDb 40459 40470 40482 (OptReplay.join certDb 40459 40464 40470 (OptReplay.join certDb 40459 40461 40464 (OptReplay.join certDb 40459 40460 40461 r40459 r40460) (OptReplay.join certDb 40461 40462 40464 r40461 (OptReplay.join certDb 40462 40463 40464 r40462 r40463))) (OptReplay.join certDb 40464 40467 40470 (OptReplay.join certDb 40464 40465 40467 r40464 (OptReplay.join certDb 40465 40466 40467 r40465 r40466)) (OptReplay.join certDb 40467 40468 40470 r40467 (OptReplay.join certDb 40468 40469 40470 r40468 r40469)))) (OptReplay.join certDb 40470 40476 40482 (OptReplay.join certDb 40470 40473 40476 (OptReplay.join certDb 40470 40471 40473 r40470 (OptReplay.join certDb 40471 40472 40473 r40471 r40472)) (OptReplay.join certDb 40473 40474 40476 r40473 (OptReplay.join certDb 40474 40475 40476 r40474 r40475))) (OptReplay.join certDb 40476 40479 40482 (OptReplay.join certDb 40476 40477 40479 r40476 (OptReplay.join certDb 40477 40478 40479 r40477 r40478)) (OptReplay.join certDb 40479 40480 40482 r40479 (OptReplay.join certDb 40480 40481 40482 r40480 r40481)))))) (OptReplay.join certDb 40482 40504 40527 (OptReplay.join certDb 40482 40493 40504 (OptReplay.join certDb 40482 40487 40493 (OptReplay.join certDb 40482 40484 40487 (OptReplay.join certDb 40482 40483 40484 r40482 r40483) (OptReplay.join certDb 40484 40485 40487 r40484 (OptReplay.join certDb 40485 40486 40487 r40485 r40486))) (OptReplay.join certDb 40487 40490 40493 (OptReplay.join certDb 40487 40488 40490 r40487 (OptReplay.join certDb 40488 40489 40490 r40488 r40489)) (OptReplay.join certDb 40490 40491 40493 r40490 (OptReplay.join certDb 40491 40492 40493 r40491 r40492)))) (OptReplay.join certDb 40493 40498 40504 (OptReplay.join certDb 40493 40495 40498 (OptReplay.join certDb 40493 40494 40495 r40493 r40494) (OptReplay.join certDb 40495 40496 40498 r40495 (OptReplay.join certDb 40496 40497 40498 r40496 r40497))) (OptReplay.join certDb 40498 40501 40504 (OptReplay.join certDb 40498 40499 40501 r40498 (OptReplay.join certDb 40499 40500 40501 r40499 r40500)) (OptReplay.join certDb 40501 40502 40504 r40501 (OptReplay.join certDb 40502 40503 40504 r40502 r40503))))) (OptReplay.join certDb 40504 40515 40527 (OptReplay.join certDb 40504 40509 40515 (OptReplay.join certDb 40504 40506 40509 (OptReplay.join certDb 40504 40505 40506 r40504 r40505) (OptReplay.join certDb 40506 40507 40509 r40506 (OptReplay.join certDb 40507 40508 40509 r40507 r40508))) (OptReplay.join certDb 40509 40512 40515 (OptReplay.join certDb 40509 40510 40512 r40509 (OptReplay.join certDb 40510 40511 40512 r40510 r40511)) (OptReplay.join certDb 40512 40513 40515 r40512 (OptReplay.join certDb 40513 40514 40515 r40513 r40514)))) (OptReplay.join certDb 40515 40521 40527 (OptReplay.join certDb 40515 40518 40521 (OptReplay.join certDb 40515 40516 40518 r40515 (OptReplay.join certDb 40516 40517 40518 r40516 r40517)) (OptReplay.join certDb 40518 40519 40521 r40518 (OptReplay.join certDb 40519 40520 40521 r40519 r40520))) (OptReplay.join certDb 40521 40524 40527 (OptReplay.join certDb 40521 40522 40524 r40521 (OptReplay.join certDb 40522 40523 40524 r40522 r40523)) (OptReplay.join certDb 40524 40525 40527 r40524 (OptReplay.join certDb 40525 40526 40527 r40525 r40526))))))) (OptReplay.join certDb 40527 40572 40617 (OptReplay.join certDb 40527 40549 40572 (OptReplay.join certDb 40527 40538 40549 (OptReplay.join certDb 40527 40532 40538 (OptReplay.join certDb 40527 40529 40532 (OptReplay.join certDb 40527 40528 40529 r40527 r40528) (OptReplay.join certDb 40529 40530 40532 r40529 (OptReplay.join certDb 40530 40531 40532 r40530 r40531))) (OptReplay.join certDb 40532 40535 40538 (OptReplay.join certDb 40532 40533 40535 r40532 (OptReplay.join certDb 40533 40534 40535 r40533 r40534)) (OptReplay.join certDb 40535 40536 40538 r40535 (OptReplay.join certDb 40536 40537 40538 r40536 r40537)))) (OptReplay.join certDb 40538 40543 40549 (OptReplay.join certDb 40538 40540 40543 (OptReplay.join certDb 40538 40539 40540 r40538 r40539) (OptReplay.join certDb 40540 40541 40543 r40540 (OptReplay.join certDb 40541 40542 40543 r40541 r40542))) (OptReplay.join certDb 40543 40546 40549 (OptReplay.join certDb 40543 40544 40546 r40543 (OptReplay.join certDb 40544 40545 40546 r40544 r40545)) (OptReplay.join certDb 40546 40547 40549 r40546 (OptReplay.join certDb 40547 40548 40549 r40547 r40548))))) (OptReplay.join certDb 40549 40560 40572 (OptReplay.join certDb 40549 40554 40560 (OptReplay.join certDb 40549 40551 40554 (OptReplay.join certDb 40549 40550 40551 r40549 r40550) (OptReplay.join certDb 40551 40552 40554 r40551 (OptReplay.join certDb 40552 40553 40554 r40552 r40553))) (OptReplay.join certDb 40554 40557 40560 (OptReplay.join certDb 40554 40555 40557 r40554 (OptReplay.join certDb 40555 40556 40557 r40555 r40556)) (OptReplay.join certDb 40557 40558 40560 r40557 (OptReplay.join certDb 40558 40559 40560 r40558 r40559)))) (OptReplay.join certDb 40560 40566 40572 (OptReplay.join certDb 40560 40563 40566 (OptReplay.join certDb 40560 40561 40563 r40560 (OptReplay.join certDb 40561 40562 40563 r40561 r40562)) (OptReplay.join certDb 40563 40564 40566 r40563 (OptReplay.join certDb 40564 40565 40566 r40564 r40565))) (OptReplay.join certDb 40566 40569 40572 (OptReplay.join certDb 40566 40567 40569 r40566 (OptReplay.join certDb 40567 40568 40569 r40567 r40568)) (OptReplay.join certDb 40569 40570 40572 r40569 (OptReplay.join certDb 40570 40571 40572 r40570 r40571)))))) (OptReplay.join certDb 40572 40594 40617 (OptReplay.join certDb 40572 40583 40594 (OptReplay.join certDb 40572 40577 40583 (OptReplay.join certDb 40572 40574 40577 (OptReplay.join certDb 40572 40573 40574 r40572 r40573) (OptReplay.join certDb 40574 40575 40577 r40574 (OptReplay.join certDb 40575 40576 40577 r40575 r40576))) (OptReplay.join certDb 40577 40580 40583 (OptReplay.join certDb 40577 40578 40580 r40577 (OptReplay.join certDb 40578 40579 40580 r40578 r40579)) (OptReplay.join certDb 40580 40581 40583 r40580 (OptReplay.join certDb 40581 40582 40583 r40581 r40582)))) (OptReplay.join certDb 40583 40588 40594 (OptReplay.join certDb 40583 40585 40588 (OptReplay.join certDb 40583 40584 40585 r40583 r40584) (OptReplay.join certDb 40585 40586 40588 r40585 (OptReplay.join certDb 40586 40587 40588 r40586 r40587))) (OptReplay.join certDb 40588 40591 40594 (OptReplay.join certDb 40588 40589 40591 r40588 (OptReplay.join certDb 40589 40590 40591 r40589 r40590)) (OptReplay.join certDb 40591 40592 40594 r40591 (OptReplay.join certDb 40592 40593 40594 r40592 r40593))))) (OptReplay.join certDb 40594 40605 40617 (OptReplay.join certDb 40594 40599 40605 (OptReplay.join certDb 40594 40596 40599 (OptReplay.join certDb 40594 40595 40596 r40594 r40595) (OptReplay.join certDb 40596 40597 40599 r40596 (OptReplay.join certDb 40597 40598 40599 r40597 r40598))) (OptReplay.join certDb 40599 40602 40605 (OptReplay.join certDb 40599 40600 40602 r40599 (OptReplay.join certDb 40600 40601 40602 r40600 r40601)) (OptReplay.join certDb 40602 40603 40605 r40602 (OptReplay.join certDb 40603 40604 40605 r40603 r40604)))) (OptReplay.join certDb 40605 40611 40617 (OptReplay.join certDb 40605 40608 40611 (OptReplay.join certDb 40605 40606 40608 r40605 (OptReplay.join certDb 40606 40607 40608 r40606 r40607)) (OptReplay.join certDb 40608 40609 40611 r40608 (OptReplay.join certDb 40609 40610 40611 r40609 r40610))) (OptReplay.join certDb 40611 40614 40617 (OptReplay.join certDb 40611 40612 40614 r40611 (OptReplay.join certDb 40612 40613 40614 r40612 r40613)) (OptReplay.join certDb 40614 40615 40617 r40614 (OptReplay.join certDb 40615 40616 40617 r40615 r40616)))))))) (OptReplay.join certDb 40617 40707 40797 (OptReplay.join certDb 40617 40662 40707 (OptReplay.join certDb 40617 40639 40662 (OptReplay.join certDb 40617 40628 40639 (OptReplay.join certDb 40617 40622 40628 (OptReplay.join certDb 40617 40619 40622 (OptReplay.join certDb 40617 40618 40619 r40617 r40618) (OptReplay.join certDb 40619 40620 40622 r40619 (OptReplay.join certDb 40620 40621 40622 r40620 r40621))) (OptReplay.join certDb 40622 40625 40628 (OptReplay.join certDb 40622 40623 40625 r40622 (OptReplay.join certDb 40623 40624 40625 r40623 r40624)) (OptReplay.join certDb 40625 40626 40628 r40625 (OptReplay.join certDb 40626 40627 40628 r40626 r40627)))) (OptReplay.join certDb 40628 40633 40639 (OptReplay.join certDb 40628 40630 40633 (OptReplay.join certDb 40628 40629 40630 r40628 r40629) (OptReplay.join certDb 40630 40631 40633 r40630 (OptReplay.join certDb 40631 40632 40633 r40631 r40632))) (OptReplay.join certDb 40633 40636 40639 (OptReplay.join certDb 40633 40634 40636 r40633 (OptReplay.join certDb 40634 40635 40636 r40634 r40635)) (OptReplay.join certDb 40636 40637 40639 r40636 (OptReplay.join certDb 40637 40638 40639 r40637 r40638))))) (OptReplay.join certDb 40639 40650 40662 (OptReplay.join certDb 40639 40644 40650 (OptReplay.join certDb 40639 40641 40644 (OptReplay.join certDb 40639 40640 40641 r40639 r40640) (OptReplay.join certDb 40641 40642 40644 r40641 (OptReplay.join certDb 40642 40643 40644 r40642 r40643))) (OptReplay.join certDb 40644 40647 40650 (OptReplay.join certDb 40644 40645 40647 r40644 (OptReplay.join certDb 40645 40646 40647 r40645 r40646)) (OptReplay.join certDb 40647 40648 40650 r40647 (OptReplay.join certDb 40648 40649 40650 r40648 r40649)))) (OptReplay.join certDb 40650 40656 40662 (OptReplay.join certDb 40650 40653 40656 (OptReplay.join certDb 40650 40651 40653 r40650 (OptReplay.join certDb 40651 40652 40653 r40651 r40652)) (OptReplay.join certDb 40653 40654 40656 r40653 (OptReplay.join certDb 40654 40655 40656 r40654 r40655))) (OptReplay.join certDb 40656 40659 40662 (OptReplay.join certDb 40656 40657 40659 r40656 (OptReplay.join certDb 40657 40658 40659 r40657 r40658)) (OptReplay.join certDb 40659 40660 40662 r40659 (OptReplay.join certDb 40660 40661 40662 r40660 r40661)))))) (OptReplay.join certDb 40662 40684 40707 (OptReplay.join certDb 40662 40673 40684 (OptReplay.join certDb 40662 40667 40673 (OptReplay.join certDb 40662 40664 40667 (OptReplay.join certDb 40662 40663 40664 r40662 r40663) (OptReplay.join certDb 40664 40665 40667 r40664 (OptReplay.join certDb 40665 40666 40667 r40665 r40666))) (OptReplay.join certDb 40667 40670 40673 (OptReplay.join certDb 40667 40668 40670 r40667 (OptReplay.join certDb 40668 40669 40670 r40668 r40669)) (OptReplay.join certDb 40670 40671 40673 r40670 (OptReplay.join certDb 40671 40672 40673 r40671 r40672)))) (OptReplay.join certDb 40673 40678 40684 (OptReplay.join certDb 40673 40675 40678 (OptReplay.join certDb 40673 40674 40675 r40673 r40674) (OptReplay.join certDb 40675 40676 40678 r40675 (OptReplay.join certDb 40676 40677 40678 r40676 r40677))) (OptReplay.join certDb 40678 40681 40684 (OptReplay.join certDb 40678 40679 40681 r40678 (OptReplay.join certDb 40679 40680 40681 r40679 r40680)) (OptReplay.join certDb 40681 40682 40684 r40681 (OptReplay.join certDb 40682 40683 40684 r40682 r40683))))) (OptReplay.join certDb 40684 40695 40707 (OptReplay.join certDb 40684 40689 40695 (OptReplay.join certDb 40684 40686 40689 (OptReplay.join certDb 40684 40685 40686 r40684 r40685) (OptReplay.join certDb 40686 40687 40689 r40686 (OptReplay.join certDb 40687 40688 40689 r40687 r40688))) (OptReplay.join certDb 40689 40692 40695 (OptReplay.join certDb 40689 40690 40692 r40689 (OptReplay.join certDb 40690 40691 40692 r40690 r40691)) (OptReplay.join certDb 40692 40693 40695 r40692 (OptReplay.join certDb 40693 40694 40695 r40693 r40694)))) (OptReplay.join certDb 40695 40701 40707 (OptReplay.join certDb 40695 40698 40701 (OptReplay.join certDb 40695 40696 40698 r40695 (OptReplay.join certDb 40696 40697 40698 r40696 r40697)) (OptReplay.join certDb 40698 40699 40701 r40698 (OptReplay.join certDb 40699 40700 40701 r40699 r40700))) (OptReplay.join certDb 40701 40704 40707 (OptReplay.join certDb 40701 40702 40704 r40701 (OptReplay.join certDb 40702 40703 40704 r40702 r40703)) (OptReplay.join certDb 40704 40705 40707 r40704 (OptReplay.join certDb 40705 40706 40707 r40705 r40706))))))) (OptReplay.join certDb 40707 40752 40797 (OptReplay.join certDb 40707 40729 40752 (OptReplay.join certDb 40707 40718 40729 (OptReplay.join certDb 40707 40712 40718 (OptReplay.join certDb 40707 40709 40712 (OptReplay.join certDb 40707 40708 40709 r40707 r40708) (OptReplay.join certDb 40709 40710 40712 r40709 (OptReplay.join certDb 40710 40711 40712 r40710 r40711))) (OptReplay.join certDb 40712 40715 40718 (OptReplay.join certDb 40712 40713 40715 r40712 (OptReplay.join certDb 40713 40714 40715 r40713 r40714)) (OptReplay.join certDb 40715 40716 40718 r40715 (OptReplay.join certDb 40716 40717 40718 r40716 r40717)))) (OptReplay.join certDb 40718 40723 40729 (OptReplay.join certDb 40718 40720 40723 (OptReplay.join certDb 40718 40719 40720 r40718 r40719) (OptReplay.join certDb 40720 40721 40723 r40720 (OptReplay.join certDb 40721 40722 40723 r40721 r40722))) (OptReplay.join certDb 40723 40726 40729 (OptReplay.join certDb 40723 40724 40726 r40723 (OptReplay.join certDb 40724 40725 40726 r40724 r40725)) (OptReplay.join certDb 40726 40727 40729 r40726 (OptReplay.join certDb 40727 40728 40729 r40727 r40728))))) (OptReplay.join certDb 40729 40740 40752 (OptReplay.join certDb 40729 40734 40740 (OptReplay.join certDb 40729 40731 40734 (OptReplay.join certDb 40729 40730 40731 r40729 r40730) (OptReplay.join certDb 40731 40732 40734 r40731 (OptReplay.join certDb 40732 40733 40734 r40732 r40733))) (OptReplay.join certDb 40734 40737 40740 (OptReplay.join certDb 40734 40735 40737 r40734 (OptReplay.join certDb 40735 40736 40737 r40735 r40736)) (OptReplay.join certDb 40737 40738 40740 r40737 (OptReplay.join certDb 40738 40739 40740 r40738 r40739)))) (OptReplay.join certDb 40740 40746 40752 (OptReplay.join certDb 40740 40743 40746 (OptReplay.join certDb 40740 40741 40743 r40740 (OptReplay.join certDb 40741 40742 40743 r40741 r40742)) (OptReplay.join certDb 40743 40744 40746 r40743 (OptReplay.join certDb 40744 40745 40746 r40744 r40745))) (OptReplay.join certDb 40746 40749 40752 (OptReplay.join certDb 40746 40747 40749 r40746 (OptReplay.join certDb 40747 40748 40749 r40747 r40748)) (OptReplay.join certDb 40749 40750 40752 r40749 (OptReplay.join certDb 40750 40751 40752 r40750 r40751)))))) (OptReplay.join certDb 40752 40774 40797 (OptReplay.join certDb 40752 40763 40774 (OptReplay.join certDb 40752 40757 40763 (OptReplay.join certDb 40752 40754 40757 (OptReplay.join certDb 40752 40753 40754 r40752 r40753) (OptReplay.join certDb 40754 40755 40757 r40754 (OptReplay.join certDb 40755 40756 40757 r40755 r40756))) (OptReplay.join certDb 40757 40760 40763 (OptReplay.join certDb 40757 40758 40760 r40757 (OptReplay.join certDb 40758 40759 40760 r40758 r40759)) (OptReplay.join certDb 40760 40761 40763 r40760 (OptReplay.join certDb 40761 40762 40763 r40761 r40762)))) (OptReplay.join certDb 40763 40768 40774 (OptReplay.join certDb 40763 40765 40768 (OptReplay.join certDb 40763 40764 40765 r40763 r40764) (OptReplay.join certDb 40765 40766 40768 r40765 (OptReplay.join certDb 40766 40767 40768 r40766 r40767))) (OptReplay.join certDb 40768 40771 40774 (OptReplay.join certDb 40768 40769 40771 r40768 (OptReplay.join certDb 40769 40770 40771 r40769 r40770)) (OptReplay.join certDb 40771 40772 40774 r40771 (OptReplay.join certDb 40772 40773 40774 r40772 r40773))))) (OptReplay.join certDb 40774 40785 40797 (OptReplay.join certDb 40774 40779 40785 (OptReplay.join certDb 40774 40776 40779 (OptReplay.join certDb 40774 40775 40776 r40774 r40775) (OptReplay.join certDb 40776 40777 40779 r40776 (OptReplay.join certDb 40777 40778 40779 r40777 r40778))) (OptReplay.join certDb 40779 40782 40785 (OptReplay.join certDb 40779 40780 40782 r40779 (OptReplay.join certDb 40780 40781 40782 r40780 r40781)) (OptReplay.join certDb 40782 40783 40785 r40782 (OptReplay.join certDb 40783 40784 40785 r40783 r40784)))) (OptReplay.join certDb 40785 40791 40797 (OptReplay.join certDb 40785 40788 40791 (OptReplay.join certDb 40785 40786 40788 r40785 (OptReplay.join certDb 40786 40787 40788 r40786 r40787)) (OptReplay.join certDb 40788 40789 40791 r40788 (OptReplay.join certDb 40789 40790 40791 r40789 r40790))) (OptReplay.join certDb 40791 40794 40797 (OptReplay.join certDb 40791 40792 40794 r40791 (OptReplay.join certDb 40792 40793 40794 r40792 r40793)) (OptReplay.join certDb 40794 40795 40797 r40794 (OptReplay.join certDb 40795 40796 40797 r40795 r40796)))))))))) (OptReplay.join certDb 40797 41157 41517 (OptReplay.join certDb 40797 40977 41157 (OptReplay.join certDb 40797 40887 40977 (OptReplay.join certDb 40797 40842 40887 (OptReplay.join certDb 40797 40819 40842 (OptReplay.join certDb 40797 40808 40819 (OptReplay.join certDb 40797 40802 40808 (OptReplay.join certDb 40797 40799 40802 (OptReplay.join certDb 40797 40798 40799 r40797 r40798) (OptReplay.join certDb 40799 40800 40802 r40799 (OptReplay.join certDb 40800 40801 40802 r40800 r40801))) (OptReplay.join certDb 40802 40805 40808 (OptReplay.join certDb 40802 40803 40805 r40802 (OptReplay.join certDb 40803 40804 40805 r40803 r40804)) (OptReplay.join certDb 40805 40806 40808 r40805 (OptReplay.join certDb 40806 40807 40808 r40806 r40807)))) (OptReplay.join certDb 40808 40813 40819 (OptReplay.join certDb 40808 40810 40813 (OptReplay.join certDb 40808 40809 40810 r40808 r40809) (OptReplay.join certDb 40810 40811 40813 r40810 (OptReplay.join certDb 40811 40812 40813 r40811 r40812))) (OptReplay.join certDb 40813 40816 40819 (OptReplay.join certDb 40813 40814 40816 r40813 (OptReplay.join certDb 40814 40815 40816 r40814 r40815)) (OptReplay.join certDb 40816 40817 40819 r40816 (OptReplay.join certDb 40817 40818 40819 r40817 r40818))))) (OptReplay.join certDb 40819 40830 40842 (OptReplay.join certDb 40819 40824 40830 (OptReplay.join certDb 40819 40821 40824 (OptReplay.join certDb 40819 40820 40821 r40819 r40820) (OptReplay.join certDb 40821 40822 40824 r40821 (OptReplay.join certDb 40822 40823 40824 r40822 r40823))) (OptReplay.join certDb 40824 40827 40830 (OptReplay.join certDb 40824 40825 40827 r40824 (OptReplay.join certDb 40825 40826 40827 r40825 r40826)) (OptReplay.join certDb 40827 40828 40830 r40827 (OptReplay.join certDb 40828 40829 40830 r40828 r40829)))) (OptReplay.join certDb 40830 40836 40842 (OptReplay.join certDb 40830 40833 40836 (OptReplay.join certDb 40830 40831 40833 r40830 (OptReplay.join certDb 40831 40832 40833 r40831 r40832)) (OptReplay.join certDb 40833 40834 40836 r40833 (OptReplay.join certDb 40834 40835 40836 r40834 r40835))) (OptReplay.join certDb 40836 40839 40842 (OptReplay.join certDb 40836 40837 40839 r40836 (OptReplay.join certDb 40837 40838 40839 r40837 r40838)) (OptReplay.join certDb 40839 40840 40842 r40839 (OptReplay.join certDb 40840 40841 40842 r40840 r40841)))))) (OptReplay.join certDb 40842 40864 40887 (OptReplay.join certDb 40842 40853 40864 (OptReplay.join certDb 40842 40847 40853 (OptReplay.join certDb 40842 40844 40847 (OptReplay.join certDb 40842 40843 40844 r40842 r40843) (OptReplay.join certDb 40844 40845 40847 r40844 (OptReplay.join certDb 40845 40846 40847 r40845 r40846))) (OptReplay.join certDb 40847 40850 40853 (OptReplay.join certDb 40847 40848 40850 r40847 (OptReplay.join certDb 40848 40849 40850 r40848 r40849)) (OptReplay.join certDb 40850 40851 40853 r40850 (OptReplay.join certDb 40851 40852 40853 r40851 r40852)))) (OptReplay.join certDb 40853 40858 40864 (OptReplay.join certDb 40853 40855 40858 (OptReplay.join certDb 40853 40854 40855 r40853 r40854) (OptReplay.join certDb 40855 40856 40858 r40855 (OptReplay.join certDb 40856 40857 40858 r40856 r40857))) (OptReplay.join certDb 40858 40861 40864 (OptReplay.join certDb 40858 40859 40861 r40858 (OptReplay.join certDb 40859 40860 40861 r40859 r40860)) (OptReplay.join certDb 40861 40862 40864 r40861 (OptReplay.join certDb 40862 40863 40864 r40862 r40863))))) (OptReplay.join certDb 40864 40875 40887 (OptReplay.join certDb 40864 40869 40875 (OptReplay.join certDb 40864 40866 40869 (OptReplay.join certDb 40864 40865 40866 r40864 r40865) (OptReplay.join certDb 40866 40867 40869 r40866 (OptReplay.join certDb 40867 40868 40869 r40867 r40868))) (OptReplay.join certDb 40869 40872 40875 (OptReplay.join certDb 40869 40870 40872 r40869 (OptReplay.join certDb 40870 40871 40872 r40870 r40871)) (OptReplay.join certDb 40872 40873 40875 r40872 (OptReplay.join certDb 40873 40874 40875 r40873 r40874)))) (OptReplay.join certDb 40875 40881 40887 (OptReplay.join certDb 40875 40878 40881 (OptReplay.join certDb 40875 40876 40878 r40875 (OptReplay.join certDb 40876 40877 40878 r40876 r40877)) (OptReplay.join certDb 40878 40879 40881 r40878 (OptReplay.join certDb 40879 40880 40881 r40879 r40880))) (OptReplay.join certDb 40881 40884 40887 (OptReplay.join certDb 40881 40882 40884 r40881 (OptReplay.join certDb 40882 40883 40884 r40882 r40883)) (OptReplay.join certDb 40884 40885 40887 r40884 (OptReplay.join certDb 40885 40886 40887 r40885 r40886))))))) (OptReplay.join certDb 40887 40932 40977 (OptReplay.join certDb 40887 40909 40932 (OptReplay.join certDb 40887 40898 40909 (OptReplay.join certDb 40887 40892 40898 (OptReplay.join certDb 40887 40889 40892 (OptReplay.join certDb 40887 40888 40889 r40887 r40888) (OptReplay.join certDb 40889 40890 40892 r40889 (OptReplay.join certDb 40890 40891 40892 r40890 r40891))) (OptReplay.join certDb 40892 40895 40898 (OptReplay.join certDb 40892 40893 40895 r40892 (OptReplay.join certDb 40893 40894 40895 r40893 r40894)) (OptReplay.join certDb 40895 40896 40898 r40895 (OptReplay.join certDb 40896 40897 40898 r40896 r40897)))) (OptReplay.join certDb 40898 40903 40909 (OptReplay.join certDb 40898 40900 40903 (OptReplay.join certDb 40898 40899 40900 r40898 r40899) (OptReplay.join certDb 40900 40901 40903 r40900 (OptReplay.join certDb 40901 40902 40903 r40901 r40902))) (OptReplay.join certDb 40903 40906 40909 (OptReplay.join certDb 40903 40904 40906 r40903 (OptReplay.join certDb 40904 40905 40906 r40904 r40905)) (OptReplay.join certDb 40906 40907 40909 r40906 (OptReplay.join certDb 40907 40908 40909 r40907 r40908))))) (OptReplay.join certDb 40909 40920 40932 (OptReplay.join certDb 40909 40914 40920 (OptReplay.join certDb 40909 40911 40914 (OptReplay.join certDb 40909 40910 40911 r40909 r40910) (OptReplay.join certDb 40911 40912 40914 r40911 (OptReplay.join certDb 40912 40913 40914 r40912 r40913))) (OptReplay.join certDb 40914 40917 40920 (OptReplay.join certDb 40914 40915 40917 r40914 (OptReplay.join certDb 40915 40916 40917 r40915 r40916)) (OptReplay.join certDb 40917 40918 40920 r40917 (OptReplay.join certDb 40918 40919 40920 r40918 r40919)))) (OptReplay.join certDb 40920 40926 40932 (OptReplay.join certDb 40920 40923 40926 (OptReplay.join certDb 40920 40921 40923 r40920 (OptReplay.join certDb 40921 40922 40923 r40921 r40922)) (OptReplay.join certDb 40923 40924 40926 r40923 (OptReplay.join certDb 40924 40925 40926 r40924 r40925))) (OptReplay.join certDb 40926 40929 40932 (OptReplay.join certDb 40926 40927 40929 r40926 (OptReplay.join certDb 40927 40928 40929 r40927 r40928)) (OptReplay.join certDb 40929 40930 40932 r40929 (OptReplay.join certDb 40930 40931 40932 r40930 r40931)))))) (OptReplay.join certDb 40932 40954 40977 (OptReplay.join certDb 40932 40943 40954 (OptReplay.join certDb 40932 40937 40943 (OptReplay.join certDb 40932 40934 40937 (OptReplay.join certDb 40932 40933 40934 r40932 r40933) (OptReplay.join certDb 40934 40935 40937 r40934 (OptReplay.join certDb 40935 40936 40937 r40935 r40936))) (OptReplay.join certDb 40937 40940 40943 (OptReplay.join certDb 40937 40938 40940 r40937 (OptReplay.join certDb 40938 40939 40940 r40938 r40939)) (OptReplay.join certDb 40940 40941 40943 r40940 (OptReplay.join certDb 40941 40942 40943 r40941 r40942)))) (OptReplay.join certDb 40943 40948 40954 (OptReplay.join certDb 40943 40945 40948 (OptReplay.join certDb 40943 40944 40945 r40943 r40944) (OptReplay.join certDb 40945 40946 40948 r40945 (OptReplay.join certDb 40946 40947 40948 r40946 r40947))) (OptReplay.join certDb 40948 40951 40954 (OptReplay.join certDb 40948 40949 40951 r40948 (OptReplay.join certDb 40949 40950 40951 r40949 r40950)) (OptReplay.join certDb 40951 40952 40954 r40951 (OptReplay.join certDb 40952 40953 40954 r40952 r40953))))) (OptReplay.join certDb 40954 40965 40977 (OptReplay.join certDb 40954 40959 40965 (OptReplay.join certDb 40954 40956 40959 (OptReplay.join certDb 40954 40955 40956 r40954 r40955) (OptReplay.join certDb 40956 40957 40959 r40956 (OptReplay.join certDb 40957 40958 40959 r40957 r40958))) (OptReplay.join certDb 40959 40962 40965 (OptReplay.join certDb 40959 40960 40962 r40959 (OptReplay.join certDb 40960 40961 40962 r40960 r40961)) (OptReplay.join certDb 40962 40963 40965 r40962 (OptReplay.join certDb 40963 40964 40965 r40963 r40964)))) (OptReplay.join certDb 40965 40971 40977 (OptReplay.join certDb 40965 40968 40971 (OptReplay.join certDb 40965 40966 40968 r40965 (OptReplay.join certDb 40966 40967 40968 r40966 r40967)) (OptReplay.join certDb 40968 40969 40971 r40968 (OptReplay.join certDb 40969 40970 40971 r40969 r40970))) (OptReplay.join certDb 40971 40974 40977 (OptReplay.join certDb 40971 40972 40974 r40971 (OptReplay.join certDb 40972 40973 40974 r40972 r40973)) (OptReplay.join certDb 40974 40975 40977 r40974 (OptReplay.join certDb 40975 40976 40977 r40975 r40976)))))))) (OptReplay.join certDb 40977 41067 41157 (OptReplay.join certDb 40977 41022 41067 (OptReplay.join certDb 40977 40999 41022 (OptReplay.join certDb 40977 40988 40999 (OptReplay.join certDb 40977 40982 40988 (OptReplay.join certDb 40977 40979 40982 (OptReplay.join certDb 40977 40978 40979 r40977 r40978) (OptReplay.join certDb 40979 40980 40982 r40979 (OptReplay.join certDb 40980 40981 40982 r40980 r40981))) (OptReplay.join certDb 40982 40985 40988 (OptReplay.join certDb 40982 40983 40985 r40982 (OptReplay.join certDb 40983 40984 40985 r40983 r40984)) (OptReplay.join certDb 40985 40986 40988 r40985 (OptReplay.join certDb 40986 40987 40988 r40986 r40987)))) (OptReplay.join certDb 40988 40993 40999 (OptReplay.join certDb 40988 40990 40993 (OptReplay.join certDb 40988 40989 40990 r40988 r40989) (OptReplay.join certDb 40990 40991 40993 r40990 (OptReplay.join certDb 40991 40992 40993 r40991 r40992))) (OptReplay.join certDb 40993 40996 40999 (OptReplay.join certDb 40993 40994 40996 r40993 (OptReplay.join certDb 40994 40995 40996 r40994 r40995)) (OptReplay.join certDb 40996 40997 40999 r40996 (OptReplay.join certDb 40997 40998 40999 r40997 r40998))))) (OptReplay.join certDb 40999 41010 41022 (OptReplay.join certDb 40999 41004 41010 (OptReplay.join certDb 40999 41001 41004 (OptReplay.join certDb 40999 41000 41001 r40999 r41000) (OptReplay.join certDb 41001 41002 41004 r41001 (OptReplay.join certDb 41002 41003 41004 r41002 r41003))) (OptReplay.join certDb 41004 41007 41010 (OptReplay.join certDb 41004 41005 41007 r41004 (OptReplay.join certDb 41005 41006 41007 r41005 r41006)) (OptReplay.join certDb 41007 41008 41010 r41007 (OptReplay.join certDb 41008 41009 41010 r41008 r41009)))) (OptReplay.join certDb 41010 41016 41022 (OptReplay.join certDb 41010 41013 41016 (OptReplay.join certDb 41010 41011 41013 r41010 (OptReplay.join certDb 41011 41012 41013 r41011 r41012)) (OptReplay.join certDb 41013 41014 41016 r41013 (OptReplay.join certDb 41014 41015 41016 r41014 r41015))) (OptReplay.join certDb 41016 41019 41022 (OptReplay.join certDb 41016 41017 41019 r41016 (OptReplay.join certDb 41017 41018 41019 r41017 r41018)) (OptReplay.join certDb 41019 41020 41022 r41019 (OptReplay.join certDb 41020 41021 41022 r41020 r41021)))))) (OptReplay.join certDb 41022 41044 41067 (OptReplay.join certDb 41022 41033 41044 (OptReplay.join certDb 41022 41027 41033 (OptReplay.join certDb 41022 41024 41027 (OptReplay.join certDb 41022 41023 41024 r41022 r41023) (OptReplay.join certDb 41024 41025 41027 r41024 (OptReplay.join certDb 41025 41026 41027 r41025 r41026))) (OptReplay.join certDb 41027 41030 41033 (OptReplay.join certDb 41027 41028 41030 r41027 (OptReplay.join certDb 41028 41029 41030 r41028 r41029)) (OptReplay.join certDb 41030 41031 41033 r41030 (OptReplay.join certDb 41031 41032 41033 r41031 r41032)))) (OptReplay.join certDb 41033 41038 41044 (OptReplay.join certDb 41033 41035 41038 (OptReplay.join certDb 41033 41034 41035 r41033 r41034) (OptReplay.join certDb 41035 41036 41038 r41035 (OptReplay.join certDb 41036 41037 41038 r41036 r41037))) (OptReplay.join certDb 41038 41041 41044 (OptReplay.join certDb 41038 41039 41041 r41038 (OptReplay.join certDb 41039 41040 41041 r41039 r41040)) (OptReplay.join certDb 41041 41042 41044 r41041 (OptReplay.join certDb 41042 41043 41044 r41042 r41043))))) (OptReplay.join certDb 41044 41055 41067 (OptReplay.join certDb 41044 41049 41055 (OptReplay.join certDb 41044 41046 41049 (OptReplay.join certDb 41044 41045 41046 r41044 r41045) (OptReplay.join certDb 41046 41047 41049 r41046 (OptReplay.join certDb 41047 41048 41049 r41047 r41048))) (OptReplay.join certDb 41049 41052 41055 (OptReplay.join certDb 41049 41050 41052 r41049 (OptReplay.join certDb 41050 41051 41052 r41050 r41051)) (OptReplay.join certDb 41052 41053 41055 r41052 (OptReplay.join certDb 41053 41054 41055 r41053 r41054)))) (OptReplay.join certDb 41055 41061 41067 (OptReplay.join certDb 41055 41058 41061 (OptReplay.join certDb 41055 41056 41058 r41055 (OptReplay.join certDb 41056 41057 41058 r41056 r41057)) (OptReplay.join certDb 41058 41059 41061 r41058 (OptReplay.join certDb 41059 41060 41061 r41059 r41060))) (OptReplay.join certDb 41061 41064 41067 (OptReplay.join certDb 41061 41062 41064 r41061 (OptReplay.join certDb 41062 41063 41064 r41062 r41063)) (OptReplay.join certDb 41064 41065 41067 r41064 (OptReplay.join certDb 41065 41066 41067 r41065 r41066))))))) (OptReplay.join certDb 41067 41112 41157 (OptReplay.join certDb 41067 41089 41112 (OptReplay.join certDb 41067 41078 41089 (OptReplay.join certDb 41067 41072 41078 (OptReplay.join certDb 41067 41069 41072 (OptReplay.join certDb 41067 41068 41069 r41067 r41068) (OptReplay.join certDb 41069 41070 41072 r41069 (OptReplay.join certDb 41070 41071 41072 r41070 r41071))) (OptReplay.join certDb 41072 41075 41078 (OptReplay.join certDb 41072 41073 41075 r41072 (OptReplay.join certDb 41073 41074 41075 r41073 r41074)) (OptReplay.join certDb 41075 41076 41078 r41075 (OptReplay.join certDb 41076 41077 41078 r41076 r41077)))) (OptReplay.join certDb 41078 41083 41089 (OptReplay.join certDb 41078 41080 41083 (OptReplay.join certDb 41078 41079 41080 r41078 r41079) (OptReplay.join certDb 41080 41081 41083 r41080 (OptReplay.join certDb 41081 41082 41083 r41081 r41082))) (OptReplay.join certDb 41083 41086 41089 (OptReplay.join certDb 41083 41084 41086 r41083 (OptReplay.join certDb 41084 41085 41086 r41084 r41085)) (OptReplay.join certDb 41086 41087 41089 r41086 (OptReplay.join certDb 41087 41088 41089 r41087 r41088))))) (OptReplay.join certDb 41089 41100 41112 (OptReplay.join certDb 41089 41094 41100 (OptReplay.join certDb 41089 41091 41094 (OptReplay.join certDb 41089 41090 41091 r41089 r41090) (OptReplay.join certDb 41091 41092 41094 r41091 (OptReplay.join certDb 41092 41093 41094 r41092 r41093))) (OptReplay.join certDb 41094 41097 41100 (OptReplay.join certDb 41094 41095 41097 r41094 (OptReplay.join certDb 41095 41096 41097 r41095 r41096)) (OptReplay.join certDb 41097 41098 41100 r41097 (OptReplay.join certDb 41098 41099 41100 r41098 r41099)))) (OptReplay.join certDb 41100 41106 41112 (OptReplay.join certDb 41100 41103 41106 (OptReplay.join certDb 41100 41101 41103 r41100 (OptReplay.join certDb 41101 41102 41103 r41101 r41102)) (OptReplay.join certDb 41103 41104 41106 r41103 (OptReplay.join certDb 41104 41105 41106 r41104 r41105))) (OptReplay.join certDb 41106 41109 41112 (OptReplay.join certDb 41106 41107 41109 r41106 (OptReplay.join certDb 41107 41108 41109 r41107 r41108)) (OptReplay.join certDb 41109 41110 41112 r41109 (OptReplay.join certDb 41110 41111 41112 r41110 r41111)))))) (OptReplay.join certDb 41112 41134 41157 (OptReplay.join certDb 41112 41123 41134 (OptReplay.join certDb 41112 41117 41123 (OptReplay.join certDb 41112 41114 41117 (OptReplay.join certDb 41112 41113 41114 r41112 r41113) (OptReplay.join certDb 41114 41115 41117 r41114 (OptReplay.join certDb 41115 41116 41117 r41115 r41116))) (OptReplay.join certDb 41117 41120 41123 (OptReplay.join certDb 41117 41118 41120 r41117 (OptReplay.join certDb 41118 41119 41120 r41118 r41119)) (OptReplay.join certDb 41120 41121 41123 r41120 (OptReplay.join certDb 41121 41122 41123 r41121 r41122)))) (OptReplay.join certDb 41123 41128 41134 (OptReplay.join certDb 41123 41125 41128 (OptReplay.join certDb 41123 41124 41125 r41123 r41124) (OptReplay.join certDb 41125 41126 41128 r41125 (OptReplay.join certDb 41126 41127 41128 r41126 r41127))) (OptReplay.join certDb 41128 41131 41134 (OptReplay.join certDb 41128 41129 41131 r41128 (OptReplay.join certDb 41129 41130 41131 r41129 r41130)) (OptReplay.join certDb 41131 41132 41134 r41131 (OptReplay.join certDb 41132 41133 41134 r41132 r41133))))) (OptReplay.join certDb 41134 41145 41157 (OptReplay.join certDb 41134 41139 41145 (OptReplay.join certDb 41134 41136 41139 (OptReplay.join certDb 41134 41135 41136 r41134 r41135) (OptReplay.join certDb 41136 41137 41139 r41136 (OptReplay.join certDb 41137 41138 41139 r41137 r41138))) (OptReplay.join certDb 41139 41142 41145 (OptReplay.join certDb 41139 41140 41142 r41139 (OptReplay.join certDb 41140 41141 41142 r41140 r41141)) (OptReplay.join certDb 41142 41143 41145 r41142 (OptReplay.join certDb 41143 41144 41145 r41143 r41144)))) (OptReplay.join certDb 41145 41151 41157 (OptReplay.join certDb 41145 41148 41151 (OptReplay.join certDb 41145 41146 41148 r41145 (OptReplay.join certDb 41146 41147 41148 r41146 r41147)) (OptReplay.join certDb 41148 41149 41151 r41148 (OptReplay.join certDb 41149 41150 41151 r41149 r41150))) (OptReplay.join certDb 41151 41154 41157 (OptReplay.join certDb 41151 41152 41154 r41151 (OptReplay.join certDb 41152 41153 41154 r41152 r41153)) (OptReplay.join certDb 41154 41155 41157 r41154 (OptReplay.join certDb 41155 41156 41157 r41155 r41156))))))))) (OptReplay.join certDb 41157 41337 41517 (OptReplay.join certDb 41157 41247 41337 (OptReplay.join certDb 41157 41202 41247 (OptReplay.join certDb 41157 41179 41202 (OptReplay.join certDb 41157 41168 41179 (OptReplay.join certDb 41157 41162 41168 (OptReplay.join certDb 41157 41159 41162 (OptReplay.join certDb 41157 41158 41159 r41157 r41158) (OptReplay.join certDb 41159 41160 41162 r41159 (OptReplay.join certDb 41160 41161 41162 r41160 r41161))) (OptReplay.join certDb 41162 41165 41168 (OptReplay.join certDb 41162 41163 41165 r41162 (OptReplay.join certDb 41163 41164 41165 r41163 r41164)) (OptReplay.join certDb 41165 41166 41168 r41165 (OptReplay.join certDb 41166 41167 41168 r41166 r41167)))) (OptReplay.join certDb 41168 41173 41179 (OptReplay.join certDb 41168 41170 41173 (OptReplay.join certDb 41168 41169 41170 r41168 r41169) (OptReplay.join certDb 41170 41171 41173 r41170 (OptReplay.join certDb 41171 41172 41173 r41171 r41172))) (OptReplay.join certDb 41173 41176 41179 (OptReplay.join certDb 41173 41174 41176 r41173 (OptReplay.join certDb 41174 41175 41176 r41174 r41175)) (OptReplay.join certDb 41176 41177 41179 r41176 (OptReplay.join certDb 41177 41178 41179 r41177 r41178))))) (OptReplay.join certDb 41179 41190 41202 (OptReplay.join certDb 41179 41184 41190 (OptReplay.join certDb 41179 41181 41184 (OptReplay.join certDb 41179 41180 41181 r41179 r41180) (OptReplay.join certDb 41181 41182 41184 r41181 (OptReplay.join certDb 41182 41183 41184 r41182 r41183))) (OptReplay.join certDb 41184 41187 41190 (OptReplay.join certDb 41184 41185 41187 r41184 (OptReplay.join certDb 41185 41186 41187 r41185 r41186)) (OptReplay.join certDb 41187 41188 41190 r41187 (OptReplay.join certDb 41188 41189 41190 r41188 r41189)))) (OptReplay.join certDb 41190 41196 41202 (OptReplay.join certDb 41190 41193 41196 (OptReplay.join certDb 41190 41191 41193 r41190 (OptReplay.join certDb 41191 41192 41193 r41191 r41192)) (OptReplay.join certDb 41193 41194 41196 r41193 (OptReplay.join certDb 41194 41195 41196 r41194 r41195))) (OptReplay.join certDb 41196 41199 41202 (OptReplay.join certDb 41196 41197 41199 r41196 (OptReplay.join certDb 41197 41198 41199 r41197 r41198)) (OptReplay.join certDb 41199 41200 41202 r41199 (OptReplay.join certDb 41200 41201 41202 r41200 r41201)))))) (OptReplay.join certDb 41202 41224 41247 (OptReplay.join certDb 41202 41213 41224 (OptReplay.join certDb 41202 41207 41213 (OptReplay.join certDb 41202 41204 41207 (OptReplay.join certDb 41202 41203 41204 r41202 r41203) (OptReplay.join certDb 41204 41205 41207 r41204 (OptReplay.join certDb 41205 41206 41207 r41205 r41206))) (OptReplay.join certDb 41207 41210 41213 (OptReplay.join certDb 41207 41208 41210 r41207 (OptReplay.join certDb 41208 41209 41210 r41208 r41209)) (OptReplay.join certDb 41210 41211 41213 r41210 (OptReplay.join certDb 41211 41212 41213 r41211 r41212)))) (OptReplay.join certDb 41213 41218 41224 (OptReplay.join certDb 41213 41215 41218 (OptReplay.join certDb 41213 41214 41215 r41213 r41214) (OptReplay.join certDb 41215 41216 41218 r41215 (OptReplay.join certDb 41216 41217 41218 r41216 r41217))) (OptReplay.join certDb 41218 41221 41224 (OptReplay.join certDb 41218 41219 41221 r41218 (OptReplay.join certDb 41219 41220 41221 r41219 r41220)) (OptReplay.join certDb 41221 41222 41224 r41221 (OptReplay.join certDb 41222 41223 41224 r41222 r41223))))) (OptReplay.join certDb 41224 41235 41247 (OptReplay.join certDb 41224 41229 41235 (OptReplay.join certDb 41224 41226 41229 (OptReplay.join certDb 41224 41225 41226 r41224 r41225) (OptReplay.join certDb 41226 41227 41229 r41226 (OptReplay.join certDb 41227 41228 41229 r41227 r41228))) (OptReplay.join certDb 41229 41232 41235 (OptReplay.join certDb 41229 41230 41232 r41229 (OptReplay.join certDb 41230 41231 41232 r41230 r41231)) (OptReplay.join certDb 41232 41233 41235 r41232 (OptReplay.join certDb 41233 41234 41235 r41233 r41234)))) (OptReplay.join certDb 41235 41241 41247 (OptReplay.join certDb 41235 41238 41241 (OptReplay.join certDb 41235 41236 41238 r41235 (OptReplay.join certDb 41236 41237 41238 r41236 r41237)) (OptReplay.join certDb 41238 41239 41241 r41238 (OptReplay.join certDb 41239 41240 41241 r41239 r41240))) (OptReplay.join certDb 41241 41244 41247 (OptReplay.join certDb 41241 41242 41244 r41241 (OptReplay.join certDb 41242 41243 41244 r41242 r41243)) (OptReplay.join certDb 41244 41245 41247 r41244 (OptReplay.join certDb 41245 41246 41247 r41245 r41246))))))) (OptReplay.join certDb 41247 41292 41337 (OptReplay.join certDb 41247 41269 41292 (OptReplay.join certDb 41247 41258 41269 (OptReplay.join certDb 41247 41252 41258 (OptReplay.join certDb 41247 41249 41252 (OptReplay.join certDb 41247 41248 41249 r41247 r41248) (OptReplay.join certDb 41249 41250 41252 r41249 (OptReplay.join certDb 41250 41251 41252 r41250 r41251))) (OptReplay.join certDb 41252 41255 41258 (OptReplay.join certDb 41252 41253 41255 r41252 (OptReplay.join certDb 41253 41254 41255 r41253 r41254)) (OptReplay.join certDb 41255 41256 41258 r41255 (OptReplay.join certDb 41256 41257 41258 r41256 r41257)))) (OptReplay.join certDb 41258 41263 41269 (OptReplay.join certDb 41258 41260 41263 (OptReplay.join certDb 41258 41259 41260 r41258 r41259) (OptReplay.join certDb 41260 41261 41263 r41260 (OptReplay.join certDb 41261 41262 41263 r41261 r41262))) (OptReplay.join certDb 41263 41266 41269 (OptReplay.join certDb 41263 41264 41266 r41263 (OptReplay.join certDb 41264 41265 41266 r41264 r41265)) (OptReplay.join certDb 41266 41267 41269 r41266 (OptReplay.join certDb 41267 41268 41269 r41267 r41268))))) (OptReplay.join certDb 41269 41280 41292 (OptReplay.join certDb 41269 41274 41280 (OptReplay.join certDb 41269 41271 41274 (OptReplay.join certDb 41269 41270 41271 r41269 r41270) (OptReplay.join certDb 41271 41272 41274 r41271 (OptReplay.join certDb 41272 41273 41274 r41272 r41273))) (OptReplay.join certDb 41274 41277 41280 (OptReplay.join certDb 41274 41275 41277 r41274 (OptReplay.join certDb 41275 41276 41277 r41275 r41276)) (OptReplay.join certDb 41277 41278 41280 r41277 (OptReplay.join certDb 41278 41279 41280 r41278 r41279)))) (OptReplay.join certDb 41280 41286 41292 (OptReplay.join certDb 41280 41283 41286 (OptReplay.join certDb 41280 41281 41283 r41280 (OptReplay.join certDb 41281 41282 41283 r41281 r41282)) (OptReplay.join certDb 41283 41284 41286 r41283 (OptReplay.join certDb 41284 41285 41286 r41284 r41285))) (OptReplay.join certDb 41286 41289 41292 (OptReplay.join certDb 41286 41287 41289 r41286 (OptReplay.join certDb 41287 41288 41289 r41287 r41288)) (OptReplay.join certDb 41289 41290 41292 r41289 (OptReplay.join certDb 41290 41291 41292 r41290 r41291)))))) (OptReplay.join certDb 41292 41314 41337 (OptReplay.join certDb 41292 41303 41314 (OptReplay.join certDb 41292 41297 41303 (OptReplay.join certDb 41292 41294 41297 (OptReplay.join certDb 41292 41293 41294 r41292 r41293) (OptReplay.join certDb 41294 41295 41297 r41294 (OptReplay.join certDb 41295 41296 41297 r41295 r41296))) (OptReplay.join certDb 41297 41300 41303 (OptReplay.join certDb 41297 41298 41300 r41297 (OptReplay.join certDb 41298 41299 41300 r41298 r41299)) (OptReplay.join certDb 41300 41301 41303 r41300 (OptReplay.join certDb 41301 41302 41303 r41301 r41302)))) (OptReplay.join certDb 41303 41308 41314 (OptReplay.join certDb 41303 41305 41308 (OptReplay.join certDb 41303 41304 41305 r41303 r41304) (OptReplay.join certDb 41305 41306 41308 r41305 (OptReplay.join certDb 41306 41307 41308 r41306 r41307))) (OptReplay.join certDb 41308 41311 41314 (OptReplay.join certDb 41308 41309 41311 r41308 (OptReplay.join certDb 41309 41310 41311 r41309 r41310)) (OptReplay.join certDb 41311 41312 41314 r41311 (OptReplay.join certDb 41312 41313 41314 r41312 r41313))))) (OptReplay.join certDb 41314 41325 41337 (OptReplay.join certDb 41314 41319 41325 (OptReplay.join certDb 41314 41316 41319 (OptReplay.join certDb 41314 41315 41316 r41314 r41315) (OptReplay.join certDb 41316 41317 41319 r41316 (OptReplay.join certDb 41317 41318 41319 r41317 r41318))) (OptReplay.join certDb 41319 41322 41325 (OptReplay.join certDb 41319 41320 41322 r41319 (OptReplay.join certDb 41320 41321 41322 r41320 r41321)) (OptReplay.join certDb 41322 41323 41325 r41322 (OptReplay.join certDb 41323 41324 41325 r41323 r41324)))) (OptReplay.join certDb 41325 41331 41337 (OptReplay.join certDb 41325 41328 41331 (OptReplay.join certDb 41325 41326 41328 r41325 (OptReplay.join certDb 41326 41327 41328 r41326 r41327)) (OptReplay.join certDb 41328 41329 41331 r41328 (OptReplay.join certDb 41329 41330 41331 r41329 r41330))) (OptReplay.join certDb 41331 41334 41337 (OptReplay.join certDb 41331 41332 41334 r41331 (OptReplay.join certDb 41332 41333 41334 r41332 r41333)) (OptReplay.join certDb 41334 41335 41337 r41334 (OptReplay.join certDb 41335 41336 41337 r41335 r41336)))))))) (OptReplay.join certDb 41337 41427 41517 (OptReplay.join certDb 41337 41382 41427 (OptReplay.join certDb 41337 41359 41382 (OptReplay.join certDb 41337 41348 41359 (OptReplay.join certDb 41337 41342 41348 (OptReplay.join certDb 41337 41339 41342 (OptReplay.join certDb 41337 41338 41339 r41337 r41338) (OptReplay.join certDb 41339 41340 41342 r41339 (OptReplay.join certDb 41340 41341 41342 r41340 r41341))) (OptReplay.join certDb 41342 41345 41348 (OptReplay.join certDb 41342 41343 41345 r41342 (OptReplay.join certDb 41343 41344 41345 r41343 r41344)) (OptReplay.join certDb 41345 41346 41348 r41345 (OptReplay.join certDb 41346 41347 41348 r41346 r41347)))) (OptReplay.join certDb 41348 41353 41359 (OptReplay.join certDb 41348 41350 41353 (OptReplay.join certDb 41348 41349 41350 r41348 r41349) (OptReplay.join certDb 41350 41351 41353 r41350 (OptReplay.join certDb 41351 41352 41353 r41351 r41352))) (OptReplay.join certDb 41353 41356 41359 (OptReplay.join certDb 41353 41354 41356 r41353 (OptReplay.join certDb 41354 41355 41356 r41354 r41355)) (OptReplay.join certDb 41356 41357 41359 r41356 (OptReplay.join certDb 41357 41358 41359 r41357 r41358))))) (OptReplay.join certDb 41359 41370 41382 (OptReplay.join certDb 41359 41364 41370 (OptReplay.join certDb 41359 41361 41364 (OptReplay.join certDb 41359 41360 41361 r41359 r41360) (OptReplay.join certDb 41361 41362 41364 r41361 (OptReplay.join certDb 41362 41363 41364 r41362 r41363))) (OptReplay.join certDb 41364 41367 41370 (OptReplay.join certDb 41364 41365 41367 r41364 (OptReplay.join certDb 41365 41366 41367 r41365 r41366)) (OptReplay.join certDb 41367 41368 41370 r41367 (OptReplay.join certDb 41368 41369 41370 r41368 r41369)))) (OptReplay.join certDb 41370 41376 41382 (OptReplay.join certDb 41370 41373 41376 (OptReplay.join certDb 41370 41371 41373 r41370 (OptReplay.join certDb 41371 41372 41373 r41371 r41372)) (OptReplay.join certDb 41373 41374 41376 r41373 (OptReplay.join certDb 41374 41375 41376 r41374 r41375))) (OptReplay.join certDb 41376 41379 41382 (OptReplay.join certDb 41376 41377 41379 r41376 (OptReplay.join certDb 41377 41378 41379 r41377 r41378)) (OptReplay.join certDb 41379 41380 41382 r41379 (OptReplay.join certDb 41380 41381 41382 r41380 r41381)))))) (OptReplay.join certDb 41382 41404 41427 (OptReplay.join certDb 41382 41393 41404 (OptReplay.join certDb 41382 41387 41393 (OptReplay.join certDb 41382 41384 41387 (OptReplay.join certDb 41382 41383 41384 r41382 r41383) (OptReplay.join certDb 41384 41385 41387 r41384 (OptReplay.join certDb 41385 41386 41387 r41385 r41386))) (OptReplay.join certDb 41387 41390 41393 (OptReplay.join certDb 41387 41388 41390 r41387 (OptReplay.join certDb 41388 41389 41390 r41388 r41389)) (OptReplay.join certDb 41390 41391 41393 r41390 (OptReplay.join certDb 41391 41392 41393 r41391 r41392)))) (OptReplay.join certDb 41393 41398 41404 (OptReplay.join certDb 41393 41395 41398 (OptReplay.join certDb 41393 41394 41395 r41393 r41394) (OptReplay.join certDb 41395 41396 41398 r41395 (OptReplay.join certDb 41396 41397 41398 r41396 r41397))) (OptReplay.join certDb 41398 41401 41404 (OptReplay.join certDb 41398 41399 41401 r41398 (OptReplay.join certDb 41399 41400 41401 r41399 r41400)) (OptReplay.join certDb 41401 41402 41404 r41401 (OptReplay.join certDb 41402 41403 41404 r41402 r41403))))) (OptReplay.join certDb 41404 41415 41427 (OptReplay.join certDb 41404 41409 41415 (OptReplay.join certDb 41404 41406 41409 (OptReplay.join certDb 41404 41405 41406 r41404 r41405) (OptReplay.join certDb 41406 41407 41409 r41406 (OptReplay.join certDb 41407 41408 41409 r41407 r41408))) (OptReplay.join certDb 41409 41412 41415 (OptReplay.join certDb 41409 41410 41412 r41409 (OptReplay.join certDb 41410 41411 41412 r41410 r41411)) (OptReplay.join certDb 41412 41413 41415 r41412 (OptReplay.join certDb 41413 41414 41415 r41413 r41414)))) (OptReplay.join certDb 41415 41421 41427 (OptReplay.join certDb 41415 41418 41421 (OptReplay.join certDb 41415 41416 41418 r41415 (OptReplay.join certDb 41416 41417 41418 r41416 r41417)) (OptReplay.join certDb 41418 41419 41421 r41418 (OptReplay.join certDb 41419 41420 41421 r41419 r41420))) (OptReplay.join certDb 41421 41424 41427 (OptReplay.join certDb 41421 41422 41424 r41421 (OptReplay.join certDb 41422 41423 41424 r41422 r41423)) (OptReplay.join certDb 41424 41425 41427 r41424 (OptReplay.join certDb 41425 41426 41427 r41425 r41426))))))) (OptReplay.join certDb 41427 41472 41517 (OptReplay.join certDb 41427 41449 41472 (OptReplay.join certDb 41427 41438 41449 (OptReplay.join certDb 41427 41432 41438 (OptReplay.join certDb 41427 41429 41432 (OptReplay.join certDb 41427 41428 41429 r41427 r41428) (OptReplay.join certDb 41429 41430 41432 r41429 (OptReplay.join certDb 41430 41431 41432 r41430 r41431))) (OptReplay.join certDb 41432 41435 41438 (OptReplay.join certDb 41432 41433 41435 r41432 (OptReplay.join certDb 41433 41434 41435 r41433 r41434)) (OptReplay.join certDb 41435 41436 41438 r41435 (OptReplay.join certDb 41436 41437 41438 r41436 r41437)))) (OptReplay.join certDb 41438 41443 41449 (OptReplay.join certDb 41438 41440 41443 (OptReplay.join certDb 41438 41439 41440 r41438 r41439) (OptReplay.join certDb 41440 41441 41443 r41440 (OptReplay.join certDb 41441 41442 41443 r41441 r41442))) (OptReplay.join certDb 41443 41446 41449 (OptReplay.join certDb 41443 41444 41446 r41443 (OptReplay.join certDb 41444 41445 41446 r41444 r41445)) (OptReplay.join certDb 41446 41447 41449 r41446 (OptReplay.join certDb 41447 41448 41449 r41447 r41448))))) (OptReplay.join certDb 41449 41460 41472 (OptReplay.join certDb 41449 41454 41460 (OptReplay.join certDb 41449 41451 41454 (OptReplay.join certDb 41449 41450 41451 r41449 r41450) (OptReplay.join certDb 41451 41452 41454 r41451 (OptReplay.join certDb 41452 41453 41454 r41452 r41453))) (OptReplay.join certDb 41454 41457 41460 (OptReplay.join certDb 41454 41455 41457 r41454 (OptReplay.join certDb 41455 41456 41457 r41455 r41456)) (OptReplay.join certDb 41457 41458 41460 r41457 (OptReplay.join certDb 41458 41459 41460 r41458 r41459)))) (OptReplay.join certDb 41460 41466 41472 (OptReplay.join certDb 41460 41463 41466 (OptReplay.join certDb 41460 41461 41463 r41460 (OptReplay.join certDb 41461 41462 41463 r41461 r41462)) (OptReplay.join certDb 41463 41464 41466 r41463 (OptReplay.join certDb 41464 41465 41466 r41464 r41465))) (OptReplay.join certDb 41466 41469 41472 (OptReplay.join certDb 41466 41467 41469 r41466 (OptReplay.join certDb 41467 41468 41469 r41467 r41468)) (OptReplay.join certDb 41469 41470 41472 r41469 (OptReplay.join certDb 41470 41471 41472 r41470 r41471)))))) (OptReplay.join certDb 41472 41494 41517 (OptReplay.join certDb 41472 41483 41494 (OptReplay.join certDb 41472 41477 41483 (OptReplay.join certDb 41472 41474 41477 (OptReplay.join certDb 41472 41473 41474 r41472 r41473) (OptReplay.join certDb 41474 41475 41477 r41474 (OptReplay.join certDb 41475 41476 41477 r41475 r41476))) (OptReplay.join certDb 41477 41480 41483 (OptReplay.join certDb 41477 41478 41480 r41477 (OptReplay.join certDb 41478 41479 41480 r41478 r41479)) (OptReplay.join certDb 41480 41481 41483 r41480 (OptReplay.join certDb 41481 41482 41483 r41481 r41482)))) (OptReplay.join certDb 41483 41488 41494 (OptReplay.join certDb 41483 41485 41488 (OptReplay.join certDb 41483 41484 41485 r41483 r41484) (OptReplay.join certDb 41485 41486 41488 r41485 (OptReplay.join certDb 41486 41487 41488 r41486 r41487))) (OptReplay.join certDb 41488 41491 41494 (OptReplay.join certDb 41488 41489 41491 r41488 (OptReplay.join certDb 41489 41490 41491 r41489 r41490)) (OptReplay.join certDb 41491 41492 41494 r41491 (OptReplay.join certDb 41492 41493 41494 r41492 r41493))))) (OptReplay.join certDb 41494 41505 41517 (OptReplay.join certDb 41494 41499 41505 (OptReplay.join certDb 41494 41496 41499 (OptReplay.join certDb 41494 41495 41496 r41494 r41495) (OptReplay.join certDb 41496 41497 41499 r41496 (OptReplay.join certDb 41497 41498 41499 r41497 r41498))) (OptReplay.join certDb 41499 41502 41505 (OptReplay.join certDb 41499 41500 41502 r41499 (OptReplay.join certDb 41500 41501 41502 r41500 r41501)) (OptReplay.join certDb 41502 41503 41505 r41502 (OptReplay.join certDb 41503 41504 41505 r41503 r41504)))) (OptReplay.join certDb 41505 41511 41517 (OptReplay.join certDb 41505 41508 41511 (OptReplay.join certDb 41505 41506 41508 r41505 (OptReplay.join certDb 41506 41507 41508 r41506 r41507)) (OptReplay.join certDb 41508 41509 41511 r41508 (OptReplay.join certDb 41509 41510 41511 r41509 r41510))) (OptReplay.join certDb 41511 41514 41517 (OptReplay.join certDb 41511 41512 41514 r41511 (OptReplay.join certDb 41512 41513 41514 r41512 r41513)) (OptReplay.join certDb 41514 41515 41517 r41514 (OptReplay.join certDb 41515 41516 41517 r41515 r41516))))))))))) (OptReplay.join certDb 41517 42237 42957 (OptReplay.join certDb 41517 41877 42237 (OptReplay.join certDb 41517 41697 41877 (OptReplay.join certDb 41517 41607 41697 (OptReplay.join certDb 41517 41562 41607 (OptReplay.join certDb 41517 41539 41562 (OptReplay.join certDb 41517 41528 41539 (OptReplay.join certDb 41517 41522 41528 (OptReplay.join certDb 41517 41519 41522 (OptReplay.join certDb 41517 41518 41519 r41517 r41518) (OptReplay.join certDb 41519 41520 41522 r41519 (OptReplay.join certDb 41520 41521 41522 r41520 r41521))) (OptReplay.join certDb 41522 41525 41528 (OptReplay.join certDb 41522 41523 41525 r41522 (OptReplay.join certDb 41523 41524 41525 r41523 r41524)) (OptReplay.join certDb 41525 41526 41528 r41525 (OptReplay.join certDb 41526 41527 41528 r41526 r41527)))) (OptReplay.join certDb 41528 41533 41539 (OptReplay.join certDb 41528 41530 41533 (OptReplay.join certDb 41528 41529 41530 r41528 r41529) (OptReplay.join certDb 41530 41531 41533 r41530 (OptReplay.join certDb 41531 41532 41533 r41531 r41532))) (OptReplay.join certDb 41533 41536 41539 (OptReplay.join certDb 41533 41534 41536 r41533 (OptReplay.join certDb 41534 41535 41536 r41534 r41535)) (OptReplay.join certDb 41536 41537 41539 r41536 (OptReplay.join certDb 41537 41538 41539 r41537 r41538))))) (OptReplay.join certDb 41539 41550 41562 (OptReplay.join certDb 41539 41544 41550 (OptReplay.join certDb 41539 41541 41544 (OptReplay.join certDb 41539 41540 41541 r41539 r41540) (OptReplay.join certDb 41541 41542 41544 r41541 (OptReplay.join certDb 41542 41543 41544 r41542 r41543))) (OptReplay.join certDb 41544 41547 41550 (OptReplay.join certDb 41544 41545 41547 r41544 (OptReplay.join certDb 41545 41546 41547 r41545 r41546)) (OptReplay.join certDb 41547 41548 41550 r41547 (OptReplay.join certDb 41548 41549 41550 r41548 r41549)))) (OptReplay.join certDb 41550 41556 41562 (OptReplay.join certDb 41550 41553 41556 (OptReplay.join certDb 41550 41551 41553 r41550 (OptReplay.join certDb 41551 41552 41553 r41551 r41552)) (OptReplay.join certDb 41553 41554 41556 r41553 (OptReplay.join certDb 41554 41555 41556 r41554 r41555))) (OptReplay.join certDb 41556 41559 41562 (OptReplay.join certDb 41556 41557 41559 r41556 (OptReplay.join certDb 41557 41558 41559 r41557 r41558)) (OptReplay.join certDb 41559 41560 41562 r41559 (OptReplay.join certDb 41560 41561 41562 r41560 r41561)))))) (OptReplay.join certDb 41562 41584 41607 (OptReplay.join certDb 41562 41573 41584 (OptReplay.join certDb 41562 41567 41573 (OptReplay.join certDb 41562 41564 41567 (OptReplay.join certDb 41562 41563 41564 r41562 r41563) (OptReplay.join certDb 41564 41565 41567 r41564 (OptReplay.join certDb 41565 41566 41567 r41565 r41566))) (OptReplay.join certDb 41567 41570 41573 (OptReplay.join certDb 41567 41568 41570 r41567 (OptReplay.join certDb 41568 41569 41570 r41568 r41569)) (OptReplay.join certDb 41570 41571 41573 r41570 (OptReplay.join certDb 41571 41572 41573 r41571 r41572)))) (OptReplay.join certDb 41573 41578 41584 (OptReplay.join certDb 41573 41575 41578 (OptReplay.join certDb 41573 41574 41575 r41573 r41574) (OptReplay.join certDb 41575 41576 41578 r41575 (OptReplay.join certDb 41576 41577 41578 r41576 r41577))) (OptReplay.join certDb 41578 41581 41584 (OptReplay.join certDb 41578 41579 41581 r41578 (OptReplay.join certDb 41579 41580 41581 r41579 r41580)) (OptReplay.join certDb 41581 41582 41584 r41581 (OptReplay.join certDb 41582 41583 41584 r41582 r41583))))) (OptReplay.join certDb 41584 41595 41607 (OptReplay.join certDb 41584 41589 41595 (OptReplay.join certDb 41584 41586 41589 (OptReplay.join certDb 41584 41585 41586 r41584 r41585) (OptReplay.join certDb 41586 41587 41589 r41586 (OptReplay.join certDb 41587 41588 41589 r41587 r41588))) (OptReplay.join certDb 41589 41592 41595 (OptReplay.join certDb 41589 41590 41592 r41589 (OptReplay.join certDb 41590 41591 41592 r41590 r41591)) (OptReplay.join certDb 41592 41593 41595 r41592 (OptReplay.join certDb 41593 41594 41595 r41593 r41594)))) (OptReplay.join certDb 41595 41601 41607 (OptReplay.join certDb 41595 41598 41601 (OptReplay.join certDb 41595 41596 41598 r41595 (OptReplay.join certDb 41596 41597 41598 r41596 r41597)) (OptReplay.join certDb 41598 41599 41601 r41598 (OptReplay.join certDb 41599 41600 41601 r41599 r41600))) (OptReplay.join certDb 41601 41604 41607 (OptReplay.join certDb 41601 41602 41604 r41601 (OptReplay.join certDb 41602 41603 41604 r41602 r41603)) (OptReplay.join certDb 41604 41605 41607 r41604 (OptReplay.join certDb 41605 41606 41607 r41605 r41606))))))) (OptReplay.join certDb 41607 41652 41697 (OptReplay.join certDb 41607 41629 41652 (OptReplay.join certDb 41607 41618 41629 (OptReplay.join certDb 41607 41612 41618 (OptReplay.join certDb 41607 41609 41612 (OptReplay.join certDb 41607 41608 41609 r41607 r41608) (OptReplay.join certDb 41609 41610 41612 r41609 (OptReplay.join certDb 41610 41611 41612 r41610 r41611))) (OptReplay.join certDb 41612 41615 41618 (OptReplay.join certDb 41612 41613 41615 r41612 (OptReplay.join certDb 41613 41614 41615 r41613 r41614)) (OptReplay.join certDb 41615 41616 41618 r41615 (OptReplay.join certDb 41616 41617 41618 r41616 r41617)))) (OptReplay.join certDb 41618 41623 41629 (OptReplay.join certDb 41618 41620 41623 (OptReplay.join certDb 41618 41619 41620 r41618 r41619) (OptReplay.join certDb 41620 41621 41623 r41620 (OptReplay.join certDb 41621 41622 41623 r41621 r41622))) (OptReplay.join certDb 41623 41626 41629 (OptReplay.join certDb 41623 41624 41626 r41623 (OptReplay.join certDb 41624 41625 41626 r41624 r41625)) (OptReplay.join certDb 41626 41627 41629 r41626 (OptReplay.join certDb 41627 41628 41629 r41627 r41628))))) (OptReplay.join certDb 41629 41640 41652 (OptReplay.join certDb 41629 41634 41640 (OptReplay.join certDb 41629 41631 41634 (OptReplay.join certDb 41629 41630 41631 r41629 r41630) (OptReplay.join certDb 41631 41632 41634 r41631 (OptReplay.join certDb 41632 41633 41634 r41632 r41633))) (OptReplay.join certDb 41634 41637 41640 (OptReplay.join certDb 41634 41635 41637 r41634 (OptReplay.join certDb 41635 41636 41637 r41635 r41636)) (OptReplay.join certDb 41637 41638 41640 r41637 (OptReplay.join certDb 41638 41639 41640 r41638 r41639)))) (OptReplay.join certDb 41640 41646 41652 (OptReplay.join certDb 41640 41643 41646 (OptReplay.join certDb 41640 41641 41643 r41640 (OptReplay.join certDb 41641 41642 41643 r41641 r41642)) (OptReplay.join certDb 41643 41644 41646 r41643 (OptReplay.join certDb 41644 41645 41646 r41644 r41645))) (OptReplay.join certDb 41646 41649 41652 (OptReplay.join certDb 41646 41647 41649 r41646 (OptReplay.join certDb 41647 41648 41649 r41647 r41648)) (OptReplay.join certDb 41649 41650 41652 r41649 (OptReplay.join certDb 41650 41651 41652 r41650 r41651)))))) (OptReplay.join certDb 41652 41674 41697 (OptReplay.join certDb 41652 41663 41674 (OptReplay.join certDb 41652 41657 41663 (OptReplay.join certDb 41652 41654 41657 (OptReplay.join certDb 41652 41653 41654 r41652 r41653) (OptReplay.join certDb 41654 41655 41657 r41654 (OptReplay.join certDb 41655 41656 41657 r41655 r41656))) (OptReplay.join certDb 41657 41660 41663 (OptReplay.join certDb 41657 41658 41660 r41657 (OptReplay.join certDb 41658 41659 41660 r41658 r41659)) (OptReplay.join certDb 41660 41661 41663 r41660 (OptReplay.join certDb 41661 41662 41663 r41661 r41662)))) (OptReplay.join certDb 41663 41668 41674 (OptReplay.join certDb 41663 41665 41668 (OptReplay.join certDb 41663 41664 41665 r41663 r41664) (OptReplay.join certDb 41665 41666 41668 r41665 (OptReplay.join certDb 41666 41667 41668 r41666 r41667))) (OptReplay.join certDb 41668 41671 41674 (OptReplay.join certDb 41668 41669 41671 r41668 (OptReplay.join certDb 41669 41670 41671 r41669 r41670)) (OptReplay.join certDb 41671 41672 41674 r41671 (OptReplay.join certDb 41672 41673 41674 r41672 r41673))))) (OptReplay.join certDb 41674 41685 41697 (OptReplay.join certDb 41674 41679 41685 (OptReplay.join certDb 41674 41676 41679 (OptReplay.join certDb 41674 41675 41676 r41674 r41675) (OptReplay.join certDb 41676 41677 41679 r41676 (OptReplay.join certDb 41677 41678 41679 r41677 r41678))) (OptReplay.join certDb 41679 41682 41685 (OptReplay.join certDb 41679 41680 41682 r41679 (OptReplay.join certDb 41680 41681 41682 r41680 r41681)) (OptReplay.join certDb 41682 41683 41685 r41682 (OptReplay.join certDb 41683 41684 41685 r41683 r41684)))) (OptReplay.join certDb 41685 41691 41697 (OptReplay.join certDb 41685 41688 41691 (OptReplay.join certDb 41685 41686 41688 r41685 (OptReplay.join certDb 41686 41687 41688 r41686 r41687)) (OptReplay.join certDb 41688 41689 41691 r41688 (OptReplay.join certDb 41689 41690 41691 r41689 r41690))) (OptReplay.join certDb 41691 41694 41697 (OptReplay.join certDb 41691 41692 41694 r41691 (OptReplay.join certDb 41692 41693 41694 r41692 r41693)) (OptReplay.join certDb 41694 41695 41697 r41694 (OptReplay.join certDb 41695 41696 41697 r41695 r41696)))))))) (OptReplay.join certDb 41697 41787 41877 (OptReplay.join certDb 41697 41742 41787 (OptReplay.join certDb 41697 41719 41742 (OptReplay.join certDb 41697 41708 41719 (OptReplay.join certDb 41697 41702 41708 (OptReplay.join certDb 41697 41699 41702 (OptReplay.join certDb 41697 41698 41699 r41697 r41698) (OptReplay.join certDb 41699 41700 41702 r41699 (OptReplay.join certDb 41700 41701 41702 r41700 r41701))) (OptReplay.join certDb 41702 41705 41708 (OptReplay.join certDb 41702 41703 41705 r41702 (OptReplay.join certDb 41703 41704 41705 r41703 r41704)) (OptReplay.join certDb 41705 41706 41708 r41705 (OptReplay.join certDb 41706 41707 41708 r41706 r41707)))) (OptReplay.join certDb 41708 41713 41719 (OptReplay.join certDb 41708 41710 41713 (OptReplay.join certDb 41708 41709 41710 r41708 r41709) (OptReplay.join certDb 41710 41711 41713 r41710 (OptReplay.join certDb 41711 41712 41713 r41711 r41712))) (OptReplay.join certDb 41713 41716 41719 (OptReplay.join certDb 41713 41714 41716 r41713 (OptReplay.join certDb 41714 41715 41716 r41714 r41715)) (OptReplay.join certDb 41716 41717 41719 r41716 (OptReplay.join certDb 41717 41718 41719 r41717 r41718))))) (OptReplay.join certDb 41719 41730 41742 (OptReplay.join certDb 41719 41724 41730 (OptReplay.join certDb 41719 41721 41724 (OptReplay.join certDb 41719 41720 41721 r41719 r41720) (OptReplay.join certDb 41721 41722 41724 r41721 (OptReplay.join certDb 41722 41723 41724 r41722 r41723))) (OptReplay.join certDb 41724 41727 41730 (OptReplay.join certDb 41724 41725 41727 r41724 (OptReplay.join certDb 41725 41726 41727 r41725 r41726)) (OptReplay.join certDb 41727 41728 41730 r41727 (OptReplay.join certDb 41728 41729 41730 r41728 r41729)))) (OptReplay.join certDb 41730 41736 41742 (OptReplay.join certDb 41730 41733 41736 (OptReplay.join certDb 41730 41731 41733 r41730 (OptReplay.join certDb 41731 41732 41733 r41731 r41732)) (OptReplay.join certDb 41733 41734 41736 r41733 (OptReplay.join certDb 41734 41735 41736 r41734 r41735))) (OptReplay.join certDb 41736 41739 41742 (OptReplay.join certDb 41736 41737 41739 r41736 (OptReplay.join certDb 41737 41738 41739 r41737 r41738)) (OptReplay.join certDb 41739 41740 41742 r41739 (OptReplay.join certDb 41740 41741 41742 r41740 r41741)))))) (OptReplay.join certDb 41742 41764 41787 (OptReplay.join certDb 41742 41753 41764 (OptReplay.join certDb 41742 41747 41753 (OptReplay.join certDb 41742 41744 41747 (OptReplay.join certDb 41742 41743 41744 r41742 r41743) (OptReplay.join certDb 41744 41745 41747 r41744 (OptReplay.join certDb 41745 41746 41747 r41745 r41746))) (OptReplay.join certDb 41747 41750 41753 (OptReplay.join certDb 41747 41748 41750 r41747 (OptReplay.join certDb 41748 41749 41750 r41748 r41749)) (OptReplay.join certDb 41750 41751 41753 r41750 (OptReplay.join certDb 41751 41752 41753 r41751 r41752)))) (OptReplay.join certDb 41753 41758 41764 (OptReplay.join certDb 41753 41755 41758 (OptReplay.join certDb 41753 41754 41755 r41753 r41754) (OptReplay.join certDb 41755 41756 41758 r41755 (OptReplay.join certDb 41756 41757 41758 r41756 r41757))) (OptReplay.join certDb 41758 41761 41764 (OptReplay.join certDb 41758 41759 41761 r41758 (OptReplay.join certDb 41759 41760 41761 r41759 r41760)) (OptReplay.join certDb 41761 41762 41764 r41761 (OptReplay.join certDb 41762 41763 41764 r41762 r41763))))) (OptReplay.join certDb 41764 41775 41787 (OptReplay.join certDb 41764 41769 41775 (OptReplay.join certDb 41764 41766 41769 (OptReplay.join certDb 41764 41765 41766 r41764 r41765) (OptReplay.join certDb 41766 41767 41769 r41766 (OptReplay.join certDb 41767 41768 41769 r41767 r41768))) (OptReplay.join certDb 41769 41772 41775 (OptReplay.join certDb 41769 41770 41772 r41769 (OptReplay.join certDb 41770 41771 41772 r41770 r41771)) (OptReplay.join certDb 41772 41773 41775 r41772 (OptReplay.join certDb 41773 41774 41775 r41773 r41774)))) (OptReplay.join certDb 41775 41781 41787 (OptReplay.join certDb 41775 41778 41781 (OptReplay.join certDb 41775 41776 41778 r41775 (OptReplay.join certDb 41776 41777 41778 r41776 r41777)) (OptReplay.join certDb 41778 41779 41781 r41778 (OptReplay.join certDb 41779 41780 41781 r41779 r41780))) (OptReplay.join certDb 41781 41784 41787 (OptReplay.join certDb 41781 41782 41784 r41781 (OptReplay.join certDb 41782 41783 41784 r41782 r41783)) (OptReplay.join certDb 41784 41785 41787 r41784 (OptReplay.join certDb 41785 41786 41787 r41785 r41786))))))) (OptReplay.join certDb 41787 41832 41877 (OptReplay.join certDb 41787 41809 41832 (OptReplay.join certDb 41787 41798 41809 (OptReplay.join certDb 41787 41792 41798 (OptReplay.join certDb 41787 41789 41792 (OptReplay.join certDb 41787 41788 41789 r41787 r41788) (OptReplay.join certDb 41789 41790 41792 r41789 (OptReplay.join certDb 41790 41791 41792 r41790 r41791))) (OptReplay.join certDb 41792 41795 41798 (OptReplay.join certDb 41792 41793 41795 r41792 (OptReplay.join certDb 41793 41794 41795 r41793 r41794)) (OptReplay.join certDb 41795 41796 41798 r41795 (OptReplay.join certDb 41796 41797 41798 r41796 r41797)))) (OptReplay.join certDb 41798 41803 41809 (OptReplay.join certDb 41798 41800 41803 (OptReplay.join certDb 41798 41799 41800 r41798 r41799) (OptReplay.join certDb 41800 41801 41803 r41800 (OptReplay.join certDb 41801 41802 41803 r41801 r41802))) (OptReplay.join certDb 41803 41806 41809 (OptReplay.join certDb 41803 41804 41806 r41803 (OptReplay.join certDb 41804 41805 41806 r41804 r41805)) (OptReplay.join certDb 41806 41807 41809 r41806 (OptReplay.join certDb 41807 41808 41809 r41807 r41808))))) (OptReplay.join certDb 41809 41820 41832 (OptReplay.join certDb 41809 41814 41820 (OptReplay.join certDb 41809 41811 41814 (OptReplay.join certDb 41809 41810 41811 r41809 r41810) (OptReplay.join certDb 41811 41812 41814 r41811 (OptReplay.join certDb 41812 41813 41814 r41812 r41813))) (OptReplay.join certDb 41814 41817 41820 (OptReplay.join certDb 41814 41815 41817 r41814 (OptReplay.join certDb 41815 41816 41817 r41815 r41816)) (OptReplay.join certDb 41817 41818 41820 r41817 (OptReplay.join certDb 41818 41819 41820 r41818 r41819)))) (OptReplay.join certDb 41820 41826 41832 (OptReplay.join certDb 41820 41823 41826 (OptReplay.join certDb 41820 41821 41823 r41820 (OptReplay.join certDb 41821 41822 41823 r41821 r41822)) (OptReplay.join certDb 41823 41824 41826 r41823 (OptReplay.join certDb 41824 41825 41826 r41824 r41825))) (OptReplay.join certDb 41826 41829 41832 (OptReplay.join certDb 41826 41827 41829 r41826 (OptReplay.join certDb 41827 41828 41829 r41827 r41828)) (OptReplay.join certDb 41829 41830 41832 r41829 (OptReplay.join certDb 41830 41831 41832 r41830 r41831)))))) (OptReplay.join certDb 41832 41854 41877 (OptReplay.join certDb 41832 41843 41854 (OptReplay.join certDb 41832 41837 41843 (OptReplay.join certDb 41832 41834 41837 (OptReplay.join certDb 41832 41833 41834 r41832 r41833) (OptReplay.join certDb 41834 41835 41837 r41834 (OptReplay.join certDb 41835 41836 41837 r41835 r41836))) (OptReplay.join certDb 41837 41840 41843 (OptReplay.join certDb 41837 41838 41840 r41837 (OptReplay.join certDb 41838 41839 41840 r41838 r41839)) (OptReplay.join certDb 41840 41841 41843 r41840 (OptReplay.join certDb 41841 41842 41843 r41841 r41842)))) (OptReplay.join certDb 41843 41848 41854 (OptReplay.join certDb 41843 41845 41848 (OptReplay.join certDb 41843 41844 41845 r41843 r41844) (OptReplay.join certDb 41845 41846 41848 r41845 (OptReplay.join certDb 41846 41847 41848 r41846 r41847))) (OptReplay.join certDb 41848 41851 41854 (OptReplay.join certDb 41848 41849 41851 r41848 (OptReplay.join certDb 41849 41850 41851 r41849 r41850)) (OptReplay.join certDb 41851 41852 41854 r41851 (OptReplay.join certDb 41852 41853 41854 r41852 r41853))))) (OptReplay.join certDb 41854 41865 41877 (OptReplay.join certDb 41854 41859 41865 (OptReplay.join certDb 41854 41856 41859 (OptReplay.join certDb 41854 41855 41856 r41854 r41855) (OptReplay.join certDb 41856 41857 41859 r41856 (OptReplay.join certDb 41857 41858 41859 r41857 r41858))) (OptReplay.join certDb 41859 41862 41865 (OptReplay.join certDb 41859 41860 41862 r41859 (OptReplay.join certDb 41860 41861 41862 r41860 r41861)) (OptReplay.join certDb 41862 41863 41865 r41862 (OptReplay.join certDb 41863 41864 41865 r41863 r41864)))) (OptReplay.join certDb 41865 41871 41877 (OptReplay.join certDb 41865 41868 41871 (OptReplay.join certDb 41865 41866 41868 r41865 (OptReplay.join certDb 41866 41867 41868 r41866 r41867)) (OptReplay.join certDb 41868 41869 41871 r41868 (OptReplay.join certDb 41869 41870 41871 r41869 r41870))) (OptReplay.join certDb 41871 41874 41877 (OptReplay.join certDb 41871 41872 41874 r41871 (OptReplay.join certDb 41872 41873 41874 r41872 r41873)) (OptReplay.join certDb 41874 41875 41877 r41874 (OptReplay.join certDb 41875 41876 41877 r41875 r41876))))))))) (OptReplay.join certDb 41877 42057 42237 (OptReplay.join certDb 41877 41967 42057 (OptReplay.join certDb 41877 41922 41967 (OptReplay.join certDb 41877 41899 41922 (OptReplay.join certDb 41877 41888 41899 (OptReplay.join certDb 41877 41882 41888 (OptReplay.join certDb 41877 41879 41882 (OptReplay.join certDb 41877 41878 41879 r41877 r41878) (OptReplay.join certDb 41879 41880 41882 r41879 (OptReplay.join certDb 41880 41881 41882 r41880 r41881))) (OptReplay.join certDb 41882 41885 41888 (OptReplay.join certDb 41882 41883 41885 r41882 (OptReplay.join certDb 41883 41884 41885 r41883 r41884)) (OptReplay.join certDb 41885 41886 41888 r41885 (OptReplay.join certDb 41886 41887 41888 r41886 r41887)))) (OptReplay.join certDb 41888 41893 41899 (OptReplay.join certDb 41888 41890 41893 (OptReplay.join certDb 41888 41889 41890 r41888 r41889) (OptReplay.join certDb 41890 41891 41893 r41890 (OptReplay.join certDb 41891 41892 41893 r41891 r41892))) (OptReplay.join certDb 41893 41896 41899 (OptReplay.join certDb 41893 41894 41896 r41893 (OptReplay.join certDb 41894 41895 41896 r41894 r41895)) (OptReplay.join certDb 41896 41897 41899 r41896 (OptReplay.join certDb 41897 41898 41899 r41897 r41898))))) (OptReplay.join certDb 41899 41910 41922 (OptReplay.join certDb 41899 41904 41910 (OptReplay.join certDb 41899 41901 41904 (OptReplay.join certDb 41899 41900 41901 r41899 r41900) (OptReplay.join certDb 41901 41902 41904 r41901 (OptReplay.join certDb 41902 41903 41904 r41902 r41903))) (OptReplay.join certDb 41904 41907 41910 (OptReplay.join certDb 41904 41905 41907 r41904 (OptReplay.join certDb 41905 41906 41907 r41905 r41906)) (OptReplay.join certDb 41907 41908 41910 r41907 (OptReplay.join certDb 41908 41909 41910 r41908 r41909)))) (OptReplay.join certDb 41910 41916 41922 (OptReplay.join certDb 41910 41913 41916 (OptReplay.join certDb 41910 41911 41913 r41910 (OptReplay.join certDb 41911 41912 41913 r41911 r41912)) (OptReplay.join certDb 41913 41914 41916 r41913 (OptReplay.join certDb 41914 41915 41916 r41914 r41915))) (OptReplay.join certDb 41916 41919 41922 (OptReplay.join certDb 41916 41917 41919 r41916 (OptReplay.join certDb 41917 41918 41919 r41917 r41918)) (OptReplay.join certDb 41919 41920 41922 r41919 (OptReplay.join certDb 41920 41921 41922 r41920 r41921)))))) (OptReplay.join certDb 41922 41944 41967 (OptReplay.join certDb 41922 41933 41944 (OptReplay.join certDb 41922 41927 41933 (OptReplay.join certDb 41922 41924 41927 (OptReplay.join certDb 41922 41923 41924 r41922 r41923) (OptReplay.join certDb 41924 41925 41927 r41924 (OptReplay.join certDb 41925 41926 41927 r41925 r41926))) (OptReplay.join certDb 41927 41930 41933 (OptReplay.join certDb 41927 41928 41930 r41927 (OptReplay.join certDb 41928 41929 41930 r41928 r41929)) (OptReplay.join certDb 41930 41931 41933 r41930 (OptReplay.join certDb 41931 41932 41933 r41931 r41932)))) (OptReplay.join certDb 41933 41938 41944 (OptReplay.join certDb 41933 41935 41938 (OptReplay.join certDb 41933 41934 41935 r41933 r41934) (OptReplay.join certDb 41935 41936 41938 r41935 (OptReplay.join certDb 41936 41937 41938 r41936 r41937))) (OptReplay.join certDb 41938 41941 41944 (OptReplay.join certDb 41938 41939 41941 r41938 (OptReplay.join certDb 41939 41940 41941 r41939 r41940)) (OptReplay.join certDb 41941 41942 41944 r41941 (OptReplay.join certDb 41942 41943 41944 r41942 r41943))))) (OptReplay.join certDb 41944 41955 41967 (OptReplay.join certDb 41944 41949 41955 (OptReplay.join certDb 41944 41946 41949 (OptReplay.join certDb 41944 41945 41946 r41944 r41945) (OptReplay.join certDb 41946 41947 41949 r41946 (OptReplay.join certDb 41947 41948 41949 r41947 r41948))) (OptReplay.join certDb 41949 41952 41955 (OptReplay.join certDb 41949 41950 41952 r41949 (OptReplay.join certDb 41950 41951 41952 r41950 r41951)) (OptReplay.join certDb 41952 41953 41955 r41952 (OptReplay.join certDb 41953 41954 41955 r41953 r41954)))) (OptReplay.join certDb 41955 41961 41967 (OptReplay.join certDb 41955 41958 41961 (OptReplay.join certDb 41955 41956 41958 r41955 (OptReplay.join certDb 41956 41957 41958 r41956 r41957)) (OptReplay.join certDb 41958 41959 41961 r41958 (OptReplay.join certDb 41959 41960 41961 r41959 r41960))) (OptReplay.join certDb 41961 41964 41967 (OptReplay.join certDb 41961 41962 41964 r41961 (OptReplay.join certDb 41962 41963 41964 r41962 r41963)) (OptReplay.join certDb 41964 41965 41967 r41964 (OptReplay.join certDb 41965 41966 41967 r41965 r41966))))))) (OptReplay.join certDb 41967 42012 42057 (OptReplay.join certDb 41967 41989 42012 (OptReplay.join certDb 41967 41978 41989 (OptReplay.join certDb 41967 41972 41978 (OptReplay.join certDb 41967 41969 41972 (OptReplay.join certDb 41967 41968 41969 r41967 r41968) (OptReplay.join certDb 41969 41970 41972 r41969 (OptReplay.join certDb 41970 41971 41972 r41970 r41971))) (OptReplay.join certDb 41972 41975 41978 (OptReplay.join certDb 41972 41973 41975 r41972 (OptReplay.join certDb 41973 41974 41975 r41973 r41974)) (OptReplay.join certDb 41975 41976 41978 r41975 (OptReplay.join certDb 41976 41977 41978 r41976 r41977)))) (OptReplay.join certDb 41978 41983 41989 (OptReplay.join certDb 41978 41980 41983 (OptReplay.join certDb 41978 41979 41980 r41978 r41979) (OptReplay.join certDb 41980 41981 41983 r41980 (OptReplay.join certDb 41981 41982 41983 r41981 r41982))) (OptReplay.join certDb 41983 41986 41989 (OptReplay.join certDb 41983 41984 41986 r41983 (OptReplay.join certDb 41984 41985 41986 r41984 r41985)) (OptReplay.join certDb 41986 41987 41989 r41986 (OptReplay.join certDb 41987 41988 41989 r41987 r41988))))) (OptReplay.join certDb 41989 42000 42012 (OptReplay.join certDb 41989 41994 42000 (OptReplay.join certDb 41989 41991 41994 (OptReplay.join certDb 41989 41990 41991 r41989 r41990) (OptReplay.join certDb 41991 41992 41994 r41991 (OptReplay.join certDb 41992 41993 41994 r41992 r41993))) (OptReplay.join certDb 41994 41997 42000 (OptReplay.join certDb 41994 41995 41997 r41994 (OptReplay.join certDb 41995 41996 41997 r41995 r41996)) (OptReplay.join certDb 41997 41998 42000 r41997 (OptReplay.join certDb 41998 41999 42000 r41998 r41999)))) (OptReplay.join certDb 42000 42006 42012 (OptReplay.join certDb 42000 42003 42006 (OptReplay.join certDb 42000 42001 42003 r42000 (OptReplay.join certDb 42001 42002 42003 r42001 r42002)) (OptReplay.join certDb 42003 42004 42006 r42003 (OptReplay.join certDb 42004 42005 42006 r42004 r42005))) (OptReplay.join certDb 42006 42009 42012 (OptReplay.join certDb 42006 42007 42009 r42006 (OptReplay.join certDb 42007 42008 42009 r42007 r42008)) (OptReplay.join certDb 42009 42010 42012 r42009 (OptReplay.join certDb 42010 42011 42012 r42010 r42011)))))) (OptReplay.join certDb 42012 42034 42057 (OptReplay.join certDb 42012 42023 42034 (OptReplay.join certDb 42012 42017 42023 (OptReplay.join certDb 42012 42014 42017 (OptReplay.join certDb 42012 42013 42014 r42012 r42013) (OptReplay.join certDb 42014 42015 42017 r42014 (OptReplay.join certDb 42015 42016 42017 r42015 r42016))) (OptReplay.join certDb 42017 42020 42023 (OptReplay.join certDb 42017 42018 42020 r42017 (OptReplay.join certDb 42018 42019 42020 r42018 r42019)) (OptReplay.join certDb 42020 42021 42023 r42020 (OptReplay.join certDb 42021 42022 42023 r42021 r42022)))) (OptReplay.join certDb 42023 42028 42034 (OptReplay.join certDb 42023 42025 42028 (OptReplay.join certDb 42023 42024 42025 r42023 r42024) (OptReplay.join certDb 42025 42026 42028 r42025 (OptReplay.join certDb 42026 42027 42028 r42026 r42027))) (OptReplay.join certDb 42028 42031 42034 (OptReplay.join certDb 42028 42029 42031 r42028 (OptReplay.join certDb 42029 42030 42031 r42029 r42030)) (OptReplay.join certDb 42031 42032 42034 r42031 (OptReplay.join certDb 42032 42033 42034 r42032 r42033))))) (OptReplay.join certDb 42034 42045 42057 (OptReplay.join certDb 42034 42039 42045 (OptReplay.join certDb 42034 42036 42039 (OptReplay.join certDb 42034 42035 42036 r42034 r42035) (OptReplay.join certDb 42036 42037 42039 r42036 (OptReplay.join certDb 42037 42038 42039 r42037 r42038))) (OptReplay.join certDb 42039 42042 42045 (OptReplay.join certDb 42039 42040 42042 r42039 (OptReplay.join certDb 42040 42041 42042 r42040 r42041)) (OptReplay.join certDb 42042 42043 42045 r42042 (OptReplay.join certDb 42043 42044 42045 r42043 r42044)))) (OptReplay.join certDb 42045 42051 42057 (OptReplay.join certDb 42045 42048 42051 (OptReplay.join certDb 42045 42046 42048 r42045 (OptReplay.join certDb 42046 42047 42048 r42046 r42047)) (OptReplay.join certDb 42048 42049 42051 r42048 (OptReplay.join certDb 42049 42050 42051 r42049 r42050))) (OptReplay.join certDb 42051 42054 42057 (OptReplay.join certDb 42051 42052 42054 r42051 (OptReplay.join certDb 42052 42053 42054 r42052 r42053)) (OptReplay.join certDb 42054 42055 42057 r42054 (OptReplay.join certDb 42055 42056 42057 r42055 r42056)))))))) (OptReplay.join certDb 42057 42147 42237 (OptReplay.join certDb 42057 42102 42147 (OptReplay.join certDb 42057 42079 42102 (OptReplay.join certDb 42057 42068 42079 (OptReplay.join certDb 42057 42062 42068 (OptReplay.join certDb 42057 42059 42062 (OptReplay.join certDb 42057 42058 42059 r42057 r42058) (OptReplay.join certDb 42059 42060 42062 r42059 (OptReplay.join certDb 42060 42061 42062 r42060 r42061))) (OptReplay.join certDb 42062 42065 42068 (OptReplay.join certDb 42062 42063 42065 r42062 (OptReplay.join certDb 42063 42064 42065 r42063 r42064)) (OptReplay.join certDb 42065 42066 42068 r42065 (OptReplay.join certDb 42066 42067 42068 r42066 r42067)))) (OptReplay.join certDb 42068 42073 42079 (OptReplay.join certDb 42068 42070 42073 (OptReplay.join certDb 42068 42069 42070 r42068 r42069) (OptReplay.join certDb 42070 42071 42073 r42070 (OptReplay.join certDb 42071 42072 42073 r42071 r42072))) (OptReplay.join certDb 42073 42076 42079 (OptReplay.join certDb 42073 42074 42076 r42073 (OptReplay.join certDb 42074 42075 42076 r42074 r42075)) (OptReplay.join certDb 42076 42077 42079 r42076 (OptReplay.join certDb 42077 42078 42079 r42077 r42078))))) (OptReplay.join certDb 42079 42090 42102 (OptReplay.join certDb 42079 42084 42090 (OptReplay.join certDb 42079 42081 42084 (OptReplay.join certDb 42079 42080 42081 r42079 r42080) (OptReplay.join certDb 42081 42082 42084 r42081 (OptReplay.join certDb 42082 42083 42084 r42082 r42083))) (OptReplay.join certDb 42084 42087 42090 (OptReplay.join certDb 42084 42085 42087 r42084 (OptReplay.join certDb 42085 42086 42087 r42085 r42086)) (OptReplay.join certDb 42087 42088 42090 r42087 (OptReplay.join certDb 42088 42089 42090 r42088 r42089)))) (OptReplay.join certDb 42090 42096 42102 (OptReplay.join certDb 42090 42093 42096 (OptReplay.join certDb 42090 42091 42093 r42090 (OptReplay.join certDb 42091 42092 42093 r42091 r42092)) (OptReplay.join certDb 42093 42094 42096 r42093 (OptReplay.join certDb 42094 42095 42096 r42094 r42095))) (OptReplay.join certDb 42096 42099 42102 (OptReplay.join certDb 42096 42097 42099 r42096 (OptReplay.join certDb 42097 42098 42099 r42097 r42098)) (OptReplay.join certDb 42099 42100 42102 r42099 (OptReplay.join certDb 42100 42101 42102 r42100 r42101)))))) (OptReplay.join certDb 42102 42124 42147 (OptReplay.join certDb 42102 42113 42124 (OptReplay.join certDb 42102 42107 42113 (OptReplay.join certDb 42102 42104 42107 (OptReplay.join certDb 42102 42103 42104 r42102 r42103) (OptReplay.join certDb 42104 42105 42107 r42104 (OptReplay.join certDb 42105 42106 42107 r42105 r42106))) (OptReplay.join certDb 42107 42110 42113 (OptReplay.join certDb 42107 42108 42110 r42107 (OptReplay.join certDb 42108 42109 42110 r42108 r42109)) (OptReplay.join certDb 42110 42111 42113 r42110 (OptReplay.join certDb 42111 42112 42113 r42111 r42112)))) (OptReplay.join certDb 42113 42118 42124 (OptReplay.join certDb 42113 42115 42118 (OptReplay.join certDb 42113 42114 42115 r42113 r42114) (OptReplay.join certDb 42115 42116 42118 r42115 (OptReplay.join certDb 42116 42117 42118 r42116 r42117))) (OptReplay.join certDb 42118 42121 42124 (OptReplay.join certDb 42118 42119 42121 r42118 (OptReplay.join certDb 42119 42120 42121 r42119 r42120)) (OptReplay.join certDb 42121 42122 42124 r42121 (OptReplay.join certDb 42122 42123 42124 r42122 r42123))))) (OptReplay.join certDb 42124 42135 42147 (OptReplay.join certDb 42124 42129 42135 (OptReplay.join certDb 42124 42126 42129 (OptReplay.join certDb 42124 42125 42126 r42124 r42125) (OptReplay.join certDb 42126 42127 42129 r42126 (OptReplay.join certDb 42127 42128 42129 r42127 r42128))) (OptReplay.join certDb 42129 42132 42135 (OptReplay.join certDb 42129 42130 42132 r42129 (OptReplay.join certDb 42130 42131 42132 r42130 r42131)) (OptReplay.join certDb 42132 42133 42135 r42132 (OptReplay.join certDb 42133 42134 42135 r42133 r42134)))) (OptReplay.join certDb 42135 42141 42147 (OptReplay.join certDb 42135 42138 42141 (OptReplay.join certDb 42135 42136 42138 r42135 (OptReplay.join certDb 42136 42137 42138 r42136 r42137)) (OptReplay.join certDb 42138 42139 42141 r42138 (OptReplay.join certDb 42139 42140 42141 r42139 r42140))) (OptReplay.join certDb 42141 42144 42147 (OptReplay.join certDb 42141 42142 42144 r42141 (OptReplay.join certDb 42142 42143 42144 r42142 r42143)) (OptReplay.join certDb 42144 42145 42147 r42144 (OptReplay.join certDb 42145 42146 42147 r42145 r42146))))))) (OptReplay.join certDb 42147 42192 42237 (OptReplay.join certDb 42147 42169 42192 (OptReplay.join certDb 42147 42158 42169 (OptReplay.join certDb 42147 42152 42158 (OptReplay.join certDb 42147 42149 42152 (OptReplay.join certDb 42147 42148 42149 r42147 r42148) (OptReplay.join certDb 42149 42150 42152 r42149 (OptReplay.join certDb 42150 42151 42152 r42150 r42151))) (OptReplay.join certDb 42152 42155 42158 (OptReplay.join certDb 42152 42153 42155 r42152 (OptReplay.join certDb 42153 42154 42155 r42153 r42154)) (OptReplay.join certDb 42155 42156 42158 r42155 (OptReplay.join certDb 42156 42157 42158 r42156 r42157)))) (OptReplay.join certDb 42158 42163 42169 (OptReplay.join certDb 42158 42160 42163 (OptReplay.join certDb 42158 42159 42160 r42158 r42159) (OptReplay.join certDb 42160 42161 42163 r42160 (OptReplay.join certDb 42161 42162 42163 r42161 r42162))) (OptReplay.join certDb 42163 42166 42169 (OptReplay.join certDb 42163 42164 42166 r42163 (OptReplay.join certDb 42164 42165 42166 r42164 r42165)) (OptReplay.join certDb 42166 42167 42169 r42166 (OptReplay.join certDb 42167 42168 42169 r42167 r42168))))) (OptReplay.join certDb 42169 42180 42192 (OptReplay.join certDb 42169 42174 42180 (OptReplay.join certDb 42169 42171 42174 (OptReplay.join certDb 42169 42170 42171 r42169 r42170) (OptReplay.join certDb 42171 42172 42174 r42171 (OptReplay.join certDb 42172 42173 42174 r42172 r42173))) (OptReplay.join certDb 42174 42177 42180 (OptReplay.join certDb 42174 42175 42177 r42174 (OptReplay.join certDb 42175 42176 42177 r42175 r42176)) (OptReplay.join certDb 42177 42178 42180 r42177 (OptReplay.join certDb 42178 42179 42180 r42178 r42179)))) (OptReplay.join certDb 42180 42186 42192 (OptReplay.join certDb 42180 42183 42186 (OptReplay.join certDb 42180 42181 42183 r42180 (OptReplay.join certDb 42181 42182 42183 r42181 r42182)) (OptReplay.join certDb 42183 42184 42186 r42183 (OptReplay.join certDb 42184 42185 42186 r42184 r42185))) (OptReplay.join certDb 42186 42189 42192 (OptReplay.join certDb 42186 42187 42189 r42186 (OptReplay.join certDb 42187 42188 42189 r42187 r42188)) (OptReplay.join certDb 42189 42190 42192 r42189 (OptReplay.join certDb 42190 42191 42192 r42190 r42191)))))) (OptReplay.join certDb 42192 42214 42237 (OptReplay.join certDb 42192 42203 42214 (OptReplay.join certDb 42192 42197 42203 (OptReplay.join certDb 42192 42194 42197 (OptReplay.join certDb 42192 42193 42194 r42192 r42193) (OptReplay.join certDb 42194 42195 42197 r42194 (OptReplay.join certDb 42195 42196 42197 r42195 r42196))) (OptReplay.join certDb 42197 42200 42203 (OptReplay.join certDb 42197 42198 42200 r42197 (OptReplay.join certDb 42198 42199 42200 r42198 r42199)) (OptReplay.join certDb 42200 42201 42203 r42200 (OptReplay.join certDb 42201 42202 42203 r42201 r42202)))) (OptReplay.join certDb 42203 42208 42214 (OptReplay.join certDb 42203 42205 42208 (OptReplay.join certDb 42203 42204 42205 r42203 r42204) (OptReplay.join certDb 42205 42206 42208 r42205 (OptReplay.join certDb 42206 42207 42208 r42206 r42207))) (OptReplay.join certDb 42208 42211 42214 (OptReplay.join certDb 42208 42209 42211 r42208 (OptReplay.join certDb 42209 42210 42211 r42209 r42210)) (OptReplay.join certDb 42211 42212 42214 r42211 (OptReplay.join certDb 42212 42213 42214 r42212 r42213))))) (OptReplay.join certDb 42214 42225 42237 (OptReplay.join certDb 42214 42219 42225 (OptReplay.join certDb 42214 42216 42219 (OptReplay.join certDb 42214 42215 42216 r42214 r42215) (OptReplay.join certDb 42216 42217 42219 r42216 (OptReplay.join certDb 42217 42218 42219 r42217 r42218))) (OptReplay.join certDb 42219 42222 42225 (OptReplay.join certDb 42219 42220 42222 r42219 (OptReplay.join certDb 42220 42221 42222 r42220 r42221)) (OptReplay.join certDb 42222 42223 42225 r42222 (OptReplay.join certDb 42223 42224 42225 r42223 r42224)))) (OptReplay.join certDb 42225 42231 42237 (OptReplay.join certDb 42225 42228 42231 (OptReplay.join certDb 42225 42226 42228 r42225 (OptReplay.join certDb 42226 42227 42228 r42226 r42227)) (OptReplay.join certDb 42228 42229 42231 r42228 (OptReplay.join certDb 42229 42230 42231 r42229 r42230))) (OptReplay.join certDb 42231 42234 42237 (OptReplay.join certDb 42231 42232 42234 r42231 (OptReplay.join certDb 42232 42233 42234 r42232 r42233)) (OptReplay.join certDb 42234 42235 42237 r42234 (OptReplay.join certDb 42235 42236 42237 r42235 r42236)))))))))) (OptReplay.join certDb 42237 42597 42957 (OptReplay.join certDb 42237 42417 42597 (OptReplay.join certDb 42237 42327 42417 (OptReplay.join certDb 42237 42282 42327 (OptReplay.join certDb 42237 42259 42282 (OptReplay.join certDb 42237 42248 42259 (OptReplay.join certDb 42237 42242 42248 (OptReplay.join certDb 42237 42239 42242 (OptReplay.join certDb 42237 42238 42239 r42237 r42238) (OptReplay.join certDb 42239 42240 42242 r42239 (OptReplay.join certDb 42240 42241 42242 r42240 r42241))) (OptReplay.join certDb 42242 42245 42248 (OptReplay.join certDb 42242 42243 42245 r42242 (OptReplay.join certDb 42243 42244 42245 r42243 r42244)) (OptReplay.join certDb 42245 42246 42248 r42245 (OptReplay.join certDb 42246 42247 42248 r42246 r42247)))) (OptReplay.join certDb 42248 42253 42259 (OptReplay.join certDb 42248 42250 42253 (OptReplay.join certDb 42248 42249 42250 r42248 r42249) (OptReplay.join certDb 42250 42251 42253 r42250 (OptReplay.join certDb 42251 42252 42253 r42251 r42252))) (OptReplay.join certDb 42253 42256 42259 (OptReplay.join certDb 42253 42254 42256 r42253 (OptReplay.join certDb 42254 42255 42256 r42254 r42255)) (OptReplay.join certDb 42256 42257 42259 r42256 (OptReplay.join certDb 42257 42258 42259 r42257 r42258))))) (OptReplay.join certDb 42259 42270 42282 (OptReplay.join certDb 42259 42264 42270 (OptReplay.join certDb 42259 42261 42264 (OptReplay.join certDb 42259 42260 42261 r42259 r42260) (OptReplay.join certDb 42261 42262 42264 r42261 (OptReplay.join certDb 42262 42263 42264 r42262 r42263))) (OptReplay.join certDb 42264 42267 42270 (OptReplay.join certDb 42264 42265 42267 r42264 (OptReplay.join certDb 42265 42266 42267 r42265 r42266)) (OptReplay.join certDb 42267 42268 42270 r42267 (OptReplay.join certDb 42268 42269 42270 r42268 r42269)))) (OptReplay.join certDb 42270 42276 42282 (OptReplay.join certDb 42270 42273 42276 (OptReplay.join certDb 42270 42271 42273 r42270 (OptReplay.join certDb 42271 42272 42273 r42271 r42272)) (OptReplay.join certDb 42273 42274 42276 r42273 (OptReplay.join certDb 42274 42275 42276 r42274 r42275))) (OptReplay.join certDb 42276 42279 42282 (OptReplay.join certDb 42276 42277 42279 r42276 (OptReplay.join certDb 42277 42278 42279 r42277 r42278)) (OptReplay.join certDb 42279 42280 42282 r42279 (OptReplay.join certDb 42280 42281 42282 r42280 r42281)))))) (OptReplay.join certDb 42282 42304 42327 (OptReplay.join certDb 42282 42293 42304 (OptReplay.join certDb 42282 42287 42293 (OptReplay.join certDb 42282 42284 42287 (OptReplay.join certDb 42282 42283 42284 r42282 r42283) (OptReplay.join certDb 42284 42285 42287 r42284 (OptReplay.join certDb 42285 42286 42287 r42285 r42286))) (OptReplay.join certDb 42287 42290 42293 (OptReplay.join certDb 42287 42288 42290 r42287 (OptReplay.join certDb 42288 42289 42290 r42288 r42289)) (OptReplay.join certDb 42290 42291 42293 r42290 (OptReplay.join certDb 42291 42292 42293 r42291 r42292)))) (OptReplay.join certDb 42293 42298 42304 (OptReplay.join certDb 42293 42295 42298 (OptReplay.join certDb 42293 42294 42295 r42293 r42294) (OptReplay.join certDb 42295 42296 42298 r42295 (OptReplay.join certDb 42296 42297 42298 r42296 r42297))) (OptReplay.join certDb 42298 42301 42304 (OptReplay.join certDb 42298 42299 42301 r42298 (OptReplay.join certDb 42299 42300 42301 r42299 r42300)) (OptReplay.join certDb 42301 42302 42304 r42301 (OptReplay.join certDb 42302 42303 42304 r42302 r42303))))) (OptReplay.join certDb 42304 42315 42327 (OptReplay.join certDb 42304 42309 42315 (OptReplay.join certDb 42304 42306 42309 (OptReplay.join certDb 42304 42305 42306 r42304 r42305) (OptReplay.join certDb 42306 42307 42309 r42306 (OptReplay.join certDb 42307 42308 42309 r42307 r42308))) (OptReplay.join certDb 42309 42312 42315 (OptReplay.join certDb 42309 42310 42312 r42309 (OptReplay.join certDb 42310 42311 42312 r42310 r42311)) (OptReplay.join certDb 42312 42313 42315 r42312 (OptReplay.join certDb 42313 42314 42315 r42313 r42314)))) (OptReplay.join certDb 42315 42321 42327 (OptReplay.join certDb 42315 42318 42321 (OptReplay.join certDb 42315 42316 42318 r42315 (OptReplay.join certDb 42316 42317 42318 r42316 r42317)) (OptReplay.join certDb 42318 42319 42321 r42318 (OptReplay.join certDb 42319 42320 42321 r42319 r42320))) (OptReplay.join certDb 42321 42324 42327 (OptReplay.join certDb 42321 42322 42324 r42321 (OptReplay.join certDb 42322 42323 42324 r42322 r42323)) (OptReplay.join certDb 42324 42325 42327 r42324 (OptReplay.join certDb 42325 42326 42327 r42325 r42326))))))) (OptReplay.join certDb 42327 42372 42417 (OptReplay.join certDb 42327 42349 42372 (OptReplay.join certDb 42327 42338 42349 (OptReplay.join certDb 42327 42332 42338 (OptReplay.join certDb 42327 42329 42332 (OptReplay.join certDb 42327 42328 42329 r42327 r42328) (OptReplay.join certDb 42329 42330 42332 r42329 (OptReplay.join certDb 42330 42331 42332 r42330 r42331))) (OptReplay.join certDb 42332 42335 42338 (OptReplay.join certDb 42332 42333 42335 r42332 (OptReplay.join certDb 42333 42334 42335 r42333 r42334)) (OptReplay.join certDb 42335 42336 42338 r42335 (OptReplay.join certDb 42336 42337 42338 r42336 r42337)))) (OptReplay.join certDb 42338 42343 42349 (OptReplay.join certDb 42338 42340 42343 (OptReplay.join certDb 42338 42339 42340 r42338 r42339) (OptReplay.join certDb 42340 42341 42343 r42340 (OptReplay.join certDb 42341 42342 42343 r42341 r42342))) (OptReplay.join certDb 42343 42346 42349 (OptReplay.join certDb 42343 42344 42346 r42343 (OptReplay.join certDb 42344 42345 42346 r42344 r42345)) (OptReplay.join certDb 42346 42347 42349 r42346 (OptReplay.join certDb 42347 42348 42349 r42347 r42348))))) (OptReplay.join certDb 42349 42360 42372 (OptReplay.join certDb 42349 42354 42360 (OptReplay.join certDb 42349 42351 42354 (OptReplay.join certDb 42349 42350 42351 r42349 r42350) (OptReplay.join certDb 42351 42352 42354 r42351 (OptReplay.join certDb 42352 42353 42354 r42352 r42353))) (OptReplay.join certDb 42354 42357 42360 (OptReplay.join certDb 42354 42355 42357 r42354 (OptReplay.join certDb 42355 42356 42357 r42355 r42356)) (OptReplay.join certDb 42357 42358 42360 r42357 (OptReplay.join certDb 42358 42359 42360 r42358 r42359)))) (OptReplay.join certDb 42360 42366 42372 (OptReplay.join certDb 42360 42363 42366 (OptReplay.join certDb 42360 42361 42363 r42360 (OptReplay.join certDb 42361 42362 42363 r42361 r42362)) (OptReplay.join certDb 42363 42364 42366 r42363 (OptReplay.join certDb 42364 42365 42366 r42364 r42365))) (OptReplay.join certDb 42366 42369 42372 (OptReplay.join certDb 42366 42367 42369 r42366 (OptReplay.join certDb 42367 42368 42369 r42367 r42368)) (OptReplay.join certDb 42369 42370 42372 r42369 (OptReplay.join certDb 42370 42371 42372 r42370 r42371)))))) (OptReplay.join certDb 42372 42394 42417 (OptReplay.join certDb 42372 42383 42394 (OptReplay.join certDb 42372 42377 42383 (OptReplay.join certDb 42372 42374 42377 (OptReplay.join certDb 42372 42373 42374 r42372 r42373) (OptReplay.join certDb 42374 42375 42377 r42374 (OptReplay.join certDb 42375 42376 42377 r42375 r42376))) (OptReplay.join certDb 42377 42380 42383 (OptReplay.join certDb 42377 42378 42380 r42377 (OptReplay.join certDb 42378 42379 42380 r42378 r42379)) (OptReplay.join certDb 42380 42381 42383 r42380 (OptReplay.join certDb 42381 42382 42383 r42381 r42382)))) (OptReplay.join certDb 42383 42388 42394 (OptReplay.join certDb 42383 42385 42388 (OptReplay.join certDb 42383 42384 42385 r42383 r42384) (OptReplay.join certDb 42385 42386 42388 r42385 (OptReplay.join certDb 42386 42387 42388 r42386 r42387))) (OptReplay.join certDb 42388 42391 42394 (OptReplay.join certDb 42388 42389 42391 r42388 (OptReplay.join certDb 42389 42390 42391 r42389 r42390)) (OptReplay.join certDb 42391 42392 42394 r42391 (OptReplay.join certDb 42392 42393 42394 r42392 r42393))))) (OptReplay.join certDb 42394 42405 42417 (OptReplay.join certDb 42394 42399 42405 (OptReplay.join certDb 42394 42396 42399 (OptReplay.join certDb 42394 42395 42396 r42394 r42395) (OptReplay.join certDb 42396 42397 42399 r42396 (OptReplay.join certDb 42397 42398 42399 r42397 r42398))) (OptReplay.join certDb 42399 42402 42405 (OptReplay.join certDb 42399 42400 42402 r42399 (OptReplay.join certDb 42400 42401 42402 r42400 r42401)) (OptReplay.join certDb 42402 42403 42405 r42402 (OptReplay.join certDb 42403 42404 42405 r42403 r42404)))) (OptReplay.join certDb 42405 42411 42417 (OptReplay.join certDb 42405 42408 42411 (OptReplay.join certDb 42405 42406 42408 r42405 (OptReplay.join certDb 42406 42407 42408 r42406 r42407)) (OptReplay.join certDb 42408 42409 42411 r42408 (OptReplay.join certDb 42409 42410 42411 r42409 r42410))) (OptReplay.join certDb 42411 42414 42417 (OptReplay.join certDb 42411 42412 42414 r42411 (OptReplay.join certDb 42412 42413 42414 r42412 r42413)) (OptReplay.join certDb 42414 42415 42417 r42414 (OptReplay.join certDb 42415 42416 42417 r42415 r42416)))))))) (OptReplay.join certDb 42417 42507 42597 (OptReplay.join certDb 42417 42462 42507 (OptReplay.join certDb 42417 42439 42462 (OptReplay.join certDb 42417 42428 42439 (OptReplay.join certDb 42417 42422 42428 (OptReplay.join certDb 42417 42419 42422 (OptReplay.join certDb 42417 42418 42419 r42417 r42418) (OptReplay.join certDb 42419 42420 42422 r42419 (OptReplay.join certDb 42420 42421 42422 r42420 r42421))) (OptReplay.join certDb 42422 42425 42428 (OptReplay.join certDb 42422 42423 42425 r42422 (OptReplay.join certDb 42423 42424 42425 r42423 r42424)) (OptReplay.join certDb 42425 42426 42428 r42425 (OptReplay.join certDb 42426 42427 42428 r42426 r42427)))) (OptReplay.join certDb 42428 42433 42439 (OptReplay.join certDb 42428 42430 42433 (OptReplay.join certDb 42428 42429 42430 r42428 r42429) (OptReplay.join certDb 42430 42431 42433 r42430 (OptReplay.join certDb 42431 42432 42433 r42431 r42432))) (OptReplay.join certDb 42433 42436 42439 (OptReplay.join certDb 42433 42434 42436 r42433 (OptReplay.join certDb 42434 42435 42436 r42434 r42435)) (OptReplay.join certDb 42436 42437 42439 r42436 (OptReplay.join certDb 42437 42438 42439 r42437 r42438))))) (OptReplay.join certDb 42439 42450 42462 (OptReplay.join certDb 42439 42444 42450 (OptReplay.join certDb 42439 42441 42444 (OptReplay.join certDb 42439 42440 42441 r42439 r42440) (OptReplay.join certDb 42441 42442 42444 r42441 (OptReplay.join certDb 42442 42443 42444 r42442 r42443))) (OptReplay.join certDb 42444 42447 42450 (OptReplay.join certDb 42444 42445 42447 r42444 (OptReplay.join certDb 42445 42446 42447 r42445 r42446)) (OptReplay.join certDb 42447 42448 42450 r42447 (OptReplay.join certDb 42448 42449 42450 r42448 r42449)))) (OptReplay.join certDb 42450 42456 42462 (OptReplay.join certDb 42450 42453 42456 (OptReplay.join certDb 42450 42451 42453 r42450 (OptReplay.join certDb 42451 42452 42453 r42451 r42452)) (OptReplay.join certDb 42453 42454 42456 r42453 (OptReplay.join certDb 42454 42455 42456 r42454 r42455))) (OptReplay.join certDb 42456 42459 42462 (OptReplay.join certDb 42456 42457 42459 r42456 (OptReplay.join certDb 42457 42458 42459 r42457 r42458)) (OptReplay.join certDb 42459 42460 42462 r42459 (OptReplay.join certDb 42460 42461 42462 r42460 r42461)))))) (OptReplay.join certDb 42462 42484 42507 (OptReplay.join certDb 42462 42473 42484 (OptReplay.join certDb 42462 42467 42473 (OptReplay.join certDb 42462 42464 42467 (OptReplay.join certDb 42462 42463 42464 r42462 r42463) (OptReplay.join certDb 42464 42465 42467 r42464 (OptReplay.join certDb 42465 42466 42467 r42465 r42466))) (OptReplay.join certDb 42467 42470 42473 (OptReplay.join certDb 42467 42468 42470 r42467 (OptReplay.join certDb 42468 42469 42470 r42468 r42469)) (OptReplay.join certDb 42470 42471 42473 r42470 (OptReplay.join certDb 42471 42472 42473 r42471 r42472)))) (OptReplay.join certDb 42473 42478 42484 (OptReplay.join certDb 42473 42475 42478 (OptReplay.join certDb 42473 42474 42475 r42473 r42474) (OptReplay.join certDb 42475 42476 42478 r42475 (OptReplay.join certDb 42476 42477 42478 r42476 r42477))) (OptReplay.join certDb 42478 42481 42484 (OptReplay.join certDb 42478 42479 42481 r42478 (OptReplay.join certDb 42479 42480 42481 r42479 r42480)) (OptReplay.join certDb 42481 42482 42484 r42481 (OptReplay.join certDb 42482 42483 42484 r42482 r42483))))) (OptReplay.join certDb 42484 42495 42507 (OptReplay.join certDb 42484 42489 42495 (OptReplay.join certDb 42484 42486 42489 (OptReplay.join certDb 42484 42485 42486 r42484 r42485) (OptReplay.join certDb 42486 42487 42489 r42486 (OptReplay.join certDb 42487 42488 42489 r42487 r42488))) (OptReplay.join certDb 42489 42492 42495 (OptReplay.join certDb 42489 42490 42492 r42489 (OptReplay.join certDb 42490 42491 42492 r42490 r42491)) (OptReplay.join certDb 42492 42493 42495 r42492 (OptReplay.join certDb 42493 42494 42495 r42493 r42494)))) (OptReplay.join certDb 42495 42501 42507 (OptReplay.join certDb 42495 42498 42501 (OptReplay.join certDb 42495 42496 42498 r42495 (OptReplay.join certDb 42496 42497 42498 r42496 r42497)) (OptReplay.join certDb 42498 42499 42501 r42498 (OptReplay.join certDb 42499 42500 42501 r42499 r42500))) (OptReplay.join certDb 42501 42504 42507 (OptReplay.join certDb 42501 42502 42504 r42501 (OptReplay.join certDb 42502 42503 42504 r42502 r42503)) (OptReplay.join certDb 42504 42505 42507 r42504 (OptReplay.join certDb 42505 42506 42507 r42505 r42506))))))) (OptReplay.join certDb 42507 42552 42597 (OptReplay.join certDb 42507 42529 42552 (OptReplay.join certDb 42507 42518 42529 (OptReplay.join certDb 42507 42512 42518 (OptReplay.join certDb 42507 42509 42512 (OptReplay.join certDb 42507 42508 42509 r42507 r42508) (OptReplay.join certDb 42509 42510 42512 r42509 (OptReplay.join certDb 42510 42511 42512 r42510 r42511))) (OptReplay.join certDb 42512 42515 42518 (OptReplay.join certDb 42512 42513 42515 r42512 (OptReplay.join certDb 42513 42514 42515 r42513 r42514)) (OptReplay.join certDb 42515 42516 42518 r42515 (OptReplay.join certDb 42516 42517 42518 r42516 r42517)))) (OptReplay.join certDb 42518 42523 42529 (OptReplay.join certDb 42518 42520 42523 (OptReplay.join certDb 42518 42519 42520 r42518 r42519) (OptReplay.join certDb 42520 42521 42523 r42520 (OptReplay.join certDb 42521 42522 42523 r42521 r42522))) (OptReplay.join certDb 42523 42526 42529 (OptReplay.join certDb 42523 42524 42526 r42523 (OptReplay.join certDb 42524 42525 42526 r42524 r42525)) (OptReplay.join certDb 42526 42527 42529 r42526 (OptReplay.join certDb 42527 42528 42529 r42527 r42528))))) (OptReplay.join certDb 42529 42540 42552 (OptReplay.join certDb 42529 42534 42540 (OptReplay.join certDb 42529 42531 42534 (OptReplay.join certDb 42529 42530 42531 r42529 r42530) (OptReplay.join certDb 42531 42532 42534 r42531 (OptReplay.join certDb 42532 42533 42534 r42532 r42533))) (OptReplay.join certDb 42534 42537 42540 (OptReplay.join certDb 42534 42535 42537 r42534 (OptReplay.join certDb 42535 42536 42537 r42535 r42536)) (OptReplay.join certDb 42537 42538 42540 r42537 (OptReplay.join certDb 42538 42539 42540 r42538 r42539)))) (OptReplay.join certDb 42540 42546 42552 (OptReplay.join certDb 42540 42543 42546 (OptReplay.join certDb 42540 42541 42543 r42540 (OptReplay.join certDb 42541 42542 42543 r42541 r42542)) (OptReplay.join certDb 42543 42544 42546 r42543 (OptReplay.join certDb 42544 42545 42546 r42544 r42545))) (OptReplay.join certDb 42546 42549 42552 (OptReplay.join certDb 42546 42547 42549 r42546 (OptReplay.join certDb 42547 42548 42549 r42547 r42548)) (OptReplay.join certDb 42549 42550 42552 r42549 (OptReplay.join certDb 42550 42551 42552 r42550 r42551)))))) (OptReplay.join certDb 42552 42574 42597 (OptReplay.join certDb 42552 42563 42574 (OptReplay.join certDb 42552 42557 42563 (OptReplay.join certDb 42552 42554 42557 (OptReplay.join certDb 42552 42553 42554 r42552 r42553) (OptReplay.join certDb 42554 42555 42557 r42554 (OptReplay.join certDb 42555 42556 42557 r42555 r42556))) (OptReplay.join certDb 42557 42560 42563 (OptReplay.join certDb 42557 42558 42560 r42557 (OptReplay.join certDb 42558 42559 42560 r42558 r42559)) (OptReplay.join certDb 42560 42561 42563 r42560 (OptReplay.join certDb 42561 42562 42563 r42561 r42562)))) (OptReplay.join certDb 42563 42568 42574 (OptReplay.join certDb 42563 42565 42568 (OptReplay.join certDb 42563 42564 42565 r42563 r42564) (OptReplay.join certDb 42565 42566 42568 r42565 (OptReplay.join certDb 42566 42567 42568 r42566 r42567))) (OptReplay.join certDb 42568 42571 42574 (OptReplay.join certDb 42568 42569 42571 r42568 (OptReplay.join certDb 42569 42570 42571 r42569 r42570)) (OptReplay.join certDb 42571 42572 42574 r42571 (OptReplay.join certDb 42572 42573 42574 r42572 r42573))))) (OptReplay.join certDb 42574 42585 42597 (OptReplay.join certDb 42574 42579 42585 (OptReplay.join certDb 42574 42576 42579 (OptReplay.join certDb 42574 42575 42576 r42574 r42575) (OptReplay.join certDb 42576 42577 42579 r42576 (OptReplay.join certDb 42577 42578 42579 r42577 r42578))) (OptReplay.join certDb 42579 42582 42585 (OptReplay.join certDb 42579 42580 42582 r42579 (OptReplay.join certDb 42580 42581 42582 r42580 r42581)) (OptReplay.join certDb 42582 42583 42585 r42582 (OptReplay.join certDb 42583 42584 42585 r42583 r42584)))) (OptReplay.join certDb 42585 42591 42597 (OptReplay.join certDb 42585 42588 42591 (OptReplay.join certDb 42585 42586 42588 r42585 (OptReplay.join certDb 42586 42587 42588 r42586 r42587)) (OptReplay.join certDb 42588 42589 42591 r42588 (OptReplay.join certDb 42589 42590 42591 r42589 r42590))) (OptReplay.join certDb 42591 42594 42597 (OptReplay.join certDb 42591 42592 42594 r42591 (OptReplay.join certDb 42592 42593 42594 r42592 r42593)) (OptReplay.join certDb 42594 42595 42597 r42594 (OptReplay.join certDb 42595 42596 42597 r42595 r42596))))))))) (OptReplay.join certDb 42597 42777 42957 (OptReplay.join certDb 42597 42687 42777 (OptReplay.join certDb 42597 42642 42687 (OptReplay.join certDb 42597 42619 42642 (OptReplay.join certDb 42597 42608 42619 (OptReplay.join certDb 42597 42602 42608 (OptReplay.join certDb 42597 42599 42602 (OptReplay.join certDb 42597 42598 42599 r42597 r42598) (OptReplay.join certDb 42599 42600 42602 r42599 (OptReplay.join certDb 42600 42601 42602 r42600 r42601))) (OptReplay.join certDb 42602 42605 42608 (OptReplay.join certDb 42602 42603 42605 r42602 (OptReplay.join certDb 42603 42604 42605 r42603 r42604)) (OptReplay.join certDb 42605 42606 42608 r42605 (OptReplay.join certDb 42606 42607 42608 r42606 r42607)))) (OptReplay.join certDb 42608 42613 42619 (OptReplay.join certDb 42608 42610 42613 (OptReplay.join certDb 42608 42609 42610 r42608 r42609) (OptReplay.join certDb 42610 42611 42613 r42610 (OptReplay.join certDb 42611 42612 42613 r42611 r42612))) (OptReplay.join certDb 42613 42616 42619 (OptReplay.join certDb 42613 42614 42616 r42613 (OptReplay.join certDb 42614 42615 42616 r42614 r42615)) (OptReplay.join certDb 42616 42617 42619 r42616 (OptReplay.join certDb 42617 42618 42619 r42617 r42618))))) (OptReplay.join certDb 42619 42630 42642 (OptReplay.join certDb 42619 42624 42630 (OptReplay.join certDb 42619 42621 42624 (OptReplay.join certDb 42619 42620 42621 r42619 r42620) (OptReplay.join certDb 42621 42622 42624 r42621 (OptReplay.join certDb 42622 42623 42624 r42622 r42623))) (OptReplay.join certDb 42624 42627 42630 (OptReplay.join certDb 42624 42625 42627 r42624 (OptReplay.join certDb 42625 42626 42627 r42625 r42626)) (OptReplay.join certDb 42627 42628 42630 r42627 (OptReplay.join certDb 42628 42629 42630 r42628 r42629)))) (OptReplay.join certDb 42630 42636 42642 (OptReplay.join certDb 42630 42633 42636 (OptReplay.join certDb 42630 42631 42633 r42630 (OptReplay.join certDb 42631 42632 42633 r42631 r42632)) (OptReplay.join certDb 42633 42634 42636 r42633 (OptReplay.join certDb 42634 42635 42636 r42634 r42635))) (OptReplay.join certDb 42636 42639 42642 (OptReplay.join certDb 42636 42637 42639 r42636 (OptReplay.join certDb 42637 42638 42639 r42637 r42638)) (OptReplay.join certDb 42639 42640 42642 r42639 (OptReplay.join certDb 42640 42641 42642 r42640 r42641)))))) (OptReplay.join certDb 42642 42664 42687 (OptReplay.join certDb 42642 42653 42664 (OptReplay.join certDb 42642 42647 42653 (OptReplay.join certDb 42642 42644 42647 (OptReplay.join certDb 42642 42643 42644 r42642 r42643) (OptReplay.join certDb 42644 42645 42647 r42644 (OptReplay.join certDb 42645 42646 42647 r42645 r42646))) (OptReplay.join certDb 42647 42650 42653 (OptReplay.join certDb 42647 42648 42650 r42647 (OptReplay.join certDb 42648 42649 42650 r42648 r42649)) (OptReplay.join certDb 42650 42651 42653 r42650 (OptReplay.join certDb 42651 42652 42653 r42651 r42652)))) (OptReplay.join certDb 42653 42658 42664 (OptReplay.join certDb 42653 42655 42658 (OptReplay.join certDb 42653 42654 42655 r42653 r42654) (OptReplay.join certDb 42655 42656 42658 r42655 (OptReplay.join certDb 42656 42657 42658 r42656 r42657))) (OptReplay.join certDb 42658 42661 42664 (OptReplay.join certDb 42658 42659 42661 r42658 (OptReplay.join certDb 42659 42660 42661 r42659 r42660)) (OptReplay.join certDb 42661 42662 42664 r42661 (OptReplay.join certDb 42662 42663 42664 r42662 r42663))))) (OptReplay.join certDb 42664 42675 42687 (OptReplay.join certDb 42664 42669 42675 (OptReplay.join certDb 42664 42666 42669 (OptReplay.join certDb 42664 42665 42666 r42664 r42665) (OptReplay.join certDb 42666 42667 42669 r42666 (OptReplay.join certDb 42667 42668 42669 r42667 r42668))) (OptReplay.join certDb 42669 42672 42675 (OptReplay.join certDb 42669 42670 42672 r42669 (OptReplay.join certDb 42670 42671 42672 r42670 r42671)) (OptReplay.join certDb 42672 42673 42675 r42672 (OptReplay.join certDb 42673 42674 42675 r42673 r42674)))) (OptReplay.join certDb 42675 42681 42687 (OptReplay.join certDb 42675 42678 42681 (OptReplay.join certDb 42675 42676 42678 r42675 (OptReplay.join certDb 42676 42677 42678 r42676 r42677)) (OptReplay.join certDb 42678 42679 42681 r42678 (OptReplay.join certDb 42679 42680 42681 r42679 r42680))) (OptReplay.join certDb 42681 42684 42687 (OptReplay.join certDb 42681 42682 42684 r42681 (OptReplay.join certDb 42682 42683 42684 r42682 r42683)) (OptReplay.join certDb 42684 42685 42687 r42684 (OptReplay.join certDb 42685 42686 42687 r42685 r42686))))))) (OptReplay.join certDb 42687 42732 42777 (OptReplay.join certDb 42687 42709 42732 (OptReplay.join certDb 42687 42698 42709 (OptReplay.join certDb 42687 42692 42698 (OptReplay.join certDb 42687 42689 42692 (OptReplay.join certDb 42687 42688 42689 r42687 r42688) (OptReplay.join certDb 42689 42690 42692 r42689 (OptReplay.join certDb 42690 42691 42692 r42690 r42691))) (OptReplay.join certDb 42692 42695 42698 (OptReplay.join certDb 42692 42693 42695 r42692 (OptReplay.join certDb 42693 42694 42695 r42693 r42694)) (OptReplay.join certDb 42695 42696 42698 r42695 (OptReplay.join certDb 42696 42697 42698 r42696 r42697)))) (OptReplay.join certDb 42698 42703 42709 (OptReplay.join certDb 42698 42700 42703 (OptReplay.join certDb 42698 42699 42700 r42698 r42699) (OptReplay.join certDb 42700 42701 42703 r42700 (OptReplay.join certDb 42701 42702 42703 r42701 r42702))) (OptReplay.join certDb 42703 42706 42709 (OptReplay.join certDb 42703 42704 42706 r42703 (OptReplay.join certDb 42704 42705 42706 r42704 r42705)) (OptReplay.join certDb 42706 42707 42709 r42706 (OptReplay.join certDb 42707 42708 42709 r42707 r42708))))) (OptReplay.join certDb 42709 42720 42732 (OptReplay.join certDb 42709 42714 42720 (OptReplay.join certDb 42709 42711 42714 (OptReplay.join certDb 42709 42710 42711 r42709 r42710) (OptReplay.join certDb 42711 42712 42714 r42711 (OptReplay.join certDb 42712 42713 42714 r42712 r42713))) (OptReplay.join certDb 42714 42717 42720 (OptReplay.join certDb 42714 42715 42717 r42714 (OptReplay.join certDb 42715 42716 42717 r42715 r42716)) (OptReplay.join certDb 42717 42718 42720 r42717 (OptReplay.join certDb 42718 42719 42720 r42718 r42719)))) (OptReplay.join certDb 42720 42726 42732 (OptReplay.join certDb 42720 42723 42726 (OptReplay.join certDb 42720 42721 42723 r42720 (OptReplay.join certDb 42721 42722 42723 r42721 r42722)) (OptReplay.join certDb 42723 42724 42726 r42723 (OptReplay.join certDb 42724 42725 42726 r42724 r42725))) (OptReplay.join certDb 42726 42729 42732 (OptReplay.join certDb 42726 42727 42729 r42726 (OptReplay.join certDb 42727 42728 42729 r42727 r42728)) (OptReplay.join certDb 42729 42730 42732 r42729 (OptReplay.join certDb 42730 42731 42732 r42730 r42731)))))) (OptReplay.join certDb 42732 42754 42777 (OptReplay.join certDb 42732 42743 42754 (OptReplay.join certDb 42732 42737 42743 (OptReplay.join certDb 42732 42734 42737 (OptReplay.join certDb 42732 42733 42734 r42732 r42733) (OptReplay.join certDb 42734 42735 42737 r42734 (OptReplay.join certDb 42735 42736 42737 r42735 r42736))) (OptReplay.join certDb 42737 42740 42743 (OptReplay.join certDb 42737 42738 42740 r42737 (OptReplay.join certDb 42738 42739 42740 r42738 r42739)) (OptReplay.join certDb 42740 42741 42743 r42740 (OptReplay.join certDb 42741 42742 42743 r42741 r42742)))) (OptReplay.join certDb 42743 42748 42754 (OptReplay.join certDb 42743 42745 42748 (OptReplay.join certDb 42743 42744 42745 r42743 r42744) (OptReplay.join certDb 42745 42746 42748 r42745 (OptReplay.join certDb 42746 42747 42748 r42746 r42747))) (OptReplay.join certDb 42748 42751 42754 (OptReplay.join certDb 42748 42749 42751 r42748 (OptReplay.join certDb 42749 42750 42751 r42749 r42750)) (OptReplay.join certDb 42751 42752 42754 r42751 (OptReplay.join certDb 42752 42753 42754 r42752 r42753))))) (OptReplay.join certDb 42754 42765 42777 (OptReplay.join certDb 42754 42759 42765 (OptReplay.join certDb 42754 42756 42759 (OptReplay.join certDb 42754 42755 42756 r42754 r42755) (OptReplay.join certDb 42756 42757 42759 r42756 (OptReplay.join certDb 42757 42758 42759 r42757 r42758))) (OptReplay.join certDb 42759 42762 42765 (OptReplay.join certDb 42759 42760 42762 r42759 (OptReplay.join certDb 42760 42761 42762 r42760 r42761)) (OptReplay.join certDb 42762 42763 42765 r42762 (OptReplay.join certDb 42763 42764 42765 r42763 r42764)))) (OptReplay.join certDb 42765 42771 42777 (OptReplay.join certDb 42765 42768 42771 (OptReplay.join certDb 42765 42766 42768 r42765 (OptReplay.join certDb 42766 42767 42768 r42766 r42767)) (OptReplay.join certDb 42768 42769 42771 r42768 (OptReplay.join certDb 42769 42770 42771 r42769 r42770))) (OptReplay.join certDb 42771 42774 42777 (OptReplay.join certDb 42771 42772 42774 r42771 (OptReplay.join certDb 42772 42773 42774 r42772 r42773)) (OptReplay.join certDb 42774 42775 42777 r42774 (OptReplay.join certDb 42775 42776 42777 r42775 r42776)))))))) (OptReplay.join certDb 42777 42867 42957 (OptReplay.join certDb 42777 42822 42867 (OptReplay.join certDb 42777 42799 42822 (OptReplay.join certDb 42777 42788 42799 (OptReplay.join certDb 42777 42782 42788 (OptReplay.join certDb 42777 42779 42782 (OptReplay.join certDb 42777 42778 42779 r42777 r42778) (OptReplay.join certDb 42779 42780 42782 r42779 (OptReplay.join certDb 42780 42781 42782 r42780 r42781))) (OptReplay.join certDb 42782 42785 42788 (OptReplay.join certDb 42782 42783 42785 r42782 (OptReplay.join certDb 42783 42784 42785 r42783 r42784)) (OptReplay.join certDb 42785 42786 42788 r42785 (OptReplay.join certDb 42786 42787 42788 r42786 r42787)))) (OptReplay.join certDb 42788 42793 42799 (OptReplay.join certDb 42788 42790 42793 (OptReplay.join certDb 42788 42789 42790 r42788 r42789) (OptReplay.join certDb 42790 42791 42793 r42790 (OptReplay.join certDb 42791 42792 42793 r42791 r42792))) (OptReplay.join certDb 42793 42796 42799 (OptReplay.join certDb 42793 42794 42796 r42793 (OptReplay.join certDb 42794 42795 42796 r42794 r42795)) (OptReplay.join certDb 42796 42797 42799 r42796 (OptReplay.join certDb 42797 42798 42799 r42797 r42798))))) (OptReplay.join certDb 42799 42810 42822 (OptReplay.join certDb 42799 42804 42810 (OptReplay.join certDb 42799 42801 42804 (OptReplay.join certDb 42799 42800 42801 r42799 r42800) (OptReplay.join certDb 42801 42802 42804 r42801 (OptReplay.join certDb 42802 42803 42804 r42802 r42803))) (OptReplay.join certDb 42804 42807 42810 (OptReplay.join certDb 42804 42805 42807 r42804 (OptReplay.join certDb 42805 42806 42807 r42805 r42806)) (OptReplay.join certDb 42807 42808 42810 r42807 (OptReplay.join certDb 42808 42809 42810 r42808 r42809)))) (OptReplay.join certDb 42810 42816 42822 (OptReplay.join certDb 42810 42813 42816 (OptReplay.join certDb 42810 42811 42813 r42810 (OptReplay.join certDb 42811 42812 42813 r42811 r42812)) (OptReplay.join certDb 42813 42814 42816 r42813 (OptReplay.join certDb 42814 42815 42816 r42814 r42815))) (OptReplay.join certDb 42816 42819 42822 (OptReplay.join certDb 42816 42817 42819 r42816 (OptReplay.join certDb 42817 42818 42819 r42817 r42818)) (OptReplay.join certDb 42819 42820 42822 r42819 (OptReplay.join certDb 42820 42821 42822 r42820 r42821)))))) (OptReplay.join certDb 42822 42844 42867 (OptReplay.join certDb 42822 42833 42844 (OptReplay.join certDb 42822 42827 42833 (OptReplay.join certDb 42822 42824 42827 (OptReplay.join certDb 42822 42823 42824 r42822 r42823) (OptReplay.join certDb 42824 42825 42827 r42824 (OptReplay.join certDb 42825 42826 42827 r42825 r42826))) (OptReplay.join certDb 42827 42830 42833 (OptReplay.join certDb 42827 42828 42830 r42827 (OptReplay.join certDb 42828 42829 42830 r42828 r42829)) (OptReplay.join certDb 42830 42831 42833 r42830 (OptReplay.join certDb 42831 42832 42833 r42831 r42832)))) (OptReplay.join certDb 42833 42838 42844 (OptReplay.join certDb 42833 42835 42838 (OptReplay.join certDb 42833 42834 42835 r42833 r42834) (OptReplay.join certDb 42835 42836 42838 r42835 (OptReplay.join certDb 42836 42837 42838 r42836 r42837))) (OptReplay.join certDb 42838 42841 42844 (OptReplay.join certDb 42838 42839 42841 r42838 (OptReplay.join certDb 42839 42840 42841 r42839 r42840)) (OptReplay.join certDb 42841 42842 42844 r42841 (OptReplay.join certDb 42842 42843 42844 r42842 r42843))))) (OptReplay.join certDb 42844 42855 42867 (OptReplay.join certDb 42844 42849 42855 (OptReplay.join certDb 42844 42846 42849 (OptReplay.join certDb 42844 42845 42846 r42844 r42845) (OptReplay.join certDb 42846 42847 42849 r42846 (OptReplay.join certDb 42847 42848 42849 r42847 r42848))) (OptReplay.join certDb 42849 42852 42855 (OptReplay.join certDb 42849 42850 42852 r42849 (OptReplay.join certDb 42850 42851 42852 r42850 r42851)) (OptReplay.join certDb 42852 42853 42855 r42852 (OptReplay.join certDb 42853 42854 42855 r42853 r42854)))) (OptReplay.join certDb 42855 42861 42867 (OptReplay.join certDb 42855 42858 42861 (OptReplay.join certDb 42855 42856 42858 r42855 (OptReplay.join certDb 42856 42857 42858 r42856 r42857)) (OptReplay.join certDb 42858 42859 42861 r42858 (OptReplay.join certDb 42859 42860 42861 r42859 r42860))) (OptReplay.join certDb 42861 42864 42867 (OptReplay.join certDb 42861 42862 42864 r42861 (OptReplay.join certDb 42862 42863 42864 r42862 r42863)) (OptReplay.join certDb 42864 42865 42867 r42864 (OptReplay.join certDb 42865 42866 42867 r42865 r42866))))))) (OptReplay.join certDb 42867 42912 42957 (OptReplay.join certDb 42867 42889 42912 (OptReplay.join certDb 42867 42878 42889 (OptReplay.join certDb 42867 42872 42878 (OptReplay.join certDb 42867 42869 42872 (OptReplay.join certDb 42867 42868 42869 r42867 r42868) (OptReplay.join certDb 42869 42870 42872 r42869 (OptReplay.join certDb 42870 42871 42872 r42870 r42871))) (OptReplay.join certDb 42872 42875 42878 (OptReplay.join certDb 42872 42873 42875 r42872 (OptReplay.join certDb 42873 42874 42875 r42873 r42874)) (OptReplay.join certDb 42875 42876 42878 r42875 (OptReplay.join certDb 42876 42877 42878 r42876 r42877)))) (OptReplay.join certDb 42878 42883 42889 (OptReplay.join certDb 42878 42880 42883 (OptReplay.join certDb 42878 42879 42880 r42878 r42879) (OptReplay.join certDb 42880 42881 42883 r42880 (OptReplay.join certDb 42881 42882 42883 r42881 r42882))) (OptReplay.join certDb 42883 42886 42889 (OptReplay.join certDb 42883 42884 42886 r42883 (OptReplay.join certDb 42884 42885 42886 r42884 r42885)) (OptReplay.join certDb 42886 42887 42889 r42886 (OptReplay.join certDb 42887 42888 42889 r42887 r42888))))) (OptReplay.join certDb 42889 42900 42912 (OptReplay.join certDb 42889 42894 42900 (OptReplay.join certDb 42889 42891 42894 (OptReplay.join certDb 42889 42890 42891 r42889 r42890) (OptReplay.join certDb 42891 42892 42894 r42891 (OptReplay.join certDb 42892 42893 42894 r42892 r42893))) (OptReplay.join certDb 42894 42897 42900 (OptReplay.join certDb 42894 42895 42897 r42894 (OptReplay.join certDb 42895 42896 42897 r42895 r42896)) (OptReplay.join certDb 42897 42898 42900 r42897 (OptReplay.join certDb 42898 42899 42900 r42898 r42899)))) (OptReplay.join certDb 42900 42906 42912 (OptReplay.join certDb 42900 42903 42906 (OptReplay.join certDb 42900 42901 42903 r42900 (OptReplay.join certDb 42901 42902 42903 r42901 r42902)) (OptReplay.join certDb 42903 42904 42906 r42903 (OptReplay.join certDb 42904 42905 42906 r42904 r42905))) (OptReplay.join certDb 42906 42909 42912 (OptReplay.join certDb 42906 42907 42909 r42906 (OptReplay.join certDb 42907 42908 42909 r42907 r42908)) (OptReplay.join certDb 42909 42910 42912 r42909 (OptReplay.join certDb 42910 42911 42912 r42910 r42911)))))) (OptReplay.join certDb 42912 42934 42957 (OptReplay.join certDb 42912 42923 42934 (OptReplay.join certDb 42912 42917 42923 (OptReplay.join certDb 42912 42914 42917 (OptReplay.join certDb 42912 42913 42914 r42912 r42913) (OptReplay.join certDb 42914 42915 42917 r42914 (OptReplay.join certDb 42915 42916 42917 r42915 r42916))) (OptReplay.join certDb 42917 42920 42923 (OptReplay.join certDb 42917 42918 42920 r42917 (OptReplay.join certDb 42918 42919 42920 r42918 r42919)) (OptReplay.join certDb 42920 42921 42923 r42920 (OptReplay.join certDb 42921 42922 42923 r42921 r42922)))) (OptReplay.join certDb 42923 42928 42934 (OptReplay.join certDb 42923 42925 42928 (OptReplay.join certDb 42923 42924 42925 r42923 r42924) (OptReplay.join certDb 42925 42926 42928 r42925 (OptReplay.join certDb 42926 42927 42928 r42926 r42927))) (OptReplay.join certDb 42928 42931 42934 (OptReplay.join certDb 42928 42929 42931 r42928 (OptReplay.join certDb 42929 42930 42931 r42929 r42930)) (OptReplay.join certDb 42931 42932 42934 r42931 (OptReplay.join certDb 42932 42933 42934 r42932 r42933))))) (OptReplay.join certDb 42934 42945 42957 (OptReplay.join certDb 42934 42939 42945 (OptReplay.join certDb 42934 42936 42939 (OptReplay.join certDb 42934 42935 42936 r42934 r42935) (OptReplay.join certDb 42936 42937 42939 r42936 (OptReplay.join certDb 42937 42938 42939 r42937 r42938))) (OptReplay.join certDb 42939 42942 42945 (OptReplay.join certDb 42939 42940 42942 r42939 (OptReplay.join certDb 42940 42941 42942 r42940 r42941)) (OptReplay.join certDb 42942 42943 42945 r42942 (OptReplay.join certDb 42943 42944 42945 r42943 r42944)))) (OptReplay.join certDb 42945 42951 42957 (OptReplay.join certDb 42945 42948 42951 (OptReplay.join certDb 42945 42946 42948 r42945 (OptReplay.join certDb 42946 42947 42948 r42946 r42947)) (OptReplay.join certDb 42948 42949 42951 r42948 (OptReplay.join certDb 42949 42950 42951 r42949 r42950))) (OptReplay.join certDb 42951 42954 42957 (OptReplay.join certDb 42951 42952 42954 r42951 (OptReplay.join certDb 42952 42953 42954 r42952 r42953)) (OptReplay.join certDb 42954 42955 42957 r42954 (OptReplay.join certDb 42955 42956 42957 r42955 r42956))))))))))))

example : OptReplay.Span certDb 40077 42957 := @solution

#print axioms solution
