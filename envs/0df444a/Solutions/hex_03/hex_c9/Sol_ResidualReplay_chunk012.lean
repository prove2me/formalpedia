-- Prove2me | solution 1 for ResidualReplay.chunk012
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T17:30:31.814274+00:00
-- url     : https://prove2.me/submissions/b530dc11-af71-40ae-81a8-81ed445786f3

import Definitions.hex_ba.hex_d8.Def_weight55_residual_replay_engine

set_option maxHeartbeats 0
set_option maxRecDepth 1048576
set_option Elab.async false
set_option exponentiation.threshold 2048

private theorem r57997 : OptReplay.Span certDb 57997 57998 :=
  OptReplay.advanceRup certDb 57997 [(52232,236), (34610,512)] (by decide +kernel)
private theorem r57998 : OptReplay.Span certDb 57998 57999 :=
  OptReplay.advanceRup certDb 57998 [(52018,148), (48832,512)] (by decide +kernel)
private theorem r57999 : OptReplay.Span certDb 57999 58000 :=
  OptReplay.advanceRup certDb 57999 [(51590,79), (1249,512)] (by decide +kernel)
private theorem r58000 : OptReplay.Span certDb 58000 58001 :=
  OptReplay.advanceRup certDb 58000 [(50699,206), (859,512)] (by decide +kernel)
private theorem r58001 : OptReplay.Span certDb 58001 58002 :=
  OptReplay.advanceRup certDb 58001 [(52840,126), (42005,512)] (by decide +kernel)
private theorem r58002 : OptReplay.Span certDb 58002 58003 :=
  OptReplay.advanceRup certDb 58002 [(52466,95), (37191,512)] (by decide +kernel)
private theorem r58003 : OptReplay.Span certDb 58003 58004 :=
  OptReplay.advanceRup certDb 58003 [(51374,206), (40725,512)] (by decide +kernel)
private theorem r58004 : OptReplay.Span certDb 58004 58005 :=
  OptReplay.advanceRup certDb 58004 [(51537,164), (5859,512)] (by decide +kernel)
private theorem r58005 : OptReplay.Span certDb 58005 58006 :=
  OptReplay.advanceRup certDb 58005 [(52570,126), (47681,512)] (by decide +kernel)
private theorem r58006 : OptReplay.Span certDb 58006 58007 :=
  OptReplay.advanceRup certDb 58006 [(51576,174), (49928,512)] (by decide +kernel)
private theorem r58007 : OptReplay.Span certDb 58007 58008 :=
  OptReplay.advanceRup certDb 58007 [(49997,111), (26036,512)] (by decide +kernel)
private theorem r58008 : OptReplay.Span certDb 58008 58009 :=
  OptReplay.advanceRup certDb 58008 [(52319,222), (50375,512)] (by decide +kernel)
private theorem r58009 : OptReplay.Span certDb 58009 58010 :=
  OptReplay.advanceRup certDb 58009 [(50765,110), (56024,512)] (by decide +kernel)
private theorem r58010 : OptReplay.Span certDb 58010 58011 :=
  OptReplay.advanceRup certDb 58010 [(50010,244), (5638,512)] (by decide +kernel)
private theorem r58011 : OptReplay.Span certDb 58011 58012 :=
  OptReplay.advanceRup certDb 58011 [(51719,190), (860,512)] (by decide +kernel)
private theorem r58012 : OptReplay.Span certDb 58012 58013 :=
  OptReplay.advanceRup certDb 58012 [(53468,238), (5820,512)] (by decide +kernel)
private theorem r58013 : OptReplay.Span certDb 58013 58014 :=
  OptReplay.advanceRup certDb 58013 [(50034,90), (1163,512)] (by decide +kernel)
private theorem r58014 : OptReplay.Span certDb 58014 58015 :=
  OptReplay.advanceRup certDb 58014 [(50104,237), (51553,512)] (by decide +kernel)
private theorem r58015 : OptReplay.Span certDb 58015 58016 :=
  OptReplay.advanceRup certDb 58015 [(50216,236), (43666,512)] (by decide +kernel)
private theorem r58016 : OptReplay.Span certDb 58016 58017 :=
  OptReplay.advanceRup certDb 58016 [(52075,150), (822,512)] (by decide +kernel)
private theorem r58017 : OptReplay.Span certDb 58017 58018 :=
  OptReplay.advanceRup certDb 58017 [(50307,86), (38393,512)] (by decide +kernel)
private theorem r58018 : OptReplay.Span certDb 58018 58019 :=
  OptReplay.advanceRup certDb 58018 [(53466,214), (44934,512)] (by decide +kernel)
private theorem r58019 : OptReplay.Span certDb 58019 58020 :=
  OptReplay.advanceRup certDb 58019 [(50730,95), (55789,512)] (by decide +kernel)
private theorem r58020 : OptReplay.Span certDb 58020 58021 :=
  OptReplay.advanceRup certDb 58020 [(52396,150), (49959,512)] (by decide +kernel)
private theorem r58021 : OptReplay.Span certDb 58021 58022 :=
  OptReplay.advanceRup certDb 58021 [(51358,198), (56056,512)] (by decide +kernel)
private theorem r58022 : OptReplay.Span certDb 58022 58023 :=
  OptReplay.advanceRup certDb 58022 [(53695,176), (36391,512)] (by decide +kernel)
private theorem r58023 : OptReplay.Span certDb 58023 58024 :=
  OptReplay.advanceRup certDb 58023 [(53836,22), (40357,512)] (by decide +kernel)
private theorem r58024 : OptReplay.Span certDb 58024 58025 :=
  OptReplay.advanceRup certDb 58024 [(53839,59), (36966,512)] (by decide +kernel)
private theorem r58025 : OptReplay.Span certDb 58025 58026 :=
  OptReplay.advanceRup certDb 58025 [(53840,156), (6165,512)] (by decide +kernel)
private theorem r58026 : OptReplay.Span certDb 58026 58027 :=
  OptReplay.advanceRup certDb 58026 [(53871,256), (29419,512)] (by decide +kernel)
private theorem r58027 : OptReplay.Span certDb 58027 58028 :=
  OptReplay.advanceRup certDb 58027 [(53937,190), (56018,512)] (by decide +kernel)
private theorem r58028 : OptReplay.Span certDb 58028 58029 :=
  OptReplay.advanceRup certDb 58028 [(54496,122), (1072,512)] (by decide +kernel)
private theorem r58029 : OptReplay.Span certDb 58029 58030 :=
  OptReplay.advanceRup certDb 58029 [(54722,230), (55939,512)] (by decide +kernel)
private theorem r58030 : OptReplay.Span certDb 58030 58031 :=
  OptReplay.advanceRup certDb 58030 [(54835,22), (56023,512)] (by decide +kernel)
private theorem r58031 : OptReplay.Span certDb 58031 58032 :=
  OptReplay.advanceRup certDb 58031 [(55044,244), (780,512)] (by decide +kernel)
private theorem r58032 : OptReplay.Span certDb 58032 58033 :=
  OptReplay.advanceRup certDb 58032 [(55180,22), (56022,512)] (by decide +kernel)
private theorem r58033 : OptReplay.Span certDb 58033 58034 :=
  OptReplay.advanceRup certDb 58033 [(55277,172), (5877,512)] (by decide +kernel)
private theorem r58034 : OptReplay.Span certDb 58034 58035 :=
  OptReplay.advanceRup certDb 58034 [(55397,196), (56804,512)] (by decide +kernel)
private theorem r58035 : OptReplay.Span certDb 58035 58036 :=
  OptReplay.advanceRup certDb 58035 [(55419,190), (56113,512)] (by decide +kernel)
private theorem r58036 : OptReplay.Span certDb 58036 58037 :=
  OptReplay.advanceRup certDb 58036 [(55728,214), (951,512)] (by decide +kernel)
private theorem r58037 : OptReplay.Span certDb 58037 58038 :=
  OptReplay.advanceRup certDb 58037 [(55889,114), (1095,512)] (by decide +kernel)
private theorem r58038 : OptReplay.Span certDb 58038 58039 :=
  OptReplay.advanceRup certDb 58038 [(55916,220), (17266,512)] (by decide +kernel)
private theorem r58039 : OptReplay.Span certDb 58039 58040 :=
  OptReplay.advanceRup certDb 58039 [(18076,492), (56011,512)] (by decide +kernel)
private theorem r58040 : OptReplay.Span certDb 58040 58041 :=
  OptReplay.advanceRup certDb 58040 [(17848,466), (45655,512)] (by decide +kernel)
private theorem r58041 : OptReplay.Span certDb 58041 58042 :=
  OptReplay.advanceRup certDb 58041 [(37547,450), (27317,512)] (by decide +kernel)
private theorem r58042 : OptReplay.Span certDb 58042 58043 :=
  OptReplay.advanceRup certDb 58042 [(37548,450), (45649,512)] (by decide +kernel)
private theorem r58043 : OptReplay.Span certDb 58043 58044 :=
  OptReplay.advanceRup certDb 58043 [(37549,466), (45655,512)] (by decide +kernel)
private theorem r58044 : OptReplay.Span certDb 58044 58045 :=
  OptReplay.advanceRup certDb 58044 [(18087,466), (45655,512)] (by decide +kernel)
private theorem r58045 : OptReplay.Span certDb 58045 58046 :=
  OptReplay.advanceRup certDb 58045 [(37554,450), (45649,512)] (by decide +kernel)
private theorem r58046 : OptReplay.Span certDb 58046 58047 :=
  OptReplay.advanceRup certDb 58046 [(37555,450), (45649,512)] (by decide +kernel)
private theorem r58047 : OptReplay.Span certDb 58047 58048 :=
  OptReplay.advanceRup certDb 58047 [(37561,394), (54513,512)] (by decide +kernel)
private theorem r58048 : OptReplay.Span certDb 58048 58049 :=
  OptReplay.advanceRup certDb 58048 [(17845,460), (31992,512)] (by decide +kernel)
private theorem r58049 : OptReplay.Span certDb 58049 58050 :=
  OptReplay.advanceRup certDb 58049 [(37564,506), (22399,512)] (by decide +kernel)
private theorem r58050 : OptReplay.Span certDb 58050 58051 :=
  OptReplay.advanceRup certDb 58050 [(20175,304), (39847,512)] (by decide +kernel)
private theorem r58051 : OptReplay.Span certDb 58051 58052 :=
  OptReplay.advanceRup certDb 58051 [(17278,206), (56127,512)] (by decide +kernel)
private theorem r58052 : OptReplay.Span certDb 58052 58053 :=
  OptReplay.advanceRup certDb 58052 [(19898,508), (34305,512)] (by decide +kernel)
private theorem r58053 : OptReplay.Span certDb 58053 58054 :=
  OptReplay.advanceRup certDb 58053 [(18224,42), (57896,512)] (by decide +kernel)
private theorem r58054 : OptReplay.Span certDb 58054 58055 :=
  OptReplay.advanceRup certDb 58054 [(37570,26), (37271,512)] (by decide +kernel)
private theorem r58055 : OptReplay.Span certDb 58055 58056 :=
  OptReplay.advanceRup certDb 58055 [(37571,468), (52048,512)] (by decide +kernel)
private theorem r58056 : OptReplay.Span certDb 58056 58057 :=
  OptReplay.advanceRup certDb 58056 [(6195,181), (52094,253), (36880,205), (991,189), (32860,220), (55109,141), (993,133), (872,237), (47012,213), (1264,246), (37092,215), (55183,512)] (by decide +kernel)
private theorem r58057 : OptReplay.Span certDb 58057 58058 :=
  OptReplay.advanceRup certDb 58057 [(36880,205), (36947,23), (991,189), (32860,220), (55109,141), (872,237), (47012,213), (37002,119), (38550,63), (1264,246), (1246,190), (51591,215), (55183,512)] (by decide +kernel)
private theorem r58058 : OptReplay.Span certDb 58058 58059 :=
  OptReplay.advanceRup certDb 58058 [(36880,205), (36947,23), (991,189), (32860,220), (45994,228), (5966,157), (872,237), (38423,14), (56606,95), (57231,119), (56031,31), (51573,246), (58056,207), (46436,62), (55182,512)] (by decide +kernel)
private theorem r58059 : OptReplay.Span certDb 58059 58060 :=
  OptReplay.advanceRup certDb 58059 [(47012,213), (1252,214), (50012,151), (51584,172), (45994,228), (43566,220), (43694,141), (53195,133), (872,237), (991,189), (6195,181), (5966,157), (54922,253), (55310,118), (55641,223), (50242,191), (55635,512)] (by decide +kernel)
private theorem r58060 : OptReplay.Span certDb 58060 58061 :=
  OptReplay.advanceRup certDb 58060 [(943,161), (947,137), (6092,177), (7361,232), (7382,224), (878,512)] (by decide +kernel)
private theorem r58061 : OptReplay.Span certDb 58061 58062 :=
  OptReplay.advanceRup certDb 58061 [(2262,445), (23506,512)] (by decide +kernel)
private theorem r58062 : OptReplay.Span certDb 58062 58063 :=
  OptReplay.advanceRup certDb 58062 [(50480,15), (40102,79), (7278,270), (7324,334), (22428,512)] (by decide +kernel)
private theorem r58063 : OptReplay.Span certDb 58063 58064 :=
  OptReplay.advanceRup certDb 58063 [(990,189), (900,229), (53163,133), (1264,118), (47012,149), (927,221), (957,205), (53711,181), (55017,236), (1234,22), (58033,190), (57405,214), (1089,55), (50480,15), (54796,46), (1079,111), (40102,79), (41797,63), (57726,94), (41792,159), (57387,71), (7321,102), (41289,30), (6500,512)] (by decide +kernel)
private theorem r58064 : OptReplay.Span certDb 58064 58065 :=
  OptReplay.advanceRup certDb 58064 [(990,189), (46210,140), (55803,253), (53613,512)] (by decide +kernel)
private theorem r58065 : OptReplay.Span certDb 58065 58066 :=
  OptReplay.advanceRup certDb 58065 [(14004,452), (7346,388), (47491,512)] (by decide +kernel)
private theorem r58066 : OptReplay.Span certDb 58066 58067 :=
  OptReplay.advanceRup certDb 58066 [(6531,95), (56058,512)] (by decide +kernel)
private theorem r58067 : OptReplay.Span certDb 58067 58068 :=
  OptReplay.advanceRup certDb 58067 [(41299,262), (44661,305), (3322,311), (41271,512)] (by decide +kernel)
private theorem r58068 : OptReplay.Span certDb 58068 58069 :=
  OptReplay.advanceRup certDb 58068 [(3322,383), (27624,375), (22527,512)] (by decide +kernel)
private theorem r58069 : OptReplay.Span certDb 58069 58070 :=
  OptReplay.advanceRup certDb 58069 [(56056,231), (916,223), (948,207), (1249,204), (926,213), (57764,86), (41806,22), (57918,512)] (by decide +kernel)
private theorem r58070 : OptReplay.Span certDb 58070 58071 :=
  OptReplay.advanceRup certDb 58070 [(948,207), (58069,78), (37002,87), (40102,23), (54797,512)] (by decide +kernel)
private theorem r58071 : OptReplay.Span certDb 58071 58072 :=
  OptReplay.advanceRup certDb 58071 [(47181,238), (39517,62), (55366,229), (57772,189), (58011,148), (49932,164), (56764,512)] (by decide +kernel)
private theorem r58072 : OptReplay.Span certDb 58072 58073 :=
  OptReplay.advanceRup certDb 58072 [(47181,238), (41280,158), (948,207), (916,223), (56056,231), (54758,166), (57763,220), (58070,119), (1264,244), (834,141), (58071,79), (1249,204), (39513,23), (5673,181), (929,157), (1234,148), (39297,237), (56764,165), (5680,189), (5696,173), (51467,133), (7353,512)] (by decide +kernel)
private theorem r58073 : OptReplay.Span certDb 58073 58074 :=
  OptReplay.advanceRup certDb 58073 [(56764,165), (5680,189), (5696,173), (49868,229), (49932,512)] (by decide +kernel)
private theorem r58074 : OptReplay.Span certDb 58074 58075 :=
  OptReplay.advanceRup certDb 58074 [(41280,158), (1249,204), (5673,181), (929,157), (928,197), (39297,237), (58073,149), (33109,229), (51731,63), (56856,173), (51764,231), (1243,46), (1258,102), (48537,512)] (by decide +kernel)
private theorem r58075 : OptReplay.Span certDb 58075 58076 :=
  OptReplay.advanceRup certDb 58075 [(56816,289), (55970,377), (7381,160), (7443,248), (41917,512)] (by decide +kernel)
private theorem r58076 : OptReplay.Span certDb 58076 58077 :=
  OptReplay.advanceRup certDb 58076 [(716,313), (50106,169), (58075,361), (7435,232), (14055,248), (56772,512)] (by decide +kernel)
private theorem r58077 : OptReplay.Span certDb 58077 58078 :=
  OptReplay.advanceRup certDb 58077 [(41271,304), (41280,158), (35738,167), (44934,215), (918,223), (978,143), (54563,255), (7370,272), (45235,265), (25732,337), (7360,136), (7420,208), (58076,185), (7371,152), (947,217), (7427,344), (7383,160), (30923,377), (47422,249), (7443,512)] (by decide +kernel)
private theorem r58078 : OptReplay.Span certDb 58078 58079 :=
  OptReplay.advanceRup certDb 58078 [(1040,137), (1041,129), (7360,264), (55982,345), (41974,377), (56074,361), (7427,216), (7443,248), (7435,232), (47776,512)] (by decide +kernel)
private theorem r58079 : OptReplay.Span certDb 58079 58080 :=
  OptReplay.advanceRup certDb 58079 [(55982,345), (41974,377), (56074,361), (25752,257), (7427,216), (47439,129), (7435,232), (47776,512)] (by decide +kernel)
private theorem r58080 : OptReplay.Span certDb 58080 58081 :=
  OptReplay.advanceRup certDb 58080 [(41271,304), (41280,158), (918,223), (890,231), (978,143), (54563,255), (58079,265), (7360,136), (887,233), (52176,217), (41673,225), (43907,377), (44104,512)] (by decide +kernel)
private theorem r58081 : OptReplay.Span certDb 58081 58082 :=
  OptReplay.advanceRup certDb 58081 [(631,343), (681,295), (682,279), (24431,359), (41280,158), (44934,215), (918,223), (890,231), (978,143), (54563,255), (505,367), (36312,287), (38692,351), (34753,374), (56592,303), (40423,383), (40476,271), (32565,318), (56428,311), (41271,304), (58077,144), (58078,153), (58080,249), (7443,376), (23534,353), (55970,361), (44222,337), (50087,313), (53529,160), (7431,224), (7420,208), (6009,512)] (by decide +kernel)
private theorem r58082 : OptReplay.Span certDb 58082 58083 :=
  OptReplay.advanceRup certDb 58082 [(3684,353), (35131,361), (41979,337), (7431,358), (7435,366), (7420,342), (4182,512)] (by decide +kernel)
private theorem r58083 : OptReplay.Span certDb 58083 58084 :=
  OptReplay.advanceRup certDb 58083 [(56671,509), (40378,437), (7442,504), (7400,432), (39227,512)] (by decide +kernel)
private theorem r58084 : OptReplay.Span certDb 58084 58085 :=
  OptReplay.advanceRup certDb 58084 [(58083,485), (7430,480), (56147,425), (27481,473), (61,505), (7426,476), (7442,508), (40558,512)] (by decide +kernel)
private theorem r58085 : OptReplay.Span certDb 58085 58086 :=
  OptReplay.advanceRup certDb 58085 [(34694,489), (41588,473), (7434,492), (7426,476), (55954,512)] (by decide +kernel)
private theorem r58086 : OptReplay.Span certDb 58086 58087 :=
  OptReplay.advanceRup certDb 58086 [(56050,461), (366,413), (373,389), (40127,509), (7442,504), (7534,484), (2581,437), (7400,432), (31369,465), (40719,401), (34728,449), (7527,512)] (by decide +kernel)
private theorem r58087 : OptReplay.Span certDb 58087 58088 :=
  OptReplay.advanceRup certDb 58087 [(34305,493), (40558,397), (20,501), (7542,512)] (by decide +kernel)
private theorem r58088 : OptReplay.Span certDb 58088 58089 :=
  OptReplay.advanceRup certDb 58088 [(58087,477), (27583,413), (46090,389), (39861,493), (48943,420), (49995,512)] (by decide +kernel)
private theorem r58089 : OptReplay.Span certDb 58089 58090 :=
  OptReplay.advanceRup certDb 58089 [(169,489), (34736,425), (39218,464), (22418,449), (2823,473), (7566,480), (7551,416), (49379,512)] (by decide +kernel)
private theorem r58090 : OptReplay.Span certDb 58090 58091 :=
  OptReplay.advanceRup certDb 58090 [(27380,385), (910,225), (47703,464), (1741,505), (2812,473), (7442,248), (41930,217), (812,153), (56161,201), (7426,476), (7415,460), (43561,397), (17797,421), (218,453), (35907,413), (25138,388), (14006,484), (37495,444), (1891,501), (57001,512)] (by decide +kernel)
private theorem r58091 : OptReplay.Span certDb 58091 58092 :=
  OptReplay.advanceRup certDb 58091 [(751,283), (25125,291), (51184,299), (7476,410), (7478,418), (7488,426), (53806,512)] (by decide +kernel)
private theorem r58092 : OptReplay.Span certDb 58092 58093 :=
  OptReplay.advanceRup certDb 58092 [(858,175), (33742,231), (42061,223), (53928,103), (1258,512)] (by decide +kernel)
private theorem r58093 : OptReplay.Span certDb 58093 58094 :=
  OptReplay.advanceRup certDb 58093 [(46244,275), (7278,266), (7286,18), (46246,322), (29148,512)] (by decide +kernel)
private theorem r58094 : OptReplay.Span certDb 58094 58095 :=
  OptReplay.advanceRup certDb 58094 [(46244,275), (7286,18), (7345,122), (58093,10), (43463,67), (25150,59), (46480,91), (48719,99), (57484,43), (35071,107), (1105,115), (1227,27), (55958,34), (45754,461), (35769,444), (48762,389), (37858,477), (1263,498), (37540,492), (43352,51), (7532,396), (1254,474), (27529,413), (50221,437), (22983,512)] (by decide +kernel)
private theorem r58095 : OptReplay.Span certDb 58095 58096 :=
  OptReplay.advanceRup certDb 58095 [(25150,59), (46480,91), (48719,99), (57484,43), (44216,83), (35847,107), (1105,115), (55958,34), (1242,426), (48762,389), (1263,498), (43194,67), (27415,467), (7532,396), (18210,492), (35769,444), (1251,468), (46245,412), (27529,512)] (by decide +kernel)
private theorem r58096 : OptReplay.Span certDb 58096 58097 :=
  OptReplay.advanceRup certDb 58096 [(54508,492), (57882,459), (23575,461), (1248,512)] (by decide +kernel)
private theorem r58097 : OptReplay.Span certDb 58097 58098 :=
  OptReplay.advanceRup certDb 58097 [(54495,30), (46591,512)] (by decide +kernel)
private theorem r58098 : OptReplay.Span certDb 58098 58099 :=
  OptReplay.advanceRup certDb 58098 [(44857,247), (41630,512)] (by decide +kernel)
private theorem r58099 : OptReplay.Span certDb 58099 58100 :=
  OptReplay.advanceRup certDb 58099 [(5515,225), (5541,153), (14006,512)] (by decide +kernel)
private theorem r58100 : OptReplay.Span certDb 58100 58101 :=
  OptReplay.advanceRup certDb 58100 [(34897,481), (26702,512)] (by decide +kernel)
private theorem r58101 : OptReplay.Span certDb 58101 58102 :=
  OptReplay.advanceRup certDb 58101 [(35772,239), (41508,512)] (by decide +kernel)
private theorem r58102 : OptReplay.Span certDb 58102 58103 :=
  OptReplay.advanceRup certDb 58102 [(1089,55), (1079,111), (49951,39), (40102,79), (40106,247), (1249,204), (34390,221), (34610,237), (7424,212), (55017,228), (958,181), (6117,165), (35259,70), (41272,102), (6510,512)] (by decide +kernel)
private theorem r58103 : OptReplay.Span certDb 58103 58104 :=
  OptReplay.advanceRup certDb 58103 [(41299,256), (502,265), (4173,289), (13994,512)] (by decide +kernel)
private theorem r58104 : OptReplay.Span certDb 58104 58105 :=
  OptReplay.advanceRup certDb 58104 [(5516,225), (39807,192), (7431,358), (5909,233), (19459,367), (7435,512)] (by decide +kernel)
private theorem r58105 : OptReplay.Span certDb 58105 58106 :=
  OptReplay.advanceRup certDb 58105 [(7381,288), (35212,353), (4173,369), (4505,361), (41268,304), (52090,512)] (by decide +kernel)
private theorem r58106 : OptReplay.Span certDb 58106 58107 :=
  OptReplay.advanceRup certDb 58106 [(7380,420), (45711,389), (41591,508), (7346,384), (51989,392), (358,512)] (by decide +kernel)
private theorem r58107 : OptReplay.Span certDb 58107 58108 :=
  OptReplay.advanceRup certDb 58107 [(822,151), (51584,172), (1234,148), (51585,228), (43566,220), (51582,141), (47012,213), (815,143), (818,223), (40725,207), (43535,157), (1008,189), (900,197), (5859,237), (1246,62), (52026,87), (56063,71), (55098,30), (36459,39), (55362,512)] (by decide +kernel)
private theorem r58108 : OptReplay.Span certDb 58108 58109 :=
  OptReplay.advanceRup certDb 58108 [(281,385), (34723,505), (14006,512)] (by decide +kernel)
private theorem r58109 : OptReplay.Span certDb 58109 58110 :=
  OptReplay.advanceRup certDb 58109 [(45711,421), (53427,397), (7359,140), (53415,245), (52968,237), (53612,181), (53810,476), (57246,189), (16696,500), (7404,444), (23642,460), (31258,512)] (by decide +kernel)
private theorem r58110 : OptReplay.Span certDb 58110 58111 :=
  OptReplay.advanceRup certDb 58110 [(7355,228), (7354,196), (50001,237), (897,205), (53551,141), (7365,244), (7366,220), (33109,512)] (by decide +kernel)
private theorem r58111 : OptReplay.Span certDb 58111 58112 :=
  OptReplay.advanceRup certDb 58111 [(1252,214), (45001,255), (49928,175), (7399,238), (40008,127), (48310,103), (43504,223), (39489,512)] (by decide +kernel)
private theorem r58112 : OptReplay.Span certDb 58112 58113 :=
  OptReplay.advanceRup certDb 58112 [(55992,283), (3570,259), (3568,275), (56662,322), (56712,363), (7286,18), (57775,299), (49005,43), (7305,512)] (by decide +kernel)
private theorem r58113 : OptReplay.Span certDb 58113 58114 :=
  OptReplay.advanceRup certDb 58113 [(614,291), (7296,34), (58112,379), (7345,122), (23566,323), (54489,67), (7319,512)] (by decide +kernel)
private theorem r58114 : OptReplay.Span certDb 58114 58115 :=
  OptReplay.advanceRup certDb 58114 [(49126,42), (49005,512)] (by decide +kernel)
private theorem r58115 : OptReplay.Span certDb 58115 58116 :=
  OptReplay.advanceRup certDb 58115 [(58113,267), (56067,283), (25298,339), (56863,323), (7319,66), (37808,3), (54489,123), (35839,259), (13940,354), (3534,291), (7296,34), (58114,19), (13938,42), (57258,83), (16551,512)] (by decide +kernel)
private theorem r58116 : OptReplay.Span certDb 58116 58117 :=
  OptReplay.advanceRup certDb 58116 [(41913,129), (22861,512)] (by decide +kernel)
private theorem r58117 : OptReplay.Span certDb 58117 58118 :=
  OptReplay.advanceRup certDb 58117 [(56930,267), (651,307), (7278,10), (7312,50), (43352,512)] (by decide +kernel)
private theorem r58118 : OptReplay.Span certDb 58118 58119 :=
  OptReplay.advanceRup certDb 58118 [(56342,259), (31147,378), (38388,512)] (by decide +kernel)
private theorem r58119 : OptReplay.Span certDb 58119 58120 :=
  OptReplay.advanceRup certDb 58119 [(671,331), (571,283), (23638,274), (16581,26), (20394,98), (49157,512)] (by decide +kernel)
private theorem r58120 : OptReplay.Span certDb 58120 58121 :=
  OptReplay.advanceRup certDb 58120 [(54832,35), (55900,99), (56666,107), (7336,354), (7339,362), (4343,512)] (by decide +kernel)
private theorem r58121 : OptReplay.Span certDb 58121 58122 :=
  OptReplay.advanceRup certDb 58121 [(606,323), (7319,66), (58120,51), (28449,11), (7312,306), (7278,266), (48557,512)] (by decide +kernel)
private theorem r58122 : OptReplay.Span certDb 58122 58123 :=
  OptReplay.advanceRup certDb 58122 [(7405,312), (41281,280), (444,512)] (by decide +kernel)
private theorem r58123 : OptReplay.Span certDb 58123 58124 :=
  OptReplay.advanceRup certDb 58123 [(35985,305), (41271,176), (48447,185), (53876,137), (34317,145), (58122,512)] (by decide +kernel)
private theorem r58124 : OptReplay.Span certDb 58124 58125 :=
  OptReplay.advanceRup certDb 58124 [(27489,321), (7409,192), (48788,265), (35985,305), (31172,328), (7360,136), (53873,129), (50131,177), (48895,145), (58122,184), (21745,153), (21807,241), (49845,224), (7439,368), (36496,312), (48449,512)] (by decide +kernel)
private theorem r58125 : OptReplay.Span certDb 58125 58126 :=
  OptReplay.advanceRup certDb 58125 [(27489,321), (7409,192), (58123,310), (632,303), (4222,271), (38837,286), (38460,294), (54015,351), (58124,512)] (by decide +kernel)
private theorem r58126 : OptReplay.Span certDb 58126 58127 :=
  OptReplay.advanceRup certDb 58126 [(27489,321), (7409,192), (58123,310), (446,281), (48788,265), (35985,305), (4222,271), (7360,136), (50131,177), (48895,145), (58122,184), (21745,153), (52770,375), (7377,286), (58125,262), (4965,512)] (by decide +kernel)
private theorem r58127 : OptReplay.Span certDb 58127 58128 :=
  OptReplay.advanceRup certDb 58127 [(446,281), (31172,328), (52848,241), (6141,153), (7439,368), (7377,286), (36496,312), (3625,289), (23621,295), (7381,512)] (by decide +kernel)
private theorem r58128 : OptReplay.Span certDb 58128 58129 :=
  OptReplay.advanceRup certDb 58128 [(41280,150), (41279,230), (5792,167), (56035,215), (814,247), (27489,321), (7409,192), (58123,310), (35985,305), (26552,337), (49959,143), (40540,366), (58126,343), (42173,350), (7420,208), (969,145), (938,217), (47385,201), (58122,184), (882,233), (994,161), (58127,137), (7361,240), (7362,152), (5758,512)] (by decide +kernel)
private theorem r58129 : OptReplay.Span certDb 58129 58130 :=
  OptReplay.advanceRup certDb 58129 [(41280,150), (41279,230), (5792,167), (56035,215), (814,247), (27489,321), (7409,192), (58123,310), (49959,143), (58126,367), (39427,359), (628,335), (7507,512)] (by decide +kernel)
private theorem r58130 : OptReplay.Span certDb 58130 58131 :=
  OptReplay.advanceRup certDb 58130 [(27489,321), (7409,192), (58123,310), (446,281), (48788,265), (26552,337), (41279,230), (41280,150), (49959,143), (5792,167), (56035,215), (58129,343), (7458,262), (7420,208), (58128,374), (54476,271), (3845,287), (7360,136), (7377,152), (6141,512)] (by decide +kernel)
private theorem r58131 : OptReplay.Span certDb 58131 58132 :=
  OptReplay.advanceRup certDb 58131 [(48807,7), (1090,15), (7272,86), (58097,512)] (by decide +kernel)
private theorem r58132 : OptReplay.Span certDb 58132 58133 :=
  OptReplay.advanceRup certDb 58132 [(28597,507), (34930,393), (58,505), (2458,417), (7460,264), (7524,376), (7478,288), (56692,512)] (by decide +kernel)
private theorem r58133 : OptReplay.Span certDb 58133 58134 :=
  OptReplay.advanceRup certDb 58133 [(57914,158), (49488,191), (5958,167), (5793,239), (48819,247), (50355,512)] (by decide +kernel)
private theorem r58134 : OptReplay.Span certDb 58134 58135 :=
  OptReplay.advanceRup certDb 58134 [(56714,412), (38952,474), (56842,499), (55995,501), (1263,512)] (by decide +kernel)
private theorem r58135 : OptReplay.Span certDb 58135 58136 :=
  OptReplay.advanceRup certDb 58135 [(7476,282), (56879,355), (712,315), (14107,498), (7500,442), (25258,512)] (by decide +kernel)
private theorem r58136 : OptReplay.Span certDb 58136 58137 :=
  OptReplay.advanceRup certDb 58136 [(4001,371), (56508,283), (7522,498), (7476,410), (56280,512)] (by decide +kernel)
private theorem r58137 : OptReplay.Span certDb 58137 58138 :=
  OptReplay.advanceRup certDb 58137 [(34957,451), (169,489), (2617,443), (2350,491), (7500,440), (55886,457), (3179,425), (1741,505), (7508,458), (16814,426), (55966,512)] (by decide +kernel)
private theorem r58138 : OptReplay.Span certDb 58138 58139 :=
  OptReplay.advanceRup certDb 58138 [(125,497), (42072,321), (41460,395), (7518,480), (2681,417), (26546,506), (34935,433), (7478,418), (21868,467), (23485,451), (22389,458), (38362,427), (21410,498), (7510,464), (2046,411), (25258,443), (277,449), (2823,473), (14110,312), (7551,440), (48300,297), (2652,457), (14115,512)] (by decide +kernel)
private theorem r58139 : OptReplay.Span certDb 58139 58140 :=
  OptReplay.advanceRup certDb 58139 [(169,489), (7510,464), (14115,456), (2949,417), (277,449), (2823,473), (34629,480), (2652,441), (7551,512)] (by decide +kernel)
private theorem r58140 : OptReplay.Span certDb 58140 58141 :=
  OptReplay.advanceRup certDb 58140 [(21868,507), (19967,403), (14116,440), (53808,512)] (by decide +kernel)
private theorem r58141 : OptReplay.Span certDb 58141 58142 :=
  OptReplay.advanceRup certDb 58141 [(34957,451), (169,489), (55966,427), (58140,467), (7510,464), (58139,432), (280,512)] (by decide +kernel)
private theorem r58142 : OptReplay.Span certDb 58142 58143 :=
  OptReplay.advanceRup certDb 58142 [(169,489), (22389,507), (7524,504), (1741,441), (14116,426), (27415,467), (55921,395), (7510,464), (31086,512)] (by decide +kernel)
private theorem r58143 : OptReplay.Span certDb 58143 58144 :=
  OptReplay.advanceRup certDb 58143 [(55966,427), (21379,304), (58139,466), (56695,353), (31091,369), (2599,483), (58138,512)] (by decide +kernel)
private theorem r58144 : OptReplay.Span certDb 58144 58145 :=
  OptReplay.advanceRup certDb 58144 [(34915,321), (169,489), (58142,458), (55966,427), (58141,272), (40834,289), (58143,432), (280,465), (40381,441), (7510,466), (14116,506), (21868,512)] (by decide +kernel)
private theorem r58145 : OptReplay.Span certDb 58145 58146 :=
  OptReplay.advanceRup certDb 58145 [(24629,339), (7491,298), (3597,379), (49426,363), (169,489), (23548,267), (690,259), (56879,355), (5242,291), (712,315), (4872,347), (58144,376), (35985,305), (32449,345), (34914,353), (49485,361), (21379,432), (7520,490), (280,465), (34935,481), (37918,473), (7510,466), (7518,482), (7516,474), (2334,512)] (by decide +kernel)
private theorem r58146 : OptReplay.Span certDb 58146 58147 :=
  OptReplay.advanceRup certDb 58146 [(169,489), (369,409), (125,497), (27380,385), (35985,305), (34914,353), (49485,361), (446,281), (21379,432), (7520,490), (7476,410), (280,465), (40381,441), (34933,448), (41424,466), (33818,504), (3079,457), (3152,417), (21868,507), (1752,425), (32587,458), (21390,482), (24205,512)] (by decide +kernel)
private theorem r58147 : OptReplay.Span certDb 58147 58148 :=
  OptReplay.advanceRup certDb 58147 [(24629,339), (7491,298), (3597,379), (49426,363), (690,259), (27380,385), (21378,256), (369,409), (125,497), (23548,267), (34915,321), (58145,283), (7452,354), (57276,371), (7464,346), (568,291), (610,315), (58146,377), (58142,458), (58141,272), (753,281), (7476,410), (2046,499), (56045,483), (7522,368), (31091,305), (25202,353), (21379,432), (21390,416), (40381,441), (34933,448), (3152,512)] (by decide +kernel)
private theorem r58148 : OptReplay.Span certDb 58148 58149 :=
  OptReplay.advanceRup certDb 58148 [(56203,305), (36766,312), (38759,368), (4109,512)] (by decide +kernel)
private theorem r58149 : OptReplay.Span certDb 58149 58150 :=
  OptReplay.advanceRup certDb 58149 [(21378,256), (445,377), (57857,321), (21405,280), (21890,512)] (by decide +kernel)
private theorem r58150 : OptReplay.Span certDb 58150 58151 :=
  OptReplay.advanceRup certDb 58150 [(27380,385), (21378,256), (738,265), (169,489), (369,409), (125,497), (280,465), (40381,441), (34933,448), (34935,481), (7510,466), (3079,457), (3152,417), (21868,507), (58148,353), (58149,482), (102,499), (24205,459), (2590,475), (52260,345), (7508,328), (38552,280), (29419,321), (24982,512)] (by decide +kernel)
private theorem r58151 : OptReplay.Span certDb 58151 58152 :=
  OptReplay.advanceRup certDb 58151 [(58147,296), (24629,339), (7491,298), (3597,379), (49426,363), (34957,451), (690,259), (27380,385), (21378,256), (369,409), (125,497), (23548,267), (7452,354), (57276,371), (7464,346), (568,291), (610,315), (58150,433), (21379,304), (56203,353), (5313,281), (18545,369), (58136,403), (7522,498), (36625,442), (25311,512)] (by decide +kernel)
private theorem r58152 : OptReplay.Span certDb 58152 58153 :=
  OptReplay.advanceRup certDb 58152 [(27380,385), (21378,256), (21379,304), (42072,321), (22399,507), (53808,441), (14087,464), (7524,504), (26546,481), (58089,456), (56541,512)] (by decide +kernel)
private theorem r58153 : OptReplay.Span certDb 58153 58154 :=
  OptReplay.advanceRup certDb 58153 [(27380,385), (21378,256), (737,289), (738,265), (445,377), (34957,451), (169,489), (369,409), (21379,304), (42072,321), (48300,313), (24055,329), (56203,353), (5315,273), (5313,281), (18545,369), (58138,482), (58152,402), (46595,395), (56424,467), (2622,411), (2617,443), (7510,464), (7500,440), (55886,457), (2823,473), (2966,417), (26692,458), (16767,474), (26808,512)] (by decide +kernel)
private theorem r58154 : OptReplay.Span certDb 58154 58155 :=
  OptReplay.advanceRup certDb 58154 [(690,259), (21378,256), (21890,281), (661,337), (57295,361), (738,265), (445,377), (30931,345), (7461,368), (7516,346), (24300,353), (56863,379), (4872,283), (21405,512)] (by decide +kernel)
private theorem r58155 : OptReplay.Span certDb 58155 58156 :=
  OptReplay.advanceRup certDb 58155 [(578,353), (7518,354), (568,291), (4001,371), (57857,512)] (by decide +kernel)
private theorem r58156 : OptReplay.Span certDb 58156 58157 :=
  OptReplay.advanceRup certDb 58156 [(24629,339), (45758,298), (7508,330), (56663,512)] (by decide +kernel)
private theorem r58157 : OptReplay.Span certDb 58157 58158 :=
  OptReplay.advanceRup certDb 58157 [(27380,385), (40381,441), (34933,448), (3152,417), (3079,457), (33818,504), (37918,473), (34935,481), (690,259), (21378,256), (125,497), (29419,329), (28468,345), (58155,482), (58156,458), (34747,475), (2599,419), (7516,346), (7478,290), (56026,512)] (by decide +kernel)
private theorem r58158 : OptReplay.Span certDb 58158 58159 :=
  OptReplay.advanceRup certDb 58158 [(690,259), (27380,385), (21378,256), (737,289), (661,337), (24629,339), (280,465), (7510,466), (58157,321), (57295,361), (27415,427), (27317,451), (40381,441), (34933,448), (3079,457), (33818,504), (169,489), (125,497), (5283,313), (50453,329), (34306,369), (58156,458), (19984,499), (7522,370), (476,363), (57276,282), (4024,347), (7520,490), (5242,291), (22421,442), (56107,512)] (by decide +kernel)
private theorem r58159 : OptReplay.Span certDb 58159 58160 :=
  OptReplay.advanceRup certDb 58159 [(690,259), (27380,385), (21378,256), (661,337), (24629,339), (280,465), (7510,466), (27415,427), (27317,451), (21868,507), (40381,441), (34933,448), (3152,417), (37918,473), (34935,481), (737,289), (738,265), (369,409), (125,497), (57295,361), (58157,321), (21890,281), (58158,273), (7471,312), (7461,368), (14087,402), (4109,353), (56424,483), (45022,475), (38890,307), (58154,266), (23548,512)] (by decide +kernel)
private theorem r58160 : OptReplay.Span certDb 58160 58161 :=
  OptReplay.advanceRup certDb 58160 [(690,259), (27380,385), (21378,256), (661,337), (369,409), (125,497), (24629,339), (280,465), (34935,481), (7510,466), (27415,427), (27317,451), (58159,304), (42072,321), (56203,353), (5315,273), (5313,281), (14087,402), (18545,369), (56424,483), (58136,355), (7518,512)] (by decide +kernel)
private theorem r58161 : OptReplay.Span certDb 58161 58162 :=
  OptReplay.advanceRup certDb 58161 [(27415,427), (27317,451), (21868,507), (690,259), (27380,385), (21378,256), (369,409), (125,497), (56424,483), (46308,490), (58136,355), (100,499), (7518,480), (7522,370), (486,307), (56896,379), (26546,512)] (by decide +kernel)
private theorem r58162 : OptReplay.Span certDb 58162 58163 :=
  OptReplay.advanceRup certDb 58162 [(690,259), (24629,339), (486,307), (56896,379), (58152,512)] (by decide +kernel)
private theorem r58163 : OptReplay.Span certDb 58163 58164 :=
  OptReplay.advanceRup certDb 58163 [(125,497), (58160,433), (27415,427), (27317,451), (58161,403), (58162,371), (7522,498), (690,259), (27380,385), (21378,256), (369,409), (24629,339), (23548,267), (58152,378), (56863,347), (24076,330), (56837,283), (36625,442), (7476,410), (2035,512)] (by decide +kernel)
private theorem r58164 : OptReplay.Span certDb 58164 58165 :=
  OptReplay.advanceRup certDb 58164 [(27415,427), (27317,451), (690,259), (27380,385), (21378,256), (42072,321), (35985,377), (369,409), (125,497), (58160,433), (21890,281), (48300,313), (24055,329), (56203,353), (5315,273), (18545,369), (58161,403), (58162,371), (7522,498), (19984,459), (58163,306), (52141,266), (4869,347), (724,283), (56173,331), (46256,315), (56169,291), (7476,410), (7508,456), (20425,443), (55886,512)] (by decide +kernel)
private theorem r58165 : OptReplay.Span certDb 58165 58166 :=
  OptReplay.advanceRup certDb 58165 [(27415,427), (21868,507), (169,489), (52141,266), (46256,315), (53156,299), (535,363), (48462,465), (14116,440), (47703,512)] (by decide +kernel)
private theorem r58166 : OptReplay.Span certDb 58166 58167 :=
  OptReplay.advanceRup certDb 58166 [(24629,339), (476,371), (41794,512)] (by decide +kernel)
private theorem r58167 : OptReplay.Span certDb 58167 58168 :=
  OptReplay.advanceRup certDb 58167 [(690,259), (27380,385), (21378,256), (3179,425), (47703,464), (50984,378), (7488,298), (3597,512)] (by decide +kernel)
private theorem r58168 : OptReplay.Span certDb 58168 58169 :=
  OptReplay.advanceRup certDb 58168 [(690,259), (27380,385), (21378,256), (35985,377), (169,489), (21868,507), (27415,427), (58164,297), (58165,307), (23548,267), (58166,363), (58167,441), (14116,314), (36525,331), (610,347), (712,283), (7464,512)] (by decide +kernel)
private theorem r58169 : OptReplay.Span certDb 58169 58170 :=
  OptReplay.advanceRup certDb 58169 [(690,259), (36525,331), (610,347), (712,283), (7464,512)] (by decide +kernel)
private theorem r58170 : OptReplay.Span certDb 58170 58171 :=
  OptReplay.advanceRup certDb 58170 [(25752,265), (125,497), (3179,441), (36855,465), (7510,336), (56777,313), (52750,512)] (by decide +kernel)
private theorem r58171 : OptReplay.Span certDb 58171 58172 :=
  OptReplay.advanceRup certDb 58171 [(58168,467), (27317,451), (21381,402), (46540,395), (21380,418), (23548,267), (58169,315), (690,259), (27380,385), (21378,256), (369,409), (125,497), (24629,339), (57276,371), (58170,425), (7488,298), (56663,331), (3597,379), (58151,336), (7452,354), (497,369), (5065,281), (58136,512)] (by decide +kernel)
private theorem r58172 : OptReplay.Span certDb 58172 58173 :=
  OptReplay.advanceRup certDb 58172 [(23548,267), (58169,315), (58166,363), (58168,467), (46540,395), (690,259), (27380,385), (21378,256), (42072,321), (25752,265), (35985,377), (125,497), (27317,451), (21385,458), (21380,418), (21381,402), (58171,282), (56879,355), (5242,291), (4872,347), (31768,298), (56663,331), (3597,379), (58147,336), (36069,329), (497,369), (5063,289), (48257,353), (5065,281), (56777,313), (58137,483), (7518,480), (2681,417), (34935,433), (21410,498), (2057,411), (23491,443), (14088,504), (7500,440), (1741,512)] (by decide +kernel)
private theorem r58173 : OptReplay.Span certDb 58173 58174 :=
  OptReplay.advanceRup certDb 58173 [(58172,426), (38362,507), (690,259), (27380,385), (21378,256), (35985,377), (58166,363), (5242,291), (31768,298), (3597,379), (7524,504), (1741,441), (26546,481), (56663,331), (4872,347), (56879,355), (23548,267), (58169,315), (58168,467), (46540,395), (42072,321), (25752,265), (369,409), (36069,329), (497,369), (5063,289), (48257,353), (5065,281), (56777,313), (7518,482), (7500,442), (58137,419), (2608,459), (332,411), (7478,416), (7508,456), (58135,432), (3087,512)] (by decide +kernel)
private theorem r58174 : OptReplay.Span certDb 58174 58175 :=
  OptReplay.advanceRup certDb 58174 [(169,489), (277,449), (56541,457), (7566,512)] (by decide +kernel)
private theorem r58175 : OptReplay.Span certDb 58175 58176 :=
  OptReplay.advanceRup certDb 58175 [(56251,474), (19518,512)] (by decide +kernel)
private theorem r58176 : OptReplay.Span certDb 58176 58177 :=
  OptReplay.advanceRup certDb 58176 [(58172,426), (38362,507), (58166,363), (58168,467), (690,259), (27380,385), (21378,256), (24629,339), (56879,355), (5242,291), (31768,298), (3597,379), (26546,481), (58174,465), (7510,336), (48257,353), (58173,403), (7518,482), (58175,512)] (by decide +kernel)
private theorem r58177 : OptReplay.Span certDb 58177 58178 :=
  OptReplay.advanceRup certDb 58177 [(27380,385), (21378,256), (369,409), (26546,481), (21405,512)] (by decide +kernel)
private theorem r58178 : OptReplay.Span certDb 58178 58179 :=
  OptReplay.advanceRup certDb 58178 [(56009,99), (37824,359), (7278,14), (7336,102), (57032,367), (6903,23), (34737,111), (1081,119), (52145,512)] (by decide +kernel)
private theorem r58179 : OptReplay.Span certDb 58179 58180 :=
  OptReplay.advanceRup certDb 58179 [(56009,99), (7328,342), (38460,311), (7312,54), (58178,270), (33500,303), (7305,46), (35099,318), (46354,119), (43589,375), (7342,512)] (by decide +kernel)
private theorem r58180 : OptReplay.Span certDb 58180 58181 :=
  OptReplay.advanceRup certDb 58180 [(41989,303), (739,263), (38459,311), (7305,46), (7267,6), (7312,54), (56089,103), (46354,119), (7336,358), (7342,374), (451,512)] (by decide +kernel)
private theorem r58181 : OptReplay.Span certDb 58181 58182 :=
  OptReplay.advanceRup certDb 58181 [(34737,111), (25129,7), (7339,366), (7267,262), (46367,512)] (by decide +kernel)
private theorem r58182 : OptReplay.Span certDb 58182 58183 :=
  OptReplay.advanceRup certDb 58182 [(56009,99), (26193,59), (7328,342), (58179,294), (58180,271), (7278,14), (58181,55), (7312,310), (457,375), (553,359), (7342,118), (7336,102), (29161,512)] (by decide +kernel)
private theorem r58183 : OptReplay.Span certDb 58183 58184 :=
  OptReplay.advanceRup certDb 58183 [(58181,55), (54499,119), (45066,63), (1224,23), (49193,39), (57115,512)] (by decide +kernel)
private theorem r58184 : OptReplay.Span certDb 58184 58185 :=
  OptReplay.advanceRup certDb 58184 [(52770,375), (632,303), (40762,263), (7342,118), (7305,46), (7267,6), (56170,512)] (by decide +kernel)
private theorem r58185 : OptReplay.Span certDb 58185 58186 :=
  OptReplay.advanceRup certDb 58185 [(33549,39), (33606,79), (46354,47), (46341,7), (7271,512)] (by decide +kernel)
private theorem r58186 : OptReplay.Span certDb 58186 58187 :=
  OptReplay.advanceRup certDb 58186 [(58183,15), (7278,270), (58184,311), (7312,54), (55998,23), (58185,119), (7281,110), (7342,374), (56448,47), (25743,303), (7305,512)] (by decide +kernel)
private theorem r58187 : OptReplay.Span certDb 58187 58188 :=
  OptReplay.advanceRup certDb 58187 [(7328,342), (29086,355), (58179,294), (58182,382), (56689,327), (54754,311), (37208,271), (392,263), (28152,7), (7267,512)] (by decide +kernel)
private theorem r58188 : OptReplay.Span certDb 58188 58189 :=
  OptReplay.advanceRup certDb 58188 [(58114,122), (47164,74), (43463,67), (31447,115), (49005,43), (48709,3), (7328,342), (29086,355), (1260,492), (42041,429), (2253,477), (34571,421), (58095,11), (1254,90), (26193,59), (56740,51), (56009,99), (47582,27), (58186,31), (7291,286), (58187,278), (743,271), (55980,327), (633,311), (25388,263), (28152,7), (7267,512)] (by decide +kernel)
private theorem r58189 : OptReplay.Span certDb 58189 58190 :=
  OptReplay.advanceRup certDb 58189 [(49005,43), (7278,14), (50258,6), (25129,512)] (by decide +kernel)
private theorem r58190 : OptReplay.Span certDb 58190 58191 :=
  OptReplay.advanceRup certDb 58190 [(31447,115), (49005,43), (48709,3), (58189,270), (33500,303), (54501,263), (7305,46), (7267,6), (1185,79), (56089,103), (58066,119), (7336,358), (7342,374), (3775,512)] (by decide +kernel)
private theorem r58191 : OptReplay.Span certDb 58191 58192 :=
  OptReplay.advanceRup certDb 58191 [(48709,3), (58190,55), (7312,310), (553,359), (4965,263), (38460,294), (4747,351), (7336,102), (7267,6), (7333,94), (56039,512)] (by decide +kernel)
private theorem r58192 : OptReplay.Span certDb 58192 58193 :=
  OptReplay.advanceRup certDb 58192 [(628,335), (52770,375), (632,303), (56416,295), (58184,271), (7469,350), (7342,118), (7457,262), (46336,512)] (by decide +kernel)
private theorem r58193 : OptReplay.Span certDb 58193 58194 :=
  OptReplay.advanceRup certDb 58193 [(56488,351), (7333,94), (50259,7), (52837,512)] (by decide +kernel)
private theorem r58194 : OptReplay.Span certDb 58194 58195 :=
  OptReplay.advanceRup certDb 58194 [(58168,467), (21381,450), (45723,389), (27344,498), (38359,419), (58175,483), (690,259), (57276,371), (23548,267), (58169,315), (58166,363), (46540,395), (27380,385), (21378,256), (25752,265), (35985,377), (369,409), (24629,339), (662,273), (42310,344), (48257,353), (5065,281), (56777,313), (58177,378), (56863,347), (29086,355), (3597,299), (24076,330), (57561,290), (7518,480), (34935,433), (50249,475), (36801,442), (19934,459), (55953,468), (34250,491), (41778,405), (31550,83), (57552,444), (50254,87), (1233,18), (57211,509), (57911,34), (7328,342), (48709,3), (49005,43), (58114,122), (31447,115), (57346,501), (53734,413), (7534,484), (58188,106), (1065,59), (35071,11), (35862,99), (35076,51), (20467,91), (56076,27), (58191,287), (7291,30), (58192,311), (7312,54), (33951,15), (55998,23), (33606,79), (1133,103), (58189,270), (7336,358), (58193,263), (7267,6), (38003,119), (56058,94), (26036,110), (7342,374), (56448,47), (25743,303), (7305,512)] (by decide +kernel)
private theorem r58195 : OptReplay.Span certDb 58195 58196 :=
  OptReplay.advanceRup certDb 58195 [(125,497), (7510,464), (2823,473), (58174,480), (14127,346), (26546,378), (56863,512)] (by decide +kernel)
private theorem r58196 : OptReplay.Span certDb 58196 58197 :=
  OptReplay.advanceRup certDb 58196 [(58168,467), (46540,395), (690,259), (27380,385), (21378,256), (25752,265), (35985,377), (125,497), (24629,339), (23548,267), (58169,315), (58172,426), (38362,507), (58176,283), (57276,371), (58195,336), (38934,360), (497,369), (5065,281), (56777,313), (58194,402), (7522,498), (52750,440), (58170,425), (35353,419), (47703,464), (50984,378), (23311,298), (3597,512)] (by decide +kernel)
private theorem r58197 : OptReplay.Span certDb 58197 58198 :=
  OptReplay.advanceRup certDb 58197 [(46540,395), (21378,256), (38934,360), (497,369), (5065,281), (23311,418), (7522,498), (34647,512)] (by decide +kernel)
private theorem r58198 : OptReplay.Span certDb 58198 58199 :=
  OptReplay.advanceRup certDb 58198 [(27380,385), (21378,256), (35985,377), (125,497), (7488,426), (38362,507), (58197,337), (7510,464), (14127,472), (2823,512)] (by decide +kernel)
private theorem r58199 : OptReplay.Span certDb 58199 58200 :=
  OptReplay.advanceRup certDb 58199 [(58168,467), (690,259), (27380,385), (21378,256), (24629,339), (58196,306), (52141,266), (4869,347), (486,371), (46256,315), (53156,299), (56169,291), (58198,424), (3179,441), (42620,417), (58170,403), (36855,465), (38359,419), (7510,336), (7478,288), (5063,512)] (by decide +kernel)
private theorem r58200 : OptReplay.Span certDb 58200 58201 :=
  OptReplay.advanceRup certDb 58200 [(46540,395), (690,259), (4869,347), (486,371), (724,283), (47720,418), (39047,451), (7522,498), (7476,410), (38359,402), (56280,512)] (by decide +kernel)
private theorem r58201 : OptReplay.Span certDb 58201 58202 :=
  OptReplay.advanceRup certDb 58201 [(27380,385), (125,497), (369,409), (690,259), (21378,256), (35985,377), (25752,265), (58168,467), (58199,296), (661,337), (737,289), (42072,321), (21890,281), (18545,369), (24629,339), (7510,464), (2823,473), (58174,480), (2681,417), (277,449), (7551,440), (3179,425), (58200,307), (23548,267), (7522,498), (58195,506), (23485,451), (22399,402), (58136,355), (56280,411), (7481,290), (7476,282), (5242,512)] (by decide +kernel)
private theorem r58202 : OptReplay.Span certDb 58202 58203 :=
  OptReplay.advanceRup certDb 58202 [(690,259), (27380,385), (21378,256), (369,409), (125,497), (24629,339), (35985,377), (25752,265), (42072,321), (58168,467), (58199,296), (661,337), (737,289), (58160,433), (21890,281), (7510,464), (18545,369), (277,449), (2823,473), (58174,480), (2681,417), (7551,440), (3179,425), (58200,307), (23548,267), (58169,315), (58201,370), (4001,355), (57276,282), (56896,379), (4044,331), (4024,347), (5242,291), (58153,419), (7478,512)] (by decide +kernel)
private theorem r58203 : OptReplay.Span certDb 58203 58204 :=
  OptReplay.advanceRup certDb 58203 [(662,273), (7471,312), (38043,289), (4473,361), (7478,418), (7520,490), (38359,402), (2366,512)] (by decide +kernel)
private theorem r58204 : OptReplay.Span certDb 58204 58205 :=
  OptReplay.advanceRup certDb 58204 [(690,259), (57276,282), (5242,291), (4024,347), (4001,355), (27380,385), (58202,305), (21379,432), (40381,441), (34933,448), (3152,417), (3079,457), (33818,504), (37918,473), (34935,481), (280,465), (23548,267), (58169,315), (58166,363), (21378,256), (169,489), (24629,339), (46540,395), (7510,336), (26552,377), (31121,345), (7516,474), (58203,280), (582,353), (5061,313), (7518,482), (49931,329), (7500,442), (56423,402), (58156,458), (2608,512)] (by decide +kernel)
private theorem r58205 : OptReplay.Span certDb 58205 58206 :=
  OptReplay.advanceRup certDb 58205 [(58202,305), (21379,432), (27380,385), (40381,441), (34933,448), (33818,504), (1752,425), (3079,457), (58160,297), (37918,473), (280,465), (23548,267), (58169,315), (58166,363), (690,259), (21378,256), (169,489), (24629,339), (57276,282), (4044,331), (4024,347), (58204,466), (21868,507), (27415,427), (14116,376), (51142,337), (32449,345), (32587,458), (7516,474), (34747,512)] (by decide +kernel)
private theorem r58206 : OptReplay.Span certDb 58206 58207 :=
  OptReplay.advanceRup certDb 58206 [(58205,371), (58202,305), (21379,432), (27380,385), (40381,441), (34933,448), (33818,504), (1752,425), (3079,457), (58160,297), (280,465), (23548,267), (58169,315), (58166,363), (690,259), (21378,256), (169,489), (369,409), (24629,339), (21868,507), (27415,427), (7488,298), (14116,376), (51142,337), (56663,331), (44869,291), (48788,265), (32449,345), (446,281), (32587,458), (31769,283), (38552,474), (34747,512)] (by decide +kernel)
private theorem r58207 : OptReplay.Span certDb 58207 58208 :=
  OptReplay.advanceRup certDb 58207 [(37179,402), (31772,491), (52750,312), (7520,360), (4473,512)] (by decide +kernel)
private theorem r58208 : OptReplay.Span certDb 58208 58209 :=
  OptReplay.advanceRup certDb 58208 [(58202,305), (21379,432), (280,465), (24629,339), (58206,467), (7510,336), (27380,385), (40381,441), (34933,448), (3152,417), (3079,457), (33818,504), (34935,481), (58166,363), (690,259), (21378,256), (169,489), (369,409), (22389,507), (21385,426), (58156,328), (39970,290), (31834,368), (56846,353), (38038,289), (568,355), (5242,283), (49274,281), (22555,361), (7518,482), (7476,410), (7520,490), (2348,512)] (by decide +kernel)
private theorem r58209 : OptReplay.Span certDb 58209 58210 :=
  OptReplay.advanceRup certDb 58209 [(58202,305), (690,259), (27380,385), (21378,256), (169,489), (369,409), (125,497), (24629,339), (23548,267), (21379,432), (58166,363), (58169,315), (280,465), (40381,441), (34933,448), (37918,473), (3079,457), (3152,417), (58205,371), (58206,467), (7510,336), (31121,345), (58208,458), (58207,475), (7516,346), (607,331), (56026,291), (4872,283), (36766,312), (5061,281), (4473,361), (49174,289), (7476,410), (7520,490), (7478,418), (41424,512)] (by decide +kernel)
private theorem r58210 : OptReplay.Span certDb 58210 58211 :=
  OptReplay.advanceRup certDb 58210 [(46540,395), (724,283), (27380,385), (21378,256), (169,489), (369,409), (125,497), (7516,472), (37920,417), (37918,433), (242,457), (14096,264), (48381,490), (742,289), (53625,507), (23230,419), (7478,512)] (by decide +kernel)
private theorem r58211 : OptReplay.Span certDb 58211 58212 :=
  OptReplay.advanceRup certDb 58211 [(658,321), (34250,443), (31772,459), (27828,499), (27344,451), (32572,411), (48575,281), (7476,512)] (by decide +kernel)
private theorem r58212 : OptReplay.Span certDb 58212 58213 :=
  OptReplay.advanceRup certDb 58212 [(49274,369), (57718,329), (7522,498), (55931,459), (24256,443), (7508,456), (7500,440), (42281,512)] (by decide +kernel)
private theorem r58213 : OptReplay.Span certDb 58213 58214 :=
  OptReplay.advanceRup certDb 58213 [(58209,306), (52141,266), (535,363), (54876,378), (56169,291), (53156,299), (46256,315), (56173,331), (724,283), (486,371), (4869,347), (58202,305), (690,259), (27380,385), (21378,256), (169,489), (369,409), (125,497), (24629,339), (662,273), (31121,345), (58210,474), (58211,491), (7520,360), (4473,313), (58212,281), (7471,512)] (by decide +kernel)
private theorem r58214 : OptReplay.Span certDb 58214 58215 :=
  OptReplay.advanceRup certDb 58214 [(46540,395), (21378,256), (55994,459), (22389,507), (21385,426), (7508,328), (14127,376), (53806,419), (23674,368), (23302,512)] (by decide +kernel)
private theorem r58215 : OptReplay.Span certDb 58215 58216 :=
  OptReplay.advanceRup certDb 58215 [(21890,297), (57718,329), (7489,512)] (by decide +kernel)
private theorem r58216 : OptReplay.Span certDb 58216 58217 :=
  OptReplay.advanceRup certDb 58216 [(58209,306), (52141,266), (535,363), (54876,378), (56169,291), (53156,299), (56173,331), (724,283), (486,371), (4869,347), (58202,305), (690,259), (27380,385), (21378,256), (169,489), (369,409), (125,497), (24629,339), (46540,395), (58213,337), (7510,464), (277,449), (2823,473), (58174,480), (2681,417), (7551,440), (3179,425), (2652,457), (36766,312), (34562,321), (58215,281), (7476,410), (58214,475), (7516,344), (44062,361), (48190,418), (47660,512)] (by decide +kernel)
private theorem r58217 : OptReplay.Span certDb 58217 58218 :=
  OptReplay.advanceRup certDb 58217 [(369,409), (125,497), (3179,425), (47703,464), (7488,296), (2823,473), (57295,361), (47660,512)] (by decide +kernel)
private theorem r58218 : OptReplay.Span certDb 58218 58219 :=
  OptReplay.advanceRup certDb 58218 [(58216,466), (58209,306), (690,259), (27380,385), (21378,256), (48788,377), (738,297), (58165,512)] (by decide +kernel)
private theorem r58219 : OptReplay.Span certDb 58219 58220 :=
  OptReplay.advanceRup certDb 58219 [(369,409), (7476,410), (27421,418), (27415,427), (21868,507), (169,489), (58217,441), (38552,344), (38759,368), (32225,512)] (by decide +kernel)
private theorem r58220 : OptReplay.Span certDb 58220 58221 :=
  OptReplay.advanceRup certDb 58220 [(27415,427), (58219,456), (47083,425), (242,473), (7488,296), (7516,344), (4925,512)] (by decide +kernel)
private theorem r58221 : OptReplay.Span certDb 58221 58222 :=
  OptReplay.advanceRup certDb 58221 [(125,497), (39863,416), (4109,353), (2681,481), (7518,512)] (by decide +kernel)
private theorem r58222 : OptReplay.Span certDb 58222 58223 :=
  OptReplay.advanceRup certDb 58222 [(58209,306), (724,283), (369,409), (7476,410), (38363,395), (58218,265), (58216,466), (27415,427), (52141,266), (535,363), (56169,291), (53156,299), (49438,355), (46256,315), (56173,331), (486,371), (4869,347), (58202,305), (690,259), (27380,385), (21378,256), (125,497), (58220,474), (56258,483), (103,499), (7522,368), (50174,328), (58221,297), (58165,376), (7488,424), (24059,416), (42620,512)] (by decide +kernel)
private theorem r58223 : OptReplay.Span certDb 58223 58224 :=
  OptReplay.advanceRup certDb 58223 [(58216,466), (27415,427), (27317,451), (58209,306), (52141,266), (56169,291), (53156,299), (46256,315), (56173,331), (724,283), (486,371), (4869,347), (58202,305), (690,259), (27380,385), (21378,256), (369,409), (125,497), (38747,321), (7476,410), (27421,418), (58222,313), (7471,272), (34306,369), (7522,498), (103,475), (25311,443), (7500,440), (55886,457), (58217,512)] (by decide +kernel)
private theorem r58224 : OptReplay.Span certDb 58224 58225 :=
  OptReplay.advanceRup certDb 58224 [(7516,472), (14096,456), (242,512)] (by decide +kernel)
private theorem r58225 : OptReplay.Span certDb 58225 58226 :=
  OptReplay.advanceRup certDb 58225 [(58218,265), (58216,466), (27415,427), (58209,306), (52141,266), (535,363), (54876,378), (56169,291), (53156,299), (49438,355), (46256,315), (56173,331), (724,283), (486,371), (4869,347), (58202,305), (690,259), (27380,385), (21378,256), (169,489), (369,409), (125,497), (24629,339), (58223,280), (582,353), (33969,289), (57269,345), (57718,329), (58215,320), (58157,433), (53659,395), (21380,418), (58224,474), (56258,483), (34747,459), (234,443), (57857,416), (7508,456), (53896,512)] (by decide +kernel)
private theorem r58226 : OptReplay.Span certDb 58226 58227 :=
  OptReplay.advanceRup certDb 58226 [(690,259), (27380,385), (21378,256), (58209,306), (58216,466), (58225,336), (26552,377), (661,297), (58165,512)] (by decide +kernel)
private theorem r58227 : OptReplay.Span certDb 58227 58228 :=
  OptReplay.advanceRup certDb 58227 [(7570,472), (7522,368), (497,305), (494,345), (4103,353), (23662,328), (56150,265), (21390,416), (24058,512)] (by decide +kernel)
private theorem r58228 : OptReplay.Span certDb 58228 58229 :=
  OptReplay.advanceRup certDb 58228 [(27415,427), (27317,451), (21868,507), (658,321), (661,297), (662,273), (26552,377), (58226,393), (690,259), (24629,339), (52141,266), (486,371), (724,283), (56173,331), (46256,315), (53156,299), (56169,291), (535,363), (45027,385), (7488,424), (48462,465), (49413,449), (32466,505), (14087,402), (46595,395), (56424,483), (46308,490), (100,499), (45022,475), (58227,496), (19348,441), (23533,489), (14116,512)] (by decide +kernel)
private theorem r58229 : OptReplay.Span certDb 58229 58230 :=
  OptReplay.advanceRup certDb 58229 [(58228,307), (23548,267), (58169,315), (58166,363), (27415,427), (27317,451), (21868,507), (658,321), (661,297), (662,273), (26552,377), (58226,393), (690,259), (24629,339), (123,433), (121,465), (21379,304), (25752,265), (7460,394), (46595,403), (25342,384), (37660,505), (45027,298), (7524,378), (3597,512)] (by decide +kernel)
private theorem r58230 : OptReplay.Span certDb 58230 58231 :=
  OptReplay.advanceRup certDb 58230 [(27317,451), (7524,504), (53808,441), (19995,385), (14116,488), (14087,464), (56582,456), (1650,512)] (by decide +kernel)
private theorem r58231 : OptReplay.Span certDb 58231 58232 :=
  OptReplay.advanceRup certDb 58231 [(27415,427), (27317,451), (21868,507), (690,259), (24629,339), (58230,378), (3597,299), (45027,385), (48462,465), (14087,512)] (by decide +kernel)
private theorem r58232 : OptReplay.Span certDb 58232 58233 :=
  OptReplay.advanceRup certDb 58232 [(658,321), (661,297), (662,273), (26552,377), (58226,393), (690,259), (21868,507), (27415,427), (58228,307), (23548,267), (58166,363), (58169,315), (58229,497), (58231,402), (46595,395), (46308,490), (100,499), (156,443), (7460,264), (25752,305), (56848,329), (56279,352), (4103,369), (21379,432), (7522,370), (40381,441), (56896,379), (51143,505), (7524,512)] (by decide +kernel)
private theorem r58233 : OptReplay.Span certDb 58233 58234 :=
  OptReplay.advanceRup certDb 58233 [(658,321), (58203,488), (31772,491), (49427,512)] (by decide +kernel)
private theorem r58234 : OptReplay.Span certDb 58234 58235 :=
  OptReplay.advanceRup certDb 58234 [(58226,393), (58232,467), (46540,395), (23548,267), (7460,264), (754,281), (25752,305), (21379,432), (123,497), (56848,329), (23662,369), (27317,451), (21381,402), (346,409), (58136,355), (21385,458), (690,259), (662,273), (7471,312), (31077,465), (31121,345), (38966,361), (58169,315), (58166,363), (658,321), (24629,339), (7492,298), (7452,282), (56663,331), (48466,347), (5242,291), (53607,457), (40719,505), (23350,417), (58233,475), (14128,498), (24647,491), (7520,488), (49427,512)] (by decide +kernel)
private theorem r58235 : OptReplay.Span certDb 58235 58236 :=
  OptReplay.advanceRup certDb 58235 [(58226,393), (58232,467), (46540,395), (23548,267), (7460,264), (25752,305), (21379,432), (123,497), (346,409), (56848,329), (23662,369), (754,281), (58169,315), (27317,451), (21380,418), (21381,402), (58234,378), (56896,371), (57684,283), (7522,498), (7476,410), (2057,512)] (by decide +kernel)
private theorem r58236 : OptReplay.Span certDb 58236 58237 :=
  OptReplay.advanceRup certDb 58236 [(7476,410), (37351,475), (3061,459), (16775,456), (41862,512)] (by decide +kernel)
private theorem r58237 : OptReplay.Span certDb 58237 58238 :=
  OptReplay.advanceRup certDb 58237 [(38362,507), (23548,267), (58169,315), (46540,395), (24629,339), (56863,347), (3597,299), (56896,371), (57684,283), (7522,498), (7476,410), (35353,419), (56887,450), (58236,403), (14097,490), (2365,475), (23233,459), (16775,456), (41862,512)] (by decide +kernel)
private theorem r58238 : OptReplay.Span certDb 58238 58239 :=
  OptReplay.advanceRup certDb 58238 [(47582,75), (17795,461), (1248,512)] (by decide +kernel)
private theorem r58239 : OptReplay.Span certDb 58239 58240 :=
  OptReplay.advanceRup certDb 58239 [(7267,6), (56005,39), (56081,127), (25129,15), (7345,382), (13938,302), (56036,512)] (by decide +kernel)
private theorem r58240 : OptReplay.Span certDb 58240 58241 :=
  OptReplay.advanceRup certDb 58240 [(58238,91), (49862,123), (43126,19), (55859,3), (1248,460), (48249,11), (57256,106), (48114,445), (1245,58), (23629,43), (56784,67), (58239,262), (635,279), (631,327), (36020,383), (13944,6), (7345,126), (56081,512)] (by decide +kernel)
private theorem r58241 : OptReplay.Span certDb 58241 58242 :=
  OptReplay.advanceRup certDb 58241 [(49862,123), (43126,19), (55859,3), (58240,74), (1178,43), (56832,67), (58239,262), (635,279), (631,327), (36020,383), (13944,6), (7345,126), (56081,512)] (by decide +kernel)
private theorem r58242 : OptReplay.Span certDb 58242 58243 :=
  OptReplay.advanceRup certDb 58242 [(1121,75), (48249,512)] (by decide +kernel)
private theorem r58243 : OptReplay.Span certDb 58243 58244 :=
  OptReplay.advanceRup certDb 58243 [(57736,106), (58242,11), (7278,14), (51160,23), (55984,31), (48146,47), (31328,119), (7288,62), (7308,78), (57271,512)] (by decide +kernel)
private theorem r58244 : OptReplay.Span certDb 58244 58245 :=
  OptReplay.advanceRup certDb 58244 [(49862,123), (43126,19), (55859,3), (55940,11), (25944,115), (1178,75), (57258,67), (23629,59), (37674,512)] (by decide +kernel)
private theorem r58245 : OptReplay.Span certDb 58245 58246 :=
  OptReplay.advanceRup certDb 58245 [(632,303), (52770,375), (633,279), (7468,366), (4217,327), (54754,383), (7345,126), (58243,512)] (by decide +kernel)
private theorem r58246 : OptReplay.Span certDb 58246 58247 :=
  OptReplay.advanceRup certDb 58246 [(31849,15), (55941,39), (13938,512)] (by decide +kernel)
private theorem r58247 : OptReplay.Span certDb 58247 58248 :=
  OptReplay.advanceRup certDb 58247 [(26022,75), (19492,461), (1248,512)] (by decide +kernel)
private theorem r58248 : OptReplay.Span certDb 58248 58249 :=
  OptReplay.advanceRup certDb 58248 [(58238,91), (58241,55), (45514,311), (7312,512)] (by decide +kernel)
private theorem r58249 : OptReplay.Span certDb 58249 58250 :=
  OptReplay.advanceRup certDb 58249 [(45824,351), (55892,375), (13992,512)] (by decide +kernel)
private theorem r58250 : OptReplay.Span certDb 58250 58251 :=
  OptReplay.advanceRup certDb 58250 [(56331,39), (31333,15), (13938,512)] (by decide +kernel)
private theorem r58251 : OptReplay.Span certDb 58251 58252 :=
  OptReplay.advanceRup certDb 58251 [(17722,47), (58250,55), (7308,78), (45746,71), (37884,23), (13938,38), (48807,238), (44452,111), (47637,95), (52149,103), (34094,237), (34137,150), (7434,232), (57328,159), (814,247), (35889,207), (1237,156), (49204,133), (7377,152), (7439,240), (7346,128), (41532,512)] (by decide +kernel)
private theorem r58252 : OptReplay.Span certDb 58252 58253 :=
  OptReplay.advanceRup certDb 58252 [(58249,310), (44600,326), (48211,335), (7342,118), (13992,350), (56218,319), (33723,287), (32420,263), (25941,303), (7267,6), (34052,31), (37884,23), (17722,47), (45746,71), (58250,55), (13959,58), (53255,75), (1248,460), (55968,453), (2564,397), (58251,14), (46560,95), (56123,103), (25741,39), (25742,111), (21591,133), (21699,197), (17572,207), (21697,141), (7346,128), (7408,192), (7416,200), (7359,136), (34420,512)] (by decide +kernel)
private theorem r58253 : OptReplay.Span certDb 58253 58254 :=
  OptReplay.advanceRup certDb 58253 [(45746,71), (46560,95), (56123,103), (25741,39), (25742,111), (21591,133), (21699,197), (17572,207), (21697,141), (7346,128), (7408,192), (7416,200), (7359,136), (34420,512)] (by decide +kernel)
private theorem r58254 : OptReplay.Span certDb 58254 58255 :=
  OptReplay.advanceRup certDb 58254 [(45746,71), (36509,263), (17722,47), (37884,23), (56562,287), (457,295), (42216,58), (7288,62), (7308,78), (53255,75), (57271,118), (1248,460), (55968,453), (2564,397), (58253,15), (13938,38), (48807,238), (44452,111), (47637,95), (52149,103), (34094,237), (34137,150), (7434,232), (57328,159), (35889,207), (57972,167), (1237,156), (49204,133), (7377,152), (7416,200), (7381,160), (7346,128), (56616,208), (33971,185), (36579,512)] (by decide +kernel)
private theorem r58255 : OptReplay.Span certDb 58255 58256 :=
  OptReplay.advanceRup certDb 58255 [(58238,91), (49862,123), (43126,19), (55859,3), (7345,382), (47696,359), (58248,343), (58249,310), (39259,279), (44600,326), (48211,335), (58252,374), (56473,303), (36509,263), (7267,6), (34052,31), (58254,54), (56331,39), (25129,15), (13938,512)] (by decide +kernel)
private theorem r58256 : OptReplay.Span certDb 58256 58257 :=
  OptReplay.advanceRup certDb 58256 [(56081,7), (7267,262), (55476,326), (35988,310), (45534,319), (40745,335), (36509,375), (7342,118), (48139,23), (49989,14), (7272,70), (6563,63), (6553,79), (7315,58), (7324,74), (53255,512)] (by decide +kernel)
private theorem r58257 : OptReplay.Span certDb 58257 58258 :=
  OptReplay.advanceRup certDb 58257 [(31849,7), (31328,119), (7267,262), (7342,374), (40745,335), (36509,512)] (by decide +kernel)
private theorem r58258 : OptReplay.Span certDb 58258 58259 :=
  OptReplay.advanceRup certDb 58258 [(49275,255), (7416,200), (44187,177), (54502,145), (46807,217), (46806,137), (7370,150), (7427,222), (7359,140), (50442,215), (52299,174), (1252,212), (32448,239), (53574,197), (7435,232), (7408,192), (53923,512)] (by decide +kernel)
private theorem r58259 : OptReplay.Span certDb 58259 58260 :=
  OptReplay.advanceRup certDb 58259 [(50442,215), (35889,239), (57301,159), (7435,232), (7377,152), (41532,512)] (by decide +kernel)
private theorem r58260 : OptReplay.Span certDb 58260 58261 :=
  OptReplay.advanceRup certDb 58260 [(7346,128), (58258,206), (41406,240), (58259,151), (41285,214), (49241,137), (1234,148), (49928,175), (7359,140), (51582,173), (1243,512)] (by decide +kernel)
private theorem r58261 : OptReplay.Span certDb 58261 58262 :=
  OptReplay.advanceRup certDb 58261 [(51036,71), (44600,326), (755,279), (631,343), (729,303), (392,287), (47665,295), (45534,319), (40745,335), (36509,375), (3261,367), (3300,351), (7342,118), (56114,31), (48139,23), (1046,103), (1045,111), (1047,95), (56041,39), (19266,78), (40779,47), (13959,58), (56933,199), (53255,75), (38854,501), (1248,460), (55968,453), (2564,397), (58260,132), (51528,215), (1252,212), (41285,150), (964,173), (54884,157), (1243,174), (1237,158), (5827,239), (48818,512)] (by decide +kernel)
private theorem r58262 : OptReplay.Span certDb 58262 58263 :=
  OptReplay.advanceRup certDb 58262 [(51528,215), (1252,212), (41285,150), (964,173), (54884,157), (1243,174), (1237,158), (5827,239), (48818,512)] (by decide +kernel)
private theorem r58263 : OptReplay.Span certDb 58263 58264 :=
  OptReplay.advanceRup certDb 58263 [(52059,255), (17512,167), (6162,207), (7381,160), (7416,200), (53090,512)] (by decide +kernel)
private theorem r58264 : OptReplay.Span certDb 58264 58265 :=
  OptReplay.advanceRup certDb 58264 [(7435,232), (58263,159), (7377,152), (36575,185), (43183,512)] (by decide +kernel)
private theorem r58265 : OptReplay.Span certDb 58265 58266 :=
  OptReplay.advanceRup certDb 58265 [(58264,238), (35889,207), (21804,222), (7416,200), (32448,512)] (by decide +kernel)
private theorem r58266 : OptReplay.Span certDb 58266 58267 :=
  OptReplay.advanceRup certDb 58266 [(50442,215), (58265,175), (41269,206), (41406,240), (58259,512)] (by decide +kernel)
private theorem r58267 : OptReplay.Span certDb 58267 58268 :=
  OptReplay.advanceRup certDb 58267 [(58256,55), (7312,310), (44600,326), (58257,15), (58261,263), (7267,6), (1059,31), (55961,23), (34731,47), (58246,302), (34721,103), (55985,95), (44438,111), (49954,118), (55941,39), (7308,78), (632,343), (719,295), (23649,319), (512,367), (5288,287), (27625,375), (4556,359), (665,335), (40051,279), (56933,199), (13959,58), (53255,75), (38854,501), (1248,460), (2564,397), (58262,133), (7346,128), (58266,151), (41285,214), (49241,137), (1234,148), (49928,175), (7359,140), (51582,173), (1243,512)] (by decide +kernel)
private theorem r58268 : OptReplay.Span certDb 58268 58269 :=
  OptReplay.advanceRup certDb 58268 [(55859,3), (49862,123), (7270,26), (57339,51), (31686,59), (56934,75), (48884,512)] (by decide +kernel)
private theorem r58269 : OptReplay.Span certDb 58269 58270 :=
  OptReplay.advanceRup certDb 58269 [(7267,262), (755,279), (41704,327), (13944,512)] (by decide +kernel)
private theorem r58270 : OptReplay.Span certDb 58270 58271 :=
  OptReplay.advanceRup certDb 58270 [(50442,215), (910,225), (41269,206), (7391,168), (35889,239), (56654,201), (14073,512)] (by decide +kernel)
private theorem r58271 : OptReplay.Span certDb 58271 58272 :=
  OptReplay.advanceRup certDb 58271 [(58247,115), (58242,11), (58238,91), (58244,43), (43126,19), (55859,3), (56848,329), (23662,369), (25752,305), (31121,345), (38966,361), (754,281), (742,289), (658,321), (661,297), (662,273), (58255,126), (58267,383), (58269,6), (56081,55), (1059,31), (55961,23), (34731,47), (31849,15), (34721,103), (55985,95), (44438,111), (49954,118), (55941,39), (7312,310), (7308,78), (56933,199), (42037,295), (54476,375), (38459,287), (39261,279), (45557,327), (7409,192), (58262,133), (57101,303), (25333,335), (7346,128), (58246,262), (996,161), (997,145), (34704,319), (44102,359), (7381,166), (7370,150), (49959,143), (50442,215), (58270,174), (52059,255), (54337,247), (56127,207), (56128,159), (5826,239), (52201,512)] (by decide +kernel)
private theorem r58272 : OptReplay.Span certDb 58272 58273 :=
  OptReplay.advanceRup certDb 58272 [(57736,106), (58242,11), (7278,14), (46560,95), (45746,71), (29335,31), (42552,23), (31849,127), (25129,55), (56123,103), (17282,118), (25741,39), (25742,111), (54491,149), (7345,382), (7312,310), (57274,47), (21709,221), (21591,133), (17572,207), (56933,199), (1234,150), (38708,327), (58245,343), (39259,279), (1255,222), (7346,128), (7409,192), (44597,287), (23554,319), (7458,262), (21722,159), (997,145), (3322,335), (7377,152), (41281,184), (7416,200), (6179,512)] (by decide +kernel)
private theorem r58273 : OptReplay.Span certDb 58273 58274 :=
  OptReplay.advanceRup certDb 58273 [(46560,95), (42159,119), (7330,512)] (by decide +kernel)
private theorem r58274 : OptReplay.Span certDb 58274 58275 :=
  OptReplay.advanceRup certDb 58274 [(56428,311), (24431,359), (7312,54), (13971,38), (56006,512)] (by decide +kernel)
private theorem r58275 : OptReplay.Span certDb 58275 58276 :=
  OptReplay.advanceRup certDb 58275 [(7342,374), (58274,327), (53970,278), (27624,311), (52108,38), (7312,54), (56006,512)] (by decide +kernel)
private theorem r58276 : OptReplay.Span certDb 58276 58277 :=
  OptReplay.advanceRup certDb 58276 [(682,327), (42306,311), (42320,367), (44593,319), (45590,295), (56495,383), (19512,375), (53905,512)] (by decide +kernel)
private theorem r58277 : OptReplay.Span certDb 58277 58278 :=
  OptReplay.advanceRup certDb 58277 [(49862,123), (55859,3), (7270,26), (58238,91), (58244,43), (57736,106), (58247,115), (58166,363), (38966,361), (7520,490), (58242,11), (1257,484), (43126,19), (690,259), (57276,371), (23548,267), (58169,315), (7492,298), (56663,331), (56848,329), (754,281), (25752,305), (658,321), (24629,339), (58271,271), (7278,14), (46560,95), (58272,7), (7267,262), (50255,47), (58273,126), (55984,31), (56020,111), (58275,118), (48139,23), (56702,54), (1081,103), (56041,39), (56933,199), (7272,70), (6563,63), (58262,133), (6553,79), (53877,255), (33588,247), (7346,128), (13952,350), (58276,279), (13944,326), (45477,383), (56487,310), (56474,287), (33780,303), (13979,512)] (by decide +kernel)
private theorem r58278 : OptReplay.Span certDb 58278 58279 :=
  OptReplay.advanceRup certDb 58278 [(38791,71), (1080,111), (54499,31), (37002,79), (1048,127), (1086,55), (13952,350), (7345,382), (7312,310), (384,343), (383,359), (391,303), (3322,335), (46388,58), (38637,74), (50452,512)] (by decide +kernel)
private theorem r58279 : OptReplay.Span certDb 58279 58280 :=
  OptReplay.advanceRup certDb 58279 [(7342,374), (7278,14), (46560,95), (55789,23), (23625,383), (27624,279), (7345,126), (36157,55), (33537,31), (48800,79), (38355,111), (13952,350), (16573,366), (3758,319), (23497,335), (13959,58), (7324,74), (53255,512)] (by decide +kernel)
private theorem r58280 : OptReplay.Span certDb 58280 58281 :=
  OptReplay.advanceRup certDb 58280 [(7278,14), (25334,7), (7267,262), (58278,119), (7342,374), (58279,311), (7312,54), (1168,79), (33951,31), (56006,39), (13952,350), (13971,358), (52108,279), (22272,512)] (by decide +kernel)
private theorem r58281 : OptReplay.Span certDb 58281 58282 :=
  OptReplay.advanceRup certDb 58281 [(36509,334), (3779,359), (40745,311), (32220,383), (13971,38), (7345,126), (55993,512)] (by decide +kernel)
private theorem r58282 : OptReplay.Span certDb 58282 58283 :=
  OptReplay.advanceRup certDb 58282 [(7342,374), (58281,263), (7267,6), (25334,15), (55990,39), (26813,127), (13938,302), (7345,382), (34107,311), (56628,512)] (by decide +kernel)
private theorem r58283 : OptReplay.Span certDb 58283 58284 :=
  OptReplay.advanceRup certDb 58283 [(38362,507), (58166,363), (46540,395), (23548,267), (7460,264), (38966,361), (7520,490), (23233,459), (23230,419), (34250,443), (58169,315), (7492,298), (56663,331), (690,259), (34378,449), (25752,305), (31121,345), (99,483), (100,403), (27828,475), (46542,450), (7516,346), (45723,389), (53663,404), (56026,291), (4872,283), (48466,354), (41778,469), (57276,371), (1251,82), (57287,34), (55859,3), (43126,19), (49862,123), (45719,99), (7270,26), (57710,421), (57339,51), (58238,91), (1254,476), (48897,428), (57439,493), (33496,509), (58244,43), (57736,106), (58242,11), (58247,115), (58268,67), (58277,86), (58280,270), (58282,118), (37002,79), (1048,127), (38393,7), (1086,55), (7345,382), (7267,262), (7312,310), (45534,319), (3322,335), (755,279), (7324,74), (42026,59), (7315,62), (13959,30), (50000,512)] (by decide +kernel)
private theorem r58284 : OptReplay.Span certDb 58284 58285 :=
  OptReplay.advanceRup certDb 58284 [(58232,467), (46540,395), (662,273), (26552,377), (58226,393), (690,259), (24629,339), (23548,267), (58166,363), (7460,264), (25752,305), (754,281), (38966,361), (56848,329), (31121,345), (7471,312), (21379,432), (23662,369), (31077,465), (346,409), (123,497), (58235,426), (38362,507), (58237,379), (7524,504), (1748,385), (23002,489), (52816,473), (7520,490), (23233,459), (58283,499), (32572,411), (7522,370), (16835,346), (7476,282), (4024,512)] (by decide +kernel)
private theorem r58285 : OptReplay.Span certDb 58285 58286 :=
  OptReplay.advanceRup certDb 58285 [(31148,465), (2830,425), (21391,512)] (by decide +kernel)
private theorem r58286 : OptReplay.Span certDb 58286 58287 :=
  OptReplay.advanceRup certDb 58286 [(7522,498), (35353,419), (7478,416), (58285,473), (7516,474), (27828,491), (7520,488), (162,425), (25953,504), (1650,465), (21391,512)] (by decide +kernel)
private theorem r58287 : OptReplay.Span certDb 58287 58288 :=
  OptReplay.advanceRup certDb 58287 [(21385,426), (25752,305), (742,289), (754,281), (38966,361), (56848,329), (31121,345), (23662,369), (7508,456), (58286,496), (121,465), (2109,473), (23591,489), (21391,424), (7516,474), (2142,417), (58203,512)] (by decide +kernel)
private theorem r58288 : OptReplay.Span certDb 58288 58289 :=
  OptReplay.advanceRup certDb 58288 [(662,273), (7471,280), (31121,345), (7516,474), (58212,496), (2142,417), (49341,408), (7551,448), (3077,512)] (by decide +kernel)
private theorem r58289 : OptReplay.Span certDb 58289 58290 :=
  OptReplay.advanceRup certDb 58289 [(58284,306), (52141,266), (46256,315), (7500,442), (535,363), (54876,378), (53156,299), (56173,331), (486,371), (4869,347), (24629,339), (58288,472), (2109,497), (2830,417), (7522,498), (38890,482), (2008,512)] (by decide +kernel)
private theorem r58290 : OptReplay.Span certDb 58290 58291 :=
  OptReplay.advanceRup certDb 58290 [(662,273), (24629,339), (58232,467), (58284,306), (4869,347), (486,371), (52141,266), (56173,331), (53156,299), (56169,291), (535,363), (58287,265), (23662,369), (7461,360), (45765,353), (4473,313), (7508,456), (21385,426), (54876,378), (46256,315), (58226,393), (31121,345), (7471,280), (42281,441), (58289,425), (7526,416), (21391,464), (58285,473), (45417,497), (7516,474), (58212,512)] (by decide +kernel)
private theorem r58291 : OptReplay.Span certDb 58291 58292 :=
  OptReplay.advanceRup certDb 58291 [(56614,441), (45417,497), (276,425), (58197,512)] (by decide +kernel)
private theorem r58292 : OptReplay.Span certDb 58292 58293 :=
  OptReplay.advanceRup certDb 58292 [(46540,395), (7526,416), (14086,418), (58197,496), (50412,504), (50316,512)] (by decide +kernel)
private theorem r58293 : OptReplay.Span certDb 58293 58294 :=
  OptReplay.advanceRup certDb 58293 [(24629,339), (58232,467), (58284,306), (4869,347), (486,371), (52141,266), (56173,331), (53156,299), (56169,291), (535,363), (58287,265), (21385,426), (22389,507), (49438,355), (46256,315), (724,283), (46540,395), (661,297), (662,273), (58226,393), (690,259), (23662,369), (7508,456), (7461,360), (4473,313), (45765,353), (58290,304), (5063,289), (5065,281), (58291,465), (58292,424), (3083,441), (7500,442), (38360,419), (7478,416), (46269,409), (2653,481), (7476,410), (7518,482), (34672,512)] (by decide +kernel)
private theorem r58294 : OptReplay.Span certDb 58294 58295 :=
  OptReplay.advanceRup certDb 58294 [(616,345), (162,489), (39970,416), (7520,490), (3092,409), (2830,473), (58211,475), (7516,512)] (by decide +kernel)
private theorem r58295 : OptReplay.Span certDb 58295 58296 :=
  OptReplay.advanceRup certDb 58295 [(23672,361), (38038,289), (46540,395), (58294,425), (14086,418), (23230,491), (53806,411), (7520,488), (7476,408), (2444,512)] (by decide +kernel)
private theorem r58296 : OptReplay.Span certDb 58296 58297 :=
  OptReplay.advanceRup certDb 58296 [(7526,416), (34100,512)] (by decide +kernel)
private theorem r58297 : OptReplay.Span certDb 58297 58298 :=
  OptReplay.advanceRup certDb 58297 [(2468,489), (21861,512)] (by decide +kernel)
private theorem r58298 : OptReplay.Span certDb 58298 58299 :=
  OptReplay.advanceRup certDb 58298 [(58296,424), (50023,449), (31174,505), (58297,409), (7476,410), (7528,480), (14096,474), (2365,491), (2413,489), (7520,512)] (by decide +kernel)
private theorem r58299 : OptReplay.Span certDb 58299 58300 :=
  OptReplay.advanceRup certDb 58299 [(23672,361), (38038,289), (616,345), (46540,395), (58298,417), (7478,418), (39970,488), (53806,411), (22898,409), (7476,512)] (by decide +kernel)
private theorem r58300 : OptReplay.Span certDb 58300 58301 :=
  OptReplay.advanceRup certDb 58300 [(7526,424), (39970,488), (56640,512)] (by decide +kernel)
private theorem r58301 : OptReplay.Span certDb 58301 58302 :=
  OptReplay.advanceRup certDb 58301 [(58284,306), (52141,266), (535,363), (54876,378), (56169,291), (53156,299), (46256,315), (56173,331), (724,283), (486,371), (4869,347), (58232,467), (46540,395), (661,297), (26552,377), (58226,393), (690,259), (24629,339), (22389,507), (21385,426), (58287,265), (58293,328), (36069,305), (31834,368), (38038,289), (49931,312), (47251,281), (23672,361), (58295,457), (58299,464), (56614,441), (277,449), (58300,416), (2648,481), (7566,488), (24147,418), (56582,505), (56755,425), (23230,491), (38360,443), (16812,512)] (by decide +kernel)
private theorem r58302 : OptReplay.Span certDb 58302 58303 :=
  OptReplay.advanceRup certDb 58302 [(50023,449), (661,297), (26552,377), (56614,441), (2648,481), (7566,488), (56582,505), (56755,425), (7488,426), (38362,507), (39800,443), (23233,491), (16812,360), (7500,312), (4473,512)] (by decide +kernel)
private theorem r58303 : OptReplay.Span certDb 58303 58304 :=
  OptReplay.advanceRup certDb 58303 [(37976,426), (23233,491), (39800,443), (7520,360), (7500,312), (4473,512)] (by decide +kernel)
private theorem r58304 : OptReplay.Span certDb 58304 58305 :=
  OptReplay.advanceRup certDb 58304 [(50023,449), (58302,465), (58296,424), (31174,505), (58297,409), (337,441), (7528,480), (116,497), (2413,489), (58303,506), (22399,402), (52750,312), (5061,281), (4473,361), (7476,410), (7520,490), (56176,512)] (by decide +kernel)
private theorem r58305 : OptReplay.Span certDb 58305 58306 :=
  OptReplay.advanceRup certDb 58305 [(22399,402), (46540,395), (661,297), (26552,377), (23661,345), (7490,312), (7520,490), (5061,281), (34250,443), (56176,411), (148,483), (24647,499), (31772,475), (7476,408), (7516,472), (40238,465), (36610,505), (2119,497), (58227,512)] (by decide +kernel)
private theorem r58306 : OptReplay.Span certDb 58306 58307 :=
  OptReplay.advanceRup certDb 58306 [(46540,395), (34250,443), (148,483), (24647,499), (7500,440), (14110,472), (7522,496), (25217,512)] (by decide +kernel)
private theorem r58307 : OptReplay.Span certDb 58307 58308 :=
  OptReplay.advanceRup certDb 58307 [(312,449), (19348,512)] (by decide +kernel)
private theorem r58308 : OptReplay.Span certDb 58308 58309 :=
  OptReplay.advanceRup certDb 58308 [(39962,369), (31834,329), (661,297), (123,433), (121,465), (21412,304), (42310,344), (5065,281), (58307,441), (7500,442), (2608,483), (56245,411), (32076,480), (7476,408), (2664,449), (40589,472), (2119,512)] (by decide +kernel)
private theorem r58309 : OptReplay.Span certDb 58309 58310 :=
  OptReplay.advanceRup certDb 58309 [(58304,417), (7526,424), (658,321), (23485,451), (22399,402), (28597,418), (38362,427), (58305,360), (38966,265), (4473,313), (45765,353), (39962,369), (58306,491), (58308,497), (52750,440), (7522,498), (36766,304), (41934,409), (56280,411), (5065,281), (7476,512)] (by decide +kernel)
private theorem r58310 : OptReplay.Span certDb 58310 58311 :=
  OptReplay.advanceRup certDb 58310 [(58304,417), (58309,507), (23233,491), (32645,419), (58303,440), (7520,360), (7478,288), (58307,497), (4473,313), (5063,305), (36766,512)] (by decide +kernel)
private theorem r58311 : OptReplay.Span certDb 58311 58312 :=
  OptReplay.advanceRup certDb 58311 [(7500,442), (52750,403), (19934,512)] (by decide +kernel)
private theorem r58312 : OptReplay.Span certDb 58312 58313 :=
  OptReplay.advanceRup certDb 58312 [(46540,395), (58304,417), (7526,424), (58310,488), (27702,441), (56044,449), (56582,505), (23533,497), (56640,465), (2468,409), (58311,312), (5061,281), (38043,289), (7476,410), (7478,418), (2046,499), (55994,475), (56045,483), (58227,512)] (by decide +kernel)
private theorem r58313 : OptReplay.Span certDb 58313 58314 :=
  OptReplay.advanceRup certDb 58313 [(162,425), (2444,409), (7526,416), (7476,410), (2428,473), (55994,475), (7516,512)] (by decide +kernel)
private theorem r58314 : OptReplay.Span certDb 58314 58315 :=
  OptReplay.advanceRup certDb 58314 [(661,297), (38362,427), (58305,425), (7488,512)] (by decide +kernel)
private theorem r58315 : OptReplay.Span certDb 58315 58316 :=
  OptReplay.advanceRup certDb 58315 [(5061,281), (4473,361), (23661,345), (58313,489), (7520,490), (37270,418), (58314,507), (23230,512)] (by decide +kernel)
private theorem r58316 : OptReplay.Span certDb 58316 58317 :=
  OptReplay.advanceRup certDb 58316 [(38043,289), (46540,395), (32645,419), (58303,440), (7478,416), (23311,424), (337,512)] (by decide +kernel)
private theorem r58317 : OptReplay.Span certDb 58317 58318 :=
  OptReplay.advanceRup certDb 58317 [(48700,353), (661,297), (22399,402), (38362,427), (7488,424), (3083,441), (7500,442), (58311,496), (2608,483), (23608,481), (7518,512)] (by decide +kernel)
private theorem r58318 : OptReplay.Span certDb 58318 58319 :=
  OptReplay.advanceRup certDb 58318 [(58232,467), (58284,306), (486,371), (52141,266), (46256,315), (49438,355), (53156,299), (58301,458), (24629,339), (690,259), (58226,393), (4869,347), (724,283), (56173,331), (56169,291), (535,363), (58312,456), (58315,313), (58317,507), (26552,377), (661,297), (7490,360), (54876,378), (58303,440), (58316,280), (57117,416), (58307,497), (5065,305), (40833,288), (56201,345), (58212,475), (25621,473), (7516,512)] (by decide +kernel)
private theorem r58319 : OptReplay.Span certDb 58319 58320 :=
  OptReplay.advanceRup certDb 58319 [(58284,306), (52141,266), (535,363), (56169,291), (53156,299), (49438,355), (46256,315), (56173,331), (724,283), (486,371), (4869,347), (58232,467), (58226,393), (690,259), (24629,339), (58301,458), (58312,456), (58315,313), (58317,507), (37976,426), (39800,443), (58318,488), (7500,440), (27702,512)] (by decide +kernel)
private theorem r58320 : OptReplay.Span certDb 58320 58321 :=
  OptReplay.advanceRup certDb 58320 [(22862,432), (27702,441), (123,497), (58311,512)] (by decide +kernel)
private theorem r58321 : OptReplay.Span certDb 58321 58322 :=
  OptReplay.advanceRup certDb 58321 [(58320,489), (23194,433), (58311,496), (19137,424), (58100,512)] (by decide +kernel)
private theorem r58322 : OptReplay.Span certDb 58322 58323 :=
  OptReplay.advanceRup certDb 58322 [(48700,353), (658,321), (58321,440), (45020,417), (42327,456), (34703,481), (39209,473), (7518,482), (28486,451), (58175,402), (2608,443), (14110,512)] (by decide +kernel)
private theorem r58323 : OptReplay.Span certDb 58323 58324 :=
  OptReplay.advanceRup certDb 58323 [(39209,473), (39962,369), (31834,329), (48700,353), (658,321), (45020,417), (34703,481), (42281,304), (7518,482), (5063,289), (28486,451), (7478,418), (14110,442), (38360,512)] (by decide +kernel)
private theorem r58324 : OptReplay.Span certDb 58324 58325 :=
  OptReplay.advanceRup certDb 58324 [(39962,369), (48700,353), (31834,329), (58322,459), (21385,426), (7508,456), (39209,473), (58323,441), (55861,416), (19090,481), (49091,497), (7518,482), (52750,403), (58175,512)] (by decide +kernel)
private theorem r58325 : OptReplay.Span certDb 58325 58326 :=
  OptReplay.advanceRup certDb 58325 [(53806,419), (7478,416), (51991,504), (34599,456), (56472,489), (41570,473), (7520,490), (7516,474), (2365,512)] (by decide +kernel)
private theorem r58326 : OptReplay.Span certDb 58326 58327 :=
  OptReplay.advanceRup certDb 58326 [(690,259), (24629,339), (661,297), (58232,467), (58284,306), (52141,266), (4869,347), (486,371), (724,283), (56173,331), (46256,315), (49438,355), (53156,299), (56169,291), (535,363), (58319,384), (370,409), (58324,312), (5061,281), (4473,361), (38043,289), (7476,410), (23661,345), (58325,427), (37976,506), (21385,458), (7488,424), (58314,488), (56155,433), (22862,512)] (by decide +kernel)
private theorem r58327 : OptReplay.Span certDb 58327 58328 :=
  OptReplay.advanceRup certDb 58327 [(34562,321), (27317,451), (22862,432), (2446,457), (56582,505), (123,497), (56155,425), (23350,417), (49427,490), (7522,368), (7488,296), (148,483), (50174,328), (39863,512)] (by decide +kernel)
private theorem r58328 : OptReplay.Span certDb 58328 58329 :=
  OptReplay.advanceRup certDb 58328 [(34717,481), (7488,296), (7518,352), (4925,345), (29729,329), (25748,512)] (by decide +kernel)
private theorem r58329 : OptReplay.Span certDb 58329 58330 :=
  OptReplay.advanceRup certDb 58329 [(52141,266), (54876,378), (56169,291), (486,371), (34747,475), (46324,264), (56151,353), (25752,305), (20028,512)] (by decide +kernel)
private theorem r58330 : OptReplay.Span certDb 58330 58331 :=
  OptReplay.advanceRup certDb 58330 [(58326,337), (24629,339), (27696,465), (7510,466), (20036,361), (19984,499), (27415,427), (21868,507), (370,409), (52141,266), (486,371), (56173,331), (46256,315), (49438,355), (53156,299), (56169,291), (535,363), (58327,489), (7520,490), (148,483), (58328,424), (35701,505), (357,417), (58100,497), (24416,457), (19094,441), (7522,368), (32225,345), (50174,328), (58329,288), (33574,512)] (by decide +kernel)
private theorem r58331 : OptReplay.Span certDb 58331 58332 :=
  OptReplay.advanceRup certDb 58331 [(27696,465), (35701,505), (58100,497), (26702,480), (7570,472), (33520,489), (23723,433), (7520,490), (39819,394), (25214,512)] (by decide +kernel)
private theorem r58332 : OptReplay.Span certDb 58332 58333 :=
  OptReplay.advanceRup certDb 58332 [(48788,377), (24653,273), (738,297), (58231,512)] (by decide +kernel)
private theorem r58333 : OptReplay.Span certDb 58333 58334 :=
  OptReplay.advanceRup certDb 58333 [(34562,321), (27415,427), (27317,451), (21868,507), (56663,331), (3597,379), (14123,354), (7524,376), (568,291), (31740,368), (3625,289), (7478,512)] (by decide +kernel)
private theorem r58334 : OptReplay.Span certDb 58334 58335 :=
  OptReplay.advanceRup certDb 58334 [(34562,321), (58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (21868,507), (58226,393), (19967,403), (20036,361), (58330,307), (23548,267), (58166,363), (58169,315), (58331,425), (34717,481), (58332,265), (7460,394), (49155,419), (25214,491), (7520,488), (22862,432), (2446,457), (56582,505), (123,497), (23350,417), (58333,299), (7491,330), (7488,296), (4044,371), (5283,273), (14097,512)] (by decide +kernel)
private theorem r58335 : OptReplay.Span certDb 58335 58336 :=
  OptReplay.advanceRup certDb 58335 [(34562,321), (58326,337), (24629,339), (27696,465), (7510,466), (21868,507), (370,409), (445,377), (21890,281), (48300,305), (7476,282), (724,307), (5242,291), (58166,363), (21379,432), (31768,298), (1748,505), (3597,379), (7524,512)] (by decide +kernel)
private theorem r58336 : OptReplay.Span certDb 58336 58337 :=
  OptReplay.advanceRup certDb 58336 [(58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (21868,507), (123,497), (23194,488), (24416,457), (56155,425), (7488,298), (53156,307), (56663,331), (3597,379), (32587,304), (7524,376), (35985,512)] (by decide +kernel)
private theorem r58337 : OptReplay.Span certDb 58337 58338 :=
  OptReplay.advanceRup certDb 58337 [(53156,307), (3597,379), (21379,304), (7524,376), (35985,512)] (by decide +kernel)
private theorem r58338 : OptReplay.Span certDb 58338 58339 :=
  OptReplay.advanceRup certDb 58338 [(58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (21868,507), (23548,267), (58166,363), (21379,304), (58169,315), (45027,376), (35985,512)] (by decide +kernel)
private theorem r58339 : OptReplay.Span certDb 58339 58340 :=
  OptReplay.advanceRup certDb 58339 [(58326,337), (24629,339), (27696,465), (7510,466), (21868,507), (370,409), (58336,433), (58337,299), (58338,306), (52141,266), (724,283), (46256,315), (535,363), (7476,280), (48460,376), (446,512)] (by decide +kernel)
private theorem r58340 : OptReplay.Span certDb 58340 58341 :=
  OptReplay.advanceRup certDb 58340 [(58334,459), (58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (21868,507), (58335,297), (58339,504), (1748,433), (56152,441), (35701,425), (22862,489), (7488,298), (45399,267), (53156,307), (49426,363), (58169,315), (21379,304), (14116,376), (35985,512)] (by decide +kernel)
private theorem r58341 : OptReplay.Span certDb 58341 58342 :=
  OptReplay.advanceRup certDb 58341 [(58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (58226,393), (1748,433), (35701,425), (7488,298), (45399,267), (53156,307), (7460,264), (21379,304), (25752,512)] (by decide +kernel)
private theorem r58342 : OptReplay.Span certDb 58342 58343 :=
  OptReplay.advanceRup certDb 58342 [(58340,410), (38363,395), (58334,459), (58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (21868,507), (370,409), (58226,393), (58341,505), (51991,417), (58336,433), (39819,306), (58337,299), (52141,266), (486,371), (724,283), (56173,331), (46256,315), (56169,291), (7488,424), (535,363), (48460,376), (58100,497), (48788,265), (35985,305), (32449,345), (34914,353), (24416,457), (21390,482), (14096,474), (56258,512)] (by decide +kernel)
private theorem r58343 : OptReplay.Span certDb 58343 58344 :=
  OptReplay.advanceRup certDb 58343 [(370,409), (58100,497), (45026,457), (21390,482), (38552,474), (56258,512)] (by decide +kernel)
private theorem r58344 : OptReplay.Span certDb 58344 58345 :=
  OptReplay.advanceRup certDb 58344 [(370,409), (7516,472), (38552,456), (39209,512)] (by decide +kernel)
private theorem r58345 : OptReplay.Span certDb 58345 58346 :=
  OptReplay.advanceRup certDb 58345 [(58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (58226,393), (690,259), (34562,321), (58340,410), (38363,395), (58342,296), (445,377), (738,265), (21890,281), (48300,305), (57295,361), (4925,345), (5283,273), (7460,266), (7511,368), (24300,353), (25076,283), (488,371), (4874,347), (535,363), (23548,306), (45399,299), (31147,378), (23805,291), (56173,331), (49438,355), (58344,474), (56258,483), (58328,424), (357,417), (58343,512)] (by decide +kernel)
private theorem r58346 : OptReplay.Span certDb 58346 58347 :=
  OptReplay.advanceRup certDb 58346 [(40363,497), (48799,417), (34717,424), (33520,489), (56147,457), (36766,512)] (by decide +kernel)
private theorem r58347 : OptReplay.Span certDb 58347 58348 :=
  OptReplay.advanceRup certDb 58347 [(52141,266), (535,363), (54876,378), (56169,291), (49438,355), (56173,331), (486,371), (58345,313), (24052,329), (737,289), (27696,465), (58326,337), (7480,320), (25748,353), (42072,305), (58346,481), (26702,425), (7518,482), (49306,458), (148,512)] (by decide +kernel)
private theorem r58348 : OptReplay.Span certDb 58348 58349 :=
  OptReplay.advanceRup certDb 58348 [(27696,465), (7510,466), (27415,427), (27317,451), (21868,507), (48803,443), (56258,475), (56045,459), (56335,499), (7500,440), (7508,456), (56152,505), (39209,473), (16833,512)] (by decide +kernel)
private theorem r58349 : OptReplay.Span certDb 58349 58350 :=
  OptReplay.advanceRup certDb 58349 [(26481,449), (7508,456), (2446,489), (53131,480), (34717,424), (56147,512)] (by decide +kernel)
private theorem r58350 : OptReplay.Span certDb 58350 58351 :=
  OptReplay.advanceRup certDb 58350 [(52141,266), (535,363), (56169,291), (49438,355), (46256,315), (56173,331), (724,283), (486,371), (4869,347), (58345,313), (24052,329), (445,377), (58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (27317,451), (370,409), (28552,490), (58347,344), (28468,321), (39996,369), (21890,281), (7476,410), (58348,483), (58349,458), (19984,499), (56107,443), (7522,496), (7500,440), (2155,417), (56517,505), (56826,473), (49452,512)] (by decide +kernel)
private theorem r58351 : OptReplay.Span certDb 58351 58352 :=
  OptReplay.advanceRup certDb 58351 [(58345,313), (24052,329), (737,289), (27696,465), (370,409), (58326,337), (52141,266), (486,371), (724,283), (56173,331), (56169,291), (54876,378), (535,363), (58350,394), (38363,411), (46595,403), (7476,280), (5313,305), (57295,361), (58346,481), (57269,345), (26702,425), (58347,491), (49306,458), (7520,488), (23570,419), (2446,457), (7478,416), (34599,512)] (by decide +kernel)
private theorem r58352 : OptReplay.Span certDb 58352 58353 :=
  OptReplay.advanceRup certDb 58352 [(58226,393), (58326,337), (58345,313), (47029,265), (58351,307), (23548,267), (7460,394), (46595,403), (38363,411), (24052,329), (737,289), (24629,339), (27696,465), (7510,466), (370,409), (1748,433), (61,481), (35702,473), (21379,304), (37446,360), (5313,281), (4091,369), (7476,282), (56879,355), (4872,347), (14098,458), (19984,499), (32635,419), (14107,512)] (by decide +kernel)
private theorem r58353 : OptReplay.Span certDb 58353 58354 :=
  OptReplay.advanceRup certDb 58353 [(58326,337), (58345,313), (47029,265), (24629,339), (27696,465), (7510,466), (21868,507), (370,409), (58226,393), (445,377), (24052,329), (58351,307), (23548,267), (58169,315), (7460,394), (38363,411), (46595,403), (58352,505), (7524,378), (3597,299), (56896,371), (57684,283), (7476,280), (5313,305), (753,273), (57295,361), (21379,432), (123,497), (23194,488), (14097,490), (56155,425), (25214,459), (21391,512)] (by decide +kernel)
private theorem r58354 : OptReplay.Span certDb 58354 58355 :=
  OptReplay.advanceRup certDb 58354 [(1748,433), (19995,376), (21379,304), (35985,512)] (by decide +kernel)
private theorem r58355 : OptReplay.Span certDb 58355 58356 :=
  OptReplay.advanceRup certDb 58355 [(24629,339), (27696,465), (7510,466), (21868,507), (48460,298), (7524,378), (3597,512)] (by decide +kernel)
private theorem r58356 : OptReplay.Span certDb 58356 58357 :=
  OptReplay.advanceRup certDb 58356 [(58353,297), (34915,321), (58326,337), (58345,313), (47029,265), (24629,339), (27696,465), (7510,466), (27415,427), (27317,451), (21868,507), (370,409), (58226,393), (690,259), (23548,267), (58166,363), (58169,315), (7460,394), (38363,411), (41460,482), (46595,403), (58354,505), (58339,458), (34747,475), (19984,499), (148,491), (58355,376), (35985,305), (31172,328), (32449,345), (49485,361), (446,281), (21379,432), (36496,369), (7520,488), (7476,282), (123,497), (14128,378), (7522,370), (2446,457), (56609,331), (49449,512)] (by decide +kernel)
private theorem r58357 : OptReplay.Span certDb 58357 58358 :=
  OptReplay.advanceRup certDb 58357 [(58326,337), (24629,339), (27696,465), (7510,466), (27415,427), (58345,313), (58353,297), (58356,306), (52141,266), (486,371), (56173,331), (46256,315), (53156,299), (56169,291), (535,363), (7488,424), (48460,376), (26702,480), (35985,305), (58346,512)] (by decide +kernel)
private theorem r58358 : OptReplay.Span certDb 58358 58359 :=
  OptReplay.advanceRup certDb 58358 [(34747,475), (19984,499), (7516,472), (7522,496), (2109,457), (2119,409), (38552,512)] (by decide +kernel)
private theorem r58359 : OptReplay.Span certDb 58359 58360 :=
  OptReplay.advanceRup certDb 58359 [(7476,410), (58307,441), (23608,457), (7500,442), (38552,474), (27289,512)] (by decide +kernel)
private theorem r58360 : OptReplay.Span certDb 58360 58361 :=
  OptReplay.advanceRup certDb 58360 [(52141,266), (46256,315), (56173,331), (724,283), (486,371), (58226,393), (7476,410), (38363,395), (27421,418), (58359,497), (7570,472), (7522,498), (103,475), (102,483), (24058,417), (38890,512)] (by decide +kernel)
private theorem r58361 : OptReplay.Span certDb 58361 58362 :=
  OptReplay.advanceRup certDb 58361 [(2468,489), (198,457), (56676,472), (22543,417), (36766,496), (2119,512)] (by decide +kernel)
private theorem r58362 : OptReplay.Span certDb 58362 58363 :=
  OptReplay.advanceRup certDb 58362 [(34914,353), (32449,345), (48788,265), (52141,266), (535,363), (56169,291), (46256,315), (56173,331), (724,283), (486,371), (58357,385), (58226,393), (58361,409), (7476,410), (58359,497), (58360,504), (27421,418), (7522,498), (67,441), (25311,443), (7500,512)] (by decide +kernel)
private theorem r58363 : OptReplay.Span certDb 58363 58364 :=
  OptReplay.advanceRup certDb 58363 [(56743,473), (56755,489), (7518,482), (7516,474), (7520,490), (25190,512)] (by decide +kernel)
private theorem r58364 : OptReplay.Span certDb 58364 58365 :=
  OptReplay.advanceRup certDb 58364 [(32449,345), (48788,265), (52141,266), (535,363), (56169,291), (46256,315), (56173,331), (724,283), (486,371), (58357,385), (58226,393), (36496,369), (58361,409), (58362,464), (58359,497), (56257,457), (2648,417), (56640,489), (36766,512)] (by decide +kernel)
private theorem r58365 : OptReplay.Span certDb 58365 58366 :=
  OptReplay.advanceRup certDb 58365 [(56257,457), (121,497), (2648,417), (56640,489), (40238,409), (38552,474), (21390,482), (7478,418), (2590,512)] (by decide +kernel)
private theorem r58366 : OptReplay.Span certDb 58366 58367 :=
  OptReplay.advanceRup certDb 58366 [(34914,353), (32449,345), (48788,265), (52141,266), (535,363), (54876,378), (58326,337), (58215,281), (56169,291), (56173,331), (724,283), (486,371), (4869,347), (58357,385), (58226,393), (21868,507), (58364,312), (23674,368), (3626,273), (3625,289), (58365,465), (49416,402), (46595,395), (56424,483), (45022,475), (7516,472), (24058,417), (21390,496), (23608,457), (2119,409), (38552,512)] (by decide +kernel)
private theorem r58367 : OptReplay.Span certDb 58367 58368 :=
  OptReplay.advanceRup certDb 58367 [(49485,361), (34914,353), (32449,345), (48788,265), (58326,337), (7489,328), (52141,266), (535,363), (54876,378), (34915,321), (58215,281), (56169,291), (53156,299), (49438,355), (56173,331), (724,283), (486,371), (4869,347), (58226,393), (24629,339), (27317,451), (7488,424), (58363,480), (58366,467), (7510,464), (21381,402), (56257,457), (121,497), (2648,417), (56640,489), (48463,288), (36766,312), (3625,369), (23674,512)] (by decide +kernel)
private theorem r58368 : OptReplay.Span certDb 58368 58369 :=
  OptReplay.advanceRup certDb 58368 [(121,497), (22361,424), (2648,417), (48463,403), (21390,482), (58175,512)] (by decide +kernel)
private theorem r58369 : OptReplay.Span certDb 58369 58370 :=
  OptReplay.advanceRup certDb 58369 [(38362,507), (55921,395), (27415,467), (49485,361), (34914,353), (32449,345), (48788,265), (23674,368), (3625,289), (58368,481), (7518,482), (28486,451), (58175,402), (48463,425), (23302,418), (23230,491), (53806,411), (7520,488), (14123,456), (7476,408), (2444,512)] (by decide +kernel)
private theorem r58370 : OptReplay.Span certDb 58370 58371 :=
  OptReplay.advanceRup certDb 58370 [(58326,337), (7489,328), (52141,266), (535,363), (54876,378), (34915,321), (58215,281), (56169,291), (53156,299), (49438,355), (46256,315), (56173,331), (724,283), (486,371), (58357,385), (58226,393), (690,259), (24629,339), (34914,353), (49485,361), (58367,426), (27415,467), (7510,464), (56614,441), (121,497), (58369,313), (36496,369), (7500,442), (7522,498), (34250,491), (38360,419), (2008,483), (7520,488), (53660,416), (7518,480), (2413,512)] (by decide +kernel)
private theorem r58371 : OptReplay.Span certDb 58371 58372 :=
  OptReplay.advanceRup certDb 58371 [(52762,361), (53660,482), (7520,490), (58175,402), (2352,512)] (by decide +kernel)
private theorem r58372 : OptReplay.Span certDb 58372 58373 :=
  OptReplay.advanceRup certDb 58372 [(280,433), (121,497), (22361,424), (56257,457), (2648,417), (56640,489), (40238,409), (7476,410), (58371,418), (38359,402), (2622,483), (41424,491), (2809,475), (33571,345), (48381,265), (38552,512)] (by decide +kernel)
private theorem r58373 : OptReplay.Span certDb 58373 58374 :=
  OptReplay.advanceRup certDb 58373 [(277,449), (58226,393), (56614,441), (52141,266), (54876,378), (53156,299), (24629,339), (40238,409), (7566,456), (45764,425), (49319,427), (7488,512)] (by decide +kernel)
private theorem r58374 : OptReplay.Span certDb 58374 58375 :=
  OptReplay.advanceRup certDb 58374 [(58326,337), (7489,328), (58370,377), (20215,368), (52141,266), (535,363), (54876,378), (34915,321), (58215,281), (56169,291), (53156,299), (56173,331), (724,283), (486,371), (4869,347), (58226,393), (24629,339), (7510,464), (121,497), (280,433), (58372,481), (7550,416), (58373,488), (56755,425), (2428,473), (7488,426), (14127,506), (38362,512)] (by decide +kernel)
private theorem r58375 : OptReplay.Span certDb 58375 58376 :=
  OptReplay.advanceRup certDb 58375 [(56743,473), (7528,408), (40589,512)] (by decide +kernel)
private theorem r58376 : OptReplay.Span certDb 58376 58377 :=
  OptReplay.advanceRup certDb 58376 [(56676,409), (7570,496), (49341,512)] (by decide +kernel)
private theorem r58377 : OptReplay.Span certDb 58377 58378 :=
  OptReplay.advanceRup certDb 58377 [(53156,299), (58374,466), (27415,427), (7488,424), (337,417), (58357,385), (52141,266), (535,363), (58370,377), (46256,315), (21868,507), (49413,449), (32466,505), (58375,480), (2652,457), (48462,465), (58376,472), (30569,409), (20030,497), (58326,337), (7489,328), (20215,368), (54876,378), (34915,321), (58215,281), (56169,291), (56173,331), (724,283), (486,371), (34251,273), (38890,352), (33571,345), (58231,402), (56151,265), (38552,474), (45022,512)] (by decide +kernel)
private theorem r58378 : OptReplay.Span certDb 58378 58379 :=
  OptReplay.advanceRup certDb 58378 [(52141,266), (535,363), (54876,378), (34915,321), (58326,337), (58215,281), (724,283), (53156,299), (58374,466), (27415,427), (7488,424), (21868,507), (58370,377), (46256,315), (48462,465), (32466,505), (58357,385), (49413,449), (58375,480), (58376,472), (30569,409), (7476,410), (38363,395), (27317,451), (7489,328), (49931,312), (56173,331), (690,259), (24629,339), (2652,457), (58377,482), (56424,403), (56258,475), (36640,265), (14087,272), (38552,344), (56925,512)] (by decide +kernel)
private theorem r58379 : OptReplay.Span certDb 58379 58380 :=
  OptReplay.advanceRup certDb 58379 [(7476,410), (38363,395), (27415,427), (27317,451), (56424,403), (56258,475), (36640,265), (14087,272), (38552,344), (56925,512)] (by decide +kernel)
private theorem r58380 : OptReplay.Span certDb 58380 58381 :=
  OptReplay.advanceRup certDb 58380 [(34915,321), (52141,266), (535,363), (54876,378), (56169,291), (53156,299), (46256,315), (56173,331), (724,283), (486,371), (58357,385), (58326,337), (690,259), (24629,339), (58215,281), (7489,328), (58370,377), (49931,312), (20215,368), (58374,466), (21868,507), (27415,427), (48462,465), (49413,449), (7488,424), (32466,505), (58375,480), (58376,472), (20030,497), (30569,409), (58378,441), (14116,488), (27885,457), (2413,417), (58379,483), (34251,273), (38890,352), (33571,345), (58231,402), (56151,265), (38552,474), (45022,512)] (by decide +kernel)
private theorem r58381 : OptReplay.Span certDb 58381 58382 :=
  OptReplay.advanceRup certDb 58381 [(19967,459), (45022,475), (100,499), (7508,328), (38552,344), (7522,368), (33571,512)] (by decide +kernel)
private theorem r58382 : OptReplay.Span certDb 58382 58383 :=
  OptReplay.advanceRup certDb 58382 [(31091,369), (36309,329), (7522,498), (7508,458), (19984,512)] (by decide +kernel)
private theorem r58383 : OptReplay.Span certDb 58383 58384 :=
  OptReplay.advanceRup certDb 58383 [(724,283), (7476,410), (38363,395), (28552,490), (52141,266), (535,363), (56169,291), (46256,315), (56173,331), (486,371), (27885,457), (2413,417), (58382,273), (58231,402), (56424,483), (58381,512)] (by decide +kernel)
private theorem r58384 : OptReplay.Span certDb 58384 58385 :=
  OptReplay.advanceRup certDb 58384 [(52141,266), (535,363), (53156,299), (7488,424), (46256,315), (37976,466), (48462,465), (32466,505), (58376,472), (30569,409), (20030,497), (27317,451), (56169,291), (56173,331), (724,283), (486,371), (7476,410), (38363,395), (28552,490), (58383,489), (14116,440), (2652,457), (337,417), (58382,273), (58231,402), (56424,483), (58381,512)] (by decide +kernel)
private theorem r58385 : OptReplay.Span certDb 58385 58386 :=
  OptReplay.advanceRup certDb 58385 [(53156,299), (7488,424), (27317,451), (58380,304), (25752,265), (35985,377), (34915,321), (52141,266), (535,363), (49438,355), (46256,315), (56173,331), (486,371), (58357,385), (37976,466), (49413,449), (32466,505), (58375,480), (58384,280), (676,329), (582,353), (753,273), (56894,369), (58231,402), (48874,512)] (by decide +kernel)
private theorem r58386 : OptReplay.Span certDb 58386 58387 :=
  OptReplay.advanceRup certDb 58386 [(715,313), (56894,369), (7500,442), (7522,498), (25311,512)] (by decide +kernel)
private theorem r58387 : OptReplay.Span certDb 58387 58388 :=
  OptReplay.advanceRup certDb 58387 [(58380,304), (25752,265), (52141,266), (535,363), (53156,299), (46256,315), (56173,331), (724,283), (486,371), (58357,385), (58326,337), (58226,393), (24629,339), (7488,424), (58385,506), (21868,467), (22389,458), (22399,402), (28597,418), (7510,464), (56614,441), (121,497), (277,449), (276,457), (34723,505), (58375,480), (2648,417), (57593,472), (56640,489), (2821,409), (58386,281), (7476,410), (41424,491), (55994,475), (2046,499), (332,443), (7520,360), (38552,344), (7522,368), (7500,312), (4073,512)] (by decide +kernel)
private theorem r58388 : OptReplay.Span certDb 58388 58389 :=
  OptReplay.advanceRup certDb 58388 [(714,313), (56696,329), (7500,442), (7508,458), (39800,512)] (by decide +kernel)
private theorem r58389 : OptReplay.Span certDb 58389 58390 :=
  OptReplay.advanceRup certDb 58389 [(52141,266), (56169,291), (46256,315), (56173,331), (486,371), (4869,347), (58326,337), (58226,393), (24629,339), (58380,304), (35985,377), (58387,426), (27415,467), (38362,507), (7510,464), (56614,441), (121,497), (45416,457), (14127,472), (2420,489), (34725,424), (56743,480), (2626,417), (2821,409), (58388,289), (7478,418), (34647,499), (23230,491), (53806,411), (21675,512)] (by decide +kernel)
private theorem r58390 : OptReplay.Span certDb 58390 58391 :=
  OptReplay.advanceRup certDb 58390 [(52141,266), (54876,378), (56173,331), (724,283), (486,371), (24629,339), (121,497), (7522,498), (23491,459), (7508,456), (49319,427), (2951,409), (20425,411), (7476,512)] (by decide +kernel)
private theorem r58391 : OptReplay.Span certDb 58391 58392 :=
  OptReplay.advanceRup certDb 58391 [(58389,296), (5313,281), (18545,369), (5315,273), (56203,353), (24055,329), (48300,313), (42072,321), (445,377), (52141,266), (535,363), (54876,378), (49438,355), (46256,315), (56173,331), (486,371), (58357,385), (58326,337), (24629,339), (7500,442), (58390,465), (7510,466), (25946,451), (48874,403), (49416,512)] (by decide +kernel)
private theorem r58392 : OptReplay.Span certDb 58392 58393 :=
  OptReplay.advanceRup certDb 58392 [(58389,296), (724,283), (486,371), (58357,385), (58326,337), (58226,393), (690,259), (24629,339), (42072,321), (5315,273), (5313,281), (18545,369), (58391,440), (41934,409), (56614,465), (58307,497), (7476,410), (7510,466), (7522,498), (27421,418), (2057,403), (34957,451), (14087,512)] (by decide +kernel)
private theorem r58393 : OptReplay.Span certDb 58393 58394 :=
  OptReplay.advanceRup certDb 58393 [(27702,489), (445,377), (7511,344), (20215,329), (7522,498), (4925,313), (2046,459), (36764,456), (42281,512)] (by decide +kernel)
private theorem r58394 : OptReplay.Span certDb 58394 58395 :=
  OptReplay.advanceRup certDb 58394 [(58326,337), (24629,339), (58226,393), (56614,465), (7510,466), (27415,427), (27317,451), (58357,385), (58307,497), (41934,409), (58392,305), (58389,296), (738,265), (52141,266), (535,363), (54876,378), (53156,299), (49438,355), (56173,331), (724,283), (486,371), (38747,321), (7476,410), (27421,418), (58393,368), (39996,345), (7462,328), (29729,353), (50453,273), (49416,402), (56424,483), (2809,475), (7518,480), (38890,416), (38552,456), (53809,424), (2653,512)] (by decide +kernel)
private theorem r58395 : OptReplay.Span certDb 58395 58396 :=
  OptReplay.advanceRup certDb 58395 [(2652,481), (42281,458), (7518,482), (24205,512)] (by decide +kernel)
private theorem r58396 : OptReplay.Span certDb 58396 58397 :=
  OptReplay.advanceRup certDb 58396 [(58307,497), (56614,465), (27702,489), (58296,424), (36766,416), (337,512)] (by decide +kernel)
private theorem r58397 : OptReplay.Span certDb 58397 58398 :=
  OptReplay.advanceRup certDb 58397 [(58326,337), (58389,296), (58392,305), (57295,361), (52141,266), (535,363), (54876,378), (56169,291), (53156,299), (49438,355), (56173,331), (486,371), (58357,385), (58226,393), (24629,339), (27702,489), (56614,465), (7520,490), (7510,466), (21868,507), (58394,280), (582,353), (57718,329), (40684,368), (57120,313), (58396,456), (42281,458), (58395,419), (37270,512)] (by decide +kernel)
private theorem r58398 : OptReplay.Span certDb 58398 58399 :=
  OptReplay.advanceRup certDb 58398 [(52141,266), (54876,378), (49438,355), (4869,347), (37270,459), (44665,425), (49306,512)] (by decide +kernel)
private theorem r58399 : OptReplay.Span certDb 58399 58400 :=
  OptReplay.advanceRup certDb 58399 [(52141,266), (56169,291), (7478,416), (535,363), (54876,378), (49438,355), (46256,315), (486,371), (4869,347), (49451,504), (58398,491), (7520,488), (22865,433), (27885,481), (162,425), (52264,459), (49306,512)] (by decide +kernel)
private theorem r58400 : OptReplay.Span certDb 58400 58401 :=
  OptReplay.advanceRup certDb 58400 [(28597,507), (24629,339), (58389,296), (445,377), (58397,441), (52141,266), (54876,378), (58326,337), (49319,427), (37976,466), (56169,291), (737,289), (7478,416), (58392,305), (57295,361), (49438,355), (486,371), (4869,347), (58357,385), (7503,320), (28468,345), (34562,313), (58399,464), (121,497), (280,433), (2648,481), (31148,473), (21409,498), (7516,474), (103,512)] (by decide +kernel)
private theorem r58401 : OptReplay.Span certDb 58401 58402 :=
  OptReplay.advanceRup certDb 58401 [(52141,266), (56169,291), (58389,296), (737,289), (7478,416), (28597,507), (58397,441), (58326,337), (58392,305), (57295,361), (445,377), (535,363), (54876,378), (724,283), (24629,339), (49319,427), (37976,466), (21380,394), (27421,411), (54513,442), (58400,352), (582,281), (36493,369), (7476,408), (58390,465), (22898,489), (3092,425), (7520,490), (49306,458), (37270,512)] (by decide +kernel)
private theorem r58402 : OptReplay.Span certDb 58402 58403 :=
  OptReplay.advanceRup certDb 58402 [(52141,266), (56169,291), (58389,296), (737,289), (7478,416), (58326,337), (58392,305), (57295,361), (738,265), (535,363), (53156,299), (49438,355), (56173,331), (4869,347), (690,259), (58401,457), (7508,458), (37270,491), (7520,488), (2413,481), (24147,394), (2428,473), (22749,451), (231,475), (14123,320), (7516,344), (28468,512)] (by decide +kernel)
private theorem r58403 : OptReplay.Span certDb 58403 58404 :=
  OptReplay.advanceRup certDb 58403 [(2413,481), (24147,394), (2428,473), (22749,451), (54513,442), (7516,474), (14123,490), (26607,512)] (by decide +kernel)
private theorem r58404 : OptReplay.Span certDb 58404 58405 :=
  OptReplay.advanceRup certDb 58404 [(58403,489), (22543,409), (7520,490), (7476,410), (38552,474), (37270,459), (27421,467), (27828,499), (32572,512)] (by decide +kernel)
private theorem r58405 : OptReplay.Span certDb 58405 58406 :=
  OptReplay.advanceRup certDb 58405 [(58397,441), (58326,337), (58389,296), (58392,305), (57295,361), (737,289), (738,265), (445,377), (52141,266), (535,363), (54876,378), (56169,291), (53156,299), (49438,355), (56173,331), (724,283), (4869,347), (58357,385), (690,259), (24629,339), (28597,507), (7478,416), (58402,328), (29419,321), (57718,281), (50453,273), (32516,345), (58404,456), (49319,427), (27317,451), (37976,466), (21380,394), (27421,411), (46595,403), (7476,408), (49416,464), (2951,512)] (by decide +kernel)
private theorem r58406 : OptReplay.Span certDb 58406 58407 :=
  OptReplay.advanceRup certDb 58406 [(45655,442), (7476,408), (234,475), (241,473), (7516,512)] (by decide +kernel)
private theorem r58407 : OptReplay.Span certDb 58407 58408 :=
  OptReplay.advanceRup certDb 58407 [(34957,451), (49451,504), (14087,402), (56424,483), (2809,475), (7518,480), (7516,472), (1673,512)] (by decide +kernel)
private theorem r58408 : OptReplay.Span certDb 58408 58409 :=
  OptReplay.advanceRup certDb 58408 [(58406,410), (38363,395), (58407,464), (2648,481), (31148,473), (7518,482), (7516,474), (56258,512)] (by decide +kernel)
private theorem r58409 : OptReplay.Span certDb 58409 58410 :=
  OptReplay.advanceRup certDb 58409 [(445,377), (20215,368), (57718,281), (24052,312), (7510,464), (37976,506), (58372,481), (2951,409), (45763,512)] (by decide +kernel)
private theorem r58410 : OptReplay.Span certDb 58410 58411 :=
  OptReplay.advanceRup certDb 58410 [(52141,266), (54876,378), (535,363), (57718,281), (58389,296), (58392,305), (445,377), (20215,368), (50453,273), (24300,353), (32516,345), (24052,312), (29419,321), (58405,418), (34957,451), (58397,441), (58326,337), (57295,361), (56169,291), (49438,355), (56173,331), (724,283), (486,371), (4869,347), (58357,385), (58226,393), (690,259), (24629,339), (49319,427), (58409,466), (58408,417), (7526,424), (276,465), (58363,480), (14087,402), (23608,497), (56424,483), (39863,512)] (by decide +kernel)
private theorem r58411 : OptReplay.Span certDb 58411 58412 :=
  OptReplay.advanceRup certDb 58411 [(34957,451), (52141,266), (56173,331), (724,283), (4869,347), (58226,393), (690,259), (24629,339), (14087,402), (58296,424), (46595,395), (56424,483), (46308,490), (2366,475), (7516,472), (38552,408), (24058,417), (2119,497), (38890,512)] (by decide +kernel)
private theorem r58412 : OptReplay.Span certDb 58412 58413 :=
  OptReplay.advanceRup certDb 58412 [(280,433), (121,497), (7526,424), (7550,480), (58365,512)] (by decide +kernel)
private theorem r58413 : OptReplay.Span certDb 58413 58414 :=
  OptReplay.advanceRup certDb 58413 [(52141,266), (56169,291), (49438,355), (56173,331), (724,283), (486,371), (4869,347), (58226,393), (58411,464), (277,449), (58412,416), (2648,481), (7566,488), (7518,482), (2428,473), (2590,475), (7516,512)] (by decide +kernel)
private theorem r58414 : OptReplay.Span certDb 58414 58415 :=
  OptReplay.advanceRup certDb 58414 [(58405,418), (34957,451), (58326,337), (58389,296), (58392,305), (57295,361), (737,289), (738,265), (445,377), (52141,266), (535,363), (54876,378), (56169,291), (49438,355), (56173,331), (724,283), (486,371), (58357,385), (58226,393), (24629,339), (29419,321), (57718,281), (50453,273), (32516,345), (20215,368), (24300,353), (58410,457), (58413,467), (7510,464), (21381,402), (58372,481), (7518,482), (14123,490), (2350,512)] (by decide +kernel)
private theorem r58415 : OptReplay.Span certDb 58415 58416 :=
  OptReplay.advanceRup certDb 58415 [(58414,329), (58397,441), (58389,296), (738,265), (445,377), (52141,266), (46256,315), (58326,337), (7462,344), (4925,313), (39996,369), (7500,442), (58390,512)] (by decide +kernel)
private theorem r58416 : OptReplay.Span certDb 58416 58417 :=
  OptReplay.advanceRup certDb 58416 [(58405,418), (58414,329), (52141,266), (56173,331), (7508,458), (49155,395), (58397,441), (58392,305), (58389,296), (738,265), (46256,315), (724,283), (4869,347), (58326,337), (58415,280), (21890,320), (57269,345), (47032,475), (7516,472), (14096,408), (2821,512)] (by decide +kernel)
private theorem r58417 : OptReplay.Span certDb 58417 58418 :=
  OptReplay.advanceRup certDb 58417 [(58414,329), (58405,418), (34957,451), (58397,441), (58389,296), (52141,266), (46256,315), (56173,331), (58357,385), (58326,337), (690,259), (24629,339), (7508,458), (58416,465), (7510,466), (2927,443), (19967,403), (7500,312), (34562,321), (5283,273), (14087,512)] (by decide +kernel)
private theorem r58418 : OptReplay.Span certDb 58418 58419 :=
  OptReplay.advanceRup certDb 58418 [(21868,507), (58417,456), (58414,329), (58405,418), (58397,441), (58326,337), (58389,296), (58392,305), (57295,361), (738,265), (445,377), (52141,266), (54876,378), (46256,315), (486,371), (4869,347), (58357,385), (24629,339), (21890,281), (7503,352), (7462,344), (36493,369), (4925,313), (7500,442), (25311,499), (234,475), (2927,459), (7522,496), (49306,424), (23608,481), (49131,473), (2142,417), (16833,504), (56517,512)] (by decide +kernel)
private theorem r58419 : OptReplay.Span certDb 58419 58420 :=
  OptReplay.advanceRup certDb 58419 [(58417,456), (58414,329), (58405,418), (58397,441), (58326,337), (58389,296), (58392,305), (57295,361), (52141,266), (535,363), (54876,378), (56169,291), (46256,315), (486,371), (4869,347), (58418,320), (28468,345), (34562,313), (7500,442), (234,475), (2927,459), (7516,472), (49306,424), (2830,417), (2109,497), (162,489), (57857,482), (7520,490), (2342,512)] (by decide +kernel)
private theorem r58420 : OptReplay.Span certDb 58420 58421 :=
  OptReplay.advanceRup certDb 58420 [(58417,456), (58405,418), (58389,296), (49438,355), (4869,347), (58357,385), (58226,393), (690,259), (58419,464), (56257,481), (2951,409), (58415,280), (7528,504), (582,353), (21890,320), (28573,474), (7518,482), (2590,512)] (by decide +kernel)
private theorem r58421 : OptReplay.Span certDb 58421 58422 :=
  OptReplay.advanceRup certDb 58421 [(58326,337), (58226,393), (24629,339), (52141,266), (49438,355), (535,363), (58389,296), (58392,305), (57295,361), (58405,418), (34957,451), (58417,456), (58420,467), (7510,464), (21381,402), (56257,481), (2951,409), (58415,280), (22894,489), (582,353), (7520,490), (7518,482), (2350,512)] (by decide +kernel)
private theorem r58422 : OptReplay.Span certDb 58422 58423 :=
  OptReplay.advanceRup certDb 58422 [(46540,395), (7510,464), (7460,264), (280,433), (25752,305), (21379,512)] (by decide +kernel)
private theorem r58423 : OptReplay.Span certDb 58423 58424 :=
  OptReplay.advanceRup certDb 58423 [(58226,393), (58421,307), (23548,267), (280,433), (21379,304), (25752,265), (7460,394), (38363,411), (35985,377), (690,259), (33920,321), (56614,441), (24629,339), (58326,337), (58422,466), (27415,427), (21868,507), (58169,315), (58166,363), (58357,385), (56257,481), (2951,409), (31148,473), (22894,489), (7528,504), (14116,296), (737,289), (21890,281), (24055,329), (56203,353), (18545,369), (7476,282), (56879,355), (4872,347), (19981,459), (14098,512)] (by decide +kernel)
private theorem r58424 : OptReplay.Span certDb 58424 58425 :=
  OptReplay.advanceRup certDb 58424 [(58421,307), (280,433), (21379,304), (690,259), (33920,321), (21890,281), (18545,369), (24055,329), (58423,457), (58226,393), (23548,267), (25752,265), (7460,394), (38363,411), (35985,377), (277,449), (121,497), (24629,339), (58326,337), (58422,466), (21868,507), (7550,416), (7566,488), (2428,473), (56582,505), (7524,378), (56863,347), (56896,371), (14098,458), (7522,498), (19984,512)] (by decide +kernel)
private theorem r58425 : OptReplay.Span certDb 58425 58426 :=
  OptReplay.advanceRup certDb 58425 [(58226,393), (58421,307), (23548,267), (280,433), (21379,304), (25752,265), (7460,394), (38363,411), (690,259), (33920,321), (24629,339), (58326,337), (58422,466), (21868,507), (58169,315), (21890,281), (58424,480), (2648,417), (22361,424), (56640,489), (42722,378), (40238,409), (56896,371), (7476,282), (57684,512)] (by decide +kernel)
private theorem r58426 : OptReplay.Span certDb 58426 58427 :=
  OptReplay.advanceRup certDb 58426 [(24629,339), (58226,393), (58326,337), (58421,307), (23548,267), (58422,466), (27415,427), (21868,507), (58169,315), (58166,363), (56614,441), (280,433), (21379,304), (35985,377), (58423,457), (58425,297), (48462,298), (14116,488), (58337,504), (56582,512)] (by decide +kernel)
private theorem r58427 : OptReplay.Span certDb 58427 58428 :=
  OptReplay.advanceRup certDb 58427 [(34915,321), (58426,465), (24629,339), (58226,393), (58326,337), (58421,307), (23548,267), (58422,466), (27415,427), (27317,451), (21868,507), (58169,315), (58166,363), (58357,385), (690,259), (22865,433), (22898,409), (21379,304), (35985,377), (25752,265), (7460,394), (38363,411), (46595,403), (14087,272), (753,281), (31091,369), (36309,329), (40834,289), (7476,282), (56879,355), (5242,291), (4872,347), (31768,298), (58337,504), (32466,425), (27843,481), (7526,416), (2428,473), (14098,458), (49155,419), (19984,499), (14107,512)] (by decide +kernel)
private theorem r58428 : OptReplay.Span certDb 58428 58429 :=
  OptReplay.advanceRup certDb 58428 [(58427,489), (34915,321), (58426,465), (24629,339), (58226,393), (58326,337), (58421,307), (23548,267), (58422,466), (27415,427), (27317,451), (21868,507), (58169,315), (58166,363), (58357,385), (690,259), (14116,440), (32466,425), (40381,433), (41934,409), (58307,497), (56131,473), (53809,481), (21379,304), (28485,265), (7460,394), (38363,411), (46595,403), (14087,272), (753,281), (31091,369), (36309,329), (40834,289), (7476,282), (56879,355), (4872,347), (14098,458), (49155,419), (19984,499), (14107,512)] (by decide +kernel)
private theorem r58429 : OptReplay.Span certDb 58429 58430 :=
  OptReplay.advanceRup certDb 58429 [(58427,489), (24629,339), (58226,393), (58326,337), (58421,307), (23548,267), (58422,466), (27415,427), (58166,363), (58428,376), (48788,265), (35985,305), (32449,345), (49485,361), (446,281), (7460,394), (21379,432), (7520,490), (38363,411), (41460,482), (346,409), (52816,473), (25190,475), (7476,282), (7516,346), (4872,512)] (by decide +kernel)
private theorem r58430 : OptReplay.Span certDb 58430 58431 :=
  OptReplay.advanceRup certDb 58430 [(58429,505), (58427,489), (34915,321), (24629,339), (58226,393), (58326,337), (58421,307), (23548,267), (58422,466), (27415,427), (27317,451), (58169,315), (58166,363), (58357,385), (48788,265), (35985,305), (31172,328), (32449,345), (49485,361), (446,281), (7460,394), (21379,432), (7520,490), (38363,411), (41460,482), (54513,442), (346,409), (40381,441), (56675,449), (2342,419), (25190,475), (7476,282), (7528,480), (5242,291), (4872,347), (201,417), (7478,288), (16800,312), (3625,369), (23674,512)] (by decide +kernel)
private theorem r58431 : OptReplay.Span certDb 58431 58432 :=
  OptReplay.advanceRup certDb 58431 [(58426,465), (24629,339), (58226,393), (58326,337), (58421,307), (23548,267), (58422,466), (27415,427), (27317,451), (21868,507), (58169,315), (58166,363), (58357,385), (690,259), (34915,321), (58427,489), (58429,505), (58430,377), (14116,440), (7524,378), (40381,433), (41934,409), (56896,371), (39819,394), (57684,283), (38363,411), (46595,403), (7476,280), (14087,272), (753,512)] (by decide +kernel)
private theorem r58432 : OptReplay.Span certDb 58432 58433 :=
  OptReplay.advanceRup certDb 58432 [(42072,321), (5315,273), (14087,512)] (by decide +kernel)
private theorem r58433 : OptReplay.Span certDb 58433 58434 :=
  OptReplay.advanceRup certDb 58433 [(27415,427), (57332,107), (25190,475), (99,499), (2342,419), (56107,459), (57392,115), (46481,91), (57111,512)] (by decide +kernel)
private theorem r58434 : OptReplay.Span certDb 58434 58435 :=
  OptReplay.advanceRup certDb 58434 [(1086,55), (7315,62), (13959,30), (50000,512)] (by decide +kernel)
private theorem r58435 : OptReplay.Span certDb 58435 58436 :=
  OptReplay.advanceRup certDb 58435 [(2342,419), (1239,420), (27415,427), (57332,107), (25190,475), (99,499), (56107,459), (58433,19), (1233,404), (46326,429), (7279,114), (49455,75), (41778,469), (1242,42), (57487,460), (22634,501), (27876,445), (58434,58), (27307,91), (39245,512)] (by decide +kernel)
private theorem r58436 : OptReplay.Span certDb 58436 58437 :=
  OptReplay.advanceRup certDb 58436 [(27415,427), (25190,475), (99,499), (2342,419), (56107,459), (755,279), (54501,287), (40745,335), (34704,319), (44102,359), (58435,27), (7291,30), (56031,103), (7336,98), (52189,74), (49462,512)] (by decide +kernel)
private theorem r58437 : OptReplay.Span certDb 58437 58438 :=
  OptReplay.advanceRup certDb 58437 [(49459,99), (57990,512)] (by decide +kernel)
private theorem r58438 : OptReplay.Span certDb 58438 58439 :=
  OptReplay.advanceRup certDb 58438 [(2342,419), (56107,459), (27415,427), (57332,107), (99,499), (58437,3), (38393,7), (1086,55), (34619,95), (7267,262), (58436,311), (7312,50), (45048,351), (45702,91), (7333,512)] (by decide +kernel)
private theorem r58439 : OptReplay.Span certDb 58439 58440 :=
  OptReplay.advanceRup certDb 58439 [(755,279), (45048,351), (43846,367), (7339,110), (13954,14), (34737,55), (46560,95), (7312,50), (7333,90), (45702,512)] (by decide +kernel)
private theorem r58440 : OptReplay.Span certDb 58440 58441 :=
  OptReplay.advanceRup certDb 58440 [(27415,427), (1242,42), (27307,91), (39245,512)] (by decide +kernel)
private theorem r58441 : OptReplay.Span certDb 58441 58442 :=
  OptReplay.advanceRup certDb 58441 [(27415,427), (1242,42), (755,279), (58439,310), (40762,343), (34704,319), (44102,359), (7336,102), (49955,7), (56031,31), (7315,62), (13959,54), (24308,14), (37117,95), (34737,111), (7339,366), (3261,383), (25950,91), (13990,82), (20265,50), (47025,512)] (by decide +kernel)
private theorem r58442 : OptReplay.Span certDb 58442 58443 :=
  OptReplay.advanceRup certDb 58442 [(2342,419), (1239,420), (27415,427), (57332,107), (49475,75), (56107,459), (1248,460), (31435,429), (49471,413), (56559,469), (49454,19), (1233,404), (1236,26), (57753,114), (99,499), (25190,475), (57599,508), (57162,501), (27876,445), (58440,59), (40774,11), (44179,123), (7320,66), (58437,3), (58438,119), (58441,263), (7267,6), (25334,15), (33939,31), (20463,103), (7336,358), (13940,382), (46512,512)] (by decide +kernel)
private theorem r58443 : OptReplay.Span certDb 58443 58444 :=
  OptReplay.advanceRup certDb 58443 [(7267,6), (17282,15), (49955,103), (7336,358), (13940,382), (46512,512)] (by decide +kernel)
private theorem r58444 : OptReplay.Span certDb 58444 58445 :=
  OptReplay.advanceRup certDb 58444 [(58443,262), (755,279), (58439,310), (34704,319), (44102,359), (7315,62), (13959,54), (7336,102), (46575,512)] (by decide +kernel)
private theorem r58445 : OptReplay.Span certDb 58445 58446 :=
  OptReplay.advanceRup certDb 58445 [(755,279), (1081,55), (44557,111), (13959,318), (7339,366), (56694,512)] (by decide +kernel)
private theorem r58446 : OptReplay.Span certDb 58446 58447 :=
  OptReplay.advanceRup certDb 58446 [(40774,11), (58445,103), (7336,358), (44102,311), (46466,342), (4182,367), (4523,335), (7339,110), (1079,23), (1080,15), (48859,71), (7272,6), (46415,90), (7057,51), (7312,54), (13981,46), (37852,512)] (by decide +kernel)
private theorem r58447 : OptReplay.Span certDb 58447 58448 :=
  OptReplay.advanceRup certDb 58447 [(1080,15), (43938,335), (56037,367), (382,287), (39423,351), (49385,279), (45746,71), (40774,11), (37406,94), (24116,79), (6489,63), (37852,47), (16572,90), (7315,318), (7057,51), (20122,342), (13981,310), (54754,326), (23767,512)] (by decide +kernel)
private theorem r58448 : OptReplay.Span certDb 58448 58449 :=
  OptReplay.advanceRup certDb 58448 [(13940,382), (49385,279), (39423,351), (56037,367), (43938,335), (7339,110), (56815,39), (58447,55), (13959,318), (57170,62), (57034,78), (20122,342), (44270,47), (6714,95), (23767,327), (7333,90), (44600,311), (7057,51), (13981,512)] (by decide +kernel)
private theorem r58449 : OptReplay.Span certDb 58449 58450 :=
  OptReplay.advanceRup certDb 58449 [(58448,102), (44557,111), (56039,95), (56445,47), (7339,366), (512,303), (507,335), (40775,287), (22181,351), (21481,311), (7333,90), (13981,50), (7057,512)] (by decide +kernel)
private theorem r58450 : OptReplay.Span certDb 58450 58451 :=
  OptReplay.advanceRup certDb 58450 [(7320,66), (58444,118), (58446,263), (7267,6), (58449,359), (7336,102), (1081,55), (44557,111), (7339,366), (507,335), (56411,319), (38967,351), (13959,278), (56579,311), (23292,383), (57318,512)] (by decide +kernel)
private theorem r58451 : OptReplay.Span certDb 58451 58452 :=
  OptReplay.advanceRup certDb 58451 [(7267,6), (46341,78), (56170,47), (56166,111), (1135,103), (1148,95), (7339,366), (7336,358), (507,335), (38967,351), (21481,311), (7333,90), (13981,50), (7057,512)] (by decide +kernel)
private theorem r58452 : OptReplay.Span certDb 58452 58453 :=
  OptReplay.advanceRup certDb 58452 [(739,295), (54501,287), (755,279), (44102,311), (46466,342), (4182,367), (45048,351), (7475,318), (3776,375), (7339,110), (56815,39), (6477,95), (56166,7), (39402,55), (32408,70), (7333,90), (45451,50), (54848,512)] (by decide +kernel)
private theorem r58453 : OptReplay.Span certDb 58453 58454 :=
  OptReplay.advanceRup certDb 58453 [(54499,15), (58451,262), (58452,359), (7336,102), (44557,111), (1135,7), (7339,366), (25084,63), (56411,319), (7315,512)] (by decide +kernel)
private theorem r58454 : OptReplay.Span certDb 58454 58455 :=
  OptReplay.advanceRup certDb 58454 [(58439,310), (34704,512)] (by decide +kernel)
private theorem r58455 : OptReplay.Span certDb 58455 58456 :=
  OptReplay.advanceRup certDb 58455 [(2342,419), (1239,420), (27415,427), (57332,107), (49475,75), (56107,459), (1248,460), (31435,429), (49471,413), (56559,469), (49454,19), (1233,404), (1236,26), (57753,114), (99,499), (25190,475), (57599,508), (57162,501), (27876,445), (58440,59), (49474,453), (44179,123), (1242,42), (7320,66), (45711,389), (58437,3), (58442,87), (58450,30), (58453,119), (56700,63), (7315,318), (58454,263), (7267,6), (45746,71), (29335,15), (49954,127), (1225,23), (36206,94), (49955,103), (55999,39), (20454,79), (56333,110), (7014,47), (7336,358), (57369,206), (46512,383), (32930,221), (46509,311), (39740,149), (41271,176), (1234,150), (49959,143), (50442,215), (35876,239), (32868,159), (1252,212), (53705,191), (42526,175), (50312,157), (52126,188), (1243,172), (41292,166), (56585,197), (42500,245), (964,133), (7408,192), (7438,240), (7346,128), (5769,512)] (by decide +kernel)
private theorem r58456 : OptReplay.Span certDb 58456 58457 :=
  OptReplay.advanceRup certDb 58456 [(46560,95), (54499,119), (55984,127), (29335,7), (47490,103), (7330,86), (7267,262), (7336,358), (31019,47), (554,295), (13942,512)] (by decide +kernel)
private theorem r58457 : OptReplay.Span certDb 58457 58458 :=
  OptReplay.advanceRup certDb 58457 [(46560,95), (555,287), (554,295), (13942,46), (17733,111), (37778,55), (7339,366), (46848,335), (4192,303), (7469,350), (19459,279), (4517,319), (13959,512)] (by decide +kernel)
private theorem r58458 : OptReplay.Span certDb 58458 58459 :=
  OptReplay.advanceRup certDb 58458 [(27415,427), (1242,42), (635,343), (45591,383), (25950,91), (13990,82), (20265,50), (47025,512)] (by decide +kernel)
private theorem r58459 : OptReplay.Span certDb 58459 58460 :=
  OptReplay.advanceRup certDb 58459 [(7333,350), (20265,50), (56364,343), (51163,83), (13990,512)] (by decide +kernel)
private theorem r58460 : OptReplay.Span certDb 58460 58461 :=
  OptReplay.advanceRup certDb 58460 [(57753,114), (40774,11), (27415,427), (1242,42), (45904,383), (58459,90), (7057,51), (25950,342), (45451,512)] (by decide +kernel)
private theorem r58461 : OptReplay.Span certDb 58461 58462 :=
  OptReplay.advanceRup certDb 58461 [(17282,7), (46560,95), (57753,114), (40774,11), (17733,111), (37778,55), (48540,39), (7339,366), (58460,319), (13959,278), (25388,287), (42320,310), (58068,335), (32334,295), (58458,512)] (by decide +kernel)
private theorem r58462 : OptReplay.Span certDb 58462 58463 :=
  OptReplay.advanceRup certDb 58462 [(32175,303), (45030,311), (40334,351), (7312,50), (7333,90), (45702,512)] (by decide +kernel)
private theorem r58463 : OptReplay.Span certDb 58463 58464 :=
  OptReplay.advanceRup certDb 58463 [(7278,14), (46560,95), (46436,62), (56504,102), (55789,23), (38791,71), (17282,7), (7267,262), (58462,54), (1168,79), (36157,127), (56006,39), (34737,111), (45640,191), (54018,245), (7339,366), (7405,184), (1264,246), (53914,136), (7438,240), (46451,221), (21807,193), (39029,177), (1255,222), (41271,310), (56004,207), (26543,335), (3253,383), (50706,512)] (by decide +kernel)
private theorem r58464 : OptReplay.Span certDb 58464 58465 :=
  OptReplay.advanceRup certDb 58464 [(40774,11), (7278,14), (17282,7), (7267,262), (46560,95), (57753,114), (27415,427), (1242,42), (46436,62), (56504,102), (58457,359), (58461,47), (13942,294), (58463,318), (590,351), (34848,374), (56408,334), (3332,383), (7333,90), (3807,343), (25950,512)] (by decide +kernel)
private theorem r58465 : OptReplay.Span certDb 58465 58466 :=
  OptReplay.advanceRup certDb 58465 [(40774,11), (7278,14), (58456,31), (46560,95), (17282,7), (7267,262), (58464,87), (7330,126), (50255,47), (13942,294), (554,359), (7336,102), (47681,71), (42033,23), (7272,512)] (by decide +kernel)
private theorem r58466 : OptReplay.Span certDb 58466 58467 :=
  OptReplay.advanceRup certDb 58466 [(554,359), (7336,102), (1081,55), (45030,311), (7312,50), (43837,351), (45702,91), (7333,512)] (by decide +kernel)
private theorem r58467 : OptReplay.Span certDb 58467 58468 :=
  OptReplay.advanceRup certDb 58467 [(1090,39), (13942,46), (57274,54), (50255,86), (1172,512)] (by decide +kernel)
private theorem r58468 : OptReplay.Span certDb 58468 58469 :=
  OptReplay.advanceRup certDb 58468 [(50480,23), (46560,95), (38393,87), (56433,62), (31849,127), (25129,55), (56123,103), (6565,47), (7336,358), (58253,334), (46848,512)] (by decide +kernel)
private theorem r58469 : OptReplay.Span certDb 58469 58470 :=
  OptReplay.advanceRup certDb 58469 [(7460,394), (54513,442), (38363,411), (46595,403), (41460,482), (2342,419), (56107,459), (27415,427), (57332,107), (99,499), (58437,3), (25190,475), (1239,420), (45711,389), (49475,75), (1248,460), (49454,19), (7320,66), (49471,413), (31435,429), (56559,469), (31451,397), (1233,404), (1236,26), (57599,508), (44179,123), (40774,11), (57753,114), (57162,501), (49474,453), (27876,445), (58440,59), (58455,271), (7278,14), (46560,95), (58456,31), (58465,118), (1080,111), (7339,366), (58468,7), (7267,262), (58467,294), (58466,512)] (by decide +kernel)
private theorem r58470 : OptReplay.Span certDb 58470 58471 :=
  OptReplay.advanceRup certDb 58470 [(44179,123), (57753,114), (57736,42), (56441,75), (25633,91), (52861,512)] (by decide +kernel)
private theorem r58471 : OptReplay.Span certDb 58471 58472 :=
  OptReplay.advanceRup certDb 58471 [(7267,262), (54501,271), (555,359), (7278,14), (7336,102), (46560,95), (7333,350), (4756,343), (3805,375), (7328,86), (23621,295), (7342,118), (7486,310), (40673,303), (51079,46), (40667,512)] (by decide +kernel)
private theorem r58472 : OptReplay.Span certDb 58472 58473 :=
  OptReplay.advanceRup certDb 58472 [(46560,95), (25334,87), (56123,103), (7333,350), (7328,342), (7336,358), (4508,512)] (by decide +kernel)
private theorem r58473 : OptReplay.Span certDb 58473 58474 :=
  OptReplay.advanceRup certDb 58473 [(7270,122), (47162,43), (56077,115), (56873,18), (49862,83), (16550,50), (58471,6), (58472,15), (7278,270), (593,351), (46473,87), (7333,94), (7328,342), (58190,55), (56039,103), (38304,39), (33500,303), (7299,118), (48331,512)] (by decide +kernel)
private theorem r58474 : OptReplay.Span certDb 58474 58475 :=
  OptReplay.advanceRup certDb 58474 [(57684,283), (743,279), (46473,87), (58187,512)] (by decide +kernel)
private theorem r58475 : OptReplay.Span certDb 58475 58476 :=
  OptReplay.advanceRup certDb 58475 [(57684,283), (58474,271), (7278,14), (25334,87), (25129,55), (7328,342), (58187,278), (7312,310), (633,512)] (by decide +kernel)
private theorem r58476 : OptReplay.Span certDb 58476 58477 :=
  OptReplay.advanceRup certDb 58476 [(7270,122), (47162,43), (56934,67), (56077,115), (56873,18), (49862,83), (57684,283), (29086,355), (56863,347), (58473,90), (56740,51), (57030,335), (58475,7), (7267,262), (46485,327), (54501,271), (555,359), (23539,303), (7507,366), (7278,14), (7336,102), (7305,46), (3766,375), (6515,119), (7342,512)] (by decide +kernel)
private theorem r58477 : OptReplay.Span certDb 58477 58478 :=
  OptReplay.advanceRup certDb 58477 [(54499,119), (45066,63), (7342,374), (7315,318), (56528,512)] (by decide +kernel)
private theorem r58478 : OptReplay.Span certDb 58478 58479 :=
  OptReplay.advanceRup certDb 58478 [(32341,342), (34704,311), (45451,38), (7312,54), (1088,512)] (by decide +kernel)
private theorem r58479 : OptReplay.Span certDb 58479 58480 :=
  OptReplay.advanceRup certDb 58479 [(7267,262), (46485,327), (58477,15), (7278,270), (729,303), (36509,375), (55476,383), (7342,118), (58478,319), (36740,359), (7315,62), (7336,102), (25084,512)] (by decide +kernel)
private theorem r58480 : OptReplay.Span certDb 58480 58481 :=
  OptReplay.advanceRup certDb 58480 [(56740,51), (57030,335), (58479,6), (33939,87), (7328,342), (58186,512)] (by decide +kernel)
private theorem r58481 : OptReplay.Span certDb 58481 58482 :=
  OptReplay.advanceRup certDb 58481 [(56166,111), (56170,47), (7339,366), (7305,302), (512,512)] (by decide +kernel)
private theorem r58482 : OptReplay.Span certDb 58482 58483 :=
  OptReplay.advanceRup certDb 58482 [(29335,15), (1225,23), (7278,270), (58481,119), (7342,374), (36206,94), (7281,110), (25743,303), (7014,47), (7305,512)] (by decide +kernel)
private theorem r58483 : OptReplay.Span certDb 58483 58484 :=
  OptReplay.advanceRup certDb 58483 [(729,303), (24629,339), (36509,334), (3779,359), (39070,343), (29135,87), (7328,512)] (by decide +kernel)
private theorem r58484 : OptReplay.Span certDb 58484 58485 :=
  OptReplay.advanceRup certDb 58484 [(729,303), (24629,339), (7328,86), (46466,359), (29135,512)] (by decide +kernel)
private theorem r58485 : OptReplay.Span certDb 58485 58486 :=
  OptReplay.advanceRup certDb 58485 [(56896,371), (58483,375), (7342,118), (58484,342), (34710,367), (41997,351), (7339,110), (7333,94), (6477,512)] (by decide +kernel)
private theorem r58486 : OptReplay.Span certDb 58486 58487 :=
  OptReplay.advanceRup certDb 58486 [(23548,267), (58169,315), (56896,371), (57684,283), (56863,347), (24629,339), (24076,330), (3597,299), (29086,355), (7460,394), (54513,442), (38363,411), (46595,403), (41460,482), (2342,419), (56107,459), (27415,427), (57332,107), (99,499), (58437,3), (25190,475), (58166,363), (690,259), (58469,34), (58470,27), (1236,412), (7270,122), (49471,74), (49862,83), (56873,18), (56077,115), (57305,11), (47162,43), (56934,67), (1263,500), (1242,428), (49457,59), (58476,287), (7291,30), (58480,91), (58482,7), (7267,262), (58485,271), (7278,14), (46560,95), (54499,119), (58477,334), (7333,350), (48425,86), (7342,374), (46330,512)] (by decide +kernel)
private theorem r58487 : OptReplay.Span certDb 58487 58488 :=
  OptReplay.advanceRup certDb 58487 [(377,383), (52114,343), (13990,512)] (by decide +kernel)
private theorem r58488 : OptReplay.Span certDb 58488 58489 :=
  OptReplay.advanceRup certDb 58488 [(55274,319), (3297,295), (7315,62), (13942,46), (45591,279), (45066,31), (1200,55), (13959,512)] (by decide +kernel)
private theorem r58489 : OptReplay.Span certDb 58489 58490 :=
  OptReplay.advanceRup certDb 58489 [(39237,319), (635,279), (56435,295), (7315,62), (13942,46), (45066,31), (1200,55), (13959,512)] (by decide +kernel)
private theorem r58490 : OptReplay.Span certDb 58490 58491 :=
  OptReplay.advanceRup certDb 58490 [(46560,95), (58487,375), (13990,382), (58488,512)] (by decide +kernel)
private theorem r58491 : OptReplay.Span certDb 58491 58492 :=
  OptReplay.advanceRup certDb 58491 [(58489,343), (7328,86), (58490,118), (54499,31), (58467,294), (1086,55), (45590,310), (45030,512)] (by decide +kernel)
private theorem r58492 : OptReplay.Span certDb 58492 58493 :=
  OptReplay.advanceRup certDb 58492 [(2342,419), (56107,459), (27415,427), (57332,107), (99,499), (58437,3), (7267,262), (46326,429), (1242,42), (45574,420), (1233,404), (46489,413), (1236,26), (56108,508), (57162,501), (1263,114), (56576,66), (55940,11), (46560,95), (7333,350), (58491,270), (3300,383), (41997,343), (13990,118), (7328,86), (58438,512)] (by decide +kernel)
private theorem r58493 : OptReplay.Span certDb 58493 58494 :=
  OptReplay.advanceRup certDb 58493 [(2342,419), (56107,459), (27415,427), (57332,107), (99,499), (58437,3), (7267,262), (755,279), (58438,87), (7328,342), (631,327), (44712,335), (54604,318), (58478,512)] (by decide +kernel)
private theorem r58494 : OptReplay.Span certDb 58494 58495 :=
  OptReplay.advanceRup certDb 58494 [(2342,419), (56107,459), (27415,427), (57332,107), (99,499), (58437,3), (7267,262), (46326,429), (1242,42), (45574,420), (1233,404), (46489,413), (1236,26), (56108,508), (57162,501), (1263,114), (56576,66), (55940,11), (58492,15), (7278,270), (755,279), (58493,119), (58454,319), (13954,366), (46369,343), (7315,62), (3261,383), (7328,86), (37117,95), (13990,512)] (by decide +kernel)
private theorem r58495 : OptReplay.Span certDb 58495 58496 :=
  OptReplay.advanceRup certDb 58495 [(2342,419), (45574,420), (1233,404), (46489,413), (1236,26), (27415,427), (46326,429), (1242,42), (55940,11), (56107,459), (57332,107), (99,499), (58437,3), (7267,262), (58494,286), (54501,271), (25388,279), (7278,14), (46560,95), (7333,350), (4756,343), (586,335), (7328,86), (58490,118), (18506,319), (58435,512)] (by decide +kernel)
private theorem r58496 : OptReplay.Span certDb 58496 58497 :=
  OptReplay.advanceRup certDb 58496 [(46560,95), (25334,87), (17282,118), (24538,23), (31849,127), (25129,55), (25741,39), (29335,31), (48425,335), (58253,46), (57274,512)] (by decide +kernel)
private theorem r58497 : OptReplay.Span certDb 58497 58498 :=
  OptReplay.advanceRup certDb 58497 [(7328,342), (7333,350), (56433,62), (48425,335), (34911,311), (45028,512)] (by decide +kernel)
private theorem r58498 : OptReplay.Span certDb 58498 58499 :=
  OptReplay.advanceRup certDb 58498 [(2342,419), (56107,459), (27415,427), (57332,107), (99,499), (25190,475), (49462,75), (49463,19), (45574,420), (1233,404), (46489,413), (1236,26), (46326,429), (1242,42), (55940,11), (7278,270), (46548,51), (1248,460), (55945,35), (56108,508), (57162,501), (24380,123), (49157,83), (1263,114), (6621,59), (43593,91), (21868,507), (41778,469), (24385,476), (58495,6), (56576,66), (58437,3), (58438,87), (7328,342), (58497,94), (56039,103), (6531,47), (37284,31), (40778,367), (46415,263), (7339,110), (58449,359), (13940,382), (6473,79), (39070,335), (39095,287), (384,351), (16572,512)] (by decide +kernel)
private theorem r58499 : OptReplay.Span certDb 58499 58500 :=
  OptReplay.advanceRup certDb 58499 [(49157,83), (7328,342), (40778,367), (13940,382), (13954,278), (37787,512)] (by decide +kernel)
private theorem r58500 : OptReplay.Span certDb 58500 58501 :=
  OptReplay.advanceRup certDb 58500 [(49157,83), (7328,342), (49955,103), (36206,94), (58499,30), (55989,63), (7014,47), (7315,318), (37082,279), (13981,310), (13954,366), (45731,512)] (by decide +kernel)
private theorem r58501 : OptReplay.Span certDb 58501 58502 :=
  OptReplay.advanceRup certDb 58501 [(7278,270), (49157,83), (7328,342), (46369,263), (58500,334), (507,367), (4945,279), (13954,512)] (by decide +kernel)
private theorem r58502 : OptReplay.Span certDb 58502 58503 :=
  OptReplay.advanceRup certDb 58502 [(58226,393), (58421,307), (23548,267), (58431,296), (738,265), (7460,394), (54513,442), (38363,411), (46595,403), (41460,482), (2342,419), (56107,459), (24629,339), (58326,337), (58422,466), (27415,427), (57332,107), (99,499), (58437,3), (25190,475), (690,259), (58357,385), (27317,451), (58426,465), (58432,305), (21379,432), (123,497), (346,409), (445,377), (21868,507), (58169,315), (58166,363), (7524,378), (56863,347), (29086,355), (3597,299), (56896,371), (24076,330), (57684,283), (56675,449), (7476,280), (7522,368), (57718,329), (57120,313), (58486,98), (46548,51), (49462,75), (1248,460), (49463,19), (45574,420), (1233,404), (46326,429), (45711,389), (31451,397), (41778,469), (56108,508), (46489,413), (1242,42), (57162,501), (1236,26), (55940,11), (55945,35), (24380,123), (1263,114), (49157,83), (6621,59), (43593,91), (56576,66), (49474,453), (24385,476), (58495,6), (58496,15), (7278,270), (58498,119), (49955,103), (58501,86), (33939,31), (56061,63), (7315,318), (58454,263), (13940,382), (46512,359), (38466,287), (41461,335), (45904,367), (7507,326), (54510,512)] (by decide +kernel)
private theorem r58503 : OptReplay.Span certDb 58503 58504 :=
  OptReplay.advanceRup certDb 58503 [(58502,504), (58421,307), (24629,339), (690,259), (58357,385), (58226,393), (58326,337), (23548,267), (58422,466), (27415,427), (27317,451), (58426,465), (58431,296), (738,265), (7460,394), (46595,403), (58432,305), (21379,432), (52816,473), (41460,482), (25190,475), (54513,442), (56107,459), (56863,347), (3597,299), (7516,344), (45758,328), (32516,512)] (by decide +kernel)
private theorem r58504 : OptReplay.Span certDb 58504 58505 :=
  OptReplay.advanceRup certDb 58504 [(738,265), (7460,394), (38363,411), (7516,344), (32516,329), (57269,281), (14098,512)] (by decide +kernel)
private theorem r58505 : OptReplay.Span certDb 58505 58506 :=
  OptReplay.advanceRup certDb 58505 [(58421,307), (24629,339), (690,259), (58357,385), (58226,393), (58326,337), (23548,267), (58422,466), (27415,427), (27317,451), (58426,465), (58431,296), (738,265), (7460,394), (46595,403), (58432,305), (21379,432), (346,409), (54513,442), (41460,482), (38363,411), (58169,315), (58166,363), (56107,459), (25190,475), (58502,504), (52816,473), (58503,379), (7492,298), (56663,331), (58504,346), (4872,283), (7476,280), (56202,329), (57269,345), (16768,512)] (by decide +kernel)
private theorem r58506 : OptReplay.Span certDb 58506 58507 :=
  OptReplay.advanceRup certDb 58506 [(58226,393), (690,259), (24629,339), (58326,337), (58357,385), (58421,307), (23548,267), (58166,363), (58422,466), (27415,427), (27317,451), (58426,465), (58431,296), (738,265), (7460,394), (46595,403), (58432,305), (57295,361), (21379,432), (58505,491), (22865,489), (7520,512)] (by decide +kernel)
private theorem r58507 : OptReplay.Span certDb 58507 58508 :=
  OptReplay.advanceRup certDb 58507 [(27317,451), (28552,394), (38363,411), (46308,403), (21868,507), (690,259), (58506,257), (21378,384), (1748,505), (51991,417), (123,497), (370,409), (58226,393), (56026,291), (56863,379), (4872,283), (7524,376), (57276,371), (7476,280), (24980,273), (14097,512)] (by decide +kernel)
private theorem r58508 : OptReplay.Span certDb 58508 58509 :=
  OptReplay.advanceRup certDb 58508 [(690,259), (58506,257), (21378,384), (27696,465), (24629,339), (7510,466), (58507,347), (21868,507), (1748,505), (51991,417), (123,497), (24416,457), (52141,307), (58166,363), (58169,315), (58226,393), (7524,376), (7492,298), (35317,291), (24980,273), (37726,320), (56663,331), (56680,329), (26480,418), (7508,458), (40837,512)] (by decide +kernel)
private theorem r58509 : OptReplay.Span certDb 58509 58510 :=
  OptReplay.advanceRup certDb 58509 [(690,259), (58506,257), (21378,384), (27696,465), (24629,339), (7510,466), (46308,403), (21868,507), (23194,488), (2417,481), (123,497), (58169,315), (52141,307), (370,409), (58226,393), (58508,378), (29086,355), (56896,371), (57684,283), (14097,272), (32271,512)] (by decide +kernel)
private theorem r58510 : OptReplay.Span certDb 58510 58511 :=
  OptReplay.advanceRup certDb 58510 [(28552,394), (38363,411), (21868,507), (690,259), (58506,257), (21378,384), (21379,432), (23194,488), (2417,481), (1748,505), (123,497), (24416,457), (58166,363), (370,409), (7476,282), (56879,355), (5242,291), (31768,298), (56663,331), (3597,379), (14123,320), (7524,376), (21399,352), (35472,512)] (by decide +kernel)
private theorem r58511 : OptReplay.Span certDb 58511 58512 :=
  OptReplay.advanceRup certDb 58511 [(690,259), (58506,257), (21378,384), (27696,465), (24629,339), (7510,466), (46308,403), (21868,507), (27317,451), (52141,307), (21379,432), (1748,505), (123,497), (58226,393), (58510,280), (58509,264), (46580,320), (28549,377), (44112,273), (7524,378), (14097,370), (56896,512)] (by decide +kernel)
private theorem r58512 : OptReplay.Span certDb 58512 58513 :=
  OptReplay.advanceRup certDb 58512 [(690,259), (58506,257), (21378,384), (52141,307), (21379,432), (23194,488), (2417,481), (1748,505), (58169,315), (27696,465), (370,409), (24629,339), (7510,466), (21868,507), (58511,360), (435,377), (7524,378), (29086,355), (56896,371), (21388,282), (57684,512)] (by decide +kernel)
private theorem r58513 : OptReplay.Span certDb 58513 58514 :=
  OptReplay.advanceRup certDb 58513 [(690,259), (58506,257), (21378,384), (23194,488), (2417,481), (1748,505), (58169,315), (52141,307), (370,409), (7524,378), (29086,355), (56896,371), (21388,282), (57684,512)] (by decide +kernel)
private theorem r58514 : OptReplay.Span certDb 58514 58515 :=
  OptReplay.advanceRup certDb 58514 [(690,259), (58506,257), (21378,384), (52141,307), (21379,432), (23194,488), (1748,505), (123,497), (58166,363), (58169,315), (370,409), (58226,393), (27317,451), (58512,336), (656,329), (441,377), (58513,506), (22399,402), (28597,418), (31446,395), (7460,264), (43454,321), (545,361), (7503,352), (42882,312), (42794,369), (5281,281), (58136,355), (49427,330), (56663,299), (4044,371), (7492,378), (57684,283), (7522,498), (7476,410), (2057,512)] (by decide +kernel)
private theorem r58515 : OptReplay.Span certDb 58515 58516 :=
  OptReplay.advanceRup certDb 58515 [(52141,307), (21379,432), (690,259), (58506,257), (21378,384), (27696,465), (24629,339), (58514,426), (27415,467), (38362,507), (7510,336), (58513,376), (441,512)] (by decide +kernel)
private theorem r58516 : OptReplay.Span certDb 58516 58517 :=
  OptReplay.advanceRup certDb 58516 [(27420,321), (438,345), (31122,369), (690,259), (58506,257), (21378,384), (52141,307), (21379,432), (1748,505), (51991,417), (123,497), (24416,457), (58166,363), (58169,315), (27696,465), (370,409), (58226,393), (27415,467), (55921,395), (7460,264), (56876,281), (35131,361), (56692,289), (41979,273), (19323,329), (58237,379), (7492,298), (56663,331), (7508,458), (55966,419), (7478,290), (23671,371), (44869,512)] (by decide +kernel)
private theorem r58517 : OptReplay.Span certDb 58517 58518 :=
  OptReplay.advanceRup certDb 58517 [(58506,257), (58226,393), (21386,290), (7488,298), (4066,371), (44869,512)] (by decide +kernel)
private theorem r58518 : OptReplay.Span certDb 58518 58519 :=
  OptReplay.advanceRup certDb 58518 [(52141,307), (690,259), (58506,257), (21378,384), (27696,465), (24629,339), (21379,432), (1748,505), (23194,488), (51991,417), (56155,425), (58515,297), (58517,426), (27415,467), (38362,507), (58513,376), (7510,336), (58516,512)] (by decide +kernel)
private theorem r58519 : OptReplay.Span certDb 58519 58520 :=
  OptReplay.advanceRup certDb 58519 [(58518,304), (497,369), (36069,329), (25732,273), (659,297), (52141,307), (58166,363), (58169,315), (690,259), (58506,257), (21378,384), (58226,393), (55970,361), (38941,313), (7520,488), (22862,432), (27702,441), (2446,457), (56155,425), (123,497), (7500,442), (34599,417), (58517,426), (39800,459), (7508,330), (4044,371), (14097,402), (7522,498), (22942,512)] (by decide +kernel)
private theorem r58520 : OptReplay.Span certDb 58520 58521 :=
  OptReplay.advanceRup certDb 58520 [(690,259), (58506,257), (21378,384), (1748,505), (23194,488), (58513,506), (51991,417), (56155,425), (38362,427), (58517,512)] (by decide +kernel)
private theorem r58521 : OptReplay.Span certDb 58521 58522 :=
  OptReplay.advanceRup certDb 58521 [(58518,304), (52141,307), (58166,363), (58169,315), (690,259), (58506,257), (21378,384), (58226,393), (659,297), (25732,273), (58519,377), (49412,321), (58520,433), (22862,489), (7520,360), (43848,265), (7460,394), (46595,403), (46540,466), (58231,512)] (by decide +kernel)
private theorem r58522 : OptReplay.Span certDb 58522 58523 :=
  OptReplay.advanceRup certDb 58522 [(52141,307), (58166,363), (690,259), (58506,257), (21378,384), (27696,465), (370,409), (58226,393), (24629,339), (58518,304), (58521,337), (7510,466), (56893,361), (21868,507), (27415,427), (46308,403), (34512,442), (25946,451), (7520,488), (28552,394), (22862,432), (2417,481), (2446,457), (56155,425), (38363,411), (123,497), (1748,505), (58513,376), (34599,417), (30923,345), (58517,296), (22758,353), (49042,273), (3732,281), (14097,370), (4001,355), (56896,379), (21399,512)] (by decide +kernel)
private theorem r58523 : OptReplay.Span certDb 58523 58524 :=
  OptReplay.advanceRup certDb 58523 [(56933,199), (1252,212), (41285,150), (34103,230), (863,239), (5949,207), (49488,159), (56882,236), (57914,512)] (by decide +kernel)
private theorem r58524 : OptReplay.Span certDb 58524 58525 :=
  OptReplay.advanceRup certDb 58524 [(56107,491), (40608,499), (55859,3), (27317,451), (41460,395), (21384,418), (28552,467), (32645,506), (16942,509), (45588,501), (41820,91), (28727,388), (1263,114), (57171,43), (52913,512)] (by decide +kernel)
private theorem r58525 : OptReplay.Span certDb 58525 58526 :=
  OptReplay.advanceRup certDb 58525 [(24397,505), (56156,425), (246,473), (48781,512)] (by decide +kernel)
private theorem r58526 : OptReplay.Span certDb 58526 58527 :=
  OptReplay.advanceRup certDb 58526 [(56065,19), (38632,512)] (by decide +kernel)
private theorem r58527 : OptReplay.Span certDb 58527 58528 :=
  OptReplay.advanceRup certDb 58527 [(49472,38), (57104,512)] (by decide +kernel)
private theorem r58528 : OptReplay.Span certDb 58528 58529 :=
  OptReplay.advanceRup certDb 58528 [(36803,265), (56722,352), (7447,288), (48256,512)] (by decide +kernel)
private theorem r58529 : OptReplay.Span certDb 58529 58530 :=
  OptReplay.advanceRup certDb 58529 [(7516,472), (19931,417), (38853,393), (31240,497), (38851,425), (7538,400), (7550,480), (34717,512)] (by decide +kernel)
private theorem r58530 : OptReplay.Span certDb 58530 58531 :=
  OptReplay.advanceRup certDb 58530 [(48300,313), (725,289), (659,337), (7516,472), (7480,320), (42072,257), (56292,361), (21378,384), (7520,490), (58529,368), (56516,505), (18545,280), (3732,377), (7524,506), (21868,467), (34250,443), (7510,464), (7500,440), (55760,480), (2628,512)] (by decide +kernel)
private theorem r58531 : OptReplay.Span certDb 58531 58532 :=
  OptReplay.advanceRup certDb 58531 [(27344,451), (54513,395), (7500,440), (14095,400), (45020,417), (42327,456), (14110,472), (39209,512)] (by decide +kernel)
private theorem r58532 : OptReplay.Span certDb 58532 58533 :=
  OptReplay.advanceRup certDb 58532 [(21868,467), (31446,395), (7510,464), (14095,400), (27696,512)] (by decide +kernel)
private theorem r58533 : OptReplay.Span certDb 58533 58534 :=
  OptReplay.advanceRup certDb 58533 [(24055,329), (53131,257), (16826,360), (56824,512)] (by decide +kernel)
private theorem r58534 : OptReplay.Span certDb 58534 58535 :=
  OptReplay.advanceRup certDb 58534 [(44656,509), (56011,429), (57849,512)] (by decide +kernel)
private theorem r58535 : OptReplay.Span certDb 58535 58536 :=
  OptReplay.advanceRup certDb 58535 [(54436,11), (2342,491), (34672,411), (22634,115), (58534,493), (1260,106), (20467,123), (57801,42), (35313,27), (56599,3), (1236,412), (7270,98), (38172,509), (40344,469), (26536,512)] (by decide +kernel)
private theorem r58536 : OptReplay.Span certDb 58536 58537 :=
  OptReplay.advanceRup certDb 58536 [(7298,90), (2342,491), (34672,411), (1248,460), (18056,83), (54436,11), (58535,501), (1263,114), (20120,27), (1236,412), (57286,405), (52257,18), (288,437), (35907,477), (48330,51), (21392,444), (25973,512)] (by decide +kernel)
private theorem r58537 : OptReplay.Span certDb 58537 58538 :=
  OptReplay.advanceRup certDb 58537 [(2342,491), (34672,411), (7298,90), (58536,74), (37905,83), (27222,115), (45506,107), (47582,27), (23244,18), (1263,500), (1260,492), (1236,412), (49101,42), (52781,98), (56918,123), (56740,51), (86,405), (25708,445), (56872,437), (21392,512)] (by decide +kernel)
private theorem r58538 : OptReplay.Span certDb 58538 58539 :=
  OptReplay.advanceRup certDb 58538 [(45403,91), (26569,107), (56283,19), (1260,492), (1233,404), (86,512)] (by decide +kernel)
private theorem r58539 : OptReplay.Span certDb 58539 58540 :=
  OptReplay.advanceRup certDb 58539 [(58538,501), (1263,114), (55955,19), (1233,404), (41778,469), (48916,508), (37611,493), (50403,429), (1260,106), (1242,42), (1120,512)] (by decide +kernel)
private theorem r58540 : OptReplay.Span certDb 58540 58541 :=
  OptReplay.advanceRup certDb 58540 [(41778,469), (36060,453), (57698,445), (25974,421), (34369,477), (7555,512)] (by decide +kernel)
private theorem r58541 : OptReplay.Span certDb 58541 58542 :=
  OptReplay.advanceRup certDb 58541 [(2342,491), (34672,411), (58537,58), (58539,75), (57180,115), (1248,460), (1263,500), (58540,405), (1233,18), (49101,42), (42029,83), (1211,27), (26675,107), (1074,123), (1236,412), (1260,492), (38172,509), (57950,389), (48327,512)] (by decide +kernel)
private theorem r58542 : OptReplay.Span certDb 58542 58543 :=
  OptReplay.advanceRup certDb 58542 [(1248,460), (58541,66), (2342,491), (34672,411), (22634,115), (58540,405), (1233,18), (49101,42), (52781,98), (24608,90), (57437,83), (52198,59), (58535,512)] (by decide +kernel)
private theorem r58543 : OptReplay.Span certDb 58543 58544 :=
  OptReplay.advanceRup certDb 58543 [(37808,3), (57392,27), (6618,99), (7270,512)] (by decide +kernel)
private theorem r58544 : OptReplay.Span certDb 58544 58545 :=
  OptReplay.advanceRup certDb 58544 [(49954,7), (58527,111), (7267,262), (7339,366), (4182,512)] (by decide +kernel)
private theorem r58545 : OptReplay.Span certDb 58545 58546 :=
  OptReplay.advanceRup certDb 58545 [(7345,382), (56331,39), (3270,295), (7296,512)] (by decide +kernel)
private theorem r58546 : OptReplay.Span certDb 58546 58547 :=
  OptReplay.advanceRup certDb 58546 [(1129,103), (1168,87), (7336,358), (7328,342), (58181,15), (58545,126), (42005,95), (49989,22), (58544,118), (56698,512)] (by decide +kernel)
private theorem r58547 : OptReplay.Span certDb 58547 58548 :=
  OptReplay.advanceRup certDb 58547 [(1086,87), (1081,103), (1088,39), (7328,342), (7336,358), (38814,127), (58545,512)] (by decide +kernel)
private theorem r58548 : OptReplay.Span certDb 58548 58549 :=
  OptReplay.advanceRup certDb 58548 [(7345,382), (7328,342), (58545,359), (36020,263), (7336,102), (7267,6), (49955,512)] (by decide +kernel)
private theorem r58549 : OptReplay.Span certDb 58549 58550 :=
  OptReplay.advanceRup certDb 58549 [(58546,79), (7345,382), (33582,39), (7296,294), (47677,278), (58548,86), (32166,111), (49400,7), (7339,366), (7267,262), (24330,351), (24506,512)] (by decide +kernel)
private theorem r58550 : OptReplay.Span certDb 58550 58551 :=
  OptReplay.advanceRup certDb 58550 [(7312,54), (58546,79), (7324,334), (58547,119), (58549,126), (47092,103), (36157,87), (56622,39), (7336,358), (7328,342), (38814,512)] (by decide +kernel)
private theorem r58551 : OptReplay.Span certDb 58551 58552 :=
  OptReplay.advanceRup certDb 58551 [(696,319), (7315,62), (37117,95), (26543,335), (55789,23), (47661,279), (7286,512)] (by decide +kernel)
private theorem r58552 : OptReplay.Span certDb 58552 58553 :=
  OptReplay.advanceRup certDb 58552 [(58551,295), (7296,38), (55993,127), (34627,7), (34844,79), (49849,366), (7345,382), (7267,262), (7324,334), (56139,512)] (by decide +kernel)
private theorem r58553 : OptReplay.Span certDb 58553 58554 :=
  OptReplay.advanceRup certDb 58553 [(58550,310), (58552,87), (7328,342), (633,279), (628,335), (56416,295), (7286,22), (7324,78), (7296,38), (49401,7), (42192,126), (49849,366), (7267,262), (42173,350), (46367,15), (4182,359), (56364,319), (7336,102), (7315,62), (56231,512)] (by decide +kernel)
private theorem r58554 : OptReplay.Span certDb 58554 58555 :=
  OptReplay.advanceRup certDb 58554 [(633,279), (628,335), (56416,295), (7286,22), (7324,78), (7296,38), (49401,7), (56030,103), (49849,366), (7267,262), (7336,358), (4182,512)] (by decide +kernel)
private theorem r58555 : OptReplay.Span certDb 58555 58556 :=
  OptReplay.advanceRup certDb 58555 [(58553,30), (58554,343), (7328,86), (33939,7), (33537,127), (56031,103), (58551,295), (7267,262), (7345,382), (7336,358), (52744,327), (57399,366), (56037,512)] (by decide +kernel)
private theorem r58556 : OptReplay.Span certDb 58556 58557 :=
  OptReplay.advanceRup certDb 58556 [(58553,30), (58555,311), (7312,54), (1133,103), (33606,79), (58547,119), (55998,23), (56575,71), (37698,127), (7324,334), (7321,110), (7286,278), (58548,86), (32166,512)] (by decide +kernel)
private theorem r58557 : OptReplay.Span certDb 58557 58558 :=
  OptReplay.advanceRup certDb 58557 [(58556,286), (7312,54), (58550,30), (1133,103), (37698,127), (7336,358), (7345,382), (382,512)] (by decide +kernel)
private theorem r58558 : OptReplay.Span certDb 58558 58559 :=
  OptReplay.advanceRup certDb 58558 [(58556,286), (58557,310), (38458,319), (664,335), (720,279), (553,359), (7315,62), (7324,78), (7286,22), (7336,102), (7153,15), (56254,119), (44795,47), (35813,87), (36453,512)] (by decide +kernel)
private theorem r58559 : OptReplay.Span certDb 58559 58560 :=
  OptReplay.advanceRup certDb 58559 [(37808,3), (45702,51), (44496,107), (58558,512)] (by decide +kernel)
private theorem r58560 : OptReplay.Span certDb 58560 58561 :=
  OptReplay.advanceRup certDb 58560 [(38458,319), (664,335), (720,279), (7315,62), (7324,78), (7286,22), (7153,15), (56219,39), (6856,95), (41563,512)] (by decide +kernel)
private theorem r58561 : OptReplay.Span certDb 58561 58562 :=
  OptReplay.advanceRup certDb 58561 [(35813,87), (49401,7), (40102,119), (7328,342), (28826,63), (7267,262), (7315,318), (33943,350), (39237,512)] (by decide +kernel)
private theorem r58562 : OptReplay.Span certDb 58562 58563 :=
  OptReplay.advanceRup certDb 58562 [(7324,78), (1129,55), (56030,31), (58561,23), (7288,62), (7286,278), (6878,39), (47661,295), (7296,512)] (by decide +kernel)
private theorem r58563 : OptReplay.Span certDb 58563 58564 :=
  OptReplay.advanceRup certDb 58563 [(58562,334), (628,343), (7328,86), (20463,7), (7267,262), (3322,383), (58068,279), (7345,126), (7286,22), (38794,512)] (by decide +kernel)
private theorem r58564 : OptReplay.Span certDb 58564 58565 :=
  OptReplay.advanceRup certDb 58564 [(628,343), (56762,512)] (by decide +kernel)
private theorem r58565 : OptReplay.Span certDb 58565 58566 :=
  OptReplay.advanceRup certDb 58565 [(37950,127), (38550,63), (7345,382), (7315,318), (38786,512)] (by decide +kernel)
private theorem r58566 : OptReplay.Span certDb 58566 58567 :=
  OptReplay.advanceRup certDb 58566 [(58563,103), (7336,358), (552,295), (7296,38), (54070,78), (58565,87), (7328,342), (632,303), (633,279), (54863,270), (7286,22), (40762,263), (49401,7), (7267,512)] (by decide +kernel)
private theorem r58567 : OptReplay.Span certDb 58567 58568 :=
  OptReplay.advanceRup certDb 58567 [(56081,7), (42005,95), (7267,262), (7333,350), (56488,512)] (by decide +kernel)
private theorem r58568 : OptReplay.Span certDb 58568 58569 :=
  OptReplay.advanceRup certDb 58568 [(58567,127), (7345,382), (58548,86), (3267,335), (1168,79), (7324,512)] (by decide +kernel)
private theorem r58569 : OptReplay.Span certDb 58569 58570 :=
  OptReplay.advanceRup certDb 58569 [(7336,358), (58568,343), (7328,86), (37950,127), (23600,63), (7345,382), (7315,318), (20122,512)] (by decide +kernel)
private theorem r58570 : OptReplay.Span certDb 58570 58571 :=
  OptReplay.advanceRup certDb 58570 [(58569,102), (46573,7), (47092,127), (1132,39), (7267,262), (58548,86), (7296,294), (45590,351), (27462,23), (7333,94), (48310,512)] (by decide +kernel)
private theorem r58571 : OptReplay.Span certDb 58571 58572 :=
  OptReplay.advanceRup certDb 58571 [(37808,3), (7268,42), (52202,123), (1248,460), (8903,508), (58559,91), (1254,476), (21950,493), (1260,106), (27405,51), (58566,311), (7312,54), (58547,119), (58570,512)] (by decide +kernel)
private theorem r58572 : OptReplay.Span certDb 58572 58573 :=
  OptReplay.advanceRup certDb 58572 [(37808,3), (7268,42), (58571,82), (21945,91), (25944,492), (21950,512)] (by decide +kernel)
private theorem r58573 : OptReplay.Span certDb 58573 58574 :=
  OptReplay.advanceRup certDb 58573 [(1161,91), (27285,477), (1254,512)] (by decide +kernel)
private theorem r58574 : OptReplay.Span certDb 58574 58575 :=
  OptReplay.advanceRup certDb 58574 [(7571,466), (27415,427), (32613,403), (2927,459), (48803,394), (58541,66), (37808,3), (2342,491), (34672,411), (1248,460), (58542,501), (1263,114), (25248,11), (7268,42), (52202,123), (58543,19), (52257,413), (1233,404), (1236,26), (41778,469), (58573,59), (58572,98), (49157,83), (57833,492), (24385,476), (8903,508), (34305,512)] (by decide +kernel)
private theorem r58575 : OptReplay.Span certDb 58575 58576 :=
  OptReplay.advanceRup certDb 58575 [(7571,466), (48803,394), (2342,491), (34672,411), (2927,459), (32613,403), (27415,427), (58541,66), (58574,74), (45049,107), (56130,19), (58539,59), (1158,91), (1260,492), (1233,404), (1254,476), (56016,445), (57480,437), (143,453), (41778,469), (86,501), (56220,421), (27298,461), (34305,509), (49840,428), (38049,512)] (by decide +kernel)
private theorem r58576 : OptReplay.Span certDb 58576 58577 :=
  OptReplay.advanceRup certDb 58576 [(53869,83), (56934,42), (1158,91), (57259,512)] (by decide +kernel)
private theorem r58577 : OptReplay.Span certDb 58577 58578 :=
  OptReplay.advanceRup certDb 58577 [(2342,491), (37808,3), (43194,11), (1139,99), (58576,75), (1248,460), (47164,123), (57735,42), (7270,26), (56064,19), (6830,107), (35316,91), (57097,114), (57258,83), (1260,492), (20278,469), (1254,476), (18058,512)] (by decide +kernel)
private theorem r58578 : OptReplay.Span certDb 58578 58579 :=
  OptReplay.advanceRup certDb 58578 [(674,331), (25076,275), (751,259), (1168,79), (27462,23), (7324,334), (7286,278), (32166,111), (30098,31), (49400,7), (57390,95), (7267,262), (55316,512)] (by decide +kernel)
private theorem r58579 : OptReplay.Span certDb 58579 58580 :=
  OptReplay.advanceRup certDb 58579 [(7333,350), (7330,126), (43837,367), (56487,327), (37698,31), (47092,103), (58527,111), (7336,358), (4512,335), (4517,319), (16618,70), (53918,512)] (by decide +kernel)
private theorem r58580 : OptReplay.Span certDb 58580 58581 :=
  OptReplay.advanceRup certDb 58580 [(24308,63), (7315,318), (42112,512)] (by decide +kernel)
private theorem r58581 : OptReplay.Span certDb 58581 58582 :=
  OptReplay.advanceRup certDb 58581 [(34404,59), (58579,94), (46560,15), (42005,127), (7345,382), (383,359), (58580,6), (7336,102), (46573,512)] (by decide +kernel)
private theorem r58582 : OptReplay.Span certDb 58582 58583 :=
  OptReplay.advanceRup certDb 58582 [(7312,54), (34404,59), (7269,82), (58581,263), (7267,6), (56081,127), (46573,103), (36206,94), (42569,319), (7345,382), (7336,358), (7315,62), (382,287), (50119,79), (1200,47), (7475,278), (7324,334), (3271,343), (28685,294), (3262,351), (16604,302), (23541,512)] (by decide +kernel)
private theorem r58583 : OptReplay.Span certDb 58583 58584 :=
  OptReplay.advanceRup certDb 58583 [(1088,39), (56081,127), (42569,319), (7345,382), (7315,62), (44349,327), (6526,95), (53917,512)] (by decide +kernel)
private theorem r58584 : OptReplay.Span certDb 58584 58585 :=
  OptReplay.advanceRup certDb 58584 [(34404,59), (56029,3), (47164,123), (56064,19), (7269,82), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (42096,370), (30087,363), (55992,347), (7312,54), (58578,87), (58582,118), (1089,23), (1081,103), (7286,278), (7336,358), (58583,7), (7267,262), (7272,70), (52837,95), (50360,79), (55316,512)] (by decide +kernel)
private theorem r58585 : OptReplay.Span certDb 58585 58586 :=
  OptReplay.advanceRup certDb 58585 [(751,259), (49261,319), (7315,62), (51604,23), (24962,79), (55316,512)] (by decide +kernel)
private theorem r58586 : OptReplay.Span certDb 58586 58587 :=
  OptReplay.advanceRup certDb 58586 [(55992,347), (7333,350), (40019,366), (58585,6), (46573,103), (56005,39), (7336,358), (53250,512)] (by decide +kernel)
private theorem r58587 : OptReplay.Span certDb 58587 58588 :=
  OptReplay.advanceRup certDb 58587 [(674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (58586,94), (42005,127), (36147,383), (7345,512)] (by decide +kernel)
private theorem r58588 : OptReplay.Span certDb 58588 58589 :=
  OptReplay.advanceRup certDb 58588 [(34404,59), (7269,82), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (29172,355), (42096,370), (58578,87), (58587,263), (7267,6), (56081,127), (46573,103), (42569,319), (7345,382), (7336,358), (7315,62), (552,295), (51604,23), (50340,270), (7286,278), (49385,512)] (by decide +kernel)
private theorem r58589 : OptReplay.Span certDb 58589 58590 :=
  OptReplay.advanceRup certDb 58589 [(7333,94), (35644,359), (56039,103), (7336,512)] (by decide +kernel)
private theorem r58590 : OptReplay.Span certDb 58590 58591 :=
  OptReplay.advanceRup certDb 58590 [(7269,82), (7267,6), (42569,319), (7315,62), (56370,78), (49956,23), (57271,118), (7286,278), (720,287), (44107,367), (58589,350), (3294,383), (7345,126), (42786,327), (38534,512)] (by decide +kernel)
private theorem r58591 : OptReplay.Span certDb 58591 58592 :=
  OptReplay.advanceRup certDb 58591 [(42569,319), (49954,118), (34721,103), (7315,62), (38534,326), (7336,358), (24432,512)] (by decide +kernel)
private theorem r58592 : OptReplay.Span certDb 58592 58593 :=
  OptReplay.advanceRup certDb 58592 [(55965,95), (1057,47), (7333,350), (36453,103), (40019,366), (7336,358), (4192,303), (24431,327), (19459,279), (13944,512)] (by decide +kernel)
private theorem r58593 : OptReplay.Span certDb 58593 58594 :=
  OptReplay.advanceRup certDb 58593 [(7345,126), (58591,7), (56702,119), (58592,63), (7315,318), (695,303), (42687,111), (13979,512)] (by decide +kernel)
private theorem r58594 : OptReplay.Span certDb 58594 58595 :=
  OptReplay.advanceRup certDb 58594 [(34404,59), (7269,82), (42096,370), (58590,262), (58593,382), (3227,375), (36147,95), (391,303), (383,359), (3322,335), (55274,319), (7333,350), (7336,102), (7324,78), (7315,62), (3294,279), (3300,271), (34756,326), (52868,512)] (by decide +kernel)
private theorem r58595 : OptReplay.Span certDb 58595 58596 :=
  OptReplay.advanceRup certDb 58595 [(7333,350), (55789,23), (3294,279), (7286,512)] (by decide +kernel)
private theorem r58596 : OptReplay.Span certDb 58596 58597 :=
  OptReplay.advanceRup certDb 58596 [(58595,94), (36147,263), (1145,79), (37117,63), (7267,6), (49400,110), (44451,39), (57170,512)] (by decide +kernel)
private theorem r58597 : OptReplay.Span certDb 58597 58598 :=
  OptReplay.advanceRup certDb 58597 [(674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (30087,363), (55992,347), (1248,460), (47164,123), (56029,3), (56064,19), (1233,404), (7269,82), (57286,26), (58540,501), (49157,99), (18056,91), (57339,51), (57256,106), (1263,114), (34404,59), (57171,43), (58584,310), (58588,55), (58594,86), (58596,383), (7345,126), (48800,79), (26813,7), (1053,95), (38794,23), (7267,262), (55316,512)] (by decide +kernel)
private theorem r58598 : OptReplay.Span certDb 58598 58599 :=
  OptReplay.advanceRup certDb 58598 [(6590,107), (37611,493), (1260,512)] (by decide +kernel)
private theorem r58599 : OptReplay.Span certDb 58599 58600 :=
  OptReplay.advanceRup certDb 58599 [(38794,23), (38355,111), (7286,278), (48018,512)] (by decide +kernel)
private theorem r58600 : OptReplay.Span certDb 58600 58601 :=
  OptReplay.advanceRup certDb 58600 [(7286,278), (41949,111), (48018,512)] (by decide +kernel)
private theorem r58601 : OptReplay.Span certDb 58601 58602 :=
  OptReplay.advanceRup certDb 58601 [(7345,126), (58599,87), (58600,22), (55961,7), (48139,119), (7267,262), (58592,63), (7315,318), (698,279), (44966,327), (13944,512)] (by decide +kernel)
private theorem r58602 : OptReplay.Span certDb 58602 58603 :=
  OptReplay.advanceRup certDb 58602 [(38794,87), (55961,7), (48139,119), (7267,262), (42112,319), (58592,63), (7315,512)] (by decide +kernel)
private theorem r58603 : OptReplay.Span certDb 58603 58604 :=
  OptReplay.advanceRup certDb 58603 [(3227,375), (383,359), (23103,350), (7336,102), (3300,271), (49480,7), (34508,512)] (by decide +kernel)
private theorem r58604 : OptReplay.Span certDb 58604 58605 :=
  OptReplay.advanceRup certDb 58604 [(39259,279), (58603,263), (7267,6), (49480,103), (49956,63), (7336,358), (7315,318), (552,295), (47696,271), (37824,343), (20122,512)] (by decide +kernel)
private theorem r58605 : OptReplay.Span certDb 58605 58606 :=
  OptReplay.advanceRup certDb 58605 [(674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (29172,355), (42096,370), (30087,363), (55992,347), (58602,127), (58604,86), (58595,94), (1175,7), (56023,111), (37117,63), (7267,262), (42306,279), (7315,318), (3227,375), (36020,343), (3322,335), (47665,295), (32341,271), (38703,512)] (by decide +kernel)
private theorem r58606 : OptReplay.Span certDb 58606 58607 :=
  OptReplay.advanceRup certDb 58606 [(674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (29172,355), (30087,363), (55992,347), (58601,382), (58605,23), (7286,278), (54085,367), (3294,351), (56397,263), (58589,7), (7267,512)] (by decide +kernel)
private theorem r58607 : OptReplay.Span certDb 58607 58608 :=
  OptReplay.advanceRup certDb 58607 [(49928,175), (50442,151), (1243,172), (1234,148), (1004,181), (6173,205), (45637,247), (873,237), (43539,157), (50214,220), (32833,228), (48483,512)] (by decide +kernel)
private theorem r58608 : OptReplay.Span certDb 58608 58609 :=
  OptReplay.advanceRup certDb 58608 [(7404,188), (7405,190), (58607,215), (57402,206), (53705,220), (43577,247), (32935,512)] (by decide +kernel)
private theorem r58609 : OptReplay.Span certDb 58609 58610 :=
  OptReplay.advanceRup certDb 58609 [(53705,220), (43577,247), (32935,512)] (by decide +kernel)
private theorem r58610 : OptReplay.Span certDb 58610 58611 :=
  OptReplay.advanceRup certDb 58610 [(49548,173), (786,253), (8889,512)] (by decide +kernel)
private theorem r58611 : OptReplay.Span certDb 58611 58612 :=
  OptReplay.advanceRup certDb 58611 [(1243,174), (8889,252), (5624,247), (780,245), (1264,512)] (by decide +kernel)
private theorem r58612 : OptReplay.Span certDb 58612 58613 :=
  OptReplay.advanceRup certDb 58612 [(48823,143), (1252,212), (57402,206), (7420,208), (7360,136), (47012,149), (1234,150), (35876,239), (58609,191), (58611,172), (962,181), (7400,176), (39802,233), (6136,193), (7434,236), (34899,512)] (by decide +kernel)
private theorem r58613 : OptReplay.Span certDb 58613 58614 :=
  OptReplay.advanceRup certDb 58613 [(56081,127), (56005,39), (46573,103), (7336,358), (44349,327), (49385,271), (56072,375), (48013,110), (3271,343), (20122,319), (7315,62), (38429,87), (34111,31), (1200,47), (6489,119), (48801,79), (13992,350), (3262,335), (58608,184), (58612,214), (50442,151), (1234,148), (47012,213), (48816,238), (7419,208), (50265,207), (19021,192), (7416,200), (47385,512)] (by decide +kernel)
private theorem r58614 : OptReplay.Span certDb 58614 58615 :=
  OptReplay.advanceRup certDb 58614 [(7286,278), (58613,7), (7267,262), (52837,95), (56495,351), (7333,512)] (by decide +kernel)
private theorem r58615 : OptReplay.Span certDb 58615 58616 :=
  OptReplay.advanceRup certDb 58615 [(58614,22), (27462,87), (51604,63), (7315,318), (20197,327), (25949,351), (7333,94), (42005,127), (13992,374), (46576,359), (3223,279), (7336,102), (52759,512)] (by decide +kernel)
private theorem r58616 : OptReplay.Span certDb 58616 58617 :=
  OptReplay.advanceRup certDb 58616 [(58615,383), (7345,126), (47092,103), (56081,7), (42005,95), (7336,358), (7267,262), (7333,350), (24431,327), (4517,319), (7315,62), (13973,38), (1201,512)] (by decide +kernel)
private theorem r58617 : OptReplay.Span certDb 58617 58618 :=
  OptReplay.advanceRup certDb 58617 [(50043,43), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (30087,363), (55992,347), (56969,59), (7287,26), (1192,11), (58606,311), (7312,54), (58616,512)] (by decide +kernel)
private theorem r58618 : OptReplay.Span certDb 58618 58619 :=
  OptReplay.advanceRup certDb 58618 [(1254,476), (25076,275), (25079,307), (30087,363), (21379,304), (659,337), (751,259), (55992,347), (674,331), (7491,298), (7451,322), (56892,315), (58530,344), (36803,265), (56648,281), (18545,369), (58532,507), (7571,466), (27415,427), (29172,355), (725,289), (30923,377), (7524,504), (61,481), (14107,418), (56392,291), (48300,313), (31210,321), (58531,442), (32613,403), (2927,459), (27344,451), (39940,449), (58533,482), (34672,411), (2342,491), (48803,394), (58575,34), (58577,67), (58597,74), (66,465), (24055,329), (1233,404), (23652,51), (41778,469), (58598,115), (1263,500), (50454,3), (57858,453), (86,493), (55995,413), (57698,445), (23576,437), (56873,123), (58617,98), (57833,512)] (by decide +kernel)
private theorem r58619 : OptReplay.Span certDb 58619 58620 :=
  OptReplay.advanceRup certDb 58619 [(25076,275), (25079,307), (30087,363), (21379,304), (659,337), (751,259), (55992,347), (674,331), (7491,298), (7451,322), (56892,315), (58530,344), (36803,265), (56648,281), (18545,369), (58532,507), (7571,466), (27415,427), (29172,355), (725,289), (30923,377), (7524,504), (61,481), (14107,418), (56392,291), (48300,313), (31210,321), (58531,442), (32613,403), (2927,459), (27344,451), (39940,449), (58533,482), (34672,411), (2342,491), (48803,394), (58575,34), (58577,67), (58597,74), (1254,476), (58618,18), (31447,115), (40685,27), (1263,500), (1236,412), (27238,404), (55995,512)] (by decide +kernel)
private theorem r58620 : OptReplay.Span certDb 58620 58621 :=
  OptReplay.advanceRup certDb 58620 [(45500,51), (25633,115), (1165,11), (35316,43), (37905,83), (45506,107), (1163,59), (1242,428), (1260,492), (23244,18), (25396,445), (44638,512)] (by decide +kernel)
private theorem r58621 : OptReplay.Span certDb 58621 58622 :=
  OptReplay.advanceRup certDb 58621 [(25079,307), (21379,304), (751,259), (55992,347), (30087,363), (674,331), (7491,298), (25076,275), (7451,322), (56892,315), (58530,344), (56648,281), (18545,369), (36803,265), (31210,321), (30923,377), (48300,313), (725,289), (659,337), (27344,451), (56392,291), (29172,355), (58531,442), (58532,507), (7571,466), (7524,504), (27415,427), (61,481), (39940,449), (14107,418), (32613,403), (2927,459), (58533,482), (34672,411), (2342,491), (48803,394), (7520,360), (56893,256), (5315,273), (58575,34), (58577,67), (58597,74), (58620,91), (55865,400), (58619,440), (56152,512)] (by decide +kernel)
private theorem r58622 : OptReplay.Span certDb 58622 58623 :=
  OptReplay.advanceRup certDb 58622 [(7470,400), (53808,512)] (by decide +kernel)
private theorem r58623 : OptReplay.Span certDb 58623 58624 :=
  OptReplay.advanceRup certDb 58623 [(27344,451), (7571,506), (7510,464), (22389,458), (121,497), (2966,417), (2812,473), (21410,482), (14110,442), (2608,512)] (by decide +kernel)
private theorem r58624 : OptReplay.Span certDb 58624 58625 :=
  OptReplay.advanceRup certDb 58624 [(27344,451), (58622,402), (46595,395), (14095,400), (58623,466), (56424,483), (19967,459), (7518,480), (7508,456), (2652,512)] (by decide +kernel)
private theorem r58625 : OptReplay.Span certDb 58625 58626 :=
  OptReplay.advanceRup certDb 58625 [(21378,256), (46595,395), (332,411), (156,491), (7541,458), (28552,467), (56785,418), (2607,483), (7510,464), (7518,480), (58138,393), (14088,504), (25526,416), (2648,512)] (by decide +kernel)
private theorem r58626 : OptReplay.Span certDb 58626 58627 :=
  OptReplay.advanceRup certDb 58626 [(47092,103), (56081,7), (42005,95), (7336,358), (7267,262), (7333,350), (24431,327), (4517,319), (7315,62), (13973,38), (1201,512)] (by decide +kernel)
private theorem r58627 : OptReplay.Span certDb 58627 58628 :=
  OptReplay.advanceRup certDb 58627 [(56495,263), (24330,367), (384,343), (45824,271), (25949,319), (377,375), (7267,6), (7315,62), (7468,278), (56005,39), (46573,103), (23600,87), (51604,23), (34111,31), (1200,47), (47952,327), (7336,358), (48013,110), (13973,94), (3262,335), (6714,79), (6489,119), (58608,184), (58612,214), (50442,151), (1234,148), (47012,213), (48816,238), (43539,157), (50265,207), (19021,192), (7376,152), (7416,200), (6179,512)] (by decide +kernel)
private theorem r58628 : OptReplay.Span certDb 58628 58629 :=
  OptReplay.advanceRup certDb 58628 [(24308,6), (56061,87), (46575,103), (46576,359), (7336,512)] (by decide +kernel)
private theorem r58629 : OptReplay.Span certDb 58629 58630 :=
  OptReplay.advanceRup certDb 58629 [(7345,382), (46576,86), (20122,342), (27462,23), (3271,279), (7286,512)] (by decide +kernel)
private theorem r58630 : OptReplay.Span certDb 58630 58631 :=
  OptReplay.advanceRup certDb 58630 [(25079,307), (21379,304), (48300,313), (674,331), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (55992,347), (30087,363), (29172,355), (56392,291), (659,337), (725,289), (24055,329), (58530,344), (30923,377), (31210,321), (36803,265), (56648,281), (18545,369), (58621,385), (21378,256), (56203,353), (5315,273), (58624,441), (7500,442), (27344,451), (55865,400), (58625,403), (21381,466), (27415,427), (58152,393), (58432,464), (22399,507), (42722,425), (22361,481), (14107,418), (277,449), (7524,504), (19981,459), (58533,482), (2342,491), (58575,34), (34672,411), (48803,394), (58577,67), (58597,74), (58620,91), (1254,476), (40238,409), (1263,500), (50454,3), (27239,404), (49289,445), (25178,437), (86,493), (55995,413), (36060,453), (58540,461), (1260,106), (57833,99), (1236,26), (36335,43), (23651,59), (1121,11), (36076,19), (44179,123), (1190,51), (58606,311), (7312,54), (58626,127), (7345,382), (58627,351), (7333,94), (46560,15), (58628,63), (7315,318), (58629,359), (7336,102), (1132,39), (28791,87), (56917,7), (42112,263), (7267,512)] (by decide +kernel)
private theorem r58631 : OptReplay.Span certDb 58631 58632 :=
  OptReplay.advanceRup certDb 58631 [(25079,307), (21379,304), (27344,451), (674,331), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (30087,363), (55992,347), (659,337), (725,289), (48300,313), (24055,329), (58530,344), (30923,377), (31210,321), (36803,265), (56648,281), (18545,369), (58621,385), (21378,256), (56203,353), (5315,273), (58624,441), (7500,442), (55865,400), (58625,403), (22399,507), (21381,466), (58432,464), (58152,393), (7524,504), (27415,427), (277,449), (42722,425), (19981,459), (22361,481), (58533,482), (14107,418), (34672,411), (2342,491), (48803,394), (58575,34), (58577,67), (58597,74), (58620,91), (1254,476), (58630,114), (22634,501), (56618,58), (25957,404), (58598,468), (41778,512)] (by decide +kernel)
private theorem r58632 : OptReplay.Span certDb 58632 58633 :=
  OptReplay.advanceRup certDb 58632 [(58576,67), (6590,107), (37816,43), (6666,27), (1260,492), (1242,428), (1236,412), (46999,512)] (by decide +kernel)
private theorem r58633 : OptReplay.Span certDb 58633 58634 :=
  OptReplay.advanceRup certDb 58633 [(1868,413), (24503,429), (18068,19), (1242,42), (50043,512)] (by decide +kernel)
private theorem r58634 : OptReplay.Span certDb 58634 58635 :=
  OptReplay.advanceRup certDb 58634 [(7345,382), (7333,94), (46560,15), (58628,63), (7315,318), (58629,359), (7336,102), (1132,39), (28791,87), (56917,7), (42112,263), (7267,512)] (by decide +kernel)
private theorem r58635 : OptReplay.Span certDb 58635 58636 :=
  OptReplay.advanceRup certDb 58635 [(56061,87), (57402,206), (58612,185), (58609,191), (7405,512)] (by decide +kernel)
private theorem r58636 : OptReplay.Span certDb 58636 58637 :=
  OptReplay.advanceRup certDb 58636 [(1254,476), (25079,307), (21379,304), (30087,363), (7520,360), (56074,265), (55970,377), (52909,321), (58631,297), (27344,451), (674,331), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (55992,347), (58576,67), (58632,115), (1263,500), (50454,3), (20,509), (49289,445), (34369,461), (27621,397), (58633,493), (1260,106), (23576,437), (41729,389), (7563,428), (19885,99), (1120,43), (23651,59), (1121,11), (36076,19), (58040,442), (50046,459), (23652,51), (56873,123), (55846,404), (22389,507), (53603,403), (58606,311), (55995,413), (36060,453), (7524,504), (14116,440), (7312,54), (39994,449), (68,409), (58622,272), (58626,127), (25732,337), (716,313), (7345,382), (58634,350), (56495,263), (24330,367), (384,343), (45824,271), (25949,319), (377,375), (7267,6), (7468,278), (7315,62), (56005,39), (46573,103), (47952,327), (51604,23), (56061,87), (34111,31), (1200,47), (13973,94), (57390,110), (6526,119), (56730,79), (58635,214), (49928,175), (50442,151), (1243,172), (1234,148), (47012,213), (50265,207), (1249,204), (36263,229), (5696,245), (45994,512)] (by decide +kernel)
private theorem r58637 : OptReplay.Span certDb 58637 58638 :=
  OptReplay.advanceRup certDb 58637 [(39265,107), (56747,115), (56283,19), (1263,500), (48864,27), (1868,413), (1236,512)] (by decide +kernel)
private theorem r58638 : OptReplay.Span certDb 58638 58639 :=
  OptReplay.advanceRup certDb 58638 [(45904,367), (7339,110), (44587,103), (7336,358), (383,263), (20122,342), (7267,6), (3270,295), (56005,39), (7296,512)] (by decide +kernel)
private theorem r58639 : OptReplay.Span certDb 58639 58640 :=
  OptReplay.advanceRup certDb 58639 [(56130,19), (56745,43), (17780,115), (1242,428), (57622,512)] (by decide +kernel)
private theorem r58640 : OptReplay.Span certDb 58640 58641 :=
  OptReplay.advanceRup certDb 58640 [(1254,476), (39265,107), (1260,492), (34305,509), (58637,59), (7298,66), (47089,83), (56130,19), (23222,99), (58639,123), (7270,26), (8903,468), (57722,484), (56347,512)] (by decide +kernel)
private theorem r58641 : OptReplay.Span certDb 58641 58642 :=
  OptReplay.advanceRup certDb 58641 [(7328,342), (47092,103), (56081,7), (42005,95), (7336,358), (7333,350), (584,327), (4174,367), (13944,278), (7339,110), (48319,22), (23555,512)] (by decide +kernel)
private theorem r58642 : OptReplay.Span certDb 58642 58643 :=
  OptReplay.advanceRup certDb 58642 [(7328,342), (58641,55), (7312,310), (633,279), (7286,22), (55961,7), (13944,326), (45557,271), (631,263), (54569,287), (17728,512)] (by decide +kernel)
private theorem r58643 : OptReplay.Span certDb 58643 58644 :=
  OptReplay.advanceRup certDb 58643 [(7345,126), (58642,86), (36157,55), (1053,95), (55993,39), (38794,23), (7312,310), (7333,350), (7296,294), (7286,278), (18400,302), (719,512)] (by decide +kernel)
private theorem r58644 : OptReplay.Span certDb 58644 58645 :=
  OptReplay.advanceRup certDb 58644 [(1053,95), (58595,512)] (by decide +kernel)
private theorem r58645 : OptReplay.Span certDb 58645 58646 :=
  OptReplay.advanceRup certDb 58645 [(58644,87), (7328,342), (384,351), (54754,326), (7333,94), (4217,367), (1055,31), (1047,119), (57244,111), (7339,512)] (by decide +kernel)
private theorem r58646 : OptReplay.Span certDb 58646 58647 :=
  OptReplay.advanceRup certDb 58646 [(58645,311), (7312,54), (36157,87), (58641,512)] (by decide +kernel)
private theorem r58647 : OptReplay.Span certDb 58647 58648 :=
  OptReplay.advanceRup certDb 58647 [(7328,342), (56331,39), (384,351), (58545,359), (7296,294), (7333,94), (20124,319), (7336,102), (40661,327), (46555,71), (46575,63), (16596,512)] (by decide +kernel)
private theorem r58648 : OptReplay.Span certDb 58648 58649 :=
  OptReplay.advanceRup certDb 58648 [(58647,86), (1168,79), (27462,23), (7286,278), (54085,367), (7339,110), (44587,103), (7336,358), (13985,326), (44349,512)] (by decide +kernel)
private theorem r58649 : OptReplay.Span certDb 58649 58650 :=
  OptReplay.advanceRup certDb 58649 [(7336,358), (7299,38), (54070,512)] (by decide +kernel)
private theorem r58650 : OptReplay.Span certDb 58650 58651 :=
  OptReplay.advanceRup certDb 58650 [(7312,310), (36108,119), (58595,94), (37117,63), (1145,79), (58649,102), (54084,111), (57113,39), (52748,295), (7296,512)] (by decide +kernel)
private theorem r58651 : OptReplay.Span certDb 58651 58652 :=
  OptReplay.advanceRup certDb 58651 [(1254,476), (37931,427), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (30087,363), (55992,347), (34466,411), (58636,35), (58640,2), (37808,67), (48709,19), (55859,83), (7298,58), (58539,402), (46595,395), (46308,467), (7541,458), (7571,506), (1251,468), (16942,509), (27224,501), (46616,429), (1263,114), (1242,42), (33491,107), (17780,123), (57904,99), (1189,51), (45584,443), (58643,382), (58646,127), (58648,55), (7312,310), (58650,87), (7328,342), (633,279), (54754,326), (40661,295), (7286,22), (7296,38), (42192,512)] (by decide +kernel)
private theorem r58652 : OptReplay.Span certDb 58652 58653 :=
  OptReplay.advanceRup certDb 58652 [(37808,67), (56029,35), (21564,11), (56049,99), (7298,58), (7280,26), (7320,106), (1208,51), (57261,512)] (by decide +kernel)
private theorem r58653 : OptReplay.Span certDb 58653 58654 :=
  OptReplay.advanceRup certDb 58653 [(58652,3), (7312,310), (58596,87), (7328,342), (36020,263), (54754,326), (40661,295), (4524,359), (7267,6), (7296,38), (7336,102), (55956,512)] (by decide +kernel)
private theorem r58654 : OptReplay.Span certDb 58654 58655 :=
  OptReplay.advanceRup certDb 58654 [(58652,3), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (55992,347), (58653,54), (58578,87), (58547,119), (7328,342), (58548,126), (47092,103), (58570,310), (54754,326), (4524,359), (7336,512)] (by decide +kernel)
private theorem r58655 : OptReplay.Span certDb 58655 58656 :=
  OptReplay.advanceRup certDb 58655 [(58652,3), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (55992,347), (58578,87), (47092,103), (42005,95), (58547,119), (7328,342), (7336,358), (7333,350), (58570,310), (4743,319), (39427,512)] (by decide +kernel)
private theorem r58656 : OptReplay.Span certDb 58656 58657 :=
  OptReplay.advanceRup certDb 58656 [(52770,375), (633,279), (628,335), (7286,22), (7324,78), (55961,7), (24109,38), (7267,262), (52744,327), (40540,366), (33943,350), (4182,359), (4743,319), (7336,102), (7315,62), (6878,512)] (by decide +kernel)
private theorem r58657 : OptReplay.Span certDb 58657 58658 :=
  OptReplay.advanceRup certDb 58657 [(58652,3), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (35847,11), (7280,26), (44179,123), (56076,19), (18505,99), (57282,42), (17080,51), (7329,114), (1124,59), (48855,35), (58654,383), (7345,126), (58655,55), (7312,310), (58656,343), (7328,86), (48800,79), (26813,7), (1053,95), (38794,23), (7267,262), (55316,512)] (by decide +kernel)
private theorem r58658 : OptReplay.Span certDb 58658 58659 :=
  OptReplay.advanceRup certDb 58658 [(1254,476), (34305,509), (37931,427), (7329,114), (8903,468), (22634,501), (56273,461), (56253,445), (1248,458), (31299,411), (1245,442), (32635,402), (19967,467), (45584,512)] (by decide +kernel)
private theorem r58659 : OptReplay.Span certDb 58659 58660 :=
  OptReplay.advanceRup certDb 58659 [(24503,501), (24511,512)] (by decide +kernel)
private theorem r58660 : OptReplay.Span certDb 58660 58661 :=
  OptReplay.advanceRup certDb 58660 [(58652,3), (751,259), (48800,79), (26813,7), (1053,95), (38794,23), (7267,262), (55316,512)] (by decide +kernel)
private theorem r58661 : OptReplay.Span certDb 58661 58662 :=
  OptReplay.advanceRup certDb 58661 [(7345,126), (55970,377), (52909,321), (632,303), (633,279), (628,335), (7286,22), (7324,78), (55961,7), (48139,119), (55943,47), (56100,71), (24109,38), (7267,262), (49849,366), (52744,327), (4965,287), (4182,359), (58554,31), (7336,102), (6878,63), (41374,95), (42033,15), (50839,238), (57967,175), (57683,207), (41269,214), (7391,168), (49275,255), (57371,199), (50443,151), (7443,248), (7409,192), (48868,272), (5549,201), (36309,329), (7416,512)] (by decide +kernel)
private theorem r58662 : OptReplay.Span certDb 58662 58663 :=
  OptReplay.advanceRup certDb 58662 [(58652,3), (56392,291), (25076,275), (29172,355), (25079,307), (30087,363), (674,331), (55992,347), (751,259), (7345,126), (58660,87), (7328,342), (58661,311), (7312,54), (58567,512)] (by decide +kernel)
private theorem r58663 : OptReplay.Span certDb 58663 58664 :=
  OptReplay.advanceRup certDb 58663 [(36020,263), (384,351), (7267,6), (7333,94), (38304,39), (56039,103), (7296,294), (7336,358), (3270,512)] (by decide +kernel)
private theorem r58664 : OptReplay.Span certDb 58664 58665 :=
  OptReplay.advanceRup certDb 58664 [(45746,71), (55990,39), (20463,103), (33939,31), (25334,15), (56038,94), (1175,23), (26561,47), (37514,79), (57252,110), (7299,54), (54503,207), (49275,255), (1249,204), (58030,150), (49959,143), (50442,215), (52838,247), (41269,174), (1264,244), (7425,222), (48607,213), (31955,237), (56938,230), (34409,239), (52140,156), (43539,149), (982,141), (16464,512)] (by decide +kernel)
private theorem r58665 : OptReplay.Span certDb 58665 58666 :=
  OptReplay.advanceRup certDb 58665 [(58652,3), (56392,291), (25076,275), (29172,355), (25079,307), (30087,363), (55992,347), (751,259), (58662,382), (58663,343), (7328,86), (36108,119), (58660,127), (58664,7), (7267,262), (383,359), (7336,102), (54084,111), (7339,366), (54097,351), (56139,335), (56967,310), (42173,512)] (by decide +kernel)
private theorem r58666 : OptReplay.Span certDb 58666 58667 :=
  OptReplay.advanceRup certDb 58666 [(37931,427), (1254,476), (58657,107), (1260,492), (56636,405), (58659,429), (1242,42), (34305,509), (58652,3), (7320,66), (44209,11), (52202,123), (7280,26), (7329,114), (8903,468), (58658,58), (1211,19), (22634,501), (23551,51), (25957,402), (56273,461), (46308,467), (1248,458), (45584,443), (58665,34), (19603,512)] (by decide +kernel)
private theorem r58667 : OptReplay.Span certDb 58667 58668 :=
  OptReplay.advanceRup certDb 58667 [(7345,382), (36020,343), (54097,351), (56139,335), (56967,310), (42173,512)] (by decide +kernel)
private theorem r58668 : OptReplay.Span certDb 58668 58669 :=
  OptReplay.advanceRup certDb 58668 [(58652,3), (56392,291), (25079,307), (30087,363), (55992,347), (25076,275), (751,259), (36108,119), (58660,127), (7345,382), (58664,7), (7267,262), (52744,327), (383,359), (58667,367), (7339,110), (7507,334), (41805,351), (56023,23), (3322,311), (7333,94), (7312,54), (52837,512)] (by decide +kernel)
private theorem r58669 : OptReplay.Span certDb 58669 58670 :=
  OptReplay.advanceRup certDb 58669 [(48139,119), (1050,63), (49472,38), (34823,31), (57244,95), (23555,55), (7315,318), (7333,350), (7312,310), (4743,512)] (by decide +kernel)
private theorem r58670 : OptReplay.Span certDb 58670 58671 :=
  OptReplay.advanceRup certDb 58670 [(25732,337), (726,281), (36309,329), (7377,152), (17534,512)] (by decide +kernel)
private theorem r58671 : OptReplay.Span certDb 58671 58672 :=
  OptReplay.advanceRup certDb 58671 [(45827,153), (5550,185), (7377,280), (7405,312), (715,512)] (by decide +kernel)
private theorem r58672 : OptReplay.Span certDb 58672 58673 :=
  OptReplay.advanceRup certDb 58672 [(1252,212), (48823,143), (48139,119), (28826,103), (39588,31), (24109,38), (1152,95), (51604,55), (56100,71), (55943,47), (55970,377), (52909,321), (49275,255), (57342,239), (41269,174), (7443,248), (1261,236), (53856,191), (41596,245), (1264,246), (49214,222), (49213,230), (54337,167), (56084,159), (5581,199), (7409,192), (53884,176), (58671,201), (7416,328), (44661,256), (56696,289), (56501,281), (7381,160), (7377,152), (6201,512)] (by decide +kernel)
private theorem r58673 : OptReplay.Span certDb 58673 58674 :=
  OptReplay.advanceRup certDb 58673 [(48139,119), (28826,103), (24109,38), (1152,95), (56100,71), (55943,47), (56074,265), (48823,143), (1252,212), (7360,136), (58672,206), (56761,247), (49852,199), (1264,244), (41285,150), (50971,255), (832,221), (35889,239), (40422,167), (53705,191), (39760,512)] (by decide +kernel)
private theorem r58674 : OptReplay.Span certDb 58674 58675 :=
  OptReplay.advanceRup certDb 58674 [(24109,38), (48139,119), (24342,303), (36020,383), (55970,377), (52909,321), (4756,287), (56488,310), (4743,319), (4747,295), (7315,62), (39588,31), (28826,103), (58673,214), (45001,255), (49928,175), (57371,199), (50442,151), (7443,248), (7391,168), (7409,192), (48868,272), (809,185), (5549,201), (5522,225), (36309,329), (56695,353), (716,313), (7431,230), (7416,206), (7405,190), (54462,236), (54452,512)] (by decide +kernel)
private theorem r58675 : OptReplay.Span certDb 58675 58676 :=
  OptReplay.advanceRup certDb 58675 [(7328,342), (58652,3), (7267,262), (52744,327), (36020,383), (635,279), (7345,126), (7286,22), (58669,111), (7339,366), (4182,359), (4216,335), (34710,271), (7324,78), (24109,38), (58674,351), (7333,94), (42173,311), (56447,55), (7312,512)] (by decide +kernel)
private theorem r58676 : OptReplay.Span certDb 58676 58677 :=
  OptReplay.advanceRup certDb 58676 [(40422,167), (7399,174), (1240,164), (5624,247), (5691,245), (1264,512)] (by decide +kernel)
private theorem r58677 : OptReplay.Span certDb 58677 58678 :=
  OptReplay.advanceRup certDb 58677 [(50265,212), (47012,149), (1234,150), (49959,143), (50442,215), (35876,239), (58609,191), (58611,172), (58676,254), (55240,247), (1264,244), (53415,141), (41596,237), (16464,512)] (by decide +kernel)
private theorem r58678 : OptReplay.Span certDb 58678 58679 :=
  OptReplay.advanceRup certDb 58678 [(45746,71), (46560,15), (55985,127), (56039,103), (38304,39), (7345,382), (7296,294), (39099,271), (56036,303), (40661,327), (3270,359), (54754,311), (20124,319), (7312,54), (7315,62), (51604,23), (34111,31), (1200,47), (6526,119), (56730,79), (25142,110), (7286,278), (7324,334), (4215,367), (58677,207), (49275,255), (1249,204), (48608,175), (57402,214), (1243,172), (7391,168), (50442,151), (959,213), (44738,253), (1234,148), (48816,238), (34436,223), (8904,246), (815,143), (49021,199), (7360,136), (7409,192), (886,233), (6020,225), (14065,184), (39424,512)] (by decide +kernel)
private theorem r58679 : OptReplay.Span certDb 58679 58680 :=
  OptReplay.advanceRup certDb 58679 [(1254,476), (37931,427), (56074,265), (55970,377), (52909,321), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (30087,363), (55992,347), (58657,107), (1260,492), (56636,405), (58659,429), (1242,42), (58666,98), (49098,11), (56412,19), (37789,123), (55945,35), (38061,51), (27854,59), (7280,26), (58668,87), (7328,342), (58675,6), (49478,263), (58678,95), (7333,350), (42552,23), (384,383), (7286,278), (7345,126), (44128,358), (48321,103), (48319,512)] (by decide +kernel)
private theorem r58680 : OptReplay.Span certDb 58680 58681 :=
  OptReplay.advanceRup certDb 58680 [(1260,492), (7339,366), (56636,405), (58659,429), (1242,42), (1181,51), (7312,310), (4763,335), (4249,303), (47661,295), (19459,359), (7296,34), (7336,98), (55945,512)] (by decide +kernel)
private theorem r58681 : OptReplay.Span certDb 58681 58682 :=
  OptReplay.advanceRup certDb 58681 [(7333,350), (42777,19), (7286,278), (58652,3), (1254,476), (19885,99), (38952,26), (47025,51), (7336,358), (7312,310), (450,375), (39422,271), (698,319), (53844,327), (53917,115), (1263,500), (13950,10), (49289,445), (43194,67), (47142,43), (41936,59), (50271,512)] (by decide +kernel)
private theorem r58682 : OptReplay.Span certDb 58682 58683 :=
  OptReplay.advanceRup certDb 58682 [(56666,51), (7296,294), (7312,310), (4762,335), (47661,512)] (by decide +kernel)
private theorem r58683 : OptReplay.Span certDb 58683 58684 :=
  OptReplay.advanceRup certDb 58683 [(42777,19), (58652,3), (1254,476), (56081,55), (55941,39), (55961,23), (34721,103), (55985,95), (44438,111), (7286,278), (7333,350), (58680,106), (58682,34), (56008,123), (58681,512)] (by decide +kernel)
private theorem r58684 : OptReplay.Span certDb 58684 58685 :=
  OptReplay.advanceRup certDb 58684 [(755,271), (682,327), (19885,99), (38952,26), (7336,358), (4517,319), (7315,58), (19512,375), (53917,115), (41936,11), (13950,512)] (by decide +kernel)
private theorem r58685 : OptReplay.Span certDb 58685 58686 :=
  OptReplay.advanceRup certDb 58685 [(45590,310), (4762,335), (47661,512)] (by decide +kernel)
private theorem r58686 : OptReplay.Span certDb 58686 58687 :=
  OptReplay.advanceRup certDb 58686 [(58652,3), (751,259), (7267,262), (42777,19), (55992,347), (25076,275), (7286,278), (40008,95), (7272,70), (50068,39), (41949,111), (7333,350), (55316,78), (47681,103), (56063,63), (58685,295), (7296,34), (38952,26), (58684,107), (57256,512)] (by decide +kernel)
private theorem r58687 : OptReplay.Span certDb 58687 58688 :=
  OptReplay.advanceRup certDb 58687 [(7336,358), (7315,58), (56784,67), (1124,43), (16618,366), (13979,302), (4192,512)] (by decide +kernel)
private theorem r58688 : OptReplay.Span certDb 58688 58689 :=
  OptReplay.advanceRup certDb 58688 [(19459,302), (4192,512)] (by decide +kernel)
private theorem r58689 : OptReplay.Span certDb 58689 58690 :=
  OptReplay.advanceRup certDb 58689 [(58685,295), (45591,383), (682,327), (7336,358), (4517,319), (4512,335), (58688,367), (23553,311), (7312,54), (23622,63), (23555,111), (58687,512)] (by decide +kernel)
private theorem r58690 : OptReplay.Span certDb 58690 58691 :=
  OptReplay.advanceRup certDb 58690 [(48139,119), (58689,102), (47092,55), (1106,111), (36453,63), (7312,310), (42306,42), (698,319), (1124,59), (7315,512)] (by decide +kernel)
private theorem r58691 : OptReplay.Span certDb 58691 58692 :=
  OptReplay.advanceRup certDb 58691 [(7267,262), (40019,366), (56784,67), (1124,43), (34505,271), (34508,383), (13944,326), (13979,302), (4206,512)] (by decide +kernel)
private theorem r58692 : OptReplay.Span certDb 58692 58693 :=
  OptReplay.advanceRup certDb 58692 [(7267,262), (42777,19), (47092,55), (1106,111), (36453,63), (7312,310), (40019,366), (58691,59), (7315,318), (49261,66), (588,327), (42236,42), (57258,512)] (by decide +kernel)
private theorem r58693 : OptReplay.Span certDb 58693 58694 :=
  OptReplay.advanceRup certDb 58693 [(48139,119), (58652,3), (7267,262), (42777,19), (1254,476), (47164,123), (38952,26), (57256,106), (49157,99), (57339,51), (58690,279), (58692,103), (7336,358), (24431,327), (13944,66), (31686,59), (57258,43), (28439,11), (6585,115), (38491,445), (57735,461), (1263,500), (1245,442), (1248,458), (34050,512)] (by decide +kernel)
private theorem r58694 : OptReplay.Span certDb 58694 58695 :=
  OptReplay.advanceRup certDb 58694 [(21379,304), (7520,360), (55970,377), (52909,321), (36069,337), (44661,256), (56696,289), (56501,281), (575,353), (34693,344), (4118,369), (39421,313), (49374,400), (58623,441), (7500,512)] (by decide +kernel)
private theorem r58695 : OptReplay.Span certDb 58695 58696 :=
  OptReplay.advanceRup certDb 58695 [(56330,38), (35810,78), (7333,350), (58652,3), (37931,427), (58683,7), (7267,262), (42777,19), (1254,476), (21379,304), (7520,360), (55970,377), (52909,321), (47025,51), (7297,114), (50469,59), (7336,358), (22634,501), (57674,26), (32039,66), (1063,123), (37706,11), (555,287), (22272,375), (554,295), (383,383), (24431,327), (4517,319), (4512,335), (6585,107), (7475,310), (40540,366), (7315,62), (1260,492), (44102,271), (39427,343), (49850,111), (4192,303), (58673,214), (56636,405), (55954,397), (34305,509), (21950,458), (45001,255), (49928,175), (57371,199), (1233,402), (49155,395), (19967,467), (42520,469), (7443,248), (7391,168), (7409,192), (26549,388), (5549,201), (49589,485), (22437,443), (58694,329), (7416,206), (40402,143), (49860,167), (41292,512)] (by decide +kernel)
private theorem r58696 : OptReplay.Span certDb 58696 58697 :=
  OptReplay.advanceRup certDb 58696 [(56330,38), (56060,71), (7333,350), (58652,3), (37931,427), (58683,7), (7267,262), (42777,19), (1254,476), (58695,98), (49157,27), (48711,58), (42337,10), (57674,115), (56095,67), (57488,123), (1263,500), (34505,271), (13944,326), (24221,421), (45477,383), (56487,310), (34707,287), (42786,366), (589,295), (31869,375), (4206,303), (57484,43), (38294,111), (13967,54), (13979,62), (23622,512)] (by decide +kernel)
private theorem r58697 : OptReplay.Span certDb 58697 58698 :=
  OptReplay.advanceRup certDb 58697 [(58652,3), (7267,262), (42777,19), (7280,10), (57674,115), (56095,67), (1263,500), (7298,58), (34505,271), (13944,326), (24221,421), (57488,123), (45477,383), (56487,310), (34707,287), (42786,366), (4206,303), (57484,43), (13979,512)] (by decide +kernel)
private theorem r58698 : OptReplay.Span certDb 58698 58699 :=
  OptReplay.advanceRup certDb 58698 [(37931,427), (58683,7), (7333,350), (56330,38), (56060,71), (49255,47), (35810,78), (58693,35), (48139,119), (58652,3), (7267,262), (42777,19), (1254,476), (21379,304), (7520,360), (56074,265), (55970,377), (52909,321), (27344,451), (58696,102), (47092,55), (1106,111), (1052,31), (36453,63), (42033,15), (50839,238), (57967,175), (57683,207), (49275,255), (57342,214), (57371,199), (58697,26), (49157,99), (57339,51), (7312,310), (7297,114), (50469,59), (40019,366), (32039,66), (37706,11), (7315,318), (6585,107), (45904,383), (588,327), (26604,303), (4759,335), (1260,492), (7443,248), (7409,192), (7391,168), (56636,405), (21950,458), (5549,201), (1233,402), (49155,395), (28551,467), (7416,328), (49881,506), (36069,337), (44661,256), (56696,289), (56501,281), (575,353), (58694,442), (34693,344), (4118,369), (49374,400), (58532,385), (58625,512)] (by decide +kernel)
private theorem r58699 : OptReplay.Span certDb 58699 58700 :=
  OptReplay.advanceRup certDb 58699 [(35810,78), (56060,71), (49255,47), (48139,119), (58652,3), (7267,262), (44179,123), (49157,99), (57339,51), (58690,107), (50469,59), (49849,366), (511,319), (58688,359), (7315,62), (7336,102), (28826,512)] (by decide +kernel)
private theorem r58700 : OptReplay.Span certDb 58700 58701 :=
  OptReplay.advanceRup certDb 58700 [(37931,427), (58683,7), (42777,19), (1254,476), (7333,350), (56330,38), (56060,71), (49255,47), (35810,78), (58693,35), (58698,278), (58699,27), (7280,10), (57674,115), (56095,67), (38742,445), (1263,500), (7298,58), (24221,421), (20,509), (34369,461), (57484,43), (56861,51), (1248,458), (1242,428), (49155,395), (28551,467), (34487,512)] (by decide +kernel)
private theorem r58701 : OptReplay.Span certDb 58701 58702 :=
  OptReplay.advanceRup certDb 58701 [(42777,19), (1254,476), (37931,427), (7280,10), (38952,35), (57674,115), (56095,67), (38742,445), (1263,500), (7298,58), (24221,421), (20,509), (34369,461), (57484,43), (56861,51), (1248,458), (1242,428), (49155,395), (28551,467), (34487,512)] (by decide +kernel)
private theorem r58702 : OptReplay.Span certDb 58702 58703 :=
  OptReplay.advanceRup certDb 58702 [(49157,99), (7297,114), (50469,59), (32039,66), (7315,318), (6585,107), (696,295), (7339,366), (7296,38), (42173,350), (41374,103), (4517,359), (7336,512)] (by decide +kernel)
private theorem r58703 : OptReplay.Span certDb 58703 58704 :=
  OptReplay.advanceRup certDb 58703 [(42777,19), (698,279), (44966,327), (42236,42), (13944,66), (57171,115), (57633,512)] (by decide +kernel)
private theorem r58704 : OptReplay.Span certDb 58704 58705 :=
  OptReplay.advanceRup certDb 58704 [(25079,307), (21379,304), (58631,297), (30087,363), (7520,360), (58651,75), (58679,82), (58652,3), (58701,26), (57339,51), (44179,123), (42777,19), (1254,476), (37931,427), (674,331), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (55992,347), (58683,7), (7267,262), (58686,22), (48139,119), (58700,94), (42005,55), (55965,63), (1055,31), (57244,111), (7312,310), (58702,34), (57256,106), (58703,319), (7315,58), (23289,115), (41936,11), (1124,43), (57012,461), (1263,500), (1242,428), (34340,458), (37898,445), (57323,493), (23570,402), (27621,397), (55846,404), (57977,512)] (by decide +kernel)
private theorem r58705 : OptReplay.Span certDb 58705 58706 :=
  OptReplay.advanceRup certDb 58705 [(57256,106), (44179,123), (42777,19), (23289,115), (41936,11), (1124,43), (57012,461), (1263,500), (1242,428), (34340,458), (37898,445), (57323,493), (23570,402), (27621,397), (55846,404), (57977,512)] (by decide +kernel)
private theorem r58706 : OptReplay.Span certDb 58706 58707 :=
  OptReplay.advanceRup certDb 58706 [(37931,427), (49289,445), (34369,461), (1245,442), (1248,458), (2607,483), (58524,512)] (by decide +kernel)
private theorem r58707 : OptReplay.Span certDb 58707 58708 :=
  OptReplay.advanceRup certDb 58707 [(58652,3), (58701,26), (57339,51), (49157,99), (44179,123), (42777,19), (1254,476), (37931,427), (674,331), (25079,307), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (30087,363), (55992,347), (57256,106), (58705,59), (58706,501), (1263,114), (6600,43), (6648,67), (58584,310), (58594,54), (58588,512)] (by decide +kernel)
private theorem r58708 : OptReplay.Span certDb 58708 58709 :=
  OptReplay.advanceRup certDb 58708 [(552,359), (3253,367), (7336,102), (7339,110), (31853,15), (23547,512)] (by decide +kernel)
private theorem r58709 : OptReplay.Span certDb 58709 58710 :=
  OptReplay.advanceRup certDb 58709 [(7345,382), (42192,23), (49849,366), (54085,512)] (by decide +kernel)
private theorem r58710 : OptReplay.Span certDb 58710 58711 :=
  OptReplay.advanceRup certDb 58710 [(696,319), (58708,63), (7315,512)] (by decide +kernel)
private theorem r58711 : OptReplay.Span certDb 58711 58712 :=
  OptReplay.advanceRup certDb 58711 [(25079,307), (21379,304), (58631,297), (30087,363), (7520,360), (58651,75), (58679,82), (58652,3), (58701,26), (57339,51), (49157,99), (44179,123), (42777,19), (56074,265), (55970,377), (52909,321), (674,331), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (55992,347), (58704,127), (7345,382), (58707,35), (7297,114), (50469,59), (32039,66), (6585,107), (58709,39), (7296,294), (58710,311), (7312,54), (58638,319), (7315,62), (51604,23), (34111,31), (1200,47), (46575,103), (7286,278), (54085,367), (56778,71), (7273,6), (7336,358), (56808,271), (7339,110), (25129,15), (36699,327), (21497,334), (6489,119), (3262,351), (23495,303), (56813,79), (58677,207), (49275,255), (1249,204), (48608,175), (57402,214), (1243,172), (7391,168), (50442,151), (959,213), (44738,253), (1234,148), (48816,238), (34436,223), (8904,246), (815,143), (49021,199), (7360,136), (7409,192), (886,233), (6020,225), (14065,184), (39424,512)] (by decide +kernel)
private theorem r58712 : OptReplay.Span certDb 58712 58713 :=
  OptReplay.advanceRup certDb 58712 [(49157,99), (7297,114), (50469,59), (58667,367), (32039,66), (7339,106), (6585,512)] (by decide +kernel)
private theorem r58713 : OptReplay.Span certDb 58713 58714 :=
  OptReplay.advanceRup certDb 58713 [(37931,427), (25079,307), (30087,363), (7520,360), (58631,297), (21379,304), (674,331), (7491,298), (751,259), (25076,275), (7451,322), (56892,315), (56392,291), (29172,355), (55992,347), (1254,476), (58651,75), (58652,3), (58679,82), (42777,19), (58701,26), (44179,123), (49157,99), (57339,51), (58711,86), (36108,119), (58660,127), (7345,382), (58664,7), (7267,262), (383,359), (7336,102), (54084,111), (58712,34), (58705,59), (58578,55), (58596,311), (7312,512)] (by decide +kernel)
private theorem r58714 : OptReplay.Span certDb 58714 58715 :=
  OptReplay.advanceRup certDb 58714 [(44179,123), (25633,115), (56009,99), (48856,82), (45070,106), (41820,507), (41819,444), (7571,466), (20088,402), (50358,512)] (by decide +kernel)
private theorem r58715 : OptReplay.Span certDb 58715 58716 :=
  OptReplay.advanceRup certDb 58715 [(21945,83), (27307,59), (47582,75), (44179,123), (48343,19), (58559,67), (7269,2), (45699,43), (32039,115), (7320,106), (57943,501), (1263,512)] (by decide +kernel)
private theorem r58716 : OptReplay.Span certDb 58716 58717 :=
  OptReplay.advanceRup certDb 58716 [(27344,451), (44179,123), (47582,75), (27307,59), (1166,11), (58714,35), (21945,83), (58715,98), (56049,3), (43593,18), (6919,67), (18505,107), (49118,42), (43046,51), (23782,115), (19937,509), (1260,492), (1263,500), (8903,468), (38364,445), (54506,443), (1245,512)] (by decide +kernel)
private theorem r58717 : OptReplay.Span certDb 58717 58718 :=
  OptReplay.advanceRup certDb 58717 [(37931,427), (55975,509), (86,405), (8903,468), (27224,477), (38364,445), (47445,453), (93,437), (1873,389), (7555,420), (7548,412), (28635,429), (57849,402), (46308,467), (23427,443), (7571,506), (28611,482), (57677,512)] (by decide +kernel)
private theorem r58718 : OptReplay.Span certDb 58718 58719 :=
  OptReplay.advanceRup certDb 58718 [(1028,161), (48866,256), (48861,225), (7381,288), (7431,352), (35212,512)] (by decide +kernel)
private theorem r58719 : OptReplay.Span certDb 58719 58720 :=
  OptReplay.advanceRup certDb 58719 [(7296,38), (56331,55), (37054,103), (13967,512)] (by decide +kernel)
private theorem r58720 : OptReplay.Span certDb 58720 58721 :=
  OptReplay.advanceRup certDb 58720 [(33943,350), (4743,512)] (by decide +kernel)
private theorem r58721 : OptReplay.Span certDb 58721 58722 :=
  OptReplay.advanceRup certDb 58721 [(7267,262), (45451,38), (50068,22), (58720,311), (7312,54), (23555,111), (7339,366), (42171,294), (51073,375), (34848,512)] (by decide +kernel)
private theorem r58722 : OptReplay.Span certDb 58722 58723 :=
  OptReplay.advanceRup certDb 58722 [(40661,295), (56422,367), (7296,38), (7339,110), (44452,512)] (by decide +kernel)
private theorem r58723 : OptReplay.Span certDb 58723 58724 :=
  OptReplay.advanceRup certDb 58723 [(46573,103), (58545,359), (7336,512)] (by decide +kernel)
private theorem r58724 : OptReplay.Span certDb 58724 58725 :=
  OptReplay.advanceRup certDb 58724 [(20124,319), (7336,102), (7315,62), (34756,79), (36313,512)] (by decide +kernel)
private theorem r58725 : OptReplay.Span certDb 58725 58726 :=
  OptReplay.advanceRup certDb 58725 [(3271,279), (3270,295), (7286,22), (7296,38), (42192,512)] (by decide +kernel)
private theorem r58726 : OptReplay.Span certDb 58726 58727 :=
  OptReplay.advanceRup certDb 58726 [(48343,19), (7345,382), (34628,375), (23500,327), (58723,55), (7312,50), (50478,106), (58725,359), (7336,102), (7486,294), (58724,58), (49955,118), (49480,23), (44557,111), (37208,271), (56138,115), (13950,512)] (by decide +kernel)
private theorem r58727 : OptReplay.Span certDb 58727 58728 :=
  OptReplay.advanceRup certDb 58727 [(55941,39), (55961,23), (34721,103), (7296,294), (7286,278), (7336,358), (4530,512)] (by decide +kernel)
private theorem r58728 : OptReplay.Span certDb 58728 58729 :=
  OptReplay.advanceRup certDb 58728 [(48343,19), (58727,127), (7345,382), (58726,310), (58725,359), (633,279), (7336,102), (7286,22), (49480,512)] (by decide +kernel)
private theorem r58729 : OptReplay.Span certDb 58729 58730 :=
  OptReplay.advanceRup certDb 58729 [(44128,351), (7459,286), (44639,303), (34772,319), (13979,42), (7315,58), (34519,512)] (by decide +kernel)
private theorem r58730 : OptReplay.Span certDb 58730 58731 :=
  OptReplay.advanceRup certDb 58730 [(56138,115), (48927,501), (1263,512)] (by decide +kernel)
private theorem r58731 : OptReplay.Span certDb 58731 58732 :=
  OptReplay.advanceRup certDb 58731 [(4530,295), (511,319), (31190,512)] (by decide +kernel)
private theorem r58732 : OptReplay.Span certDb 58732 58733 :=
  OptReplay.advanceRup certDb 58732 [(57371,199), (51591,191), (56723,512)] (by decide +kernel)
private theorem r58733 : OptReplay.Span certDb 58733 58734 :=
  OptReplay.advanceRup certDb 58733 [(56897,230), (51373,222), (49187,512)] (by decide +kernel)
private theorem r58734 : OptReplay.Span certDb 58734 58735 :=
  OptReplay.advanceRup certDb 58734 [(21868,507), (34512,442), (56303,411), (58575,483), (21382,512)] (by decide +kernel)
private theorem r58735 : OptReplay.Span certDb 58735 58736 :=
  OptReplay.advanceRup certDb 58735 [(37808,67), (16618,74), (7339,106), (55867,114), (23682,512)] (by decide +kernel)
private theorem r58736 : OptReplay.Span certDb 58736 58737 :=
  OptReplay.advanceRup certDb 58736 [(52249,19), (44651,512)] (by decide +kernel)
private theorem r58737 : OptReplay.Span certDb 58737 58738 :=
  OptReplay.advanceRup certDb 58737 [(39588,31), (1050,111), (55965,95), (53900,38), (46259,78), (56250,47), (57371,215), (48823,143), (1252,212), (57342,239), (1261,236), (53856,191), (49214,222), (5581,231), (49213,512)] (by decide +kernel)
private theorem r58738 : OptReplay.Span certDb 58738 58739 :=
  OptReplay.advanceRup certDb 58738 [(56927,507), (234,443), (18475,459), (1245,444), (1248,460), (17708,453), (40733,509), (44095,512)] (by decide +kernel)
private theorem r58739 : OptReplay.Span certDb 58739 58740 :=
  OptReplay.advanceRup certDb 58739 [(7329,114), (7298,58), (35078,512)] (by decide +kernel)
private theorem r58740 : OptReplay.Span certDb 58740 58741 :=
  OptReplay.advanceRup certDb 58740 [(25311,443), (35353,427), (1245,444), (1242,428), (321,512)] (by decide +kernel)
private theorem r58741 : OptReplay.Span certDb 58741 58742 :=
  OptReplay.advanceRup certDb 58741 [(49101,19), (58740,419), (1239,420), (35352,445), (52058,453), (24935,512)] (by decide +kernel)
private theorem r58742 : OptReplay.Span certDb 58742 58743 :=
  OptReplay.advanceRup certDb 58742 [(49101,19), (43107,83), (45702,67), (7269,2), (48414,99), (50478,106), (56302,123), (47582,75), (27307,59), (32039,115), (57943,501), (58741,499), (1263,512)] (by decide +kernel)
private theorem r58743 : OptReplay.Span certDb 58743 58744 :=
  OptReplay.advanceRup certDb 58743 [(647,331), (57255,512)] (by decide +kernel)
private theorem r58744 : OptReplay.Span certDb 58744 58745 :=
  OptReplay.advanceRup certDb 58744 [(7345,126), (13979,110), (47757,512)] (by decide +kernel)
private theorem r58745 : OptReplay.Span certDb 58745 58746 :=
  OptReplay.advanceRup certDb 58745 [(45392,323), (56662,379), (4883,307), (733,291), (42645,371), (7481,354), (4844,315), (57672,512)] (by decide +kernel)
private theorem r58746 : OptReplay.Span certDb 58746 58747 :=
  OptReplay.advanceRup certDb 58746 [(56470,392), (2455,385), (21378,256), (34631,512)] (by decide +kernel)
private theorem r58747 : OptReplay.Span certDb 58747 58748 :=
  OptReplay.advanceRup certDb 58747 [(56512,441), (7508,328), (7500,312), (31926,512)] (by decide +kernel)
private theorem r58748 : OptReplay.Span certDb 58748 58749 :=
  OptReplay.advanceRup certDb 58748 [(28597,507), (33529,417), (7478,288), (58747,456), (56440,433), (33731,505), (21379,304), (7524,376), (44222,512)] (by decide +kernel)
private theorem r58749 : OptReplay.Span certDb 58749 58750 :=
  OptReplay.advanceRup certDb 58749 [(25752,265), (14086,424), (56777,337), (2959,465), (7510,512)] (by decide +kernel)
private theorem r58750 : OptReplay.Span certDb 58750 58751 :=
  OptReplay.advanceRup certDb 58750 [(7460,264), (41786,307), (25752,305), (21379,512)] (by decide +kernel)
private theorem r58751 : OptReplay.Span certDb 58751 58752 :=
  OptReplay.advanceRup certDb 58751 [(46595,395), (7500,442), (52750,337), (47029,265), (22942,499), (7522,368), (36496,329), (38024,289), (7508,458), (36493,353), (14086,418), (2607,483), (7518,512)] (by decide +kernel)
private theorem r58752 : OptReplay.Span certDb 58752 58753 :=
  OptReplay.advanceRup certDb 58752 [(100,499), (27344,451), (21384,482), (41423,411), (56424,467), (7476,280), (7510,336), (5061,512)] (by decide +kernel)
private theorem r58753 : OptReplay.Span certDb 58753 58754 :=
  OptReplay.advanceRup certDb 58753 [(2350,483), (28426,427), (7518,352), (34914,377), (582,281), (4697,345), (24287,305), (21389,410), (41424,466), (56176,507), (38759,368), (14116,296), (4109,512)] (by decide +kernel)
private theorem r58754 : OptReplay.Span certDb 58754 58755 :=
  OptReplay.advanceRup certDb 58754 [(48466,299), (7518,352), (7488,296), (4109,512)] (by decide +kernel)
private theorem r58755 : OptReplay.Span certDb 58755 58756 :=
  OptReplay.advanceRup certDb 58755 [(42142,307), (24281,266), (56574,512)] (by decide +kernel)
private theorem r58756 : OptReplay.Span certDb 58756 58757 :=
  OptReplay.advanceRup certDb 58756 [(22399,402), (22389,458), (2608,483), (38362,427), (28597,418), (45587,123), (16942,509), (56086,26), (21868,467), (26809,475), (49399,3), (23427,388), (52913,42), (52914,429), (57604,501), (1263,114), (56576,66), (56110,99), (31686,83), (45584,512)] (by decide +kernel)
private theorem r58757 : OptReplay.Span certDb 58757 58758 :=
  OptReplay.advanceRup certDb 58757 [(7315,318), (34848,263), (7267,6), (45746,71), (37983,39), (7300,94), (55985,127), (7345,382), (20124,358), (3270,512)] (by decide +kernel)
private theorem r58758 : OptReplay.Span certDb 58758 58759 :=
  OptReplay.advanceRup certDb 58758 [(20124,358), (3270,512)] (by decide +kernel)
private theorem r58759 : OptReplay.Span certDb 58759 58760 :=
  OptReplay.advanceRup certDb 58759 [(45702,91), (51163,83), (55900,99), (1189,75), (58658,512)] (by decide +kernel)
private theorem r58760 : OptReplay.Span certDb 58760 58761 :=
  OptReplay.advanceRup certDb 58760 [(7312,310), (633,279), (4747,351), (696,319), (56619,366), (33943,263), (13959,30), (3253,383), (4222,271), (7267,6), (50479,512)] (by decide +kernel)
private theorem r58761 : OptReplay.Span certDb 58761 58762 :=
  OptReplay.advanceRup certDb 58761 [(34111,31), (51604,23), (36020,383), (56435,286), (739,271), (7345,126), (4756,351), (13952,78), (49989,14), (6316,512)] (by decide +kernel)
private theorem r58762 : OptReplay.Span certDb 58762 58763 :=
  OptReplay.advanceRup certDb 58762 [(57137,98), (23782,91), (24608,512)] (by decide +kernel)
private theorem r58763 : OptReplay.Span certDb 58763 58764 :=
  OptReplay.advanceRup certDb 58763 [(6020,137), (5737,241), (7361,512)] (by decide +kernel)
private theorem r58764 : OptReplay.Span certDb 58764 58765 :=
  OptReplay.advanceRup certDb 58764 [(970,129), (969,145), (807,249), (971,177), (6140,161), (40766,233), (43673,184), (58763,225), (7382,240), (7350,152), (5758,512)] (by decide +kernel)
private theorem r58765 : OptReplay.Span certDb 58765 58766 :=
  OptReplay.advanceRup certDb 58765 [(50604,156), (899,512)] (by decide +kernel)
private theorem r58766 : OptReplay.Span certDb 58766 58767 :=
  OptReplay.advanceRup certDb 58766 [(900,165), (58059,512)] (by decide +kernel)
private theorem r58767 : OptReplay.Span certDb 58767 58768 :=
  OptReplay.advanceRup certDb 58767 [(275,433), (21379,304), (42072,257), (56292,361), (21378,384), (7520,488), (56486,497), (24286,512)] (by decide +kernel)
private theorem r58768 : OptReplay.Span certDb 58768 58769 :=
  OptReplay.advanceRup certDb 58768 [(56126,313), (36677,345), (23531,337), (28580,512)] (by decide +kernel)
private theorem r58769 : OptReplay.Span certDb 58769 58770 :=
  OptReplay.advanceRup certDb 58769 [(40635,297), (23531,312), (56241,369), (5050,281), (7522,496), (7476,408), (27310,512)] (by decide +kernel)
private theorem r58770 : OptReplay.Span certDb 58770 58771 :=
  OptReplay.advanceRup certDb 58770 [(7476,280), (14096,264), (754,512)] (by decide +kernel)
private theorem r58771 : OptReplay.Span certDb 58771 58772 :=
  OptReplay.advanceRup certDb 58771 [(1200,47), (1243,174), (54337,247), (1002,191), (5826,239), (1264,118), (8889,126), (41471,71), (23622,512)] (by decide +kernel)
private theorem r58772 : OptReplay.Span certDb 58772 58773 :=
  OptReplay.advanceRup certDb 58772 [(278,385), (35117,489), (35186,417), (47692,425), (7526,392), (56538,409), (2147,497), (21675,512)] (by decide +kernel)
private theorem r58773 : OptReplay.Span certDb 58773 58774 :=
  OptReplay.advanceRup certDb 58773 [(58772,441), (277,401), (33470,392), (7546,432), (2432,489), (47322,497), (21675,512)] (by decide +kernel)
private theorem r58774 : OptReplay.Span certDb 58774 58775 :=
  OptReplay.advanceRup certDb 58774 [(897,205), (36811,213), (867,237), (900,165), (54922,253), (50663,172), (1252,214), (50442,151), (1234,148), (58766,244), (57408,512)] (by decide +kernel)
private theorem r58775 : OptReplay.Span certDb 58775 58776 :=
  OptReplay.advanceRup certDb 58775 [(1252,214), (49928,175), (51528,133), (1243,172), (7354,148), (56907,512)] (by decide +kernel)
private theorem r58776 : OptReplay.Span certDb 58776 58777 :=
  OptReplay.advanceRup certDb 58776 [(49939,236), (870,512)] (by decide +kernel)
private theorem r58777 : OptReplay.Span certDb 58777 58778 :=
  OptReplay.advanceRup certDb 58777 [(46984,184), (21778,512)] (by decide +kernel)
private theorem r58778 : OptReplay.Span certDb 58778 58779 :=
  OptReplay.advanceRup certDb 58778 [(22399,402), (22389,458), (2608,483), (38362,427), (28597,418), (45587,123), (16942,509), (23491,499), (56086,26), (21868,467), (26809,475), (49399,3), (23427,388), (52913,42), (52914,429), (57604,501), (1263,114), (56576,66), (46254,83), (6919,99), (45584,512)] (by decide +kernel)
private theorem r58779 : OptReplay.Span certDb 58779 58780 :=
  OptReplay.advanceRup certDb 58779 [(43324,290), (5039,512)] (by decide +kernel)
private theorem r58780 : OptReplay.Span certDb 58780 58781 :=
  OptReplay.advanceRup certDb 58780 [(56061,7), (37117,95), (7267,262), (7333,350), (56435,286), (4756,512)] (by decide +kernel)
private theorem r58781 : OptReplay.Span certDb 58781 58782 :=
  OptReplay.advanceRup certDb 58781 [(56370,78), (55989,31), (56039,103), (6714,111), (13940,382), (7339,366), (40661,327), (54754,311), (3245,279), (7312,306), (47677,335), (56756,299), (24172,512)] (by decide +kernel)
private theorem r58782 : OptReplay.Span certDb 58782 58783 :=
  OptReplay.advanceRup certDb 58782 [(21379,304), (7558,424), (56088,281), (49417,361), (48257,257), (7476,408), (7520,488), (21378,384), (48281,448), (47499,512)] (by decide +kernel)
private theorem r58783 : OptReplay.Span certDb 58783 58784 :=
  OptReplay.advanceRup certDb 58783 [(34023,425), (38704,497), (7488,296), (32053,409), (7522,368), (42794,265), (57209,281), (7476,512)] (by decide +kernel)
private theorem r58784 : OptReplay.Span certDb 58784 58785 :=
  OptReplay.advanceRup certDb 58784 [(58783,385), (21378,256), (582,281), (45765,361), (7476,408), (7520,488), (32086,512)] (by decide +kernel)
private theorem r58785 : OptReplay.Span certDb 58785 58786 :=
  OptReplay.advanceRup certDb 58785 [(58784,449), (7502,320), (58769,512)] (by decide +kernel)
private theorem r58786 : OptReplay.Span certDb 58786 58787 :=
  OptReplay.advanceRup certDb 58786 [(58785,433), (21379,304), (58782,456), (56088,281), (49417,361), (48257,257), (7476,408), (7520,488), (21378,384), (36637,512)] (by decide +kernel)
private theorem r58787 : OptReplay.Span certDb 58787 58788 :=
  OptReplay.advanceRup certDb 58787 [(7328,82), (49157,99), (7336,102), (34982,71), (31853,15), (23547,111), (13987,512)] (by decide +kernel)
private theorem r58788 : OptReplay.Span certDb 58788 58789 :=
  OptReplay.advanceRup certDb 58788 [(32084,329), (27420,377), (25081,512)] (by decide +kernel)
private theorem r58789 : OptReplay.Span certDb 58789 58790 :=
  OptReplay.advanceRup certDb 58789 [(44179,123), (37808,67), (56049,99), (56750,115), (58652,90), (7320,106), (34971,43), (1263,500), (57943,512)] (by decide +kernel)
private theorem r58790 : OptReplay.Span certDb 58790 58791 :=
  OptReplay.advanceRup certDb 58790 [(7333,350), (454,375), (46557,343), (16629,512)] (by decide +kernel)
private theorem r58791 : OptReplay.Span certDb 58791 58792 :=
  OptReplay.advanceRup certDb 58791 [(56123,103), (29335,31), (13940,512)] (by decide +kernel)
private theorem r58792 : OptReplay.Span certDb 58792 58793 :=
  OptReplay.advanceRup certDb 58792 [(512,367), (695,319), (57652,512)] (by decide +kernel)
private theorem r58793 : OptReplay.Span certDb 58793 58794 :=
  OptReplay.advanceRup certDb 58793 [(22942,403), (34006,468), (1233,404), (41778,512)] (by decide +kernel)
private theorem r58794 : OptReplay.Span certDb 58794 58795 :=
  OptReplay.advanceRup certDb 58794 [(46540,395), (14086,424), (19549,409), (276,465), (2142,497), (7476,280), (7510,336), (7522,368), (49274,512)] (by decide +kernel)
private theorem r58795 : OptReplay.Span certDb 58795 58796 :=
  OptReplay.advanceRup certDb 58795 [(7508,456), (50359,409), (31154,304), (7476,280), (27448,465), (5065,337), (7510,512)] (by decide +kernel)
private theorem r58796 : OptReplay.Span certDb 58796 58797 :=
  OptReplay.advanceRup certDb 58796 [(24629,339), (535,267), (38617,283), (23496,379), (28361,512)] (by decide +kernel)
private theorem r58797 : OptReplay.Span certDb 58797 58798 :=
  OptReplay.advanceRup certDb 58797 [(28597,507), (37976,426), (7510,464), (45416,440), (42289,512)] (by decide +kernel)
private theorem r58798 : OptReplay.Span certDb 58798 58799 :=
  OptReplay.advanceRup certDb 58798 [(7476,408), (38043,289), (7478,416), (19549,512)] (by decide +kernel)
private theorem r58799 : OptReplay.Span certDb 58799 58800 :=
  OptReplay.advanceRup certDb 58799 [(42273,441), (45417,512)] (by decide +kernel)
private theorem r58800 : OptReplay.Span certDb 58800 58801 :=
  OptReplay.advanceRup certDb 58800 [(48540,47), (1193,71), (1201,55), (7267,6), (56038,87), (42552,23), (36206,118), (55941,127), (48807,238), (44452,111), (25741,15), (34831,31), (55956,103), (54794,199), (34094,237), (34137,150), (13940,382), (7336,358), (57370,215), (49959,143), (863,191), (57328,159), (814,247), (37343,271), (3292,311), (56036,343), (56072,375), (382,287), (48806,512)] (by decide +kernel)
private theorem r58801 : OptReplay.Span certDb 58801 58802 :=
  OptReplay.advanceRup certDb 58801 [(7267,262), (32175,295), (729,271), (13942,512)] (by decide +kernel)
private theorem r58802 : OptReplay.Span certDb 58802 58803 :=
  OptReplay.advanceRup certDb 58802 [(754,265), (57718,329), (40833,337), (7360,136), (7416,200), (7420,208), (47422,249), (6132,185), (46984,512)] (by decide +kernel)
private theorem r58803 : OptReplay.Span certDb 58803 58804 :=
  OptReplay.advanceRup certDb 58803 [(55956,103), (34831,31), (55941,127), (35841,382), (3295,295), (52778,355), (7336,358), (3262,335), (56591,278), (39008,311), (36668,327), (382,287), (56036,343), (34843,23), (37343,271), (44451,78), (48807,238), (45746,71), (56005,55), (1217,47), (38304,95), (25741,15), (55990,87), (44452,111), (34137,150), (35889,207), (57972,167), (57328,159), (49959,143), (55999,118), (37983,62), (34094,237), (57370,215), (54794,199), (58796,363), (690,259), (58800,289), (7381,160), (58802,281), (38747,321), (7377,152), (7409,192), (6201,177), (36417,137), (41271,304), (7360,264), (25752,512)] (by decide +kernel)
private theorem r58804 : OptReplay.Span certDb 58804 58805 :=
  OptReplay.advanceRup certDb 58804 [(7377,152), (48783,161), (1042,137), (48601,209), (7381,288), (7360,264), (7420,336), (56391,305), (5054,321), (41813,329), (41271,176), (7409,192), (7416,200), (56931,512)] (by decide +kernel)
private theorem r58805 : OptReplay.Span certDb 58805 58806 :=
  OptReplay.advanceRup certDb 58805 [(678,329), (36606,360), (7416,200), (35131,377), (36684,321), (56074,305), (54332,193), (7409,512)] (by decide +kernel)
private theorem r58806 : OptReplay.Span certDb 58806 58807 :=
  OptReplay.advanceRup certDb 58806 [(41299,128), (7409,192), (51559,248), (48798,377), (52211,512)] (by decide +kernel)
private theorem r58807 : OptReplay.Span certDb 58807 58808 :=
  OptReplay.advanceRup certDb 58807 [(41299,128), (49959,143), (58805,265), (7360,136), (58806,320), (53882,177), (41271,304), (56362,336), (5052,512)] (by decide +kernel)
private theorem r58808 : OptReplay.Span certDb 58808 58809 :=
  OptReplay.advanceRup certDb 58808 [(58796,363), (52778,355), (690,259), (7267,6), (7458,278), (45746,71), (55990,87), (55941,127), (55999,118), (48807,238), (44452,111), (25741,15), (1217,47), (34843,23), (34831,31), (56005,55), (55956,103), (44451,78), (37983,62), (39008,311), (56690,358), (54794,199), (34094,237), (34137,150), (13940,382), (57370,215), (49959,143), (863,191), (57328,159), (57972,167), (814,247), (35889,207), (56037,367), (56072,375), (382,287), (3262,335), (3295,295), (41292,174), (7339,106), (41898,19), (58803,257), (41299,128), (58804,280), (58807,289), (7381,160), (1033,137), (996,193), (7360,264), (7409,320), (678,329), (52805,337), (7416,200), (7420,208), (34385,512)] (by decide +kernel)
private theorem r58809 : OptReplay.Span certDb 58809 58810 :=
  OptReplay.advanceRup certDb 58809 [(370,401), (241,473), (50359,417), (36637,489), (7470,402), (7516,474), (7478,418), (7520,490), (2366,512)] (by decide +kernel)
private theorem r58810 : OptReplay.Span certDb 58810 58811 :=
  OptReplay.advanceRup certDb 58810 [(29138,306), (39867,512)] (by decide +kernel)
private theorem r58811 : OptReplay.Span certDb 58811 58812 :=
  OptReplay.advanceRup certDb 58811 [(34686,304), (4155,512)] (by decide +kernel)
private theorem r58812 : OptReplay.Span certDb 58812 58813 :=
  OptReplay.advanceRup certDb 58812 [(2393,427), (2367,475), (7488,424), (7516,472), (38346,512)] (by decide +kernel)
private theorem r58813 : OptReplay.Span certDb 58813 58814 :=
  OptReplay.advanceRup certDb 58813 [(370,409), (56826,473), (58100,425), (7476,410), (7516,474), (7488,426), (2365,512)] (by decide +kernel)
private theorem r58814 : OptReplay.Span certDb 58814 58815 :=
  OptReplay.advanceRup certDb 58814 [(56547,425), (56486,465), (7488,426), (7510,466), (27415,512)] (by decide +kernel)
private theorem r58815 : OptReplay.Span certDb 58815 58816 :=
  OptReplay.advanceRup certDb 58815 [(48327,388), (23079,444), (55975,509), (50193,469), (40406,413), (56177,437), (34294,512)] (by decide +kernel)
private theorem r58816 : OptReplay.Span certDb 58816 58817 :=
  OptReplay.advanceRup certDb 58816 [(46560,95), (36206,7), (50255,86), (48146,127), (1216,39), (38791,71), (39539,31), (7319,326), (16562,358), (24292,512)] (by decide +kernel)
private theorem r58817 : OptReplay.Span certDb 58817 58818 :=
  OptReplay.advanceRup certDb 58817 [(719,311), (3816,375), (56354,366), (57133,327), (4253,279), (7319,70), (51208,512)] (by decide +kernel)
private theorem r58818 : OptReplay.Span certDb 58818 58819 :=
  OptReplay.advanceRup certDb 58818 [(1070,123), (27307,27), (38485,115), (28106,512)] (by decide +kernel)
private theorem r58819 : OptReplay.Span certDb 58819 58820 :=
  OptReplay.advanceRup certDb 58819 [(7336,102), (16562,30), (56031,512)] (by decide +kernel)
private theorem r58820 : OptReplay.Span certDb 58820 58821 :=
  OptReplay.advanceRup certDb 58820 [(665,335), (48031,327), (4562,287), (7319,70), (13956,94), (24611,512)] (by decide +kernel)
private theorem r58821 : OptReplay.Span certDb 58821 58822 :=
  OptReplay.advanceRup certDb 58821 [(58664,118), (38393,512)] (by decide +kernel)
private theorem r58822 : OptReplay.Span certDb 58822 58823 :=
  OptReplay.advanceRup certDb 58822 [(635,279), (24342,303), (56121,299), (416,363), (7305,46), (53141,23), (1172,55), (7286,274), (46317,307), (7312,310), (4965,287), (47091,102), (7291,30), (56031,512)] (by decide +kernel)
private theorem r58823 : OptReplay.Span certDb 58823 58824 :=
  OptReplay.advanceRup certDb 58823 [(7291,30), (56031,103), (635,279), (628,335), (58720,319), (52770,375), (7342,118), (37002,79), (50000,63), (1086,55), (52189,266), (7324,330), (16584,306), (56173,512)] (by decide +kernel)
private theorem r58824 : OptReplay.Span certDb 58824 58825 :=
  OptReplay.advanceRup certDb 58824 [(56756,299), (7305,46), (1169,79), (31019,15), (6481,119), (13985,330), (13954,266), (56173,512)] (by decide +kernel)
private theorem r58825 : OptReplay.Span certDb 58825 58826 :=
  OptReplay.advanceRup certDb 58825 [(27307,27), (53141,23), (1163,35), (58822,315), (635,279), (631,327), (24342,303), (56435,295), (7291,30), (56031,103), (58823,311), (42171,367), (7339,110), (56665,38), (58824,307), (7481,290), (7312,54), (50476,322), (1088,119), (1172,47), (56006,15), (52115,512)] (by decide +kernel)
private theorem r58826 : OptReplay.Span certDb 58826 58827 :=
  OptReplay.advanceRup certDb 58826 [(7481,290), (7312,54), (56228,330), (33935,322), (1172,47), (56663,299), (7305,512)] (by decide +kernel)
private theorem r58827 : OptReplay.Span certDb 58827 58828 :=
  OptReplay.advanceRup certDb 58827 [(635,279), (36020,383), (631,327), (24342,303), (46317,315), (56756,299), (724,283), (7305,46), (58825,286), (45453,63), (13979,110), (58824,366), (6481,119), (3766,375), (7342,512)] (by decide +kernel)
private theorem r58828 : OptReplay.Span certDb 58828 58829 :=
  OptReplay.advanceRup certDb 58828 [(24342,303), (48708,98), (57074,43), (26759,107), (1163,35), (56031,103), (58827,307), (7481,290), (58826,310), (4965,287), (52770,375), (56416,295), (58825,282), (24144,512)] (by decide +kernel)
private theorem r58829 : OptReplay.Span certDb 58829 58830 :=
  OptReplay.advanceRup certDb 58829 [(631,327), (24342,303), (48708,98), (57074,43), (26759,107), (58828,31), (34439,71), (7319,322), (3597,299), (7305,46), (1056,127), (47544,39), (40777,102), (42023,111), (40667,119), (7339,366), (7342,374), (3751,512)] (by decide +kernel)
private theorem r58830 : OptReplay.Span certDb 58830 58831 :=
  OptReplay.advanceRup certDb 58830 [(631,327), (24342,303), (48708,98), (57074,43), (1163,35), (58829,362), (417,299), (58796,323), (35802,307), (7305,46), (7319,70), (1172,55), (56062,103), (47091,311), (7312,512)] (by decide +kernel)
private theorem r58831 : OptReplay.Span certDb 58831 58832 :=
  OptReplay.advanceRup certDb 58831 [(635,279), (36020,383), (7512,378), (58830,275), (7286,22), (27462,55), (38794,127), (42192,39), (35467,111), (1087,119), (7342,374), (52770,311), (3751,367), (32340,334), (43492,294), (3807,512)] (by decide +kernel)
private theorem r58832 : OptReplay.Span certDb 58832 58833 :=
  OptReplay.advanceRup certDb 58832 [(36020,383), (24342,303), (7497,318), (635,279), (27371,335), (56408,512)] (by decide +kernel)
private theorem r58833 : OptReplay.Span certDb 58833 58834 :=
  OptReplay.advanceRup certDb 58833 [(36020,383), (631,327), (24342,303), (7339,110), (38355,127), (58832,295), (7296,38), (37699,103), (13985,78), (49464,47), (38550,63), (16612,512)] (by decide +kernel)
private theorem r58834 : OptReplay.Span certDb 58834 58835 :=
  OptReplay.advanceRup certDb 58834 [(24962,63), (23555,111), (49206,512)] (by decide +kernel)
private theorem r58835 : OptReplay.Span certDb 58835 58836 :=
  OptReplay.advanceRup certDb 58835 [(13950,270), (7339,366), (34710,512)] (by decide +kernel)
private theorem r58836 : OptReplay.Span certDb 58836 58837 :=
  OptReplay.advanceRup certDb 58836 [(28708,267), (7312,54), (7278,14), (56006,512)] (by decide +kernel)
private theorem r58837 : OptReplay.Span certDb 58837 58838 :=
  OptReplay.advanceRup certDb 58837 [(56065,107), (7339,362), (526,355), (44865,303), (46590,327), (628,311), (55987,123), (58114,35), (1157,67), (38485,115), (56810,87), (49476,103), (33549,55), (26652,78), (57184,119), (7342,374), (24881,279), (3807,295), (47558,262), (41892,358), (4523,512)] (by decide +kernel)
private theorem r58838 : OptReplay.Span certDb 58838 58839 :=
  OptReplay.advanceRup certDb 58838 [(55987,123), (58114,35), (21945,27), (56065,107), (7339,362), (31771,283), (56912,299), (52884,291), (56318,371), (58837,31), (7291,286), (33499,271), (3808,375), (56720,279), (7468,512)] (by decide +kernel)
private theorem r58839 : OptReplay.Span certDb 58839 58840 :=
  OptReplay.advanceRup certDb 58839 [(47637,95), (1090,15), (1088,55), (49951,23), (47636,6), (7278,266), (7312,306), (52149,103), (44452,111), (38391,355), (13940,512)] (by decide +kernel)
private theorem r58840 : OptReplay.Span certDb 58840 58841 :=
  OptReplay.advanceRup certDb 58840 [(58839,119), (55999,7), (7342,370), (7267,258), (569,355), (38774,307), (13940,102), (7312,54), (1132,512)] (by decide +kernel)
private theorem r58841 : OptReplay.Span certDb 58841 58842 :=
  OptReplay.advanceRup certDb 58841 [(38774,307), (3489,379), (7312,54), (7345,126), (36157,87), (33549,512)] (by decide +kernel)
private theorem r58842 : OptReplay.Span certDb 58842 58843 :=
  OptReplay.advanceRup certDb 58842 [(34831,7), (7267,258), (690,275), (649,339), (58841,371), (7342,118), (1090,15), (49951,23), (56041,127), (7278,266), (7345,378), (4411,363), (25125,291), (52743,315), (13950,110), (55868,87), (56815,512)] (by decide +kernel)
private theorem r58843 : OptReplay.Span certDb 58843 58844 :=
  OptReplay.advanceRup certDb 58843 [(55987,123), (1157,67), (43107,51), (38485,115), (55859,3), (7342,118), (47637,95), (1090,15), (1088,55), (49951,23), (56041,127), (47636,6), (7312,306), (7288,62), (56778,71), (47544,47), (44452,111), (724,275), (7319,322), (44662,259), (5237,291), (31771,363), (4868,347), (29295,339), (45742,299), (7305,42), (46254,27), (35316,35), (52842,107), (7270,98), (7339,366), (57074,18), (507,271), (55958,11), (13950,512)] (by decide +kernel)
private theorem r58844 : OptReplay.Span certDb 58844 58845 :=
  OptReplay.advanceRup certDb 58844 [(44452,111), (25741,15), (34843,23), (7278,266), (20045,512)] (by decide +kernel)
private theorem r58845 : OptReplay.Span certDb 58845 58846 :=
  OptReplay.advanceRup certDb 58845 [(4216,367), (34709,512)] (by decide +kernel)
private theorem r58846 : OptReplay.Span certDb 58846 58847 :=
  OptReplay.advanceRup certDb 58846 [(58844,7), (7267,258), (751,267), (56462,307), (7278,14), (7312,54), (56006,512)] (by decide +kernel)
private theorem r58847 : OptReplay.Span certDb 58847 58848 :=
  OptReplay.advanceRup certDb 58847 [(55987,123), (1157,67), (43107,51), (38485,115), (39037,319), (58845,263), (628,311), (56349,359), (7486,294), (44865,303), (46590,327), (58843,370), (58846,10), (56462,307), (56854,363), (44255,98), (46480,19), (55969,107), (7312,54), (57074,43), (1212,47), (56006,15), (34330,111), (1201,63), (40846,71), (7305,298), (7339,366), (7319,322), (5231,315), (4215,279), (13979,382), (47677,512)] (by decide +kernel)
private theorem r58848 : OptReplay.Span certDb 58848 58849 :=
  OptReplay.advanceRup certDb 58848 [(47018,275), (55988,379), (751,267), (58846,10), (56462,307), (56854,363), (46480,19), (7312,54), (55998,23), (37698,127), (1088,119), (56006,15), (7286,278), (7345,382), (16578,366), (3245,512)] (by decide +kernel)
private theorem r58849 : OptReplay.Span certDb 58849 58850 :=
  OptReplay.advanceRup certDb 58849 [(55987,123), (1157,67), (43107,51), (38485,115), (39037,319), (58845,263), (628,311), (56349,359), (7486,294), (46590,327), (751,267), (55988,379), (47018,275), (573,355), (58847,30), (49476,103), (7336,98), (35819,107), (58848,371), (7342,118), (7463,362), (1088,55), (56041,127), (52934,323), (7312,306), (7345,382), (7319,70), (47677,278), (42189,79), (3245,367), (20442,512)] (by decide +kernel)
private theorem r58850 : OptReplay.Span certDb 58850 58851 :=
  OptReplay.advanceRup certDb 58850 [(49951,23), (1088,55), (42189,79), (1193,63), (47683,331), (13961,314), (13985,354), (4637,512)] (by decide +kernel)
private theorem r58851 : OptReplay.Span certDb 58851 58852 :=
  OptReplay.advanceRup certDb 58851 [(7319,322), (7272,86), (26652,78), (37002,512)] (by decide +kernel)
private theorem r58852 : OptReplay.Span certDb 58852 58853 :=
  OptReplay.advanceRup certDb 58852 [(43107,51), (1088,55), (7312,306), (56327,346), (49951,23), (1157,67), (20403,98), (49157,27), (58851,70), (42189,79), (1193,63), (58850,274), (47683,331), (37827,355), (13985,512)] (by decide +kernel)
private theorem r58853 : OptReplay.Span certDb 58853 58854 :=
  OptReplay.advanceRup certDb 58853 [(35819,99), (55969,11), (7336,354), (7278,266), (56171,512)] (by decide +kernel)
private theorem r58854 : OptReplay.Span certDb 58854 58855 :=
  OptReplay.advanceRup certDb 58854 [(20403,98), (49157,27), (43107,51), (1088,55), (7312,306), (49951,23), (7497,382), (20475,287), (58852,363), (53624,347), (7339,110), (26815,266), (56815,86), (6480,63), (37349,512)] (by decide +kernel)
private theorem r58855 : OptReplay.Span certDb 58855 58856 :=
  OptReplay.advanceRup certDb 58855 [(49476,103), (55987,123), (1157,67), (43107,51), (38485,115), (39037,319), (58845,263), (7267,258), (628,311), (56349,359), (7486,294), (44865,303), (46590,327), (7342,118), (1090,15), (1088,55), (49951,23), (56041,127), (7312,306), (58853,107), (20403,98), (56009,35), (49157,27), (58854,366), (4215,279), (47677,383), (7345,378), (31791,275), (7286,18), (55958,11), (42029,59), (7278,266), (58842,323), (50380,512)] (by decide +kernel)
private theorem r58856 : OptReplay.Span certDb 58856 58857 :=
  OptReplay.advanceRup certDb 58856 [(55987,123), (1157,67), (43107,51), (55859,3), (44865,303), (46590,327), (628,311), (4216,263), (4215,279), (507,271), (7457,294), (47677,383), (47558,375), (58855,370), (58841,323), (7319,70), (42188,55), (56060,127), (7312,306), (7345,378), (56383,512)] (by decide +kernel)
private theorem r58857 : OptReplay.Span certDb 58857 58858 :=
  OptReplay.advanceRup certDb 58857 [(58856,367), (49476,103), (1157,67), (43107,51), (38485,115), (55859,3), (44865,303), (46590,327), (628,311), (56349,359), (7457,294), (3807,375), (27371,278), (58855,370), (56269,382), (56720,287), (48154,267), (38774,323), (486,275), (478,355), (4062,299), (52902,10), (7319,70), (7336,98), (46480,19), (55969,107), (57277,58), (41936,27), (42189,79), (1193,63), (57074,43), (35810,23), (13961,314), (7305,46), (3978,363), (38700,118), (7339,110), (6539,87), (56815,512)] (by decide +kernel)
private theorem r58858 : OptReplay.Span certDb 58858 58859 :=
  OptReplay.advanceRup certDb 58858 [(56462,283), (35372,379), (38774,323), (478,355), (7345,126), (7319,70), (27794,512)] (by decide +kernel)
private theorem r58859 : OptReplay.Span certDb 58859 58860 :=
  OptReplay.advanceRup certDb 58859 [(58856,367), (49476,103), (55987,123), (1157,67), (38485,115), (55859,3), (46590,327), (58857,270), (39070,358), (41434,383), (4945,279), (3779,375), (58858,371), (7342,118), (49951,23), (56041,127), (7345,378), (24480,355), (31791,275), (37338,331), (7286,18), (56065,107), (13985,78), (37002,87), (57184,512)] (by decide +kernel)
private theorem r58860 : OptReplay.Span certDb 58860 58861 :=
  OptReplay.advanceRup certDb 58860 [(46590,327), (628,311), (7312,54), (55998,23), (1088,119), (56006,15), (42188,71), (7319,322), (690,275), (31072,370), (44596,363), (58841,382), (42251,267), (34628,375), (41434,271), (7278,10), (46480,19), (55969,107), (16578,512)] (by decide +kernel)
private theorem r58861 : OptReplay.Span certDb 58861 58862 :=
  OptReplay.advanceRup certDb 58861 [(35372,379), (38774,323), (7345,126), (7319,70), (56060,512)] (by decide +kernel)
private theorem r58862 : OptReplay.Span certDb 58862 58863 :=
  OptReplay.advanceRup certDb 58862 [(36020,383), (4216,367), (57047,374), (44712,271), (4523,359), (55987,123), (1157,67), (38699,15), (42189,79), (56060,127), (1131,103), (58853,107), (7345,378), (24480,355), (37338,331), (55890,512)] (by decide +kernel)
private theorem r58863 : OptReplay.Span certDb 58863 58864 :=
  OptReplay.advanceRup certDb 58863 [(46590,327), (1157,67), (58862,71), (7319,322), (37926,299), (57181,331), (569,355), (690,275), (4216,367), (635,279), (36020,383), (55987,123), (42192,23), (7345,378), (7286,18), (40781,315), (35878,291), (3521,363), (58114,35), (42029,59), (56065,107), (58838,110), (58833,87), (47631,95), (56815,119), (7330,512)] (by decide +kernel)
private theorem r58864 : OptReplay.Span certDb 58864 58865 :=
  OptReplay.advanceRup certDb 58864 [(36020,383), (4216,367), (57047,374), (3808,287), (55987,123), (1157,67), (38485,115), (55859,3), (44865,303), (46590,327), (58862,71), (7319,322), (44662,283), (37926,299), (58863,126), (55993,87), (49255,47), (7305,42), (46254,27), (7270,98), (7291,30), (57074,18), (34823,111), (58838,512)] (by decide +kernel)
private theorem r58865 : OptReplay.Span certDb 58865 58866 :=
  OptReplay.advanceRup certDb 58865 [(55987,123), (1157,67), (43107,51), (38485,115), (46590,327), (628,311), (4523,359), (4216,367), (58864,307), (7312,54), (58860,31), (1212,47), (1132,103), (1088,119), (56006,15), (57104,111), (40846,71), (7319,322), (569,355), (44596,363), (7336,98), (7339,106), (35819,512)] (by decide +kernel)
private theorem r58866 : OptReplay.Span certDb 58866 58867 :=
  OptReplay.advanceRup certDb 58866 [(44596,363), (31072,370), (569,355), (43107,51), (628,311), (7312,54), (1201,63), (1088,119), (1132,103), (1212,47), (55987,123), (1157,67), (38485,115), (44865,303), (58860,31), (57104,111), (7339,106), (35819,99), (52842,26), (7336,358), (46254,43), (3267,383), (13979,314), (7305,298), (5136,331), (56464,512)] (by decide +kernel)
private theorem r58867 : OptReplay.Span certDb 58867 58868 :=
  OptReplay.advanceRup certDb 58867 [(43107,51), (628,311), (7312,54), (1132,103), (56005,7), (58865,263), (55987,123), (55859,3), (44865,303), (569,355), (58866,366), (4215,279), (507,271), (58856,31), (47558,375), (7457,294), (58849,283), (47677,383), (13940,512)] (by decide +kernel)
private theorem r58868 : OptReplay.Span certDb 58868 58869 :=
  OptReplay.advanceRup certDb 58868 [(1157,67), (43107,51), (46590,327), (628,311), (7312,54), (1212,47), (56006,15), (58867,323), (7319,70), (40846,30), (42188,512)] (by decide +kernel)
private theorem r58869 : OptReplay.Span certDb 58869 58870 :=
  OptReplay.advanceRup certDb 58869 [(58868,306), (58865,263), (45746,7), (42189,79), (1131,103), (58859,31), (56623,512)] (by decide +kernel)
private theorem r58870 : OptReplay.Span certDb 58870 58871 :=
  OptReplay.advanceRup certDb 58870 [(55987,123), (38485,115), (55859,3), (44865,303), (628,311), (56623,78), (13940,382), (49464,47), (34844,87), (34628,375), (3267,359), (7305,42), (7342,118), (7486,294), (7336,98), (57074,18), (56815,111), (47677,278), (58838,366), (3245,512)] (by decide +kernel)
private theorem r58871 : OptReplay.Span certDb 58871 58872 :=
  OptReplay.advanceRup certDb 58871 [(55987,123), (43107,51), (38485,115), (55859,3), (44865,303), (628,311), (58870,102), (34845,47), (37699,111), (7305,42), (46254,27), (35316,35), (7270,98), (7291,286), (57074,18), (33499,271), (3808,375), (55958,11), (58838,366), (58840,382), (3248,512)] (by decide +kernel)
private theorem r58872 : OptReplay.Span certDb 58872 58873 :=
  OptReplay.advanceRup certDb 58872 [(1157,67), (46590,327), (58865,263), (58868,306), (58869,71), (7319,322), (44662,283), (569,355), (37926,299), (38774,371), (58871,30), (34831,7), (58859,512)] (by decide +kernel)
private theorem r58873 : OptReplay.Span certDb 58873 58874 :=
  OptReplay.advanceRup certDb 58873 [(44865,303), (24881,279), (47558,512)] (by decide +kernel)
private theorem r58874 : OptReplay.Span certDb 58874 58875 :=
  OptReplay.advanceRup certDb 58874 [(690,275), (7278,266), (13950,362), (4411,512)] (by decide +kernel)
private theorem r58875 : OptReplay.Span certDb 58875 58876 :=
  OptReplay.advanceRup certDb 58875 [(17188,346), (56026,512)] (by decide +kernel)
private theorem r58876 : OptReplay.Span certDb 58876 58877 :=
  OptReplay.advanceRup certDb 58876 [(7339,110), (30050,512)] (by decide +kernel)
private theorem r58877 : OptReplay.Span certDb 58877 58878 :=
  OptReplay.advanceRup certDb 58877 [(20475,366), (3248,512)] (by decide +kernel)
private theorem r58878 : OptReplay.Span certDb 58878 58879 :=
  OptReplay.advanceRup certDb 58878 [(56445,7), (40779,127), (44557,111), (40667,87), (25084,63), (7345,378), (48603,512)] (by decide +kernel)
private theorem r58879 : OptReplay.Span certDb 58879 58880 :=
  OptReplay.advanceRup certDb 58879 [(628,311), (52146,358), (7342,374), (4523,263), (28561,512)] (by decide +kernel)
private theorem r58880 : OptReplay.Span certDb 58880 58881 :=
  OptReplay.advanceRup certDb 58880 [(22665,501), (26607,443), (27828,499), (31772,459), (1245,444), (1248,460), (48103,418), (50020,429), (31528,509), (31996,512)] (by decide +kernel)
private theorem r58881 : OptReplay.Span certDb 58881 58882 :=
  OptReplay.advanceRup certDb 58881 [(45001,255), (49928,175), (7443,248), (7391,168), (811,512)] (by decide +kernel)
private theorem r58882 : OptReplay.Span certDb 58882 58883 :=
  OptReplay.advanceRup certDb 58882 [(2060,441), (2427,409), (23533,448), (56547,385), (36794,433), (31483,512)] (by decide +kernel)
private theorem r58883 : OptReplay.Span certDb 58883 58884 :=
  OptReplay.advanceRup certDb 58883 [(1249,206), (7415,200), (46163,231), (5530,249), (56902,255), (7443,512)] (by decide +kernel)
private theorem r58884 : OptReplay.Span certDb 58884 58885 :=
  OptReplay.advanceRup certDb 58884 [(49928,175), (58881,376), (7391,168), (31122,369), (56642,241), (7439,512)] (by decide +kernel)
private theorem r58885 : OptReplay.Span certDb 58885 58886 :=
  OptReplay.advanceRup certDb 58885 [(26552,377), (56848,329), (20030,497), (23662,369), (7522,512)] (by decide +kernel)
private theorem r58886 : OptReplay.Span certDb 58886 58887 :=
  OptReplay.advanceRup certDb 58886 [(37385,480), (2428,401), (23609,512)] (by decide +kernel)
private theorem r58887 : OptReplay.Span certDb 58887 58888 :=
  OptReplay.advanceRup certDb 58887 [(56008,123), (7270,26), (1100,115), (43107,91), (56739,11), (41968,512)] (by decide +kernel)
private theorem r58888 : OptReplay.Span certDb 58888 58889 :=
  OptReplay.advanceRup certDb 58888 [(49959,143), (7391,168), (41292,166), (7399,254), (1020,161), (54541,216), (50224,199), (6091,193), (7409,512)] (by decide +kernel)
private theorem r58889 : OptReplay.Span certDb 58889 58890 :=
  OptReplay.advanceRup certDb 58889 [(801,233), (5557,153), (45005,241), (14081,216), (6091,193), (52176,137), (53397,512)] (by decide +kernel)
private theorem r58890 : OptReplay.Span certDb 58890 58891 :=
  OptReplay.advanceRup certDb 58890 [(59,489), (1737,401), (14014,512)] (by decide +kernel)
private theorem r58891 : OptReplay.Span certDb 58891 58892 :=
  OptReplay.advanceRup certDb 58891 [(16942,509), (21868,467), (22389,458), (22399,402), (28597,418), (46094,491), (1251,82), (28338,114), (1260,106), (55859,3), (56008,123), (36012,442), (23427,512)] (by decide +kernel)
private theorem r58892 : OptReplay.Span certDb 58892 58893 :=
  OptReplay.advanceRup certDb 58892 [(47012,149), (41773,237), (57971,140), (49939,228), (56117,512)] (by decide +kernel)
private theorem r58893 : OptReplay.Span certDb 58893 58894 :=
  OptReplay.advanceRup certDb 58893 [(934,221), (1255,94), (46560,15), (5690,245), (34610,205), (56732,141), (873,173), (48790,164), (5989,229), (5866,181), (1047,119), (1055,31), (57244,111), (42005,55), (1264,246), (8883,150), (57920,143), (33829,78), (24109,38), (57647,207), (41374,103), (7368,158), (40017,512)] (by decide +kernel)
private theorem r58894 : OptReplay.Span certDb 58894 58895 :=
  OptReplay.advanceRup certDb 58894 [(1169,87), (1109,111), (40102,119), (44992,246), (47975,512)] (by decide +kernel)
private theorem r58895 : OptReplay.Span certDb 58895 58896 :=
  OptReplay.advanceRup certDb 58895 [(6184,161), (21747,185), (7381,288), (7405,312), (5285,512)] (by decide +kernel)
private theorem r58896 : OptReplay.Span certDb 58896 58897 :=
  OptReplay.advanceRup certDb 58896 [(38038,289), (31834,368), (56848,265), (7381,160), (22555,361), (7360,136), (39801,233), (7435,512)] (by decide +kernel)
private theorem r58897 : OptReplay.Span certDb 58897 58898 :=
  OptReplay.advanceRup certDb 58897 [(56004,207), (7416,328), (29419,321), (36328,239), (56846,353), (4473,361), (7431,230), (14073,198), (5581,512)] (by decide +kernel)
private theorem r58898 : OptReplay.Span certDb 58898 58899 :=
  OptReplay.advanceRup certDb 58898 [(370,385), (346,433), (7346,388), (7400,436), (46090,509), (18977,453), (7442,504), (7408,448), (1737,512)] (by decide +kernel)
private theorem r58899 : OptReplay.Span certDb 58899 58900 :=
  OptReplay.advanceRup certDb 58899 [(296,457), (2972,465), (2160,497), (7415,460), (33507,449), (44827,469), (53570,512)] (by decide +kernel)
private theorem r58900 : OptReplay.Span certDb 58900 58901 :=
  OptReplay.advanceRup certDb 58900 [(33731,457), (32254,497), (7415,460), (7438,500), (27224,477), (57007,512)] (by decide +kernel)
private theorem r58901 : OptReplay.Span certDb 58901 58902 :=
  OptReplay.advanceRup certDb 58901 [(56916,23), (35639,207), (1234,150), (41269,174), (5827,512)] (by decide +kernel)
private theorem r58902 : OptReplay.Span certDb 58902 58903 :=
  OptReplay.advanceRup certDb 58902 [(862,175), (863,151), (56000,247), (56018,207), (1243,46), (55137,94), (1264,118), (1249,78), (41631,512)] (by decide +kernel)
private theorem r58903 : OptReplay.Span certDb 58903 58904 :=
  OptReplay.advanceRup certDb 58903 [(37929,315), (4888,283), (37917,512)] (by decide +kernel)
private theorem r58904 : OptReplay.Span certDb 58904 58905 :=
  OptReplay.advanceRup certDb 58904 [(7267,2), (37808,67), (48709,19), (55859,83), (22115,11), (7328,342), (7278,270), (40454,327), (743,279), (13944,512)] (by decide +kernel)
private theorem r58905 : OptReplay.Span certDb 58905 58906 :=
  OptReplay.advanceRup certDb 58905 [(37808,67), (55859,83), (22115,11), (7319,326), (7328,342), (7278,270), (40454,512)] (by decide +kernel)
private theorem r58906 : OptReplay.Span certDb 58906 58907 :=
  OptReplay.advanceRup certDb 58906 [(39095,383), (40454,327), (13940,122), (7319,66), (52202,512)] (by decide +kernel)
private theorem r58907 : OptReplay.Span certDb 58907 58908 :=
  OptReplay.advanceRup certDb 58907 [(246,473), (52285,384), (46680,512)] (by decide +kernel)
private theorem r58908 : OptReplay.Span certDb 58908 58909 :=
  OptReplay.advanceRup certDb 58908 [(7315,314), (13983,298), (5231,512)] (by decide +kernel)
private theorem r58909 : OptReplay.Span certDb 58909 58910 :=
  OptReplay.advanceRup certDb 58909 [(838,181), (1038,157), (50214,220), (48832,188), (5680,512)] (by decide +kernel)
private theorem r58910 : OptReplay.Span certDb 58910 58911 :=
  OptReplay.advanceRup certDb 58910 [(427,299), (424,339), (13981,512)] (by decide +kernel)
private theorem r58911 : OptReplay.Span certDb 58911 58912 :=
  OptReplay.advanceRup certDb 58911 [(41269,206), (41292,166), (46163,231), (57315,158), (5625,512)] (by decide +kernel)
private theorem r58912 : OptReplay.Span certDb 58912 58913 :=
  OptReplay.advanceRup certDb 58912 [(35425,110), (1114,512)] (by decide +kernel)
private theorem r58913 : OptReplay.Span certDb 58913 58914 :=
  OptReplay.advanceRup certDb 58913 [(55988,283), (24480,355), (13940,512)] (by decide +kernel)
private theorem r58914 : OptReplay.Span certDb 58914 58915 :=
  OptReplay.advanceRup certDb 58914 [(7339,106), (18505,99), (34689,75), (13987,512)] (by decide +kernel)
private theorem r58915 : OptReplay.Span certDb 58915 58916 :=
  OptReplay.advanceRup certDb 58915 [(40106,119), (56022,87), (53900,127), (56900,79), (7299,54), (7330,94), (35745,189), (45015,70), (46555,512)] (by decide +kernel)
private theorem r58916 : OptReplay.Span certDb 58916 58917 :=
  OptReplay.advanceRup certDb 58916 [(38947,335), (7315,314), (7324,330), (36525,512)] (by decide +kernel)
private theorem r58917 : OptReplay.Span certDb 58917 58918 :=
  OptReplay.advanceRup certDb 58917 [(56169,291), (25076,283), (7296,294), (7291,286), (23569,512)] (by decide +kernel)
private theorem r58918 : OptReplay.Span certDb 58918 58919 :=
  OptReplay.advanceRup certDb 58918 [(7330,126), (56330,512)] (by decide +kernel)
private theorem r58919 : OptReplay.Span certDb 58919 58920 :=
  OptReplay.advanceRup certDb 58919 [(49275,255), (970,209), (52217,185), (52219,241), (48469,265), (56688,201), (7360,136), (7416,328), (56160,217), (52220,512)] (by decide +kernel)
private theorem r58920 : OptReplay.Span certDb 58920 58921 :=
  OptReplay.advanceRup certDb 58920 [(1251,468), (7510,464), (260,429), (276,425), (7390,512)] (by decide +kernel)
private theorem r58921 : OptReplay.Span certDb 58921 58922 :=
  OptReplay.advanceRup certDb 58921 [(56022,87), (56332,71), (6910,15), (49476,31), (42192,126), (41374,95), (50839,238), (57965,236), (42619,512)] (by decide +kernel)
private theorem r58922 : OptReplay.Span certDb 58922 58923 :=
  OptReplay.advanceRup certDb 58922 [(7315,58), (1206,43), (38065,99), (13979,122), (7268,2), (58736,91), (56895,512)] (by decide +kernel)
private theorem r58923 : OptReplay.Span certDb 58923 58924 :=
  OptReplay.advanceRup certDb 58923 [(21828,43), (56124,3), (7268,512)] (by decide +kernel)
private theorem r58924 : OptReplay.Span certDb 58924 58925 :=
  OptReplay.advanceRup certDb 58924 [(3807,335), (56410,512)] (by decide +kernel)
private theorem r58925 : OptReplay.Span certDb 58925 58926 :=
  OptReplay.advanceRup certDb 58925 [(48859,30), (56332,39), (37347,15), (37796,512)] (by decide +kernel)
private theorem r58926 : OptReplay.Span certDb 58926 58927 :=
  OptReplay.advanceRup certDb 58926 [(1249,204), (44934,215), (56497,167), (1252,212), (40029,191), (35811,512)] (by decide +kernel)
private theorem r58927 : OptReplay.Span certDb 58927 58928 :=
  OptReplay.advanceRup certDb 58927 [(661,337), (445,377), (49275,255), (53884,176), (46790,201), (7416,328), (539,361), (29419,321), (43276,241), (14073,224), (14081,216), (42507,512)] (by decide +kernel)
private theorem r58928 : OptReplay.Span certDb 58928 58929 :=
  OptReplay.advanceRup certDb 58928 [(497,369), (52200,512)] (by decide +kernel)
private theorem r58929 : OptReplay.Span certDb 58929 58930 :=
  OptReplay.advanceRup certDb 58929 [(56128,159), (1237,156), (17253,245), (899,229), (7386,512)] (by decide +kernel)
private theorem r58930 : OptReplay.Span certDb 58930 58931 :=
  OptReplay.advanceRup certDb 58930 [(958,181), (54337,247), (1002,191), (47181,150), (1246,188), (6117,165), (58929,30), (40357,111), (1261,236), (866,229), (34185,512)] (by decide +kernel)
private theorem r58931 : OptReplay.Span certDb 58931 58932 :=
  OptReplay.advanceRup certDb 58931 [(1252,212), (49275,255), (41269,174), (56128,159), (41279,230), (54337,247), (56945,239), (35810,39), (1249,204), (58930,62), (1114,111), (51604,55), (41797,119), (19062,127), (39588,31), (33832,245), (1264,512)] (by decide +kernel)
private theorem r58932 : OptReplay.Span certDb 58932 58933 :=
  OptReplay.advanceRup certDb 58932 [(49275,255), (41269,174), (56128,159), (41279,230), (54337,247), (56945,239), (1002,191), (58931,78), (40102,119), (57363,31), (54465,236), (1264,244), (57780,512)] (by decide +kernel)
private theorem r58933 : OptReplay.Span certDb 58933 58934 :=
  OptReplay.advanceRup certDb 58933 [(58932,23), (1252,212), (49275,255), (41269,174), (56128,159), (41279,230), (54337,247), (56945,239), (1002,191), (832,221), (17253,62), (45839,111), (56063,71), (57271,118), (1261,236), (7272,6), (829,141), (41596,46), (6531,95), (38397,15), (8882,512)] (by decide +kernel)
private theorem r58934 : OptReplay.Span certDb 58934 58935 :=
  OptReplay.advanceRup certDb 58934 [(568,323), (38644,339), (16551,512)] (by decide +kernel)
private theorem r58935 : OptReplay.Span certDb 58935 58936 :=
  OptReplay.advanceRup certDb 58935 [(5039,339), (614,347), (56169,307), (733,299), (7333,90), (1158,75), (45702,51), (45028,512)] (by decide +kernel)
private theorem r58936 : OptReplay.Span certDb 58936 58937 :=
  OptReplay.advanceRup certDb 58936 [(1158,75), (45702,51), (1157,83), (7306,512)] (by decide +kernel)
private theorem r58937 : OptReplay.Span certDb 58937 58938 :=
  OptReplay.advanceRup certDb 58937 [(13992,114), (1063,83), (16551,512)] (by decide +kernel)
private theorem r58938 : OptReplay.Span certDb 58938 58939 :=
  OptReplay.advanceRup certDb 58938 [(41269,174), (58933,245), (54337,247), (1264,512)] (by decide +kernel)
private theorem r58939 : OptReplay.Span certDb 58939 58940 :=
  OptReplay.advanceRup certDb 58939 [(52229,145), (52230,273), (7370,512)] (by decide +kernel)
private theorem r58940 : OptReplay.Span certDb 58940 58941 :=
  OptReplay.advanceRup certDb 58940 [(1077,3), (56873,512)] (by decide +kernel)
private theorem r58941 : OptReplay.Span certDb 58941 58942 :=
  OptReplay.advanceRup certDb 58941 [(50454,114), (56029,74), (56617,58), (6676,512)] (by decide +kernel)
private theorem r58942 : OptReplay.Span certDb 58942 58943 :=
  OptReplay.advanceRup certDb 58942 [(1245,444), (22665,501), (1248,460), (17708,453), (20104,477), (50020,429), (1254,474), (58880,491), (8888,508), (40733,437), (37633,512)] (by decide +kernel)
private theorem r58943 : OptReplay.Span certDb 58943 58944 :=
  OptReplay.advanceRup certDb 58943 [(1729,393), (47649,400), (56614,512)] (by decide +kernel)
private theorem r58944 : OptReplay.Span certDb 58944 58945 :=
  OptReplay.advanceRup certDb 58944 [(3489,323), (3501,291), (413,347), (7482,512)] (by decide +kernel)
private theorem r58945 : OptReplay.Span certDb 58945 58946 :=
  OptReplay.advanceRup certDb 58945 [(434,361), (7460,264), (14097,272), (56402,336), (41979,512)] (by decide +kernel)
private theorem r58946 : OptReplay.Span certDb 58946 58947 :=
  OptReplay.advanceRup certDb 58946 [(38940,448), (3079,512)] (by decide +kernel)
private theorem r58947 : OptReplay.Span certDb 58947 58948 :=
  OptReplay.advanceRup certDb 58947 [(47647,400), (1752,393), (20186,416), (3072,512)] (by decide +kernel)
private theorem r58948 : OptReplay.Span certDb 58948 58949 :=
  OptReplay.advanceRup certDb 58948 [(7448,272), (56402,512)] (by decide +kernel)
private theorem r58949 : OptReplay.Span certDb 58949 58950 :=
  OptReplay.advanceRup certDb 58949 [(27344,498), (27828,491), (37351,403), (24256,443), (45723,389), (28486,483), (19492,107), (46127,501), (1260,492), (23575,512)] (by decide +kernel)
private theorem r58950 : OptReplay.Span certDb 58950 58951 :=
  OptReplay.advanceRup certDb 58950 [(27344,498), (24256,443), (1245,444), (37351,403), (34957,419), (28486,483), (58949,461), (1248,74), (23658,107), (17930,43), (7307,122), (56459,512)] (by decide +kernel)
private theorem r58951 : OptReplay.Span certDb 58951 58952 :=
  OptReplay.advanceRup certDb 58951 [(43931,489), (50227,392), (14054,440), (22418,432), (56197,465), (34930,385), (14004,512)] (by decide +kernel)
private theorem r58952 : OptReplay.Span certDb 58952 58953 :=
  OptReplay.advanceRup certDb 58952 [(838,181), (55850,172), (991,189), (51571,157), (5677,221), (5403,253), (5696,205), (40354,228), (57727,512)] (by decide +kernel)
private theorem r58953 : OptReplay.Span certDb 58953 58954 :=
  OptReplay.advanceRup certDb 58953 [(1752,393), (58947,457), (40720,512)] (by decide +kernel)
private theorem r58954 : OptReplay.Span certDb 58954 58955 :=
  OptReplay.advanceRup certDb 58954 [(55675,181), (1008,189), (52069,133), (14054,236), (5877,197), (48524,228), (7354,148), (33008,220), (5859,512)] (by decide +kernel)
private theorem r58955 : OptReplay.Span certDb 58955 58956 :=
  OptReplay.advanceRup certDb 58955 [(38859,157), (50217,512)] (by decide +kernel)
private theorem r58956 : OptReplay.Span certDb 58956 58957 :=
  OptReplay.advanceRup certDb 58956 [(942,185), (58060,153), (7371,512)] (by decide +kernel)
private theorem r58957 : OptReplay.Span certDb 58957 58958 :=
  OptReplay.advanceRup certDb 58957 [(21378,258), (41299,262), (47018,275), (682,279), (7286,512)] (by decide +kernel)
private theorem r58958 : OptReplay.Span certDb 58958 58959 :=
  OptReplay.advanceRup certDb 58958 [(56067,347), (3583,339), (7333,350), (20058,363), (39873,512)] (by decide +kernel)
private theorem r58959 : OptReplay.Span certDb 58959 58960 :=
  OptReplay.advanceRup certDb 58959 [(56926,87), (34721,7), (50068,39), (32408,512)] (by decide +kernel)
private theorem r58960 : OptReplay.Span certDb 58960 58961 :=
  OptReplay.advanceRup certDb 58960 [(38043,289), (56848,265), (4473,361), (14086,418), (14123,490), (2336,512)] (by decide +kernel)
private theorem r58961 : OptReplay.Span certDb 58961 58962 :=
  OptReplay.advanceRup certDb 58961 [(434,361), (48788,265), (23327,418), (14123,490), (2336,512)] (by decide +kernel)
private theorem r58962 : OptReplay.Span certDb 58962 58963 :=
  OptReplay.advanceRup certDb 58962 [(32168,507), (7502,448), (312,441), (26481,385), (34378,392), (7500,312), (3079,457), (125,497), (26546,481), (34472,504), (7508,328), (58953,425), (50018,473), (58961,377), (14127,336), (5061,281), (58960,512)] (by decide +kernel)
private theorem r58963 : OptReplay.Span certDb 58963 58964 :=
  OptReplay.advanceRup certDb 58963 [(312,441), (56044,489), (277,465), (7500,312), (7520,360), (7510,336), (4473,512)] (by decide +kernel)
private theorem r58964 : OptReplay.Span certDb 58964 58965 :=
  OptReplay.advanceRup certDb 58964 [(658,337), (33920,465), (7510,512)] (by decide +kernel)
private theorem r58965 : OptReplay.Span certDb 58965 58966 :=
  OptReplay.advanceRup certDb 58965 [(2608,443), (148,491), (58963,512)] (by decide +kernel)
private theorem r58966 : OptReplay.Span certDb 58966 58967 :=
  OptReplay.advanceRup certDb 58966 [(56044,489), (22389,507), (34378,392), (3152,417), (3079,457), (39970,329), (7508,512)] (by decide +kernel)
private theorem r58967 : OptReplay.Span certDb 58967 58968 :=
  OptReplay.advanceRup certDb 58967 [(7502,448), (277,465), (7510,336), (56044,489), (312,441), (125,497), (42024,504), (58311,312), (58207,475), (22418,432), (49174,289), (4473,361), (2836,473), (23661,345), (7520,490), (16797,442), (56107,512)] (by decide +kernel)
private theorem r58968 : OptReplay.Span certDb 58968 58969 :=
  OptReplay.advanceRup certDb 58968 [(58964,321), (7502,448), (50023,417), (58967,393), (40720,505), (7460,264), (56675,433), (25752,305), (21379,512)] (by decide +kernel)
private theorem r58969 : OptReplay.Span certDb 58969 58970 :=
  OptReplay.advanceRup certDb 58969 [(312,441), (3079,393), (3077,409), (35902,504), (33751,512)] (by decide +kernel)
private theorem r58970 : OptReplay.Span certDb 58970 58971 :=
  OptReplay.advanceRup certDb 58970 [(58506,323), (57275,371), (724,307), (47018,259), (58964,321), (7502,448), (277,465), (7510,336), (661,297), (25076,267), (46540,395), (58969,457), (56044,489), (312,441), (21381,402), (712,315), (58303,506), (58965,483), (58968,290), (38362,427), (20188,347), (37880,299), (52784,473), (21516,355), (7488,424), (50021,481), (58953,505), (7518,352), (56675,433), (48257,305), (21379,512)] (by decide +kernel)
private theorem r58971 : OptReplay.Span certDb 58971 58972 :=
  OptReplay.advanceRup certDb 58971 [(56044,489), (312,441), (46540,395), (7559,424), (56675,433), (21379,304), (25752,265), (58170,393), (7460,512)] (by decide +kernel)
private theorem r58972 : OptReplay.Span certDb 58972 58973 :=
  OptReplay.advanceRup certDb 58972 [(58506,323), (724,307), (47018,259), (58964,321), (7502,448), (56044,489), (277,465), (7510,336), (312,441), (21381,402), (712,315), (57275,371), (25076,267), (46540,395), (58969,457), (50023,417), (58971,504), (56517,497), (52750,312), (4473,361), (7520,490), (49174,289), (33751,392), (22418,432), (2836,473), (58953,425), (58970,459), (661,297), (26481,385), (20188,347), (37880,299), (58198,305), (32385,328), (31121,345), (56848,265), (7516,474), (14086,418), (2366,512)] (by decide +kernel)
private theorem r58973 : OptReplay.Span certDb 58973 58974 :=
  OptReplay.advanceRup certDb 58973 [(58506,323), (724,307), (47018,259), (58964,321), (7502,448), (25076,267), (46540,395), (58969,457), (50023,417), (277,465), (7510,336), (56044,489), (312,441), (21381,402), (712,315), (57275,371), (58970,459), (22389,507), (58971,504), (56517,497), (52750,312), (49174,289), (4473,361), (7520,490), (58972,291), (7478,418), (23230,512)] (by decide +kernel)
private theorem r58974 : OptReplay.Span certDb 58974 58975 :=
  OptReplay.advanceRup certDb 58974 [(712,315), (4382,347), (38617,298), (56352,291), (7482,512)] (by decide +kernel)
private theorem r58975 : OptReplay.Span certDb 58975 58976 :=
  OptReplay.advanceRup certDb 58975 [(46540,395), (312,441), (56044,489), (277,465), (7510,336), (58303,459), (58966,512)] (by decide +kernel)
private theorem r58976 : OptReplay.Span certDb 58976 58977 :=
  OptReplay.advanceRup certDb 58976 [(22942,443), (100,491), (7500,312), (7520,360), (4473,512)] (by decide +kernel)
private theorem r58977 : OptReplay.Span certDb 58977 58978 :=
  OptReplay.advanceRup certDb 58977 [(4473,313), (45765,353), (39962,369), (14124,328), (31834,512)] (by decide +kernel)
private theorem r58978 : OptReplay.Span certDb 58978 58979 :=
  OptReplay.advanceRup certDb 58978 [(661,297), (26552,377), (34957,419), (28486,483), (27344,498), (58977,361), (7490,312), (23661,345), (7520,490), (5061,281), (27828,475), (38043,289), (14108,512)] (by decide +kernel)
private theorem r58979 : OptReplay.Span certDb 58979 58980 :=
  OptReplay.advanceRup certDb 58979 [(7551,416), (58978,488), (169,393), (36810,433), (7460,264), (21379,304), (25752,512)] (by decide +kernel)
private theorem r58980 : OptReplay.Span certDb 58980 58981 :=
  OptReplay.advanceRup certDb 58980 [(23485,507), (46540,395), (31086,465), (50357,473), (7510,336), (26552,377), (7524,504), (58979,440), (1741,393), (56152,385), (41923,497), (28485,265), (7460,512)] (by decide +kernel)
private theorem r58981 : OptReplay.Span certDb 58981 58982 :=
  OptReplay.advanceRup certDb 58981 [(1741,393), (56152,385), (41923,497), (28485,265), (7460,512)] (by decide +kernel)
private theorem r58982 : OptReplay.Span certDb 58982 58983 :=
  OptReplay.advanceRup certDb 58982 [(26552,377), (34957,419), (27344,498), (23485,507), (46540,395), (47018,259), (712,315), (25076,267), (724,307), (7482,346), (7450,298), (56067,379), (48339,331), (7524,504), (58975,449), (58980,458), (23491,443), (58981,441), (7500,312), (58303,488), (37590,512)] (by decide +kernel)
private theorem r58983 : OptReplay.Span certDb 58983 58984 :=
  OptReplay.advanceRup certDb 58983 [(56044,489), (277,465), (56675,433), (7559,424), (21379,304), (45449,473), (58376,481), (48257,353), (7518,512)] (by decide +kernel)
private theorem r58984 : OptReplay.Span certDb 58984 58985 :=
  OptReplay.advanceRup certDb 58984 [(662,273), (169,393), (7460,264), (754,281), (25752,305), (56848,329), (7471,312), (21379,432), (56279,352), (31077,465), (56155,425), (20057,512)] (by decide +kernel)
private theorem r58985 : OptReplay.Span certDb 58985 58986 :=
  OptReplay.advanceRup certDb 58985 [(28486,483), (23485,507), (58506,323), (46540,395), (47018,259), (712,315), (25076,267), (724,307), (26552,377), (7524,378), (418,355), (3583,339), (3612,299), (58983,449), (58984,489), (58978,458), (58303,512)] (by decide +kernel)
private theorem r58986 : OptReplay.Span certDb 58986 58987 :=
  OptReplay.advanceRup certDb 58986 [(7510,464), (58422,392), (36855,512)] (by decide +kernel)
private theorem r58987 : OptReplay.Span certDb 58987 58988 :=
  OptReplay.advanceRup certDb 58987 [(28486,483), (23485,507), (7524,376), (48788,265), (34914,353), (7460,392), (7518,480), (26546,512)] (by decide +kernel)
private theorem r58988 : OptReplay.Span certDb 58988 58989 :=
  OptReplay.advanceRup certDb 58988 [(7510,464), (58422,392), (58986,425), (27696,385), (369,409), (19326,512)] (by decide +kernel)
private theorem r58989 : OptReplay.Span certDb 58989 58990 :=
  OptReplay.advanceRup certDb 58989 [(47018,259), (25076,267), (724,307), (3583,379), (5036,299), (58987,354), (7450,290), (38644,512)] (by decide +kernel)
private theorem r58990 : OptReplay.Span certDb 58990 58991 :=
  OptReplay.advanceRup certDb 58990 [(58506,323), (46540,395), (25076,267), (724,307), (58989,339), (58974,363), (58988,336), (58985,512)] (by decide +kernel)
private theorem r58991 : OptReplay.Span certDb 58991 58992 :=
  OptReplay.advanceRup certDb 58991 [(58506,323), (46540,395), (47018,259), (25076,267), (724,307), (58974,363), (58973,450), (57275,371), (23485,507), (34957,419), (58990,440), (40381,433), (21379,304), (35985,377), (25752,265), (7524,378), (7460,392), (56067,347), (3612,299), (27380,385), (3179,425), (58198,296), (47657,512)] (by decide +kernel)
private theorem r58992 : OptReplay.Span certDb 58992 58993 :=
  OptReplay.advanceRup certDb 58992 [(312,449), (40381,433), (7502,320), (21379,304), (42072,512)] (by decide +kernel)
private theorem r58993 : OptReplay.Span certDb 58993 58994 :=
  OptReplay.advanceRup certDb 58993 [(25752,265), (42072,321), (7460,392), (7502,448), (125,497), (33576,512)] (by decide +kernel)
private theorem r58994 : OptReplay.Span certDb 58994 58995 :=
  OptReplay.advanceRup certDb 58994 [(58506,323), (46540,395), (25076,267), (724,307), (58991,338), (58989,451), (58992,441), (58993,305), (21379,432), (56675,449), (123,497), (280,465), (7502,320), (7570,472), (28492,265), (37918,393), (7460,512)] (by decide +kernel)
private theorem r58995 : OptReplay.Span certDb 58995 58996 :=
  OptReplay.advanceRup certDb 58995 [(7502,320), (32263,393), (28492,265), (7460,512)] (by decide +kernel)
private theorem r58996 : OptReplay.Span certDb 58996 58997 :=
  OptReplay.advanceRup certDb 58996 [(34562,321), (58953,425), (28597,418), (38362,427), (7488,296), (661,337), (21890,281), (57295,361), (4925,345), (14123,490), (7462,328), (32289,482), (2350,512)] (by decide +kernel)
private theorem r58997 : OptReplay.Span certDb 58997 58998 :=
  OptReplay.advanceRup certDb 58997 [(445,377), (661,337), (14127,512)] (by decide +kernel)
private theorem r58998 : OptReplay.Span certDb 58998 58999 :=
  OptReplay.advanceRup certDb 58998 [(34562,321), (46540,395), (49485,361), (23327,418), (14123,490), (23230,512)] (by decide +kernel)
private theorem r58999 : OptReplay.Span certDb 58999 59000 :=
  OptReplay.advanceRup certDb 58999 [(34562,321), (58953,425), (21381,402), (46540,395), (58996,507), (58998,377), (14127,336), (31121,345), (5061,281), (7462,328), (7516,474), (45022,482), (58960,512)] (by decide +kernel)
private theorem r59000 : OptReplay.Span certDb 59000 59001 :=
  OptReplay.advanceRup certDb 59000 [(46540,395), (58995,448), (58953,425), (58969,457), (21381,402), (58981,441), (21379,432), (1690,481), (123,497), (52816,473), (1748,385), (58751,312), (34562,321), (58999,264), (38966,361), (738,297), (14123,490), (7488,426), (156,443), (100,499), (32679,459), (32572,411), (45077,474), (38362,507), (58962,483), (21382,512)] (by decide +kernel)
private theorem r59001 : OptReplay.Span certDb 59001 59002 :=
  OptReplay.advanceRup certDb 59001 [(46540,395), (58981,441), (21381,402), (58995,448), (58969,457), (33751,392), (58953,425), (59000,304), (26481,385), (125,497), (22418,432), (34935,481), (37918,473), (58751,312), (35985,377), (25752,265), (714,289), (56777,337), (48300,297), (56825,353), (53661,474), (14127,506), (7518,482), (32168,512)] (by decide +kernel)
private theorem r59002 : OptReplay.Span certDb 59002 59003 :=
  OptReplay.advanceRup certDb 59002 [(46540,395), (58969,457), (33751,392), (50023,417), (125,497), (22418,432), (34935,481), (37918,473), (7518,352), (34914,377), (35212,289), (14127,336), (48257,305), (4103,369), (21411,512)] (by decide +kernel)
private theorem r59003 : OptReplay.Span certDb 59003 59004 :=
  OptReplay.advanceRup certDb 59003 [(45649,410), (34957,419), (28486,483), (27317,426), (1690,481), (346,409), (123,497), (52816,473), (38893,393), (7518,352), (7460,264), (7539,456), (35212,289), (38966,361), (24653,273), (25347,336), (31168,345), (14108,474), (37351,403), (2365,491), (14097,512)] (by decide +kernel)
private theorem r59004 : OptReplay.Span certDb 59004 59005 :=
  OptReplay.advanceRup certDb 59004 [(724,307), (25076,267), (47018,259), (46540,395), (58994,504), (58981,441), (58506,323), (712,315), (3583,379), (23238,331), (5036,299), (55960,371), (7450,290), (4852,347), (38644,355), (59001,450), (23485,507), (28486,483), (34957,419), (59002,449), (59003,433), (21379,304), (35985,377), (25752,265), (7460,392), (27318,497), (28493,385), (31043,473), (38880,425), (14127,336), (58197,512)] (by decide +kernel)
private theorem r59005 : OptReplay.Span certDb 59005 59006 :=
  OptReplay.advanceRup certDb 59005 [(23485,507), (46540,395), (7460,392), (25231,489), (38893,433), (58089,456), (53879,465), (7510,336), (58978,458), (58303,512)] (by decide +kernel)
private theorem r59006 : OptReplay.Span certDb 59006 59007 :=
  OptReplay.advanceRup certDb 59006 [(23485,507), (58964,321), (46540,395), (58981,441), (59005,264), (48788,377), (25752,305), (38966,361), (738,297), (21379,432), (7490,312), (280,465), (23105,489), (7510,336), (58978,458), (58303,512)] (by decide +kernel)
private theorem r59007 : OptReplay.Span certDb 59007 59008 :=
  OptReplay.advanceRup certDb 59007 [(47018,259), (712,315), (25076,267), (724,307), (58506,323), (58994,504), (59004,339), (58974,363), (58973,450), (57275,371), (23485,507), (28486,483), (34957,419), (59006,448), (277,465), (7510,336), (58982,290), (20188,347), (21516,355), (59002,512)] (by decide +kernel)
private theorem r59008 : OptReplay.Span certDb 59008 59009 :=
  OptReplay.advanceRup certDb 59008 [(34957,419), (28486,483), (34340,74), (17815,512)] (by decide +kernel)
private theorem r59009 : OptReplay.Span certDb 59009 59010 :=
  OptReplay.advanceRup certDb 59009 [(56774,200), (795,233), (33600,239), (7435,512)] (by decide +kernel)
private theorem r59010 : OptReplay.Span certDb 59010 59011 :=
  OptReplay.advanceRup certDb 59010 [(1234,148), (7370,144), (47012,213), (974,209), (7419,512)] (by decide +kernel)
private theorem r59011 : OptReplay.Span certDb 59011 59012 :=
  OptReplay.advanceRup certDb 59011 [(50442,215), (1252,212), (56584,111), (832,221), (780,253), (1255,222), (21678,38), (49853,255), (56938,230), (1090,15), (57901,156), (33636,207), (33628,512)] (by decide +kernel)
private theorem r59012 : OptReplay.Span certDb 59012 59013 :=
  OptReplay.advanceRup certDb 59012 [(51528,215), (1252,212), (47012,149), (790,253), (54884,157), (964,173), (1234,150), (1237,158), (1243,174), (56584,111), (57328,239), (57851,231), (6162,207), (56933,199), (7414,512)] (by decide +kernel)
private theorem r59013 : OptReplay.Span certDb 59013 59014 :=
  OptReplay.advanceRup certDb 59013 [(632,343), (7328,82), (49862,123), (7345,382), (38708,270), (3292,351), (56473,375), (13992,512)] (by decide +kernel)
private theorem r59014 : OptReplay.Span certDb 59014 59015 :=
  OptReplay.advanceRup certDb 59014 [(1251,82), (21385,458), (40608,512)] (by decide +kernel)
private theorem r59015 : OptReplay.Span certDb 59015 59016 :=
  OptReplay.advanceRup certDb 59015 [(21378,256), (737,289), (14087,272), (7480,312), (5283,512)] (by decide +kernel)
private theorem r59016 : OptReplay.Span certDb 59016 59017 :=
  OptReplay.advanceRup certDb 59016 [(34214,287), (56416,512)] (by decide +kernel)
private theorem r59017 : OptReplay.Span certDb 59017 59018 :=
  OptReplay.advanceRup certDb 59017 [(57627,350), (32350,512)] (by decide +kernel)
private theorem r59018 : OptReplay.Span certDb 59018 59019 :=
  OptReplay.advanceRup certDb 59018 [(24881,375), (58731,359), (49167,512)] (by decide +kernel)
private theorem r59019 : OptReplay.Span certDb 59019 59020 :=
  OptReplay.advanceRup certDb 59019 [(45746,71), (56422,327), (7319,66), (7280,26), (53897,123), (49400,78), (57032,310), (38460,287), (628,335), (633,279), (4222,271), (38837,262), (13987,98), (7278,14), (58720,319), (34528,59), (26565,19), (56123,103), (56633,31), (25129,55), (13959,512)] (by decide +kernel)
private theorem r59020 : OptReplay.Span certDb 59020 59021 :=
  OptReplay.advanceRup certDb 59020 [(45746,71), (7339,366), (56422,327), (7319,66), (37808,3), (49400,78), (49401,23), (7280,26), (48076,383), (53897,123), (37271,42), (7329,114), (59019,358), (4182,263), (4174,351), (7333,94), (1148,31), (48310,103), (13940,512)] (by decide +kernel)
private theorem r59021 : OptReplay.Span certDb 59021 59022 :=
  OptReplay.advanceRup certDb 59021 [(46848,335), (4182,263), (21481,311), (7312,54), (23408,512)] (by decide +kernel)
private theorem r59022 : OptReplay.Span certDb 59022 59023 :=
  OptReplay.advanceRup certDb 59022 [(631,327), (739,271), (56435,286), (7278,14), (4965,311), (31849,127), (50477,512)] (by decide +kernel)
private theorem r59023 : OptReplay.Span certDb 59023 59024 :=
  OptReplay.advanceRup certDb 59023 [(44452,39), (1106,103), (42031,31), (13940,512)] (by decide +kernel)
private theorem r59024 : OptReplay.Span certDb 59024 59025 :=
  OptReplay.advanceRup certDb 59024 [(1106,103), (7342,118), (13967,54), (6473,95), (37406,512)] (by decide +kernel)
private theorem r59025 : OptReplay.Span certDb 59025 59026 :=
  OptReplay.advanceRup certDb 59025 [(40102,119), (44795,63), (7342,114), (7315,58), (32485,75), (23437,512)] (by decide +kernel)
private theorem r59026 : OptReplay.Span certDb 59026 59027 :=
  OptReplay.advanceRup certDb 59026 [(7052,59), (44255,98), (56206,512)] (by decide +kernel)
private theorem r59027 : OptReplay.Span certDb 59027 59028 :=
  OptReplay.advanceRup certDb 59027 [(48709,3), (54754,383), (50480,23), (37002,87), (56932,71), (1090,39), (57406,62), (29161,103), (6563,55), (7272,6), (7319,66), (47091,263), (58791,122), (43463,512)] (by decide +kernel)
private theorem r59028 : OptReplay.Span certDb 59028 59029 :=
  OptReplay.advanceRup certDb 59028 [(1124,107), (1074,123), (52198,67), (59026,11), (23629,83), (1211,27), (56442,75), (34250,466), (26607,475), (56107,459), (25946,451), (56295,499), (1248,460), (48865,500), (34542,445), (48928,389), (23079,493), (48925,482), (25326,419), (34672,411), (46484,512)] (by decide +kernel)
private theorem r59029 : OptReplay.Span certDb 59029 59030 :=
  OptReplay.advanceRup certDb 59029 [(7488,424), (46431,512)] (by decide +kernel)
private theorem r59030 : OptReplay.Span certDb 59030 59031 :=
  OptReplay.advanceRup certDb 59030 [(46308,490), (156,512)] (by decide +kernel)
private theorem r59031 : OptReplay.Span certDb 59031 59032 :=
  OptReplay.advanceRup certDb 59031 [(1099,11), (2342,419), (34672,411), (56107,459), (34250,466), (27415,427), (45704,499), (156,403), (57332,107), (58437,3), (25633,35), (7268,42), (38485,83), (26607,475), (57182,67), (46484,19), (7269,512)] (by decide +kernel)
private theorem r59032 : OptReplay.Span certDb 59032 59033 :=
  OptReplay.advanceRup certDb 59032 [(2271,485), (57480,437), (8893,512)] (by decide +kernel)
private theorem r59033 : OptReplay.Span certDb 59033 59034 :=
  OptReplay.advanceRup certDb 59033 [(1234,148), (47012,213), (7419,208), (970,193), (849,241), (56685,216), (7409,198), (53863,161), (55897,231), (41268,512)] (by decide +kernel)
private theorem r59034 : OptReplay.Span certDb 59034 59035 :=
  OptReplay.advanceRup certDb 59034 [(49959,143), (849,241), (6146,153), (967,201), (7439,246), (14028,222), (5604,512)] (by decide +kernel)
private theorem r59035 : OptReplay.Span certDb 59035 59036 :=
  OptReplay.advanceRup certDb 59035 [(49959,143), (4538,335), (49385,383), (460,375), (743,287), (951,215), (861,239), (988,191), (59034,209), (7420,342), (58731,367), (4970,303), (7435,232), (53539,161), (36878,216), (50091,153), (7377,158), (55939,231), (6044,223), (41268,240), (14028,200), (5741,512)] (by decide +kernel)
private theorem r59036 : OptReplay.Span certDb 59036 59037 :=
  OptReplay.advanceRup certDb 59036 [(4538,335), (460,375), (743,287), (49959,143), (59035,199), (7409,192), (5769,241), (56931,201), (38537,153), (7439,246), (14028,222), (7377,158), (5610,512)] (by decide +kernel)
private theorem r59037 : OptReplay.Span certDb 59037 59038 :=
  OptReplay.advanceRup certDb 59037 [(4538,335), (56808,295), (460,375), (743,287), (7439,246), (41268,160), (49021,215), (46967,191), (1029,169), (996,193), (49183,137), (48787,201), (1011,185), (22864,145), (48823,143), (45869,167), (7361,232), (57294,249), (7405,318), (41292,174), (36878,216), (25252,342), (53538,238), (858,207), (5805,223), (6097,153), (46959,512)] (by decide +kernel)
private theorem r59038 : OptReplay.Span certDb 59038 59039 :=
  OptReplay.advanceRup certDb 59038 [(815,143), (36328,223), (14028,512)] (by decide +kernel)
private theorem r59039 : OptReplay.Span certDb 59039 59040 :=
  OptReplay.advanceRup certDb 59039 [(39049,153), (56053,158), (743,287), (49944,191), (7362,216), (5746,185), (7405,318), (5256,303), (14055,238), (59038,247), (56884,214), (58072,512)] (by decide +kernel)
private theorem r59040 : OptReplay.Span certDb 59040 59041 :=
  OptReplay.advanceRup certDb 59040 [(24052,257), (24055,305), (49385,383), (39261,311), (41271,176), (4549,327), (56808,295), (743,287), (29814,345), (656,337), (539,361), (677,265), (56680,272), (34719,369), (5193,281), (3725,321), (7377,158), (59036,151), (7409,198), (56884,214), (58072,512)] (by decide +kernel)
private theorem r59041 : OptReplay.Span certDb 59041 59042 :=
  OptReplay.advanceRup certDb 59041 [(24055,305), (39261,311), (41271,176), (851,161), (21798,137), (7348,128), (46813,249), (849,209), (755,263), (656,337), (677,265), (56789,289), (7443,254), (52059,175), (45001,215), (55922,143), (41298,302), (7420,342), (4970,512)] (by decide +kernel)
private theorem r59042 : OptReplay.Span certDb 59042 59043 :=
  OptReplay.advanceRup certDb 59042 [(24055,305), (39261,311), (41271,176), (755,263), (41299,128), (5769,193), (39041,249), (45005,169), (743,287), (677,265), (56133,199), (7409,320), (23444,280), (3716,377), (7443,254), (59041,201), (55922,143), (769,223), (14028,512)] (by decide +kernel)
private theorem r59043 : OptReplay.Span certDb 59043 59044 :=
  OptReplay.advanceRup certDb 59043 [(24055,305), (39261,311), (41271,176), (755,263), (41299,128), (5769,193), (39041,249), (53912,137), (851,161), (849,209), (656,337), (677,265), (56789,289), (7443,254), (52059,175), (45001,215), (55922,143), (41298,302), (7420,342), (4970,512)] (by decide +kernel)
private theorem r59044 : OptReplay.Span certDb 59044 59045 :=
  OptReplay.advanceRup certDb 59044 [(49385,383), (56808,295), (24055,305), (39261,311), (41271,176), (45005,169), (24052,257), (59043,376), (755,263), (41299,128), (5769,193), (4538,335), (4549,327), (29814,345), (59042,191), (59040,512)] (by decide +kernel)
private theorem r59045 : OptReplay.Span certDb 59045 59046 :=
  OptReplay.advanceRup certDb 59045 [(24055,305), (49385,383), (39261,311), (41271,176), (45005,169), (849,209), (4538,335), (4549,327), (56808,295), (743,287), (755,263), (29814,345), (656,337), (539,361), (677,265), (24052,257), (41299,128), (5769,193), (53912,137), (39041,249), (59043,376), (56680,272), (34719,369), (5193,281), (3725,321), (7377,158), (59036,151), (7409,198), (59039,200), (5741,217), (35207,233), (59044,246), (49021,215), (46967,191), (7420,342), (43743,238), (57292,318), (4745,351), (36328,223), (7427,512)] (by decide +kernel)
private theorem r59046 : OptReplay.Span certDb 59046 59047 :=
  OptReplay.advanceRup certDb 59046 [(39041,249), (7409,198), (7443,254), (50224,512)] (by decide +kernel)
private theorem r59047 : OptReplay.Span certDb 59047 59048 :=
  OptReplay.advanceRup certDb 59047 [(55922,143), (770,223), (14028,512)] (by decide +kernel)
private theorem r59048 : OptReplay.Span certDb 59048 59049 :=
  OptReplay.advanceRup certDb 59048 [(24055,305), (49385,383), (39261,311), (41271,176), (851,161), (844,225), (4538,335), (4549,327), (56808,295), (743,287), (755,263), (29814,345), (539,361), (677,265), (45005,169), (59045,312), (55883,273), (33575,321), (52041,289), (443,377), (7461,368), (23610,281), (7381,166), (7377,158), (56128,175), (59046,192), (5769,129), (7348,136), (21798,201), (49944,191), (59047,255), (48533,214), (7399,238), (41304,230), (34884,143), (5930,223), (14028,512)] (by decide +kernel)
private theorem r59049 : OptReplay.Span certDb 59049 59050 :=
  OptReplay.advanceRup certDb 59049 [(24055,305), (49385,383), (39261,311), (41271,176), (56808,295), (755,263), (29814,345), (656,337), (539,361), (849,209), (851,161), (59048,152), (54547,129), (56157,137), (38542,217), (56870,249), (41299,256), (35207,233), (445,377), (737,289), (7443,254), (7381,166), (45001,215), (7420,342), (57292,318), (58731,367), (4745,351), (7435,238), (7427,222), (35486,512)] (by decide +kernel)
private theorem r59050 : OptReplay.Span certDb 59050 59051 :=
  OptReplay.advanceRup certDb 59050 [(912,225), (984,201), (6201,193), (6097,217), (7409,320), (7410,232), (29419,257), (36878,129), (41299,512)] (by decide +kernel)
private theorem r59051 : OptReplay.Span certDb 59051 59052 :=
  OptReplay.advanceRup certDb 59051 [(50224,199), (59050,161), (1012,185), (54563,150), (41299,256), (7348,136), (38542,217), (29419,321), (56908,233), (7383,192), (7427,350), (16695,318), (7393,248), (48668,342), (4745,512)] (by decide +kernel)
private theorem r59052 : OptReplay.Span certDb 59052 59053 :=
  OptReplay.advanceRup certDb 59052 [(54563,150), (50224,199), (52054,166), (49275,206), (45001,215), (52059,175), (59049,241), (24055,305), (49385,383), (39261,311), (41271,176), (4549,327), (56808,295), (460,375), (755,263), (29814,345), (656,337), (56939,169), (59050,161), (19022,368), (41268,230), (34719,273), (23605,247), (5792,239), (42847,223), (5949,191), (56680,377), (25254,289), (59051,128), (812,249), (6146,209), (7420,342), (16726,350), (57292,318), (4745,512)] (by decide +kernel)
private theorem r59053 : OptReplay.Span certDb 59053 59054 :=
  OptReplay.advanceRup certDb 59053 [(59052,153), (54563,150), (52054,166), (49275,206), (55922,143), (45001,215), (59049,241), (24055,305), (49385,383), (39261,311), (41271,176), (4538,335), (56808,295), (460,375), (743,287), (29814,345), (656,337), (539,361), (677,265), (19022,368), (41268,230), (5792,239), (42847,223), (5959,159), (5949,191), (14028,200), (7377,280), (983,169), (967,209), (37388,232), (46813,249), (56931,193), (23610,320), (56202,257), (7420,342), (41523,145), (33575,313), (53538,319), (57292,512)] (by decide +kernel)
private theorem r59054 : OptReplay.Span certDb 59054 59055 :=
  OptReplay.advanceRup certDb 59054 [(59052,153), (50224,199), (49275,206), (55922,143), (45001,215), (24055,305), (49385,383), (39261,311), (41271,176), (4538,335), (4549,327), (743,287), (29814,345), (656,337), (539,361), (677,265), (59053,160), (1029,169), (48787,201), (1011,185), (22864,145), (996,193), (1033,137), (57294,249), (7362,216), (14028,222), (7409,320), (53863,209), (56002,191), (42061,239), (29419,257), (33575,313), (7420,342), (53538,319), (7405,512)] (by decide +kernel)
private theorem r59055 : OptReplay.Span certDb 59055 59056 :=
  OptReplay.advanceRup certDb 59055 [(59049,241), (24055,305), (49385,383), (39261,311), (41271,176), (4538,335), (4549,327), (56808,295), (460,375), (743,287), (755,263), (29814,345), (677,265), (50224,199), (59052,153), (59054,129), (41299,256), (29419,321), (56202,281), (7409,192), (7377,158), (59047,200), (766,231), (6181,145), (879,233), (41268,160), (7361,136), (6184,512)] (by decide +kernel)
private theorem r59056 : OptReplay.Span certDb 59056 59057 :=
  OptReplay.advanceRup certDb 59056 [(743,287), (7377,158), (49385,383), (7443,248), (39261,311), (41271,176), (4549,327), (460,375), (755,263), (911,225), (5535,217), (41304,230), (55939,199), (7409,192), (53553,136), (6138,209), (49834,215), (7420,342), (14081,350), (57292,318), (4745,512)] (by decide +kernel)
private theorem r59057 : OptReplay.Span certDb 59057 59058 :=
  OptReplay.advanceRup certDb 59057 [(59055,255), (59049,241), (24055,305), (49385,383), (39261,311), (41271,176), (4538,335), (4549,327), (56808,295), (460,375), (743,287), (755,263), (29814,345), (656,337), (677,265), (41299,256), (29419,321), (445,377), (737,289), (33577,312), (56202,281), (7443,248), (7377,158), (59056,161), (41268,230), (7381,166), (55939,199), (49488,191), (890,207), (5959,151), (5938,223), (56497,238), (7409,192), (34884,143), (53553,136), (14028,200), (21747,185), (941,217), (967,209), (16695,318), (7427,350), (49964,342), (4745,512)] (by decide +kernel)
private theorem r59058 : OptReplay.Span certDb 59058 59059 :=
  OptReplay.advanceRup certDb 59058 [(677,265), (445,377), (737,289), (56202,281), (7443,248), (7381,166), (7377,158), (46813,201), (56128,175), (5938,223), (49488,191), (14028,142), (7399,238), (34884,512)] (by decide +kernel)
private theorem r59059 : OptReplay.Span certDb 59059 59060 :=
  OptReplay.advanceRup certDb 59059 [(23444,321), (7377,158), (21885,369), (56084,247), (7439,512)] (by decide +kernel)
private theorem r59060 : OptReplay.Span certDb 59060 59061 :=
  OptReplay.advanceRup certDb 59060 [(5938,223), (56497,238), (45798,142), (34884,512)] (by decide +kernel)
private theorem r59061 : OptReplay.Span certDb 59061 59062 :=
  OptReplay.advanceRup certDb 59061 [(53553,136), (41930,217), (56159,233), (7427,350), (7435,366), (38967,512)] (by decide +kernel)
private theorem r59062 : OptReplay.Span certDb 59062 59063 :=
  OptReplay.advanceRup certDb 59062 [(58907,433), (68,505), (21379,306), (7524,378), (651,275), (34917,291), (424,259), (25298,347), (41781,363), (21378,384), (56539,456), (58809,512)] (by decide +kernel)
private theorem r59063 : OptReplay.Span certDb 59063 59064 :=
  OptReplay.advanceRup certDb 59063 [(7510,338), (424,259), (21378,384), (25260,457), (19056,481), (31827,489), (49091,417), (371,393), (2160,433), (7558,424), (7566,448), (7460,266), (25228,490), (37640,291), (23230,419), (7478,512)] (by decide +kernel)
private theorem r59064 : OptReplay.Span certDb 59064 59065 :=
  OptReplay.advanceRup certDb 59064 [(7510,338), (59062,441), (59063,379), (7345,126), (7524,504), (51036,71), (1634,433), (24397,385), (56909,393), (7319,322), (21378,258), (7460,266), (29148,512)] (by decide +kernel)
private theorem r59065 : OptReplay.Span certDb 59065 59066 :=
  OptReplay.advanceRup certDb 59065 [(54,481), (36645,385), (21378,258), (45486,379), (649,323), (7345,126), (7319,70), (51036,512)] (by decide +kernel)
private theorem r59066 : OptReplay.Span certDb 59066 59067 :=
  OptReplay.advanceRup certDb 59066 [(7510,338), (59065,505), (7524,378), (424,259), (21378,384), (19056,481), (49298,275), (25294,307), (21379,432), (123,401), (52757,457), (38704,449), (34670,393), (21387,322), (7460,266), (28708,512)] (by decide +kernel)
private theorem r59067 : OptReplay.Span certDb 59067 59068 :=
  OptReplay.advanceRup certDb 59067 [(423,299), (27817,123), (7270,2), (37808,67), (24629,275), (3574,315), (41369,363), (7315,58), (57613,283), (34404,74), (56138,107), (7291,30), (7033,51), (49198,23), (13961,512)] (by decide +kernel)
private theorem r59068 : OptReplay.Span certDb 59068 59069 :=
  OptReplay.advanceRup certDb 59068 [(7524,378), (424,259), (21378,384), (59067,323), (24023,307), (21379,432), (123,401), (115,481), (38704,449), (49298,275), (21387,512)] (by decide +kernel)
private theorem r59069 : OptReplay.Span certDb 59069 59070 :=
  OptReplay.advanceRup certDb 59069 [(7510,338), (27817,123), (7270,2), (37808,67), (59064,409), (59066,440), (59068,504), (67,425), (54,481), (40805,433), (41923,384), (7558,456), (21379,306), (56152,401), (32254,449), (1729,393), (651,275), (25294,379), (7460,266), (24170,322), (25619,512)] (by decide +kernel)
private theorem r59070 : OptReplay.Span certDb 59070 59071 :=
  OptReplay.advanceRup certDb 59070 [(56667,283), (38303,291), (7291,30), (7296,38), (56476,78), (56114,119), (57363,512)] (by decide +kernel)
private theorem r59071 : OptReplay.Span certDb 59071 59072 :=
  OptReplay.advanceRup certDb 59071 [(46595,395), (7345,126), (51036,71), (35793,87), (7319,322), (606,347), (56210,307), (649,259), (21379,432), (21378,384), (1748,401), (24071,441), (27460,417), (59070,267), (25684,282), (7460,392), (5017,315), (28493,448), (2842,473), (7500,442), (14127,370), (32613,419), (23801,291), (7478,512)] (by decide +kernel)
private theorem r59072 : OptReplay.Span certDb 59072 59073 :=
  OptReplay.advanceRup certDb 59072 [(27817,123), (7270,2), (37808,67), (46595,395), (25633,35), (59071,378), (424,259), (19547,472), (59067,323), (21378,384), (35702,401), (56516,488), (1649,393), (56470,449), (7460,266), (21387,274), (58779,512)] (by decide +kernel)
private theorem r59073 : OptReplay.Span certDb 59073 59074 :=
  OptReplay.advanceRup certDb 59073 [(25633,35), (3584,283), (3582,291), (3573,331), (7291,30), (7296,38), (42188,55), (42189,79), (7312,50), (7324,74), (44650,512)] (by decide +kernel)
private theorem r59074 : OptReplay.Span certDb 59074 59075 :=
  OptReplay.advanceRup certDb 59074 [(27817,123), (7270,2), (37808,67), (46595,395), (28486,451), (56424,467), (7510,338), (59069,497), (59072,505), (7570,472), (7524,378), (424,259), (59067,323), (21378,384), (7319,70), (24023,307), (21379,432), (38516,488), (59073,267), (7460,392), (169,401), (33818,449), (37920,417), (19407,481), (56911,409), (21387,274), (49298,512)] (by decide +kernel)
private theorem r59075 : OptReplay.Span certDb 59075 59076 :=
  OptReplay.advanceRup certDb 59075 [(27817,123), (7270,2), (37808,67), (424,259), (59067,323), (21378,384), (7319,70), (24023,307), (21379,432), (59073,267), (56212,355), (47204,512)] (by decide +kernel)
private theorem r59076 : OptReplay.Span certDb 59076 59077 :=
  OptReplay.advanceRup certDb 59076 [(52191,43), (7419,468), (41778,405), (23565,19), (1233,402), (38485,83), (44255,11), (7510,466), (48461,106), (46308,490), (56830,75), (52256,512)] (by decide +kernel)
private theorem r59077 : OptReplay.Span certDb 59077 59078 :=
  OptReplay.advanceRup certDb 59077 [(27817,123), (7270,2), (37808,67), (7419,468), (41778,405), (23565,19), (1233,402), (25633,35), (59074,483), (21382,410), (59076,338), (59075,379), (7345,126), (51036,71), (35793,87), (7319,322), (24629,275), (606,347), (56210,307), (649,259), (59070,267), (32109,282), (21379,432), (21378,384), (47204,354), (56851,512)] (by decide +kernel)
private theorem r59078 : OptReplay.Span certDb 59078 59079 :=
  OptReplay.advanceRup certDb 59078 [(52785,31), (51578,244), (51571,157), (1237,512)] (by decide +kernel)
private theorem r59079 : OptReplay.Span certDb 59079 59080 :=
  OptReplay.advanceRup certDb 59079 [(7368,142), (59078,15), (1237,156), (43539,78), (43544,95), (1037,141), (44251,119), (49225,512)] (by decide +kernel)
private theorem r59080 : OptReplay.Span certDb 59080 59081 :=
  OptReplay.advanceRup certDb 59080 [(43544,95), (44251,119), (1255,220), (57341,512)] (by decide +kernel)
private theorem r59081 : OptReplay.Span certDb 59081 59082 :=
  OptReplay.advanceRup certDb 59081 [(27817,123), (7270,2), (59077,506), (37808,67), (21868,467), (7319,322), (7510,338), (59067,512)] (by decide +kernel)
private theorem r59082 : OptReplay.Span certDb 59082 59083 :=
  OptReplay.advanceRup certDb 59082 [(38485,83), (23565,19), (59081,26), (47582,75), (56750,3), (52251,338), (7267,258), (32265,512)] (by decide +kernel)
private theorem r59083 : OptReplay.Span certDb 59083 59084 :=
  OptReplay.advanceRup certDb 59083 [(27817,123), (1099,11), (7345,378), (59082,98), (48414,3), (49118,42), (1095,51), (34528,59), (7267,258), (7312,306), (7315,314), (40781,512)] (by decide +kernel)
private theorem r59084 : OptReplay.Span certDb 59084 59085 :=
  OptReplay.advanceRup certDb 59084 [(7342,370), (48414,3), (56009,35), (7267,258), (50341,67), (48789,307), (54042,299), (13967,354), (52789,512)] (by decide +kernel)
private theorem r59085 : OptReplay.Span certDb 59085 59086 :=
  OptReplay.advanceRup certDb 59085 [(50532,107), (50478,512)] (by decide +kernel)
private theorem r59086 : OptReplay.Span certDb 59086 59087 :=
  OptReplay.advanceRup certDb 59086 [(48708,59), (7267,258), (7315,314), (56464,330), (59085,51), (7312,306), (37338,379), (478,355), (38774,323), (7345,122), (52791,512)] (by decide +kernel)
private theorem r59087 : OptReplay.Span certDb 59087 59088 :=
  OptReplay.advanceRup certDb 59087 [(47562,127), (7419,468), (41778,405), (59083,115), (7342,370), (59084,99), (44255,11), (59086,2), (37808,67), (48709,19), (52235,123), (50454,35), (7319,322), (7279,106), (1233,402), (7345,378), (56896,275), (46595,395), (414,339), (43511,363), (47120,299), (3489,259), (7510,466), (32578,266), (27415,427), (46308,490), (58810,315), (21380,418), (100,499), (7315,58), (58730,512)] (by decide +kernel)
private theorem r59088 : OptReplay.Span certDb 59088 59089 :=
  OptReplay.advanceRup certDb 59088 [(55859,83), (52235,123), (7329,512)] (by decide +kernel)
private theorem r59089 : OptReplay.Span certDb 59089 59090 :=
  OptReplay.advanceRup certDb 59089 [(59088,3), (7345,378), (7270,26), (7329,82), (414,339), (42777,19), (52251,512)] (by decide +kernel)
private theorem r59090 : OptReplay.Span certDb 59090 59091 :=
  OptReplay.advanceRup certDb 59090 [(53867,75), (53899,27), (35840,11), (25274,512)] (by decide +kernel)
private theorem r59091 : OptReplay.Span certDb 59091 59092 :=
  OptReplay.advanceRup certDb 59091 [(59088,3), (7267,258), (7419,468), (41778,405), (59089,122), (56827,43), (59090,83), (32054,379), (37952,34), (32265,339), (25152,355), (56873,18), (7510,466), (52791,322), (21868,507), (27415,427), (56097,403), (690,275), (38774,307), (7524,504), (1242,428), (7470,400), (21379,432), (7312,50), (260,461), (1748,385), (43731,444), (57479,107), (14004,452), (37540,492), (142,512)] (by decide +kernel)
private theorem r59092 : OptReplay.Span certDb 59092 59093 :=
  OptReplay.advanceRup certDb 59092 [(35862,107), (7267,258), (32054,379), (37952,34), (47654,59), (1139,67), (58908,323), (7319,512)] (by decide +kernel)
private theorem r59093 : OptReplay.Span certDb 59093 59094 :=
  OptReplay.advanceRup certDb 59093 [(7267,258), (1067,27), (59092,82), (49862,35), (42993,51), (56095,67), (48789,307), (7312,512)] (by decide +kernel)
private theorem r59094 : OptReplay.Span certDb 59094 59095 :=
  OptReplay.advanceRup certDb 59094 [(7342,370), (59088,3), (7267,258), (59091,98), (59093,123), (7345,378), (412,355), (35372,307), (52804,512)] (by decide +kernel)
private theorem r59095 : OptReplay.Span certDb 59095 59096 :=
  OptReplay.advanceRup certDb 59095 [(424,259), (25298,347), (414,371), (7267,2), (13990,82), (55859,512)] (by decide +kernel)
private theorem r59096 : OptReplay.Span certDb 59096 59097 :=
  OptReplay.advanceRup certDb 59096 [(7345,378), (59095,339), (7510,466), (56097,403), (1233,18), (48709,3), (42777,83), (7267,258), (32054,371), (54020,347), (13990,512)] (by decide +kernel)
private theorem r59097 : OptReplay.Span certDb 59097 59098 :=
  OptReplay.advanceRup certDb 59097 [(7267,258), (32265,512)] (by decide +kernel)
private theorem r59098 : OptReplay.Span certDb 59098 59099 :=
  OptReplay.advanceRup certDb 59098 [(817,247), (23606,175), (7368,142), (57239,190), (56683,239), (50327,148), (47012,213), (7419,468), (41778,405), (59080,157), (59079,30), (48814,7), (59078,15), (49959,151), (44252,63), (1264,244), (50328,23), (838,181), (47562,127), (48404,86), (38423,103), (7281,110), (39539,38), (52168,47), (1243,172), (51528,133), (5696,205), (51585,228), (43566,220), (17233,78), (51642,55), (5668,189), (36429,95), (1167,71), (59087,91), (59094,114), (59096,122), (56077,35), (1063,83), (1061,99), (52242,27), (52249,19), (1233,402), (56097,467), (7510,338), (59097,2), (37808,67), (56895,51), (7319,322), (7312,306), (56210,378), (3574,315), (24629,275), (13961,512)] (by decide +kernel)
private theorem r59099 : OptReplay.Span certDb 59099 59100 :=
  OptReplay.advanceRup certDb 59099 [(646,331), (57302,103), (7319,322), (13985,354), (56210,378), (3537,512)] (by decide +kernel)
private theorem r59100 : OptReplay.Span certDb 59100 59101 :=
  OptReplay.advanceRup certDb 59100 [(646,331), (24023,322), (41781,363), (3537,355), (58876,512)] (by decide +kernel)
private theorem r59101 : OptReplay.Span certDb 59101 59102 :=
  OptReplay.advanceRup certDb 59101 [(30050,111), (13985,102), (1261,236), (57963,512)] (by decide +kernel)
private theorem r59102 : OptReplay.Span certDb 59102 59103 :=
  OptReplay.advanceRup certDb 59102 [(57750,55), (56114,127), (47012,213), (37808,67), (48709,19), (55859,83), (23488,11), (35800,107), (56124,51), (55925,35), (48461,338), (7312,306), (646,331), (651,275), (59099,70), (59100,379), (56210,323), (59101,354), (29321,291), (56608,266), (7296,38), (38506,259), (42192,23), (6539,87), (41939,512)] (by decide +kernel)
private theorem r59103 : OptReplay.Span certDb 59103 59104 :=
  OptReplay.advanceRup certDb 59103 [(646,331), (56172,267), (7324,74), (56608,355), (26905,362), (4390,315), (7315,58), (1065,107), (6444,67), (59101,512)] (by decide +kernel)
private theorem r59104 : OptReplay.Span certDb 59104 59105 :=
  OptReplay.advanceRup certDb 59104 [(652,299), (424,379), (7269,18), (1209,59), (7315,314), (13983,46), (4390,363), (56458,283), (7339,110), (22087,291), (20444,512)] (by decide +kernel)
private theorem r59105 : OptReplay.Span certDb 59105 59106 :=
  OptReplay.advanceRup certDb 59105 [(56458,283), (7339,110), (22087,291), (25642,46), (6728,87), (7296,38), (22804,512)] (by decide +kernel)
private theorem r59106 : OptReplay.Span certDb 59106 59107 :=
  OptReplay.advanceRup certDb 59106 [(57750,55), (56114,127), (59103,307), (7312,50), (56849,347), (35076,107), (42993,83), (59104,66), (54832,35), (59105,362), (22674,267), (57575,282), (4390,315), (5012,331), (7315,58), (7324,74), (6444,512)] (by decide +kernel)
private theorem r59107 : OptReplay.Span certDb 59107 59108 :=
  OptReplay.advanceRup certDb 59107 [(653,275), (649,323), (59106,71), (33494,38), (23791,86), (7319,66), (53891,82), (53897,27), (56095,512)] (by decide +kernel)
private theorem r59108 : OptReplay.Span certDb 59108 59109 :=
  OptReplay.advanceRup certDb 59108 [(44651,91), (1233,402), (56097,512)] (by decide +kernel)
private theorem r59109 : OptReplay.Span certDb 59109 59110 :=
  OptReplay.advanceRup certDb 59109 [(7267,258), (7319,322), (569,355), (7321,110), (56114,127), (58851,363), (13985,330), (44646,347), (56371,314), (32290,267), (5148,283), (37143,307), (3586,379), (52109,74), (16544,98), (7312,50), (38064,512)] (by decide +kernel)
private theorem r59110 : OptReplay.Span certDb 59110 59111 :=
  OptReplay.advanceRup certDb 59110 [(35071,11), (1066,43), (57479,51), (26675,59), (7268,34), (1242,428), (48704,512)] (by decide +kernel)
private theorem r59111 : OptReplay.Span certDb 59111 59112 :=
  OptReplay.advanceRup certDb 59111 [(7267,258), (43463,67), (7319,322), (690,275), (569,355), (41887,83), (56114,127), (59110,107), (58851,363), (13985,330), (59109,26), (32916,370), (52242,115), (1067,99), (59091,512)] (by decide +kernel)
private theorem r59112 : OptReplay.Span certDb 59112 59113 :=
  OptReplay.advanceRup certDb 59112 [(43463,67), (7267,258), (56114,127), (33494,38), (57302,103), (23791,86), (42192,23), (47637,95), (7321,110), (6481,47), (1255,220), (51528,133), (58023,189), (35152,181), (7319,322), (569,355), (59111,90), (43000,51), (1070,59), (20467,107), (7312,306), (58908,378), (13985,330), (37338,512)] (by decide +kernel)
private theorem r59113 : OptReplay.Span certDb 59113 59114 :=
  OptReplay.advanceRup certDb 59113 [(57750,55), (47012,213), (7419,468), (41778,405), (59102,3), (7267,258), (59107,339), (7510,466), (27415,427), (59108,18), (41887,83), (59112,70), (7328,86), (48852,110), (56465,38), (6539,512)] (by decide +kernel)
private theorem r59114 : OptReplay.Span certDb 59114 59115 :=
  OptReplay.advanceRup certDb 59114 [(57750,55), (6539,87), (47637,95), (7308,46), (22804,111), (48408,512)] (by decide +kernel)
private theorem r59115 : OptReplay.Span certDb 59115 59116 :=
  OptReplay.advanceRup certDb 59115 [(48378,274), (35878,307), (3604,315), (7312,50), (7315,58), (1209,512)] (by decide +kernel)
private theorem r59116 : OptReplay.Span certDb 59116 59117 :=
  OptReplay.advanceRup certDb 59116 [(48709,3), (1181,83), (57479,107), (56122,27), (7217,67), (59109,512)] (by decide +kernel)
private theorem r59117 : OptReplay.Span certDb 59117 59118 :=
  OptReplay.advanceRup certDb 59117 [(56114,127), (7345,378), (57750,55), (48709,3), (58114,35), (49126,42), (7267,258), (59115,291), (55866,275), (7296,38), (50839,103), (42192,23), (59114,71), (59116,51), (7312,306), (37338,331), (40781,315), (7324,74), (13961,26), (50041,115), (28625,512)] (by decide +kernel)
private theorem r59118 : OptReplay.Span certDb 59118 59119 :=
  OptReplay.advanceRup certDb 59118 [(7419,468), (41778,405), (1233,402), (7345,378), (7267,258), (424,339), (7510,466), (52251,27), (56097,90), (46308,490), (7270,98), (59083,115), (43593,10), (57074,43), (100,499), (56009,35), (55969,107), (56040,75), (56094,67), (34497,512)] (by decide +kernel)
private theorem r59119 : OptReplay.Span certDb 59119 59120 :=
  OptReplay.advanceRup certDb 59119 [(424,339), (55988,283), (690,275), (3489,371), (3521,363), (7510,466), (25399,266), (52743,315), (32916,331), (56097,90), (7315,58), (7324,74), (59083,115), (27345,512)] (by decide +kernel)
private theorem r59120 : OptReplay.Span certDb 59120 59121 :=
  OptReplay.advanceRup certDb 59120 [(7033,59), (7315,314), (3574,339), (7510,466), (59030,443), (56830,411), (45655,512)] (by decide +kernel)
private theorem r59121 : OptReplay.Span certDb 59121 59122 :=
  OptReplay.advanceRup certDb 59121 [(55859,83), (37808,67), (1233,402), (59088,90), (50454,35), (22115,11), (48414,99), (7297,50), (59120,75), (37631,58), (25450,499), (35335,501), (1263,512)] (by decide +kernel)
private theorem r59122 : OptReplay.Span certDb 59122 59123 :=
  OptReplay.advanceRup certDb 59122 [(7319,322), (59083,91), (56097,467), (7510,338), (3537,355), (3574,315), (645,331), (24629,275), (7315,58), (13961,50), (13985,106), (35078,512)] (by decide +kernel)
private theorem r59123 : OptReplay.Span certDb 59123 59124 :=
  OptReplay.advanceRup certDb 59123 [(7345,378), (7419,468), (41778,405), (1233,402), (59118,2), (37808,67), (7319,322), (59119,259), (59122,115), (59088,90), (59121,42), (48414,99), (7039,75), (34519,59), (58916,512)] (by decide +kernel)
private theorem r59124 : OptReplay.Span certDb 59124 59125 :=
  OptReplay.advanceRup certDb 59124 [(59117,19), (56114,127), (7345,378), (57750,55), (47012,213), (50839,103), (42192,23), (59114,71), (59118,2), (37808,67), (7319,322), (59123,26), (52251,338), (3537,355), (645,331), (7324,74), (13985,106), (6825,512)] (by decide +kernel)
private theorem r59125 : OptReplay.Span certDb 59125 59126 :=
  OptReplay.advanceRup certDb 59125 [(52251,338), (58941,35), (50261,291), (7296,512)] (by decide +kernel)
private theorem r59126 : OptReplay.Span certDb 59126 59127 :=
  OptReplay.advanceRup certDb 59126 [(48852,110), (56465,512)] (by decide +kernel)
private theorem r59127 : OptReplay.Span certDb 59127 59128 :=
  OptReplay.advanceRup certDb 59127 [(51547,102), (56631,512)] (by decide +kernel)
private theorem r59128 : OptReplay.Span certDb 59128 59129 :=
  OptReplay.advanceRup certDb 59128 [(33494,70), (424,259), (3537,355), (645,331), (50261,291), (7267,2), (59101,106), (7296,34), (56564,512)] (by decide +kernel)
private theorem r59129 : OptReplay.Span certDb 59129 59130 :=
  OptReplay.advanceRup certDb 59129 [(7419,468), (41778,405), (1233,402), (7510,466), (52251,27), (7328,82), (56097,90), (46308,490), (19967,459), (37905,75), (38485,115), (43107,51), (38742,445), (52842,107), (100,499), (1248,460), (7287,58), (7279,10), (1263,500), (57988,42), (25432,512)] (by decide +kernel)
private theorem r59130 : OptReplay.Span certDb 59130 59131 :=
  OptReplay.advanceRup certDb 59130 [(47012,213), (7419,468), (41778,405), (1233,402), (46595,395), (57750,55), (59129,338), (424,259), (59128,323), (7267,2), (21378,384), (24023,307), (55859,83), (21379,432), (7312,50), (16560,274), (58779,267), (3579,315), (3583,283), (46309,355), (7460,392), (7315,58), (24043,506), (34930,441), (1208,27), (56086,443), (7500,512)] (by decide +kernel)
private theorem r59131 : OptReplay.Span certDb 59131 59132 :=
  OptReplay.advanceRup certDb 59131 [(23606,175), (7368,142), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (59079,30), (48814,7), (59078,15), (47012,213), (49959,151), (44252,63), (59098,118), (56114,127), (49933,79), (1249,204), (49055,245), (59113,123), (7345,378), (59117,19), (59124,39), (33494,70), (59126,87), (59127,23), (59130,66), (37808,3), (7267,258), (424,339), (52251,27), (7328,82), (56095,512)] (by decide +kernel)
private theorem r59132 : OptReplay.Span certDb 59132 59133 :=
  OptReplay.advanceRup certDb 59132 [(56832,75), (51163,51), (7324,330), (7312,306), (37338,512)] (by decide +kernel)
private theorem r59133 : OptReplay.Span certDb 59133 59134 :=
  OptReplay.advanceRup certDb 59133 [(24480,355), (57750,55), (7312,306), (37338,331), (40781,315), (31791,275), (7324,74), (59101,106), (7315,58), (13961,26), (1192,11), (34689,115), (53255,512)] (by decide +kernel)
private theorem r59134 : OptReplay.Span certDb 59134 59135 :=
  OptReplay.advanceRup certDb 59134 [(57750,55), (7328,82), (55859,3), (7267,258), (59132,67), (59133,50), (1181,43), (43107,91), (1177,75), (7324,330), (37338,307), (21379,432), (48707,428), (56343,509), (56861,59), (56749,11), (48711,99), (7307,106), (7280,26), (47025,426), (57699,419), (58887,512)] (by decide +kernel)
private theorem r59135 : OptReplay.Span certDb 59135 59136 :=
  OptReplay.advanceRup certDb 59135 [(1249,204), (57750,55), (56114,127), (47012,213), (33494,70), (59126,87), (37374,252), (59127,23), (44738,173), (59134,338), (424,259), (7267,2), (21378,384), (37808,67), (55859,83), (59128,323), (16560,274), (24023,307), (3579,315), (3583,283), (46309,355), (21379,432), (7312,50), (7315,58), (57870,442), (31089,506), (1208,27), (56086,512)] (by decide +kernel)
private theorem r59136 : OptReplay.Span certDb 59136 59137 :=
  OptReplay.advanceRup certDb 59136 [(47322,497), (2963,441), (31809,417), (7438,500), (7404,444), (7380,420), (45496,512)] (by decide +kernel)
private theorem r59137 : OptReplay.Span certDb 59137 59138 :=
  OptReplay.advanceRup certDb 59137 [(7404,444), (49088,393), (19137,497), (7359,396), (7438,500), (1953,512)] (by decide +kernel)
private theorem r59138 : OptReplay.Span certDb 59138 59139 :=
  OptReplay.advanceRup certDb 59138 [(278,449), (281,425), (7408,452), (51529,405), (59136,433), (59137,440), (2434,489), (39032,417), (56215,409), (7380,420), (14030,444), (34711,512)] (by decide +kernel)
private theorem r59139 : OptReplay.Span certDb 59139 59140 :=
  OptReplay.advanceRup certDb 59139 [(24480,355), (424,339), (7319,322), (690,275), (3489,371), (3521,363), (3561,347), (40836,315), (32916,331), (7315,58), (7324,74), (13985,106), (23651,114), (6818,51), (13961,26), (47560,2), (6825,512)] (by decide +kernel)
private theorem r59140 : OptReplay.Span certDb 59140 59141 :=
  OptReplay.advanceRup certDb 59140 [(40836,315), (32916,331), (7315,58), (7324,74), (56747,115), (53255,512)] (by decide +kernel)
private theorem r59141 : OptReplay.Span certDb 59141 59142 :=
  OptReplay.advanceRup certDb 59141 [(23606,175), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (49959,151), (56114,127), (49933,79), (57750,55), (7345,378), (1249,204), (59117,19), (49055,245), (49056,141), (59135,38), (50839,103), (42192,23), (47637,95), (59114,71), (51546,86), (7321,110), (1255,220), (6481,47), (928,197), (58023,189), (35152,181), (1243,172), (42167,165), (59138,385), (21378,258), (424,339), (59139,66), (37808,3), (56094,11), (59132,83), (32054,371), (54020,347), (23631,363), (59140,274), (31791,307), (3604,315), (7312,50), (7315,58), (52758,35), (1206,43), (7268,512)] (by decide +kernel)
private theorem r59142 : OptReplay.Span certDb 59142 59143 :=
  OptReplay.advanceRup certDb 59142 [(32054,371), (54020,347), (13990,512)] (by decide +kernel)
private theorem r59143 : OptReplay.Span certDb 59143 59144 :=
  OptReplay.advanceRup certDb 59143 [(37808,3), (59142,82), (51163,51), (31686,59), (7312,306), (7315,314), (40781,512)] (by decide +kernel)
private theorem r59144 : OptReplay.Span certDb 59144 59145 :=
  OptReplay.advanceRup certDb 59144 [(59095,339), (59143,67), (7319,322), (690,275), (3489,371), (3561,347), (40836,315), (7342,114), (13990,82), (7315,58), (26022,75), (1100,51), (42666,43), (55859,3), (47560,107), (13961,26), (37271,512)] (by decide +kernel)
private theorem r59145 : OptReplay.Span certDb 59145 59146 :=
  OptReplay.advanceRup certDb 59145 [(7404,440), (2963,433), (2434,489), (39032,417), (56215,409), (7380,420), (14030,404), (7376,412), (46489,512)] (by decide +kernel)
private theorem r59146 : OptReplay.Span certDb 59146 59147 :=
  OptReplay.advanceRup certDb 59146 [(23606,175), (7368,142), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (59079,30), (48814,7), (59078,15), (47012,213), (49959,151), (44252,63), (59141,119), (1264,244), (50328,23), (838,181), (47562,127), (48404,86), (7281,110), (7345,378), (39539,38), (52168,47), (1243,172), (5696,205), (51585,228), (43566,220), (17233,78), (51642,55), (831,165), (5668,189), (5677,197), (36429,95), (1167,71), (59095,339), (59144,259), (7267,2), (21378,384), (37808,67), (55859,83), (278,449), (7319,322), (7408,452), (59145,444), (56080,59), (7315,314), (610,347), (56413,299), (3586,331), (13990,370), (7491,306), (3490,512)] (by decide +kernel)
private theorem r59147 : OptReplay.Span certDb 59147 59148 :=
  OptReplay.advanceRup certDb 59147 [(838,181), (278,449), (56799,220), (831,165), (5677,197), (5680,189), (7408,452), (59145,444), (56080,512)] (by decide +kernel)
private theorem r59148 : OptReplay.Span certDb 59148 59149 :=
  OptReplay.advanceRup certDb 59148 [(48832,133), (49932,164), (7355,252), (48355,220), (56105,512)] (by decide +kernel)
private theorem r59149 : OptReplay.Span certDb 59149 59150 :=
  OptReplay.advanceRup certDb 59149 [(7368,142), (56683,239), (49959,151), (828,237), (1261,110), (56024,23), (48404,86), (59147,229), (59148,188), (5680,221), (58002,78), (57703,512)] (by decide +kernel)
private theorem r59150 : OptReplay.Span certDb 59150 59151 :=
  OptReplay.advanceRup certDb 59150 [(1243,46), (7390,428), (52775,469), (1251,466), (56097,403), (7470,274), (651,339), (35802,363), (7328,86), (7339,110), (6481,512)] (by decide +kernel)
private theorem r59151 : OptReplay.Span certDb 59151 59152 :=
  OptReplay.advanceRup certDb 59151 [(23606,175), (7368,142), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (59079,30), (48814,7), (49959,151), (44252,63), (7267,2), (21378,384), (48709,19), (55859,83), (52235,114), (23488,11), (56596,58), (35800,107), (56124,51), (1068,99), (1076,43), (55925,35), (27696,401), (66,505), (281,425), (44651,91), (41924,507), (7524,378), (59149,245), (1264,118), (49933,79), (57750,55), (1249,204), (7312,306), (49056,141), (59150,172), (36880,197), (979,181), (42167,165), (6173,189), (59138,512)] (by decide +kernel)
private theorem r59152 : OptReplay.Span certDb 59152 59153 :=
  OptReplay.advanceRup certDb 59152 [(56683,239), (48852,110), (56699,38), (35398,95), (6481,47), (1255,220), (1243,172), (928,197), (58023,189), (35152,181), (42167,165), (59138,512)] (by decide +kernel)
private theorem r59153 : OptReplay.Span certDb 59153 59154 :=
  OptReplay.advanceRup certDb 59153 [(57750,55), (53867,75), (49862,35), (42993,51), (31433,67), (7324,330), (7312,306), (671,299), (57181,323), (37923,291), (7319,70), (7296,38), (59114,512)] (by decide +kernel)
private theorem r59154 : OptReplay.Span certDb 59154 59155 :=
  OptReplay.advanceRup certDb 59154 [(646,339), (671,299), (57181,323), (44120,275), (7328,86), (53891,70), (48852,110), (56699,38), (6539,512)] (by decide +kernel)
private theorem r59155 : OptReplay.Span certDb 59155 59156 :=
  OptReplay.advanceRup certDb 59155 [(56746,34), (58576,512)] (by decide +kernel)
private theorem r59156 : OptReplay.Span certDb 59156 59157 :=
  OptReplay.advanceRup certDb 59156 [(56114,127), (50839,103), (42192,23), (59114,71), (7319,322), (59139,379), (569,355), (44662,283), (13985,106), (1066,43), (35862,99), (35800,3), (57282,27), (16544,512)] (by decide +kernel)
private theorem r59157 : OptReplay.Span certDb 59157 59158 :=
  OptReplay.advanceRup certDb 59157 [(33494,70), (59126,87), (59103,339), (7328,512)] (by decide +kernel)
private theorem r59158 : OptReplay.Span certDb 59158 59159 :=
  OptReplay.advanceRup certDb 59158 [(56114,127), (59154,331), (7324,74), (59157,38), (42192,23), (59114,71), (59156,66), (37808,3), (6444,59), (7315,314), (32293,347), (42127,363), (42220,512)] (by decide +kernel)
private theorem r59159 : OptReplay.Span certDb 59159 59160 :=
  OptReplay.advanceRup certDb 59159 [(7491,298), (7324,74), (21313,315), (6444,59), (7315,512)] (by decide +kernel)
private theorem r59160 : OptReplay.Span certDb 59160 59161 :=
  OptReplay.advanceRup certDb 59160 [(54832,35), (56124,3), (23550,115), (6444,59), (37952,371), (7315,314), (36522,512)] (by decide +kernel)
private theorem r59161 : OptReplay.Span certDb 59161 59162 :=
  OptReplay.advanceRup certDb 59161 [(49959,151), (49933,79), (57750,55), (59153,83), (59158,307), (7312,50), (35076,107), (39795,27), (56124,3), (59107,339), (7328,86), (48852,110), (56031,103), (1087,23), (56699,38), (6539,71), (6481,47), (59109,66), (52202,43), (59159,330), (32290,267), (59160,75), (16605,298), (52189,346), (4864,512)] (by decide +kernel)
private theorem r59162 : OptReplay.Span certDb 59162 59163 :=
  OptReplay.advanceRup certDb 59162 [(37808,3), (43463,19), (52202,43), (53897,27), (56078,107), (31433,83), (56873,35), (47679,10), (32290,267), (45596,50), (41855,99), (59160,75), (33095,379), (20121,283), (13956,346), (16544,354), (54019,371), (4866,275), (53981,512)] (by decide +kernel)
private theorem r59163 : OptReplay.Span certDb 59163 59164 :=
  OptReplay.advanceRup certDb 59163 [(59162,67), (7319,322), (56371,314), (569,355), (5148,283), (40829,299), (3586,379), (57181,307), (7312,50), (43000,91), (42993,83), (39795,27), (56124,3), (49159,99), (16544,512)] (by decide +kernel)
private theorem r59164 : OptReplay.Span certDb 59164 59165 :=
  OptReplay.advanceRup certDb 59164 [(35076,107), (48330,115), (1209,59), (7342,370), (58908,378), (32054,512)] (by decide +kernel)
private theorem r59165 : OptReplay.Span certDb 59165 59166 :=
  OptReplay.advanceRup certDb 59165 [(649,339), (690,275), (20457,283), (13961,314), (40781,379), (57588,346), (32293,512)] (by decide +kernel)
private theorem r59166 : OptReplay.Span certDb 59166 59167 :=
  OptReplay.advanceRup certDb 59166 [(7269,18), (59164,51), (7312,306), (38774,371), (59165,26), (7342,114), (52242,512)] (by decide +kernel)
private theorem r59167 : OptReplay.Span certDb 59167 59168 :=
  OptReplay.advanceRup certDb 59167 [(649,339), (690,275), (56124,51), (1077,27), (7312,306), (20457,283), (40662,267), (13961,314), (49317,379), (57588,346), (610,512)] (by decide +kernel)
private theorem r59168 : OptReplay.Span certDb 59168 59169 :=
  OptReplay.advanceRup certDb 59168 [(7319,322), (569,355), (59167,3), (59166,82), (1063,115), (49862,35), (7342,370), (13967,306), (48789,512)] (by decide +kernel)
private theorem r59169 : OptReplay.Span certDb 59169 59170 :=
  OptReplay.advanceRup certDb 59169 [(569,355), (38774,371), (44662,283), (7342,114), (16544,378), (41375,59), (40781,315), (7315,512)] (by decide +kernel)
private theorem r59170 : OptReplay.Span certDb 59170 59171 :=
  OptReplay.advanceRup certDb 59170 [(569,355), (59169,307), (37735,379), (13967,114), (58908,58), (41375,512)] (by decide +kernel)
private theorem r59171 : OptReplay.Span certDb 59171 59172 :=
  OptReplay.advanceRup certDb 59171 [(7368,142), (7381,166), (460,375), (41268,230), (57239,190), (56683,239), (817,247), (23606,175), (50327,148), (59079,30), (48814,7), (59078,15), (47012,213), (49959,151), (44252,63), (39261,311), (743,287), (755,263), (38967,367), (38059,302), (4970,343), (5256,319), (59131,464), (59146,122), (59151,258), (59161,119), (1264,244), (50328,23), (47562,127), (48404,86), (7281,110), (56031,103), (52168,47), (1243,172), (17233,78), (1145,95), (33606,55), (1167,71), (59163,331), (59168,66), (37808,3), (43463,19), (52202,43), (53897,27), (56078,107), (31433,83), (56873,35), (47679,10), (41855,99), (59170,323), (53891,274), (47018,283), (24540,267), (7464,346), (54019,371), (32293,315), (7342,114), (7315,58), (41375,512)] (by decide +kernel)
private theorem r59172 : OptReplay.Span certDb 59172 59173 :=
  OptReplay.advanceRup certDb 59172 [(7368,142), (817,247), (23606,175), (57239,190), (56683,239), (50327,148), (59078,15), (47012,213), (49959,151), (44252,63), (1264,244), (50328,23), (48404,86), (7281,110), (52168,47), (7305,298), (1243,172), (17233,78), (1145,95), (1167,71), (7333,346), (4871,323), (37929,315), (13969,512)] (by decide +kernel)
private theorem r59173 : OptReplay.Span certDb 59173 59174 :=
  OptReplay.advanceRup certDb 59173 [(56683,239), (48852,110), (28360,314), (35398,95), (6481,47), (7333,346), (7305,298), (37929,512)] (by decide +kernel)
private theorem r59174 : OptReplay.Span certDb 59174 59175 :=
  OptReplay.advanceRup certDb 59174 [(7267,258), (572,355), (56114,127), (37795,103), (6477,95), (7333,346), (53975,275), (4853,339), (20188,283), (57020,379), (16544,512)] (by decide +kernel)
private theorem r59175 : OptReplay.Span certDb 59175 59176 :=
  OptReplay.advanceRup certDb 59175 [(56683,239), (57750,55), (56114,127), (7267,258), (59173,87), (7272,70), (59114,39), (7296,290), (572,355), (59174,111), (1261,236), (7339,362), (57963,103), (4399,331), (7324,74), (56791,275), (23550,115), (48378,379), (13967,306), (13992,338), (56875,512)] (by decide +kernel)
private theorem r59176 : OptReplay.Span certDb 59176 59177 :=
  OptReplay.advanceRup certDb 59176 [(649,339), (7368,142), (1261,236), (48852,87), (7339,362), (53949,371), (51503,189), (57744,164), (34078,94), (56853,346), (4377,267), (20473,291), (25250,299), (48253,512)] (by decide +kernel)
private theorem r59177 : OptReplay.Span certDb 59177 59178 :=
  OptReplay.advanceRup certDb 59177 [(7368,142), (56683,239), (56114,127), (1249,204), (49055,245), (57750,55), (48814,7), (7267,258), (59078,15), (59175,322), (569,355), (59176,110), (37795,103), (6477,95), (7333,346), (3561,379), (44646,362), (43485,283), (16544,512)] (by decide +kernel)
private theorem r59178 : OptReplay.Span certDb 59178 59179 :=
  OptReplay.advanceRup certDb 59178 [(23606,175), (7368,142), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (59079,30), (48814,7), (49959,151), (44252,63), (37808,3), (43463,19), (52202,43), (53897,27), (56078,107), (31433,83), (7267,258), (44651,91), (56873,35), (47679,10), (45596,50), (41855,99), (59172,118), (56114,127), (49933,79), (1249,204), (49055,245), (49056,141), (59177,22), (1087,87), (57135,39), (59127,71), (33494,512)] (by decide +kernel)
private theorem r59179 : OptReplay.Span certDb 59179 59180 :=
  OptReplay.advanceRup certDb 59179 [(57750,55), (49101,42), (55958,11), (56748,75), (58923,51), (7324,330), (7312,306), (671,299), (37923,291), (57181,323), (7296,38), (7319,70), (59114,512)] (by decide +kernel)
private theorem r59180 : OptReplay.Span certDb 59180 59181 :=
  OptReplay.advanceRup certDb 59180 [(7312,306), (51184,299), (5161,331), (56172,339), (16608,512)] (by decide +kernel)
private theorem r59181 : OptReplay.Span certDb 59181 59182 :=
  OptReplay.advanceRup certDb 59181 [(7312,306), (59126,87), (59180,267), (37743,290), (52772,299), (37923,331), (56875,339), (16608,512)] (by decide +kernel)
private theorem r59182 : OptReplay.Span certDb 59182 59183 :=
  OptReplay.advanceRup certDb 59182 [(57750,55), (56114,127), (7312,306), (59181,38), (42192,23), (59114,71), (23791,86), (58131,110), (7319,322), (6481,47), (37926,299), (7305,512)] (by decide +kernel)
private theorem r59183 : OptReplay.Span certDb 59183 59184 :=
  OptReplay.advanceRup certDb 59183 [(56114,127), (50839,103), (42192,23), (47637,95), (59114,71), (58851,363), (7333,346), (7319,322), (44646,512)] (by decide +kernel)
private theorem r59184 : OptReplay.Span certDb 59184 59185 :=
  OptReplay.advanceRup certDb 59184 [(48332,339), (37338,379), (13992,512)] (by decide +kernel)
private theorem r59185 : OptReplay.Span certDb 59185 59186 :=
  OptReplay.advanceRup certDb 59185 [(33494,70), (56114,127), (59184,331), (59101,354), (29321,291), (56171,267), (13938,512)] (by decide +kernel)
private theorem r59186 : OptReplay.Span certDb 59186 59187 :=
  OptReplay.advanceRup certDb 59186 [(47164,74), (7269,18), (31447,115), (47162,43), (56683,239), (56114,127), (49055,245), (47012,213), (811,169), (59182,50), (43000,91), (35076,107), (39795,27), (1209,59), (38064,99), (50594,421), (45754,461), (59183,39), (59126,87), (37374,252), (51465,133), (56836,164), (44738,173), (59185,307), (21379,432), (47322,497), (279,425), (275,457), (7438,500), (7390,428), (57876,493), (50573,475), (37540,445), (1254,476), (27621,397), (7359,392), (53169,384), (35658,489), (49430,512)] (by decide +kernel)
private theorem r59187 : OptReplay.Span certDb 59187 59188 :=
  OptReplay.advanceRup certDb 59187 [(56683,239), (59153,83), (57750,55), (7487,318), (7269,18), (59179,34), (47162,43), (31447,115), (47164,74), (59186,10), (35071,107), (54436,91), (43352,51), (1192,27), (59183,39), (7312,306), (59126,87), (59185,512)] (by decide +kernel)
private theorem r59188 : OptReplay.Span certDb 59188 59189 :=
  OptReplay.advanceRup certDb 59188 [(56683,239), (57750,55), (59187,2), (48709,19), (35800,107), (56124,51), (55925,35), (44651,91), (59183,39), (7312,306), (33494,70), (7296,290), (572,355), (37923,331), (59101,512)] (by decide +kernel)
private theorem r59189 : OptReplay.Span certDb 59189 59190 :=
  OptReplay.advanceRup certDb 59189 [(23606,175), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (47470,137), (803,225), (41271,176), (46813,201), (7410,232), (47012,213), (49959,151), (44779,145), (44778,185), (811,169), (56114,127), (49933,79), (57750,55), (1249,204), (49055,245), (49056,141), (59188,259), (7267,2), (21378,384), (48709,19), (55859,83), (23488,11), (35800,107), (56124,51), (1068,99), (1076,43), (55925,35), (27696,401), (66,505), (281,425), (59152,87), (44651,91), (7312,306), (43686,252), (41924,507), (44738,173), (7524,378), (7390,428), (52775,469), (1251,466), (56097,403), (7470,274), (56756,299), (35802,363), (32188,347), (7339,110), (7333,94), (6477,512)] (by decide +kernel)
private theorem r59190 : OptReplay.Span certDb 59190 59191 :=
  OptReplay.advanceRup certDb 59190 [(7267,2), (21378,384), (52235,114), (56596,58), (59149,512)] (by decide +kernel)
private theorem r59191 : OptReplay.Span certDb 59191 59192 :=
  OptReplay.advanceRup certDb 59191 [(7333,346), (4871,299), (50173,371), (7305,42), (7342,114), (47162,35), (56748,75), (1074,59), (56576,27), (40695,512)] (by decide +kernel)
private theorem r59192 : OptReplay.Span certDb 59192 59193 :=
  OptReplay.advanceRup certDb 59192 [(44639,303), (23606,175), (7368,142), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (59079,30), (48814,7), (59078,15), (47012,213), (49959,151), (44252,63), (41271,176), (44779,145), (44778,185), (59178,67), (59189,119), (1264,244), (50328,23), (48404,86), (7281,110), (52168,47), (1243,172), (17233,78), (1145,95), (33606,55), (1167,71), (7319,322), (59190,258), (59191,90), (27817,115), (43000,51), (7342,370), (7312,306), (38774,512)] (by decide +kernel)
private theorem r59193 : OptReplay.Span certDb 59193 59194 :=
  OptReplay.advanceRup certDb 59193 [(7319,322), (37735,306), (49317,266), (3489,371), (7342,114), (38485,83), (32485,75), (20120,27), (52191,3), (56597,107), (7269,18), (55891,99), (57098,512)] (by decide +kernel)
private theorem r59194 : OptReplay.Span certDb 59194 59195 :=
  OptReplay.advanceRup certDb 59194 [(59026,11), (35316,35), (7470,402), (46595,395), (48480,467), (7460,392), (24170,448), (45594,458), (48317,489), (2961,417), (44049,418), (49881,512)] (by decide +kernel)
private theorem r59195 : OptReplay.Span certDb 59195 59196 :=
  OptReplay.advanceRup certDb 59195 [(56518,500), (3013,445), (31304,512)] (by decide +kernel)
private theorem r59196 : OptReplay.Span certDb 59196 59197 :=
  OptReplay.advanceRup certDb 59196 [(35316,35), (36694,451), (59026,11), (54044,507), (48752,389), (59194,400), (277,449), (7408,452), (48478,493), (50078,485), (1260,490), (1257,482), (53421,460), (148,459), (53453,397), (20281,469), (31435,421), (59195,413), (218,477), (48943,512)] (by decide +kernel)
private theorem r59197 : OptReplay.Span certDb 59197 59198 :=
  OptReplay.advanceRup certDb 59197 [(280,433), (277,449), (7408,452), (48478,493), (50078,485), (1260,490), (1257,482), (53421,460), (148,459), (53453,397), (20281,469), (7359,392), (55680,456), (59195,413), (49450,505), (14006,512)] (by decide +kernel)
private theorem r59198 : OptReplay.Span certDb 59198 59199 :=
  OptReplay.advanceRup certDb 59198 [(35316,35), (36694,451), (59026,11), (7470,402), (59194,506), (48480,467), (16942,509), (22389,458), (38362,427), (34245,491), (1251,468), (34787,444), (57818,493), (1260,512)] (by decide +kernel)
private theorem r59199 : OptReplay.Span certDb 59199 59200 :=
  OptReplay.advanceRup certDb 59199 [(7345,378), (427,299), (7305,42), (35316,35), (59026,11), (59193,66), (37808,3), (45702,51), (1158,75), (1161,59), (1157,83), (44496,107), (7312,306), (35372,371), (40781,315), (31791,275), (7342,114), (13961,26), (16612,362), (37129,99), (23782,19), (3521,323), (3530,267), (59196,429), (59198,400), (27696,385), (59197,512)] (by decide +kernel)
private theorem r59200 : OptReplay.Span certDb 59200 59201 :=
  OptReplay.advanceRup certDb 59200 [(41778,405), (258,461), (47528,509), (1233,402), (1248,458), (57013,512)] (by decide +kernel)
private theorem r59201 : OptReplay.Span certDb 59201 59202 :=
  OptReplay.advanceRup certDb 59201 [(277,449), (7408,452), (48478,493), (1260,490), (59200,469), (1251,466), (56097,403), (1233,404), (41775,413), (36061,445), (7376,408), (7404,440), (41934,512)] (by decide +kernel)
private theorem r59202 : OptReplay.Span certDb 59202 59203 :=
  OptReplay.advanceRup certDb 59202 [(7345,378), (755,263), (44639,303), (39261,311), (460,375), (743,287), (427,299), (7305,42), (59199,91), (7333,346), (3561,323), (32179,306), (3569,275), (3570,267), (413,371), (7319,66), (40781,315), (7342,114), (37808,3), (56094,11), (50072,34), (56565,59), (1102,51), (1096,99), (6648,83), (49005,19), (6600,107), (48810,75), (59201,401), (7470,402), (46595,395), (48480,467), (7460,392), (1251,468), (21387,448), (19915,457), (2961,417), (7415,460), (7380,420), (20280,512)] (by decide +kernel)
private theorem r59203 : OptReplay.Span certDb 59203 59204 :=
  OptReplay.advanceRup certDb 59203 [(23606,175), (7368,142), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (59079,30), (59078,15), (47012,213), (49959,151), (44252,63), (1264,244), (50328,23), (828,237), (838,181), (840,141), (47562,127), (48404,86), (7281,110), (56031,103), (52168,47), (1243,172), (51528,133), (5696,205), (57853,253), (17233,78), (7355,228), (7366,220), (1145,95), (33606,55), (1167,71), (831,165), (5668,189), (5677,197), (59202,259), (21378,384), (278,449), (59145,444), (7408,452), (34711,421), (7380,416), (27448,408), (50359,457), (362,393), (7415,460), (7359,396), (17708,500), (1953,512)] (by decide +kernel)
private theorem r59204 : OptReplay.Span certDb 59204 59205 :=
  OptReplay.advanceRup certDb 59204 [(21492,508), (290,413), (56552,436), (56514,445), (7376,408), (49998,441), (7404,512)] (by decide +kernel)
private theorem r59205 : OptReplay.Span certDb 59205 59206 :=
  OptReplay.advanceRup certDb 59205 [(427,299), (258,469), (139,493), (56553,421), (7380,416), (59204,397), (7359,392), (7542,500), (46537,433), (21379,306), (37338,331), (40781,315), (31791,275), (7324,74), (54873,114), (56441,35), (57175,419), (1239,512)] (by decide +kernel)
private theorem r59206 : OptReplay.Span certDb 59206 59207 :=
  OptReplay.advanceRup certDb 59206 [(427,299), (7380,416), (46537,433), (124,497), (21379,306), (7438,500), (37338,331), (40781,315), (31791,275), (7324,74), (54873,114), (56441,35), (57175,419), (1239,512)] (by decide +kernel)
private theorem r59207 : OptReplay.Span certDb 59207 59208 :=
  OptReplay.advanceRup certDb 59207 [(59206,420), (182,485), (34711,445), (14071,488), (7404,440), (35658,433), (2459,409), (14030,512)] (by decide +kernel)
private theorem r59208 : OptReplay.Span certDb 59208 59209 :=
  OptReplay.advanceRup certDb 59208 [(55950,493), (34711,445), (350,429), (49995,509), (7563,512)] (by decide +kernel)
private theorem r59209 : OptReplay.Span certDb 59209 59210 :=
  OptReplay.advanceRup certDb 59209 [(55950,493), (427,299), (7404,440), (19348,497), (36331,433), (7438,500), (21379,306), (56869,469), (37338,331), (40781,315), (31791,275), (49780,115), (7324,74), (54873,512)] (by decide +kernel)
private theorem r59210 : OptReplay.Span certDb 59210 59211 :=
  OptReplay.advanceRup certDb 59210 [(7408,452), (56683,239), (1261,110), (6477,95), (1255,220), (34390,189), (51529,405), (56024,23), (7308,86), (1243,172), (59152,385), (36489,253), (42167,165), (21378,258), (427,299), (7305,42), (59205,461), (59207,393), (7359,396), (55950,493), (59208,421), (7380,416), (59209,444), (1953,501), (7438,496), (56515,413), (121,401), (47322,433), (56,505), (48827,441), (16682,436), (14006,484), (18947,508), (56651,512)] (by decide +kernel)
private theorem r59211 : OptReplay.Span certDb 59211 59212 :=
  OptReplay.advanceRup certDb 59211 [(7438,496), (42901,429), (47031,425), (7390,512)] (by decide +kernel)
private theorem r59212 : OptReplay.Span certDb 59212 59213 :=
  OptReplay.advanceRup certDb 59212 [(7359,396), (39768,477), (59211,500), (1953,445), (25932,485), (43731,401), (7404,440), (7430,480), (23529,489), (37473,385), (7538,496), (19348,512)] (by decide +kernel)
private theorem r59213 : OptReplay.Span certDb 59213 59214 :=
  OptReplay.advanceRup certDb 59213 [(2459,489), (23626,425), (14071,460), (7390,428), (56012,512)] (by decide +kernel)
private theorem r59214 : OptReplay.Span certDb 59214 59215 :=
  OptReplay.advanceRup certDb 59214 [(39768,477), (59211,500), (25932,485), (59213,409), (7376,412), (14030,432), (290,461), (35658,489), (14071,512)] (by decide +kernel)
private theorem r59215 : OptReplay.Span certDb 59215 59216 :=
  OptReplay.advanceRup certDb 59215 [(279,425), (2963,385), (35658,489), (14002,420), (45865,461), (182,485), (14071,512)] (by decide +kernel)
private theorem r59216 : OptReplay.Span certDb 59216 59217 :=
  OptReplay.advanceRup certDb 59216 [(51529,405), (7404,440), (59214,397), (59215,433), (14030,408), (371,385), (2459,489), (23626,425), (45865,461), (14002,420), (14071,484), (182,512)] (by decide +kernel)
private theorem r59217 : OptReplay.Span certDb 59217 59218 :=
  OptReplay.advanceRup certDb 59217 [(36692,469), (183,389), (27374,428), (1904,512)] (by decide +kernel)
private theorem r59218 : OptReplay.Span certDb 59218 59219 :=
  OptReplay.advanceRup certDb 59218 [(14071,488), (36511,385), (168,425), (14002,512)] (by decide +kernel)
private theorem r59219 : OptReplay.Span certDb 59219 59220 :=
  OptReplay.advanceRup certDb 59219 [(7408,452), (56114,127), (47012,213), (56683,239), (1261,110), (6477,95), (1255,220), (34390,189), (6064,181), (48832,133), (51529,405), (59210,46), (56577,87), (43686,252), (56836,164), (44738,173), (5432,229), (59212,392), (59216,444), (221,477), (34711,421), (59211,500), (1953,397), (59217,485), (7430,480), (59218,460), (3013,413), (46127,388), (7376,408), (40786,429), (369,401), (56322,497), (7390,424), (32147,512)] (by decide +kernel)
private theorem r59220 : OptReplay.Span certDb 59220 59221 :=
  OptReplay.advanceRup certDb 59220 [(48709,3), (58114,35), (7267,258), (7296,290), (24480,355), (35878,307), (7312,50), (13967,114), (48330,512)] (by decide +kernel)
private theorem r59221 : OptReplay.Span certDb 59221 59222 :=
  OptReplay.advanceRup certDb 59221 [(21379,432), (38053,363), (47322,497), (7339,106), (7438,500), (22665,512)] (by decide +kernel)
private theorem r59222 : OptReplay.Span certDb 59222 59223 :=
  OptReplay.advanceRup certDb 59222 [(427,299), (424,339), (59221,306), (37338,331), (35878,291), (7324,74), (7296,34), (26022,83), (56441,43), (23652,51), (16608,512)] (by decide +kernel)
private theorem r59223 : OptReplay.Span certDb 59223 59224 :=
  OptReplay.advanceRup certDb 59223 [(427,299), (37338,331), (35878,291), (40781,315), (7324,74), (7296,34), (50043,43), (50454,3), (31823,362), (13938,266), (3530,512)] (by decide +kernel)
private theorem r59224 : OptReplay.Span certDb 59224 59225 :=
  OptReplay.advanceRup certDb 59224 [(7345,378), (24480,355), (427,299), (59222,115), (59223,307), (7312,50), (13967,34), (53606,267), (38053,363), (56096,3), (1214,43), (48253,290), (52857,512)] (by decide +kernel)
private theorem r59225 : OptReplay.Span certDb 59225 59226 :=
  OptReplay.advanceRup certDb 59225 [(7368,142), (57239,190), (56683,239), (23606,175), (817,247), (50327,148), (59079,30), (59080,157), (49959,151), (44252,63), (49933,79), (1249,204), (49056,141), (56114,127), (49055,245), (7345,378), (57750,55), (48814,7), (59078,15), (7410,232), (7408,452), (59219,236), (57963,103), (44253,221), (866,229), (34610,189), (57744,164), (34078,94), (5880,181), (869,173), (47000,87), (37254,111), (51529,405), (47637,39), (59212,392), (59220,19), (1233,402), (59224,259), (21378,384), (281,425), (56485,489), (362,417), (371,409), (7390,428), (49430,433), (34629,480), (7376,412), (49030,444), (25396,493), (321,437), (2091,497), (34779,500), (3013,461), (2904,469), (224,477), (56080,59), (53765,397), (57335,467), (51531,512)] (by decide +kernel)
private theorem r59226 : OptReplay.Span certDb 59226 59227 :=
  OptReplay.advanceRup certDb 59226 [(1249,204), (56114,127), (7345,378), (57750,55), (48814,7), (7368,142), (59078,15), (1261,236), (48852,87), (57963,103), (34610,189), (57744,164), (34078,94), (47637,39), (59220,19), (59224,512)] (by decide +kernel)
private theorem r59227 : OptReplay.Span certDb 59227 59228 :=
  OptReplay.advanceRup certDb 59227 [(24480,355), (7487,318), (37338,331), (35878,291), (7324,74), (7296,34), (58576,67), (56326,91), (30050,106), (7333,346), (1121,11), (56564,3), (1120,43), (3570,267), (37743,512)] (by decide +kernel)
private theorem r59228 : OptReplay.Span certDb 59228 59229 :=
  OptReplay.advanceRup certDb 59228 [(278,385), (21378,258), (24480,355), (21379,432), (7312,50), (32179,347), (38053,363), (43646,392), (7333,90), (2962,409), (2432,489), (33818,504), (45500,35), (7520,490), (1676,481), (13967,114), (34245,507), (21421,512)] (by decide +kernel)
private theorem r59229 : OptReplay.Span certDb 59229 59230 :=
  OptReplay.advanceRup certDb 59229 [(7324,74), (427,299), (424,339), (56815,86), (6481,47), (54873,114), (7305,42), (1120,107), (56441,35), (32485,91), (54875,362), (28360,322), (3521,512)] (by decide +kernel)
private theorem r59230 : OptReplay.Span certDb 59230 59231 :=
  OptReplay.advanceRup certDb 59230 [(56114,127), (7345,378), (57750,55), (44639,303), (48814,7), (7368,142), (59078,15), (278,385), (21378,258), (59226,110), (37795,103), (56024,23), (6477,95), (59228,306), (37338,331), (35878,291), (40781,315), (31791,275), (59229,39), (33494,70), (59220,19), (59227,512)] (by decide +kernel)
private theorem r59231 : OptReplay.Span certDb 59231 59232 :=
  OptReplay.advanceRup certDb 59231 [(7487,318), (755,263), (44639,303), (7381,166), (23606,175), (7368,142), (57239,190), (56683,239), (817,247), (50327,148), (59080,157), (59079,30), (47470,137), (49959,151), (44252,63), (39261,311), (41271,176), (44779,145), (44778,185), (46813,201), (811,169), (803,225), (808,209), (460,375), (743,287), (59192,123), (59203,118), (56114,127), (49933,79), (1249,204), (49055,245), (49056,141), (59230,449), (59225,196), (46210,181), (897,229), (57956,512)] (by decide +kernel)
private theorem r59232 : OptReplay.Span certDb 59232 59233 :=
  OptReplay.advanceRup certDb 59232 [(46210,181), (897,229), (57956,512)] (by decide +kernel)
private theorem r59233 : OptReplay.Span certDb 59233 59234 :=
  OptReplay.advanceRup certDb 59233 [(59030,443), (56830,411), (45655,512)] (by decide +kernel)
private theorem r59234 : OptReplay.Span certDb 59234 59235 :=
  OptReplay.advanceRup certDb 59234 [(979,173), (6064,221), (56055,237), (51551,512)] (by decide +kernel)
private theorem r59235 : OptReplay.Span certDb 59235 59236 :=
  OptReplay.advanceRup certDb 59235 [(26481,401), (41778,405), (371,393), (33507,496), (56537,441), (31827,489), (23616,433), (7359,396), (7404,444), (56047,437), (49975,509), (57357,484), (16682,412), (2576,512)] (by decide +kernel)
private theorem r59236 : OptReplay.Span certDb 59236 59237 :=
  OptReplay.advanceRup certDb 59236 [(26481,401), (7404,444), (7546,432), (23601,509), (48525,461), (23650,501), (38704,497), (7438,512)] (by decide +kernel)
private theorem r59237 : OptReplay.Span certDb 59237 59238 :=
  OptReplay.advanceRup certDb 59237 [(33529,417), (41778,405), (42167,165), (6173,189), (7380,420), (59235,409), (7376,412), (40348,492), (59236,440), (35117,489), (3142,393), (40278,433), (7359,396), (14030,444), (56556,484), (58061,512)] (by decide +kernel)
private theorem r59238 : OptReplay.Span certDb 59238 59239 :=
  OptReplay.advanceRup certDb 59238 [(25788,425), (7390,428), (41778,405), (35117,489), (3142,393), (40278,433), (7359,396), (14030,444), (28004,509), (57357,484), (47484,512)] (by decide +kernel)
private theorem r59239 : OptReplay.Span certDb 59239 59240 :=
  OptReplay.advanceRup certDb 59239 [(26481,401), (7376,412), (25788,425), (7390,428), (59238,441), (7546,432), (38704,497), (7438,500), (21,509), (28635,421), (57708,492), (40349,512)] (by decide +kernel)
private theorem r59240 : OptReplay.Span certDb 59240 59241 :=
  OptReplay.advanceRup certDb 59240 [(866,237), (54325,221), (51551,512)] (by decide +kernel)
private theorem r59241 : OptReplay.Span certDb 59241 59242 :=
  OptReplay.advanceRup certDb 59241 [(48973,111), (874,237), (1261,512)] (by decide +kernel)
private theorem r59242 : OptReplay.Span certDb 59242 59243 :=
  OptReplay.advanceRup certDb 59242 [(59234,181), (51567,133), (59232,197), (41778,405), (47012,213), (14004,384), (7408,448), (200,481), (26481,401), (59237,173), (7353,164), (59239,408), (33507,496), (56537,441), (31827,489), (23616,433), (59240,229), (59241,189), (7430,484), (59235,421), (52182,501), (14037,512)] (by decide +kernel)
private theorem r59243 : OptReplay.Span certDb 59243 59244 :=
  OptReplay.advanceRup certDb 59243 [(47524,437), (41778,405), (7404,444), (16682,412), (2904,512)] (by decide +kernel)
private theorem r59244 : OptReplay.Span certDb 59244 59245 :=
  OptReplay.advanceRup certDb 59244 [(874,237), (34390,221), (6173,173), (51551,512)] (by decide +kernel)
private theorem r59245 : OptReplay.Span certDb 59245 59246 :=
  OptReplay.advanceRup certDb 59245 [(52048,421), (258,461), (7404,444), (59243,400), (36692,501), (2904,413), (7438,496), (7376,408), (125,393), (22898,489), (2119,473), (56676,481), (14024,220), (42958,228), (54325,172), (42167,165), (7380,416), (2144,457), (22543,512)] (by decide +kernel)
private theorem r59246 : OptReplay.Span certDb 59246 59247 :=
  OptReplay.advanceRup certDb 59246 [(41778,405), (43731,444), (41934,409), (2904,413), (7376,512)] (by decide +kernel)
private theorem r59247 : OptReplay.Span certDb 59247 59248 :=
  OptReplay.advanceRup certDb 59247 [(52048,421), (47528,509), (262,389), (59234,181), (41778,405), (7376,408), (36866,444), (56937,481), (68,505), (246,473), (36692,501), (42958,228), (59240,172), (42167,165), (7380,416), (337,425), (48781,512)] (by decide +kernel)
private theorem r59248 : OptReplay.Span certDb 59248 59249 :=
  OptReplay.advanceRup certDb 59248 [(59244,189), (59234,181), (41778,405), (59245,440), (59246,401), (59247,412), (2904,445), (2910,397), (14030,408), (7359,392), (68,505), (246,473), (371,385), (7570,496), (7527,448), (2147,512)] (by decide +kernel)
private theorem r59249 : OptReplay.Span certDb 59249 59250 :=
  OptReplay.advanceRup certDb 59249 [(59244,189), (52048,421), (47528,509), (262,389), (40381,401), (58907,409), (55559,481), (7376,412), (2904,445), (2552,485), (46198,385), (7430,228), (7527,448), (59240,172), (35186,417), (42167,165), (7380,512)] (by decide +kernel)
private theorem r59250 : OptReplay.Span certDb 59250 59251 :=
  OptReplay.advanceRup certDb 59250 [(1249,204), (49055,245), (49056,141), (59234,181), (51567,133), (59242,452), (262,389), (56027,477), (52048,421), (59244,189), (59248,432), (59249,441), (7404,444), (36692,501), (2904,413), (7438,496), (42901,429), (7376,408), (123,401), (2159,393), (2160,385), (52753,417), (7380,164), (16647,172), (42167,512)] (by decide +kernel)
private theorem r59251 : OptReplay.Span certDb 59251 59252 :=
  OptReplay.advanceRup certDb 59251 [(258,461), (2904,413), (7415,456), (7376,408), (296,512)] (by decide +kernel)
private theorem r59252 : OptReplay.Span certDb 59252 59253 :=
  OptReplay.advanceRup certDb 59252 [(7419,468), (41778,405), (7404,444), (59251,453), (14004,384), (7408,448), (49946,512)] (by decide +kernel)
private theorem r59253 : OptReplay.Span certDb 59253 59254 :=
  OptReplay.advanceRup certDb 59253 [(14004,384), (7408,448), (56512,456), (56440,512)] (by decide +kernel)
private theorem r59254 : OptReplay.Span certDb 59254 59255 :=
  OptReplay.advanceRup certDb 59254 [(7419,468), (41778,405), (59252,440), (58907,409), (7376,412), (56109,389), (59253,452), (258,461), (47528,509), (52048,421), (2904,445), (2552,485), (7415,456), (7380,416), (46198,385), (44114,448), (19274,512)] (by decide +kernel)
private theorem r59255 : OptReplay.Span certDb 59255 59256 :=
  OptReplay.advanceRup certDb 59255 [(258,461), (52048,421), (59246,401), (7415,456), (7380,416), (47651,505), (35186,449), (49451,384), (44114,484), (50359,409), (2552,413), (7376,512)] (by decide +kernel)
private theorem r59256 : OptReplay.Span certDb 59256 59257 :=
  OptReplay.advanceRup certDb 59256 [(41778,405), (59255,453), (14004,384), (7408,448), (33529,417), (3142,393), (56512,456), (56229,496), (56537,409), (7380,420), (7359,396), (51594,509), (7376,412), (14030,444), (57357,484), (2576,512)] (by decide +kernel)
private theorem r59257 : OptReplay.Span certDb 59257 59258 :=
  OptReplay.advanceRup certDb 59257 [(7419,468), (41778,405), (14004,384), (7408,448), (49946,512)] (by decide +kernel)
private theorem r59258 : OptReplay.Span certDb 59258 59259 :=
  OptReplay.advanceRup certDb 59258 [(50327,148), (47012,213), (7419,468), (41778,405), (59080,157), (59250,78), (1148,95), (49933,119), (57363,86), (33606,55), (56030,103), (1167,71), (1169,47), (57185,23), (1255,220), (53919,253), (1264,244), (39574,237), (33118,205), (51528,133), (834,141), (5677,197), (5680,189), (7355,228), (838,181), (831,165), (59254,433), (59256,441), (7404,444), (59257,452), (258,461), (56027,477), (59243,400), (2904,413), (36692,501), (7376,408), (42901,429), (370,385), (369,393), (21378,258), (57978,442), (54467,339), (7510,466), (27415,427), (59030,403), (25946,451), (1242,42), (1233,18), (53739,418), (48865,114), (21498,411), (57392,27), (1236,512)] (by decide +kernel)
private theorem r59259 : OptReplay.Span certDb 59259 59260 :=
  OptReplay.advanceRup certDb 59259 [(743,287), (4538,335), (56808,295), (460,375), (41268,230), (7381,166), (40421,207), (49385,383), (39261,311), (41271,176), (7443,248), (46813,201), (59060,159), (44779,145), (44778,185), (811,169), (803,225), (808,209), (817,247), (4549,327), (755,263), (23606,175), (7425,214), (7368,142), (49959,151), (57239,190), (56683,239), (50327,148), (44252,63), (59061,193), (47470,137), (59078,15), (59079,30), (59171,351), (44639,303), (19459,367), (59231,465), (59258,126), (51036,71), (56114,119), (47757,111), (43516,512)] (by decide +kernel)
private theorem r59260 : OptReplay.Span certDb 59260 59261 :=
  OptReplay.advanceRup certDb 59260 [(828,237), (56059,127), (1261,110), (840,141), (35967,150), (922,191), (5680,221), (991,197), (5406,253), (32948,229), (56907,173), (21632,46), (37313,15), (6711,95), (8882,512)] (by decide +kernel)
private theorem r59261 : OptReplay.Span certDb 59261 59262 :=
  OptReplay.advanceRup certDb 59261 [(922,191), (828,237), (1261,110), (59260,189), (1246,62), (45839,79), (57206,31), (43539,157), (1237,512)] (by decide +kernel)
private theorem r59262 : OptReplay.Span certDb 59262 59263 :=
  OptReplay.advanceRup certDb 59262 [(35967,150), (922,191), (47012,213), (1252,86), (59261,245), (1264,118), (51573,15), (49642,63), (54495,30), (56114,127), (1086,55), (6505,103), (1087,23), (34619,95), (1246,188), (52192,111), (874,237), (1261,512)] (by decide +kernel)
private theorem r59263 : OptReplay.Span certDb 59263 59264 :=
  OptReplay.advanceRup certDb 59263 [(1252,86), (58010,221), (32667,30), (37002,79), (6505,103), (34619,95), (56396,15), (36743,512)] (by decide +kernel)
private theorem r59264 : OptReplay.Span certDb 59264 59265 :=
  OptReplay.advanceRup certDb 59264 [(38393,7), (32667,30), (37002,79), (1086,55), (6505,103), (1087,23), (34619,95), (56396,15), (45456,221), (36743,512)] (by decide +kernel)
private theorem r59265 : OptReplay.Span certDb 59265 59266 :=
  OptReplay.advanceRup certDb 59265 [(2904,413), (34708,396), (41780,512)] (by decide +kernel)
private theorem r59266 : OptReplay.Span certDb 59266 59267 :=
  OptReplay.advanceRup certDb 59266 [(41778,405), (7369,400), (262,389), (258,461), (47528,509), (47445,493), (56027,477), (52048,421), (7380,416), (59265,445), (36866,412), (7563,428), (57827,500), (46899,425), (42921,384), (46864,512)] (by decide +kernel)
private theorem r59267 : OptReplay.Span certDb 59267 59268 :=
  OptReplay.advanceRup certDb 59267 [(3150,409), (34685,433), (14030,512)] (by decide +kernel)
private theorem r59268 : OptReplay.Span certDb 59268 59269 :=
  OptReplay.advanceRup certDb 59268 [(26481,385), (59267,417), (7526,424), (14047,472), (56743,480), (40370,512)] (by decide +kernel)
private theorem r59269 : OptReplay.Span certDb 59269 59270 :=
  OptReplay.advanceRup certDb 59269 [(26481,385), (7380,420), (7526,424), (45496,501), (23601,509), (58953,505), (7438,496), (48525,461), (56675,433), (35219,408), (7415,456), (3077,512)] (by decide +kernel)
private theorem r59270 : OptReplay.Span certDb 59270 59271 :=
  OptReplay.advanceRup certDb 59270 [(41778,405), (7369,400), (59266,453), (7408,448), (41779,393), (59268,444), (59269,416), (50023,456), (3150,409), (2138,497), (7376,412), (7438,500), (56589,512)] (by decide +kernel)
private theorem r59271 : OptReplay.Span certDb 59271 59272 :=
  OptReplay.advanceRup certDb 59271 [(7533,388), (7369,400), (45711,421), (26481,385), (7380,416), (50023,456), (3150,409), (3072,425), (7376,412), (14002,396), (368,512)] (by decide +kernel)
private theorem r59272 : OptReplay.Span certDb 59272 59273 :=
  OptReplay.advanceRup certDb 59272 [(50023,456), (3150,409), (2138,497), (7376,412), (7438,500), (55995,512)] (by decide +kernel)
private theorem r59273 : OptReplay.Span certDb 59273 59274 :=
  OptReplay.advanceRup certDb 59273 [(59272,417), (7380,420), (46489,413), (40157,429), (7376,408), (346,433), (3077,457), (55680,512)] (by decide +kernel)
private theorem r59274 : OptReplay.Span certDb 59274 59275 :=
  OptReplay.advanceRup certDb 59274 [(46489,413), (41431,473), (34023,385), (53800,485), (14006,504), (34728,392), (1751,512)] (by decide +kernel)
private theorem r59275 : OptReplay.Span certDb 59275 59276 :=
  OptReplay.advanceRup certDb 59275 [(7380,420), (46489,413), (40157,429), (7376,408), (7390,424), (59274,433), (55680,456), (24979,473), (58947,505), (19275,385), (53800,485), (14006,512)] (by decide +kernel)
private theorem r59276 : OptReplay.Span certDb 59276 59277 :=
  OptReplay.advanceRup certDb 59276 [(41776,393), (3075,457), (45566,433), (1736,505), (21379,306), (55680,428), (37973,339), (40517,507), (7510,466), (7524,378), (56838,403), (31791,275), (7470,512)] (by decide +kernel)
private theorem r59277 : OptReplay.Span certDb 59277 59278 :=
  OptReplay.advanceRup certDb 59277 [(7408,448), (59271,404), (59273,401), (59275,416), (33529,385), (21378,258), (59276,409), (7376,412), (7546,432), (48452,493), (366,397), (56674,421), (34109,512)] (by decide +kernel)
private theorem r59278 : OptReplay.Span certDb 59278 59279 :=
  OptReplay.advanceRup certDb 59278 [(49091,385), (124,393), (2144,457), (31174,505), (7415,460), (14006,484), (55968,512)] (by decide +kernel)
private theorem r59279 : OptReplay.Span certDb 59279 59280 :=
  OptReplay.advanceRup certDb 59279 [(36060,501), (56013,413), (7438,496), (7376,408), (59278,417), (7380,420), (59275,449), (182,485), (56108,508), (22748,505), (54895,385), (14006,512)] (by decide +kernel)
private theorem r59280 : OptReplay.Span certDb 59280 59281 :=
  OptReplay.advanceRup certDb 59280 [(3077,449), (241,473), (7551,512)] (by decide +kernel)
private theorem r59281 : OptReplay.Span certDb 59281 59282 :=
  OptReplay.advanceRup certDb 59281 [(7380,420), (34711,445), (56553,461), (7415,456), (59280,409), (14030,432), (56544,449), (47444,473), (7551,512)] (by decide +kernel)
private theorem r59282 : OptReplay.Span certDb 59282 59283 :=
  OptReplay.advanceRup certDb 59282 [(7369,400), (182,485), (34711,445), (222,477), (40172,493), (59208,397), (57662,509), (46899,425), (46864,385), (14030,432), (7542,500), (49395,481), (34933,393), (49780,115), (45486,379), (7345,122), (31380,59), (1245,442), (56996,418), (27719,459), (34006,499), (45587,507), (32613,403), (234,475), (38843,410), (44791,482), (34672,512)] (by decide +kernel)
private theorem r59283 : OptReplay.Span certDb 59283 59284 :=
  OptReplay.advanceRup certDb 59283 [(123,497), (295,425), (3088,385), (7438,500), (7390,428), (14002,396), (1953,445), (24508,477), (16687,512)] (by decide +kernel)
private theorem r59284 : OptReplay.Span certDb 59284 59285 :=
  OptReplay.advanceRup certDb 59284 [(56085,389), (14030,444), (56270,493), (224,477), (323,437), (33,509), (47040,428), (24644,485), (16701,424), (7572,500), (56264,397), (56260,393), (357,385), (51531,466), (57978,442), (51533,512)] (by decide +kernel)
private theorem r59285 : OptReplay.Span certDb 59285 59286 :=
  OptReplay.advanceRup certDb 59285 [(7369,400), (59281,416), (59284,432), (47444,473), (59283,420), (59282,512)] (by decide +kernel)
private theorem r59286 : OptReplay.Span certDb 59286 59287 :=
  OptReplay.advanceRup certDb 59286 [(7369,400), (290,397), (56553,421), (3013,445), (46899,425), (46864,385), (14002,512)] (by decide +kernel)
private theorem r59287 : OptReplay.Span certDb 59287 59288 :=
  OptReplay.advanceRup certDb 59287 [(59270,469), (7369,400), (59281,416), (7376,412), (59286,461), (7415,456), (59284,432), (59285,448), (56544,512)] (by decide +kernel)
private theorem r59288 : OptReplay.Span certDb 59288 59289 :=
  OptReplay.advanceRup certDb 59288 [(18947,397), (341,421), (14002,512)] (by decide +kernel)
private theorem r59289 : OptReplay.Span certDb 59289 59290 :=
  OptReplay.advanceRup certDb 59289 [(59270,469), (7355,228), (59277,452), (59279,405), (7369,400), (59281,416), (59287,408), (22898,489), (370,385), (369,393), (346,433), (3150,449), (21861,425), (7390,428), (53419,509), (59288,437), (16701,460), (56552,397), (45865,512)] (by decide +kernel)
private theorem r59290 : OptReplay.Span certDb 59290 59291 :=
  OptReplay.advanceRup certDb 59290 [(35186,449), (41934,401), (58907,433), (58525,385), (7527,512)] (by decide +kernel)
private theorem r59291 : OptReplay.Span certDb 59291 59292 :=
  OptReplay.advanceRup certDb 59291 [(35186,449), (337,425), (7408,452), (7390,428), (59290,409), (7376,412), (56013,405), (59286,461), (7369,400), (47703,393), (40381,433), (45020,385), (53419,509), (16701,436), (59288,512)] (by decide +kernel)
private theorem r59292 : OptReplay.Span certDb 59292 59293 :=
  OptReplay.advanceRup certDb 59292 [(45711,389), (7376,412), (46489,405), (7533,452), (7369,400), (34711,445), (40381,433), (14030,512)] (by decide +kernel)
private theorem r59293 : OptReplay.Span certDb 59293 59294 :=
  OptReplay.advanceRup certDb 59293 [(59270,469), (7355,228), (59289,440), (59291,417), (7380,420), (59292,408), (41934,401), (68,505), (246,473), (7369,404), (53800,485), (40157,429), (46489,413), (7390,424), (14006,384), (56156,512)] (by decide +kernel)
private theorem r59294 : OptReplay.Span certDb 59294 59295 :=
  OptReplay.advanceRup certDb 59294 [(41934,401), (42273,457), (58907,433), (7369,404), (53710,428), (40157,512)] (by decide +kernel)
private theorem r59295 : OptReplay.Span certDb 59295 59296 :=
  OptReplay.advanceRup certDb 59295 [(7380,420), (40157,429), (46489,413), (59275,449), (56108,508), (7390,424), (58108,484), (7408,452), (49051,512)] (by decide +kernel)
private theorem r59296 : OptReplay.Span certDb 59296 59297 :=
  OptReplay.advanceRup certDb 59296 [(7380,420), (45711,389), (59295,405), (7533,452), (7369,400), (59281,512)] (by decide +kernel)
private theorem r59297 : OptReplay.Span certDb 59297 59298 :=
  OptReplay.advanceRup certDb 59297 [(57354,165), (7380,420), (59296,440), (59292,408), (59294,512)] (by decide +kernel)
private theorem r59298 : OptReplay.Span certDb 59298 59299 :=
  OptReplay.advanceRup certDb 59298 [(36331,433), (2966,401), (42273,457), (2130,497), (7369,404), (7415,460), (53710,428), (7438,500), (1949,512)] (by decide +kernel)
private theorem r59299 : OptReplay.Span certDb 59299 59300 :=
  OptReplay.advanceRup certDb 59299 [(40157,421), (26557,453), (1949,501), (7408,448), (7438,496), (2063,489), (56310,512)] (by decide +kernel)
private theorem r59300 : OptReplay.Span certDb 59300 59301 :=
  OptReplay.advanceRup certDb 59300 [(24984,449), (45417,497), (7408,452), (7438,500), (36060,512)] (by decide +kernel)
private theorem r59301 : OptReplay.Span certDb 59301 59302 :=
  OptReplay.advanceRup certDb 59301 [(59300,457), (7415,460), (59299,429), (7390,424), (55680,432), (345,512)] (by decide +kernel)
private theorem r59302 : OptReplay.Span certDb 59302 59303 :=
  OptReplay.advanceRup certDb 59302 [(59298,441), (59301,405), (7369,400), (280,433), (277,449), (27696,385), (2951,457), (53710,428), (7408,452), (58297,425), (7415,460), (55978,437), (45865,396), (56552,512)] (by decide +kernel)
private theorem r59303 : OptReplay.Span certDb 59303 59304 :=
  OptReplay.advanceRup certDb 59303 [(56469,245), (5866,181), (41773,133), (873,173), (871,197), (782,253), (8882,140), (56732,157), (57354,165), (59270,469), (59293,464), (59297,416), (59302,409), (32710,449), (7376,412), (27448,385), (7408,452), (56085,389), (21378,258), (44826,433), (56013,405), (14030,444), (7369,400), (59286,461), (56270,493), (224,477), (323,437), (34711,421), (47040,428), (56264,397), (2574,485), (40521,507), (2648,481), (14002,424), (53378,472), (25639,504), (37386,512)] (by decide +kernel)
private theorem r59304 : OptReplay.Span certDb 59304 59305 :=
  OptReplay.advanceRup certDb 59304 [(1261,236), (782,253), (59263,212), (41773,133), (59264,87), (58932,23), (51503,205), (1249,78), (57242,95), (56611,39), (57406,70), (44883,30), (56461,127), (6553,15), (59303,220), (934,157), (55935,141), (7355,228), (52172,512)] (by decide +kernel)
private theorem r59305 : OptReplay.Span certDb 59305 59306 :=
  OptReplay.advanceRup certDb 59305 [(277,449), (280,433), (7376,412), (22894,489), (14030,444), (14071,484), (47040,428), (2574,512)] (by decide +kernel)
private theorem r59306 : OptReplay.Span certDb 59306 59307 :=
  OptReplay.advanceRup certDb 59306 [(40380,397), (33874,421), (14002,512)] (by decide +kernel)
private theorem r59307 : OptReplay.Span certDb 59307 59308 :=
  OptReplay.advanceRup certDb 59307 [(27696,385), (59306,485), (36060,405), (49419,412), (58174,393), (14002,420), (53145,445), (40172,493), (222,477), (27719,459), (49780,115), (22389,507), (1248,74), (34006,499), (7524,378), (49456,418), (57564,59), (24480,355), (32613,403), (7518,482), (38843,410), (20086,512)] (by decide +kernel)
private theorem r59308 : OptReplay.Span certDb 59308 59309 :=
  OptReplay.advanceRup certDb 59308 [(277,449), (7408,452), (36060,405), (2648,481), (58174,393), (2966,441), (27696,385), (59305,408), (40238,488), (2821,473), (58297,425), (1653,505), (7390,428), (53419,509), (59307,396), (39768,477), (59208,421), (56264,445), (16687,512)] (by decide +kernel)
private theorem r59309 : OptReplay.Span certDb 59309 59310 :=
  OptReplay.advanceRup certDb 59309 [(280,433), (121,497), (277,449), (27696,385), (2966,441), (2648,481), (7438,500), (7408,452), (21378,258), (58174,393), (36060,405), (57978,442), (59308,460), (56553,421), (59286,413), (55968,485), (41780,397), (58108,425), (14002,512)] (by decide +kernel)
private theorem r59310 : OptReplay.Span certDb 59310 59311 :=
  OptReplay.advanceRup certDb 59310 [(7408,452), (36060,501), (56013,413), (7438,496), (59211,476), (7376,408), (47031,425), (31832,385), (222,421), (39768,397), (14002,512)] (by decide +kernel)
private theorem r59311 : OptReplay.Span certDb 59311 59312 :=
  OptReplay.advanceRup certDb 59311 [(59310,448), (278,385), (35186,441), (2959,425), (2961,393), (43646,433), (7390,428), (19393,497), (40157,421), (7438,500), (14002,396), (98,512)] (by decide +kernel)
private theorem r59312 : OptReplay.Span certDb 59312 59313 :=
  OptReplay.advanceRup certDb 59312 [(59311,405), (7369,400), (277,449), (59309,468), (7408,452), (59266,512)] (by decide +kernel)
private theorem r59313 : OptReplay.Span certDb 59313 59314 :=
  OptReplay.advanceRup certDb 59313 [(7408,452), (39768,477), (59208,421), (56264,445), (56012,461), (53091,488), (47658,441), (2428,473), (16687,512)] (by decide +kernel)
private theorem r59314 : OptReplay.Span certDb 59314 59315 :=
  OptReplay.advanceRup certDb 59314 [(34100,456), (7390,428), (7408,452), (59306,485), (59313,397), (14002,420), (45865,461), (53091,488), (47658,441), (22898,409), (2428,473), (59282,512)] (by decide +kernel)
private theorem r59315 : OptReplay.Span certDb 59315 59316 :=
  OptReplay.advanceRup certDb 59315 [(7408,452), (7390,428), (34100,456), (40786,389), (59314,384), (362,393), (56540,497), (2446,489), (46864,444), (56270,493), (56264,397), (16669,512)] (by decide +kernel)
private theorem r59316 : OptReplay.Span certDb 59316 59317 :=
  OptReplay.advanceRup certDb 59316 [(7408,452), (59266,469), (59315,424), (345,433), (42620,393), (58297,409), (337,441), (357,385), (46899,444), (46890,397), (57978,442), (7376,412), (3013,461), (224,477), (323,437), (33,509), (142,493), (47040,428), (2574,485), (51531,466), (51533,512)] (by decide +kernel)
private theorem r59317 : OptReplay.Span certDb 59317 59318 :=
  OptReplay.advanceRup certDb 59317 [(7408,452), (59316,501), (49552,493), (7542,396), (56515,413), (41780,512)] (by decide +kernel)
private theorem r59318 : OptReplay.Span certDb 59318 59319 :=
  OptReplay.advanceRup certDb 59318 [(7408,452), (59317,404), (36060,501), (56013,413), (7438,496), (7376,408), (123,433), (118,473), (58297,425), (22748,505), (48781,512)] (by decide +kernel)
private theorem r59319 : OptReplay.Span certDb 59319 59320 :=
  OptReplay.advanceRup certDb 59319 [(59318,448), (312,441), (3150,409), (33529,385), (59272,405), (50023,456), (3079,393), (56544,433), (59267,444), (31483,497), (3072,425), (7438,500), (53763,397), (45496,421), (14002,512)] (by decide +kernel)
private theorem r59320 : OptReplay.Span certDb 59320 59321 :=
  OptReplay.advanceRup certDb 59320 [(33529,385), (55995,413), (98,397), (7376,408), (31755,393), (1736,505), (45566,433), (14006,484), (21379,306), (37377,461), (56545,428), (40517,507), (37973,339), (7543,476), (7524,378), (7510,466), (48912,403), (31791,275), (7470,512)] (by decide +kernel)
private theorem r59321 : OptReplay.Span certDb 59321 59322 :=
  OptReplay.advanceRup certDb 59321 [(35186,441), (31773,489), (33529,385), (21378,258), (59320,501), (7438,496), (14014,396), (124,393), (52753,433), (35687,421), (56050,461), (366,413), (40699,505), (21379,306), (56715,428), (40127,509), (40517,507), (37973,339), (57006,476), (7524,378), (7510,466), (48912,403), (31791,275), (7470,512)] (by decide +kernel)
private theorem r59322 : OptReplay.Span certDb 59322 59323 :=
  OptReplay.advanceRup certDb 59322 [(59312,465), (59319,401), (7369,404), (59321,449), (7408,452), (7527,384), (36060,501), (56013,413), (7438,496), (7376,408), (49091,440), (59290,512)] (by decide +kernel)
private theorem r59323 : OptReplay.Span certDb 59323 59324 :=
  OptReplay.advanceRup certDb 59323 [(7527,384), (48281,512)] (by decide +kernel)
private theorem r59324 : OptReplay.Span certDb 59324 59325 :=
  OptReplay.advanceRup certDb 59324 [(35687,397), (33507,496), (35905,473), (31827,489), (14014,500), (36060,453), (45496,445), (14047,512)] (by decide +kernel)
private theorem r59325 : OptReplay.Span certDb 59325 59326 :=
  OptReplay.advanceRup certDb 59325 [(46489,413), (36060,453), (45496,445), (89,485), (46740,505), (14006,512)] (by decide +kernel)
private theorem r59326 : OptReplay.Span certDb 59326 59327 :=
  OptReplay.advanceRup certDb 59326 [(7369,404), (40157,429), (46489,413), (35687,397), (7390,424), (7376,408), (59323,448), (59324,385), (59325,501), (14014,488), (58890,505), (25636,473), (14006,484), (53800,512)] (by decide +kernel)
private theorem r59327 : OptReplay.Span certDb 59327 59328 :=
  OptReplay.advanceRup certDb 59327 [(56044,489), (26481,385), (312,441), (45711,389), (7376,408), (369,393), (346,433), (23348,424), (2664,481), (1737,505), (21379,306), (56743,473), (14006,484), (37973,339), (40517,507), (33874,429), (53800,405), (182,453), (89,501), (7510,466), (7524,378), (59268,444), (7533,468), (34571,493), (27415,427), (19365,291), (37338,331), (25132,477), (23601,509), (52787,114), (1242,42), (7296,34), (7324,74), (56441,512)] (by decide +kernel)
private theorem r59328 : OptReplay.Span certDb 59328 59329 :=
  OptReplay.advanceRup certDb 59328 [(56044,489), (26481,385), (312,441), (369,393), (346,433), (23348,424), (2664,481), (1737,505), (57978,442), (21379,306), (56743,473), (37973,339), (40517,507), (7510,466), (7524,378), (59030,403), (19365,291), (24480,355), (37338,331), (1233,18), (7478,418), (7518,482), (7324,74), (48709,3), (59220,122), (56918,43), (25327,11), (2342,491), (37743,266), (7520,362), (3530,512)] (by decide +kernel)
private theorem r59329 : OptReplay.Span certDb 59329 59330 :=
  OptReplay.advanceRup certDb 59329 [(26481,385), (7528,480), (56675,433), (26812,497), (14030,444), (7438,500), (45496,512)] (by decide +kernel)
private theorem r59330 : OptReplay.Span certDb 59330 59331 :=
  OptReplay.advanceRup certDb 59330 [(7380,420), (26481,385), (21378,258), (59327,412), (46489,405), (59328,409), (59329,504), (56517,497), (58953,425), (32622,392), (7438,500), (7390,428), (57140,481), (41779,469), (45496,445), (89,485), (56051,397), (24221,477), (1950,461), (341,437), (1885,493), (46969,509), (45486,379), (7345,122), (31380,59), (1245,442), (56996,418), (27719,459), (45587,507), (32613,403), (234,475), (1248,74), (1233,18), (1254,90), (56918,43), (36076,107), (56302,34), (49677,512)] (by decide +kernel)
private theorem r59331 : OptReplay.Span certDb 59331 59332 :=
  OptReplay.advanceRup certDb 59331 [(56553,461), (53091,488), (22865,433), (22898,409), (14030,512)] (by decide +kernel)
private theorem r59332 : OptReplay.Span certDb 59332 59333 :=
  OptReplay.advanceRup certDb 59332 [(34711,445), (182,485), (59331,404), (46489,413), (36060,501), (14006,504), (7438,496), (56517,512)] (by decide +kernel)
private theorem r59333 : OptReplay.Span certDb 59333 59334 :=
  OptReplay.advanceRup certDb 59333 [(25639,506), (21868,467), (40517,307), (50332,91), (7510,338), (7333,346), (56849,512)] (by decide +kernel)
private theorem r59334 : OptReplay.Span certDb 59334 59335 :=
  OptReplay.advanceRup certDb 59334 [(7380,420), (45711,389), (59326,400), (59330,449), (7408,452), (59266,469), (182,485), (34711,445), (52058,437), (222,477), (59332,384), (27380,393), (370,409), (45601,505), (7376,412), (59292,441), (46489,405), (7551,472), (59208,397), (56553,461), (40172,493), (14030,432), (26549,500), (49780,115), (7562,428), (57662,509), (23747,481), (59333,259), (7267,2), (48709,19), (55859,83), (52235,123), (57141,74), (59088,90), (1233,402), (32032,442), (49456,418), (57564,59), (23244,106), (50169,512)] (by decide +kernel)
private theorem r59335 : OptReplay.Span certDb 59335 59336 :=
  OptReplay.advanceRup certDb 59335 [(280,433), (121,497), (277,449), (7550,480), (7438,500), (59310,405), (45496,445), (14030,408), (2821,473), (56676,512)] (by decide +kernel)
private theorem r59336 : OptReplay.Span certDb 59336 59337 :=
  OptReplay.advanceRup certDb 59336 [(7381,166), (922,191), (41268,230), (5778,239), (35967,150), (56584,79), (57930,197), (1249,204), (1045,127), (1079,23), (44557,103), (1080,15), (817,247), (5929,215), (59262,149), (7405,318), (511,367), (7435,232), (1237,30), (6477,95), (56166,7), (37406,55), (52192,87), (1252,212), (34823,39), (34038,237), (34379,140), (959,173), (926,221), (958,181), (55936,253), (6117,165), (49939,228), (57643,133), (5660,245), (59322,417), (7380,420), (59334,464), (59335,401), (7369,404), (59310,448), (40157,429), (46489,413), (35687,397), (278,385), (7390,424), (7376,408), (56640,489), (59325,501), (14014,512)] (by decide +kernel)
private theorem r59337 : OptReplay.Span certDb 59337 59338 :=
  OptReplay.advanceRup certDb 59337 [(7381,166), (41268,230), (817,247), (5929,215), (5778,239), (59262,149), (41271,176), (44778,185), (922,191), (7405,318), (808,209), (7420,342), (4745,351), (35967,150), (44779,145), (46813,201), (811,169), (803,225), (1246,188), (59304,110), (56584,79), (1249,204), (57930,197), (59336,156), (56760,133), (1006,181), (899,229), (7354,212), (51508,245), (7386,164), (6117,512)] (by decide +kernel)
private theorem r59338 : OptReplay.Span certDb 59338 59339 :=
  OptReplay.advanceRup certDb 59338 [(47013,111), (1261,236), (23559,95), (1249,204), (869,173), (34056,14), (55936,253), (58771,55), (6565,47), (31328,127), (8889,512)] (by decide +kernel)
private theorem r59339 : OptReplay.Span certDb 59339 59340 :=
  OptReplay.advanceRup certDb 59339 [(279,433), (276,457), (55680,512)] (by decide +kernel)
private theorem r59340 : OptReplay.Span certDb 59340 59341 :=
  OptReplay.advanceRup certDb 59340 [(46489,413), (42946,484), (3066,441), (2577,445), (7404,512)] (by decide +kernel)
private theorem r59341 : OptReplay.Span certDb 59341 59342 :=
  OptReplay.advanceRup certDb 59341 [(41778,469), (40157,429), (59339,465), (55680,456), (162,489), (47083,393), (7538,496), (59340,449), (7408,452), (7527,384), (34897,481), (36060,501), (42958,512)] (by decide +kernel)
private theorem r59342 : OptReplay.Span certDb 59342 59343 :=
  OptReplay.advanceRup certDb 59342 [(7408,452), (7527,384), (34711,445), (34866,441), (7404,512)] (by decide +kernel)
private theorem r59343 : OptReplay.Span certDb 59343 59344 :=
  OptReplay.advanceRup certDb 59343 [(41778,469), (40157,429), (7390,424), (59339,465), (59341,432), (59342,448), (38689,481), (7430,484), (89,501), (2577,445), (7438,496), (7404,440), (56744,505), (19457,512)] (by decide +kernel)
private theorem r59344 : OptReplay.Span certDb 59344 59345 :=
  OptReplay.advanceRup certDb 59344 [(57487,460), (7390,424), (56715,500), (40120,413), (26557,453), (56545,485), (7408,448), (7430,480), (42946,497), (200,385), (2663,393), (48277,512)] (by decide +kernel)
private theorem r59345 : OptReplay.Span certDb 59345 59346 :=
  OptReplay.advanceRup certDb 59345 [(7438,500), (19378,392), (1949,461), (47083,457), (7415,512)] (by decide +kernel)
private theorem r59346 : OptReplay.Span certDb 59346 59347 :=
  OptReplay.advanceRup certDb 59346 [(56043,389), (36060,453), (1949,461), (47492,445), (7415,456), (7404,440), (3066,512)] (by decide +kernel)
private theorem r59347 : OptReplay.Span certDb 59347 59348 :=
  OptReplay.advanceRup certDb 59347 [(49935,433), (196,481), (14037,512)] (by decide +kernel)
private theorem r59348 : OptReplay.Span certDb 59348 59349 :=
  OptReplay.advanceRup certDb 59348 [(56043,389), (41778,469), (59345,496), (59346,501), (59347,457), (7415,460), (40120,413), (55978,437), (28038,509), (50019,440), (67,505), (56512,385), (56677,481), (57347,433), (14037,512)] (by decide +kernel)
private theorem r59349 : OptReplay.Span certDb 59349 59350 :=
  OptReplay.advanceRup certDb 59349 [(59348,449), (7408,452), (7527,384), (36060,501), (7438,496), (56509,433), (34897,481), (14037,512)] (by decide +kernel)
private theorem r59350 : OptReplay.Span certDb 59350 59351 :=
  OptReplay.advanceRup certDb 59350 [(56043,389), (41778,469), (7408,452), (7527,384), (3119,437), (36060,501), (36061,445), (143,493), (56013,413), (26557,461), (57163,509), (35376,397), (57337,411), (42901,476), (7438,496), (7404,440), (58891,507), (16701,432), (1236,26), (1635,505), (23727,489), (36014,114), (7524,378), (36015,442), (52242,123), (36016,59), (24864,75), (57141,3), (1248,458), (28727,419), (21322,82), (44049,307), (1100,51), (7312,512)] (by decide +kernel)
private theorem r59351 : OptReplay.Span certDb 59351 59352 :=
  OptReplay.advanceRup certDb 59351 [(7438,496), (59347,457), (7415,460), (7558,432), (56050,397), (38704,385), (14002,512)] (by decide +kernel)
private theorem r59352 : OptReplay.Span certDb 59352 59353 :=
  OptReplay.advanceRup certDb 59352 [(41778,469), (59344,428), (59349,425), (59350,448), (59351,500), (98,397), (34702,509), (1949,461), (14002,384), (43684,437), (7415,456), (16701,432), (56440,512)] (by decide +kernel)
private theorem r59353 : OptReplay.Span certDb 59353 59354 :=
  OptReplay.advanceRup certDb 59353 [(24984,457), (278,385), (7415,460), (14002,396), (56050,512)] (by decide +kernel)
private theorem r59354 : OptReplay.Span certDb 59354 59355 :=
  OptReplay.advanceRup certDb 59354 [(59353,449), (7408,452), (44826,433), (36060,501), (35376,397), (14037,480), (7438,496), (14002,384), (2091,512)] (by decide +kernel)
private theorem r59355 : OptReplay.Span certDb 59355 59356 :=
  OptReplay.advanceRup certDb 59355 [(56043,389), (59354,424), (276,457), (7415,460), (26557,453), (28038,509), (23369,445), (7408,448), (7404,440), (47692,512)] (by decide +kernel)
private theorem r59356 : OptReplay.Span certDb 59356 59357 :=
  OptReplay.advanceRup certDb 59356 [(41778,469), (59355,429), (7390,424), (59339,512)] (by decide +kernel)
private theorem r59357 : OptReplay.Span certDb 59357 59358 :=
  OptReplay.advanceRup certDb 59357 [(33529,385), (59351,500), (14002,396), (98,512)] (by decide +kernel)
private theorem r59358 : OptReplay.Span certDb 59358 59359 :=
  OptReplay.advanceRup certDb 59358 [(7369,404), (41778,469), (59343,421), (59356,465), (59344,428), (59352,416), (59349,425), (59357,449), (7408,452), (7527,384), (3119,437), (26557,461), (7415,456), (16701,432), (3088,512)] (by decide +kernel)
private theorem r59359 : OptReplay.Span certDb 59359 59360 :=
  OptReplay.advanceRup certDb 59359 [(7390,428), (41778,469), (3119,437), (36060,501), (26557,461), (7438,496), (16701,432), (123,512)] (by decide +kernel)
private theorem r59360 : OptReplay.Span certDb 59360 59361 :=
  OptReplay.advanceRup certDb 59360 [(59359,453), (7408,448), (26481,385), (59351,500), (14002,396), (98,512)] (by decide +kernel)
private theorem r59361 : OptReplay.Span certDb 59361 59362 :=
  OptReplay.advanceRup certDb 59361 [(312,441), (26481,385), (58953,505), (7404,444), (326,413), (14006,484), (1906,501), (56403,461), (7438,496), (59347,457), (7415,512)] (by decide +kernel)
private theorem r59362 : OptReplay.Span certDb 59362 59363 :=
  OptReplay.advanceRup certDb 59362 [(59356,465), (59360,424), (59361,449), (7408,452), (36060,501), (36061,445), (26557,461), (7438,496), (7404,440), (7415,456), (2109,473), (49341,408), (41934,512)] (by decide +kernel)
private theorem r59363 : OptReplay.Span certDb 59363 59364 :=
  OptReplay.advanceRup certDb 59363 [(7430,480), (55915,457), (55914,512)] (by decide +kernel)
private theorem r59364 : OptReplay.Span certDb 59364 59365 :=
  OptReplay.advanceRup certDb 59364 [(41778,469), (59362,420), (40157,429), (46489,413), (7390,424), (59363,484), (182,453), (2577,445), (7408,448), (7404,440), (312,512)] (by decide +kernel)
private theorem r59365 : OptReplay.Span certDb 59365 59366 :=
  OptReplay.advanceRup certDb 59365 [(53862,444), (23601,509), (45496,501), (48525,461), (7438,496), (7415,456), (2109,473), (49341,408), (3077,512)] (by decide +kernel)
private theorem r59366 : OptReplay.Span certDb 59366 59367 :=
  OptReplay.advanceRup certDb 59366 [(52048,469), (182,485), (34711,445), (56553,461), (7430,480), (7404,440), (7415,456), (2652,512)] (by decide +kernel)
private theorem r59367 : OptReplay.Span certDb 59367 59368 :=
  OptReplay.advanceRup certDb 59367 [(811,169), (803,225), (59366,453), (7408,448), (53862,444), (59365,425), (325,429), (7390,512)] (by decide +kernel)
private theorem r59368 : OptReplay.Span certDb 59368 59369 :=
  OptReplay.advanceRup certDb 59368 [(26481,385), (277,465), (7390,428), (57140,481), (14002,396), (7430,484), (56012,461), (1904,501), (7415,456), (7438,496), (59347,512)] (by decide +kernel)
private theorem r59369 : OptReplay.Span certDb 59369 59370 :=
  OptReplay.advanceRup certDb 59369 [(312,441), (35902,408), (3077,512)] (by decide +kernel)
private theorem r59370 : OptReplay.Span certDb 59370 59371 :=
  OptReplay.advanceRup certDb 59370 [(32,509), (260,469), (25282,388), (50020,500), (55946,413), (1904,485), (14006,512)] (by decide +kernel)
private theorem r59371 : OptReplay.Span certDb 59371 59372 :=
  OptReplay.advanceRup certDb 59371 [(57357,397), (14006,412), (24943,492), (56298,512)] (by decide +kernel)
private theorem r59372 : OptReplay.Span certDb 59372 59373 :=
  OptReplay.advanceRup certDb 59372 [(811,169), (803,225), (808,209), (312,441), (53862,444), (26481,385), (59368,424), (58953,505), (56675,433), (59369,457), (7415,460), (59370,429), (14052,468), (44827,509), (31992,477), (59371,484), (57062,501), (7438,496), (14037,480), (31483,408), (2664,512)] (by decide +kernel)
private theorem r59373 : OptReplay.Span certDb 59373 59374 :=
  OptReplay.advanceRup certDb 59373 [(55968,485), (258,469), (17708,500), (3013,413), (46127,388), (59363,428), (40786,512)] (by decide +kernel)
private theorem r59374 : OptReplay.Span certDb 59374 59375 :=
  OptReplay.advanceRup certDb 59374 [(40517,507), (50202,371), (37973,339), (7524,378), (7510,466), (35878,291), (55988,283), (27415,427), (51532,418), (7296,34), (21390,482), (7291,26), (102,499), (2590,475), (58714,91), (1254,512)] (by decide +kernel)
private theorem r59375 : OptReplay.Span certDb 59375 59376 :=
  OptReplay.advanceRup certDb 59375 [(7415,460), (258,469), (139,493), (218,477), (55968,485), (7430,480), (59373,445), (7404,440), (41934,409), (337,417), (40381,433), (3179,393), (34703,385), (21379,306), (55680,428), (56614,465), (7539,472), (21378,258), (19347,497), (55978,437), (59374,504), (56131,512)] (by decide +kernel)
private theorem r59376 : OptReplay.Span certDb 59376 59377 :=
  OptReplay.advanceRup certDb 59376 [(142,493), (221,477), (47083,393), (295,433), (32,509), (42901,500), (321,437), (1953,397), (59217,485), (36692,469), (51531,466), (7430,480), (51533,443), (56147,385), (57978,512)] (by decide +kernel)
private theorem r59377 : OptReplay.Span certDb 59377 59378 :=
  OptReplay.advanceRup certDb 59377 [(59375,456), (3083,441), (295,433), (7404,444), (59373,461), (47082,389), (59376,429), (7532,396), (1953,501), (7438,496), (14037,480), (58100,385), (23608,512)] (by decide +kernel)
private theorem r59378 : OptReplay.Span certDb 59378 59379 :=
  OptReplay.advanceRup certDb 59378 [(2908,469), (39768,477), (28004,509), (56264,445), (57515,485), (7404,440), (7430,480), (2652,512)] (by decide +kernel)
private theorem r59379 : OptReplay.Span certDb 59379 59380 :=
  OptReplay.advanceRup certDb 59379 [(7390,428), (40786,389), (7415,456), (59378,397), (14002,384), (27696,465), (34717,481), (2446,489), (7430,484), (23194,433), (56288,477), (23572,437), (42958,500), (48943,412), (16701,468), (43652,512)] (by decide +kernel)
private theorem r59380 : OptReplay.Span certDb 59380 59381 :=
  OptReplay.advanceRup certDb 59380 [(44986,31), (36405,137), (5496,193), (41271,176), (44779,145), (44778,185), (46813,201), (811,169), (803,225), (808,209), (7381,166), (58771,55), (44752,15), (57914,189), (59358,400), (59364,405), (59367,421), (59372,449), (7408,452), (59377,425), (7390,428), (59379,460), (55968,485), (56012,397), (7430,480), (14002,384), (34717,512)] (by decide +kernel)
private theorem r59381 : OptReplay.Span certDb 59381 59382 :=
  OptReplay.advanceRup certDb 59381 [(31435,421), (55968,485), (56012,397), (7430,480), (14002,384), (34717,512)] (by decide +kernel)
private theorem r59382 : OptReplay.Span certDb 59382 59383 :=
  OptReplay.advanceRup certDb 59382 [(7390,428), (59381,461), (7415,456), (59378,397), (7359,392), (27380,385), (14002,420), (40157,405), (59366,512)] (by decide +kernel)
private theorem r59383 : OptReplay.Span certDb 59383 59384 :=
  OptReplay.advanceRup certDb 59383 [(7415,456), (47083,393), (59378,397), (7359,512)] (by decide +kernel)
private theorem r59384 : OptReplay.Span certDb 59384 59385 :=
  OptReplay.advanceRup certDb 59384 [(40786,389), (59383,460), (258,469), (28038,509), (56012,397), (25282,445), (7359,392), (7404,440), (3179,512)] (by decide +kernel)
private theorem r59385 : OptReplay.Span certDb 59385 59386 :=
  OptReplay.advanceRup certDb 59385 [(258,469), (55968,485), (7430,480), (55913,393), (7359,396), (21492,508), (56514,445), (42928,501), (7404,440), (7438,496), (34703,385), (19347,512)] (by decide +kernel)
private theorem r59386 : OptReplay.Span certDb 59386 59387 :=
  OptReplay.advanceRup certDb 59386 [(7408,452), (59382,424), (59384,429), (59385,461), (7415,456), (3083,441), (47083,393), (7404,444), (7359,396), (1953,501), (47040,413), (7438,496), (14024,472), (2109,512)] (by decide +kernel)
private theorem r59387 : OptReplay.Span certDb 59387 59388 :=
  OptReplay.advanceRup certDb 59387 [(26481,385), (21378,258), (56044,489), (312,441), (56675,433), (7524,378), (21379,306), (19367,291), (427,299), (55988,283), (7296,34), (7305,42), (7291,26), (58941,3), (47162,123), (35839,512)] (by decide +kernel)
private theorem r59388 : OptReplay.Span certDb 59388 59389 :=
  OptReplay.advanceRup certDb 59388 [(59386,448), (277,465), (312,441), (26481,385), (7404,444), (21378,258), (54467,339), (7510,466), (21868,507), (59387,504), (58953,425), (7390,428), (59368,420), (325,512)] (by decide +kernel)
private theorem r59389 : OptReplay.Span certDb 59389 59390 :=
  OptReplay.advanceRup certDb 59389 [(7390,428), (40157,421), (59354,465), (59351,500), (98,397), (1949,461), (7359,392), (14002,384), (7415,456), (2140,497), (56309,512)] (by decide +kernel)
private theorem r59390 : OptReplay.Span certDb 59390 59391 :=
  OptReplay.advanceRup certDb 59390 [(200,481), (36508,441), (44134,457), (7430,484), (7404,444), (7415,460), (56403,512)] (by decide +kernel)
private theorem r59391 : OptReplay.Span certDb 59391 59392 :=
  OptReplay.advanceRup certDb 59391 [(56050,397), (7359,392), (2663,481), (7430,484), (37377,501), (56403,445), (7438,496), (7404,440), (2147,512)] (by decide +kernel)
private theorem r59392 : OptReplay.Span certDb 59392 59393 :=
  OptReplay.advanceRup certDb 59392 [(59349,420), (40157,512)] (by decide +kernel)
private theorem r59393 : OptReplay.Span certDb 59393 59394 :=
  OptReplay.advanceRup certDb 59393 [(7369,404), (59389,424), (59391,461), (7415,456), (57487,428), (276,465), (59392,512)] (by decide +kernel)
private theorem r59394 : OptReplay.Span certDb 59394 59395 :=
  OptReplay.advanceRup certDb 59394 [(166,489), (19347,384), (21858,433), (34897,481), (42958,512)] (by decide +kernel)
private theorem r59395 : OptReplay.Span certDb 59395 59396 :=
  OptReplay.advanceRup certDb 59395 [(47013,111), (1261,236), (49344,212), (57728,205), (7381,166), (922,191), (37002,87), (38590,103), (56063,71), (56611,39), (35967,150), (44986,31), (47592,133), (36405,137), (5496,193), (41271,176), (44779,145), (44778,185), (46813,201), (811,169), (803,225), (808,209), (59380,252), (786,221), (57757,14), (53548,141), (792,189), (57924,47), (6316,127), (31333,55), (59388,401), (7369,404), (59393,449), (7408,452), (36061,445), (36060,501), (7404,440), (7438,496), (59394,425), (7390,428), (40157,421), (59354,465), (59350,416), (35376,397), (14002,384), (362,393), (7359,512)] (by decide +kernel)
private theorem r59396 : OptReplay.Span certDb 59396 59397 :=
  OptReplay.advanceRup certDb 59396 [(47013,111), (1261,236), (49344,212), (7381,166), (922,191), (35967,150), (59338,78), (57728,205), (41797,23), (37002,87), (56063,71), (7272,6), (38590,103), (56611,39), (44986,31), (47592,133), (36405,137), (5496,193), (41271,176), (44779,145), (44778,185), (46813,201), (811,169), (803,225), (808,209), (59395,94), (40848,127), (49647,47), (6526,55), (8889,252), (33741,221), (17618,189), (53548,141), (59388,401), (7369,404), (59393,449), (7408,452), (36061,445), (36060,501), (7404,440), (7438,496), (59394,425), (7390,428), (40157,421), (59354,465), (59350,416), (35376,397), (14002,384), (362,393), (7359,512)] (by decide +kernel)
private theorem r59397 : OptReplay.Span certDb 59397 59398 :=
  OptReplay.advanceRup certDb 59397 [(56013,413), (36060,501), (40157,421), (35376,397), (26557,461), (7359,392), (7415,456), (48510,465), (42957,433), (28493,505), (50409,481), (14037,512)] (by decide +kernel)
private theorem r59398 : OptReplay.Span certDb 59398 59399 :=
  OptReplay.advanceRup certDb 59398 [(59397,429), (57487,460), (56050,397), (55968,485), (7359,392), (7430,480), (34670,456), (2094,512)] (by decide +kernel)
private theorem r59399 : OptReplay.Span certDb 59399 59400 :=
  OptReplay.advanceRup certDb 59399 [(7369,404), (7408,452), (36061,445), (36060,501), (56013,413), (7404,440), (7438,496), (59398,385), (7527,464), (41923,505), (48510,460), (14006,484), (55968,512)] (by decide +kernel)
private theorem r59400 : OptReplay.Span certDb 59400 59401 :=
  OptReplay.advanceRup certDb 59400 [(19274,441), (24279,392), (2140,512)] (by decide +kernel)
private theorem r59401 : OptReplay.Span certDb 59401 59402 :=
  OptReplay.advanceRup certDb 59401 [(56050,397), (40120,413), (7359,392), (42946,484), (2147,441), (56403,445), (7404,512)] (by decide +kernel)
private theorem r59402 : OptReplay.Span certDb 59402 59403 :=
  OptReplay.advanceRup certDb 59402 [(7438,496), (59401,461), (7415,456), (57487,428), (59347,420), (40157,512)] (by decide +kernel)
private theorem r59403 : OptReplay.Span certDb 59403 59404 :=
  OptReplay.advanceRup certDb 59403 [(59401,461), (2140,457), (7415,512)] (by decide +kernel)
private theorem r59404 : OptReplay.Span certDb 59404 59405 :=
  OptReplay.advanceRup certDb 59404 [(7415,456), (31282,445), (56309,385), (7404,440), (19274,512)] (by decide +kernel)
private theorem r59405 : OptReplay.Span certDb 59405 59406 :=
  OptReplay.advanceRup certDb 59405 [(803,225), (59402,500), (55995,413), (98,397), (7359,392), (59403,497), (59404,460), (37377,485), (7430,480), (200,385), (196,457), (2633,473), (42165,409), (16663,476), (39772,445), (34369,512)] (by decide +kernel)
private theorem r59406 : OptReplay.Span certDb 59406 59407 :=
  OptReplay.advanceRup certDb 59406 [(803,225), (7369,404), (59405,449), (7408,452), (59399,424), (36061,445), (36060,501), (7404,440), (7438,496), (59394,512)] (by decide +kernel)
private theorem r59407 : OptReplay.Span certDb 59407 59408 :=
  OptReplay.advanceRup certDb 59407 [(7408,452), (59384,429), (59385,461), (57487,405), (59366,421), (59377,512)] (by decide +kernel)
private theorem r59408 : OptReplay.Span certDb 59408 59409 :=
  OptReplay.advanceRup certDb 59408 [(46813,201), (44778,185), (44779,145), (59406,400), (811,169), (803,225), (808,209), (59407,448), (312,441), (26481,385), (59405,405), (58953,505), (7404,444), (59365,421), (56675,433), (59369,457), (7415,460), (59370,429), (55680,468), (56935,509), (59371,484), (31992,477), (57062,501), (7438,496), (14037,480), (31483,408), (2664,512)] (by decide +kernel)
private theorem r59409 : OptReplay.Span certDb 59409 59410 :=
  OptReplay.advanceRup certDb 59409 [(312,441), (123,433), (19393,512)] (by decide +kernel)
private theorem r59410 : OptReplay.Span certDb 59410 59411 :=
  OptReplay.advanceRup certDb 59410 [(1737,409), (181,413), (1901,397), (7359,392), (3079,457), (50018,473), (16663,512)] (by decide +kernel)
private theorem r59411 : OptReplay.Span certDb 59411 59412 :=
  OptReplay.advanceRup certDb 59411 [(277,465), (312,441), (56044,489), (57140,481), (7404,444), (7559,504), (7430,484), (59409,497), (7438,500), (1891,477), (59410,461), (23642,437), (19,509), (24644,468), (7415,456), (43652,413), (3079,393), (24979,473), (14024,512)] (by decide +kernel)
private theorem r59412 : OptReplay.Span certDb 59412 59413 :=
  OptReplay.advanceRup certDb 59412 [(7404,444), (59217,485), (1953,397), (7430,480), (7359,392), (2681,417), (50331,504), (31043,473), (7551,512)] (by decide +kernel)
private theorem r59413 : OptReplay.Span certDb 59413 59414 :=
  OptReplay.advanceRup certDb 59413 [(59217,485), (1953,397), (7430,480), (7359,392), (2652,457), (1741,505), (7415,460), (14006,412), (3013,512)] (by decide +kernel)
private theorem r59414 : OptReplay.Span certDb 59414 59415 :=
  OptReplay.advanceRup certDb 59414 [(35878,291), (427,299), (55988,283), (58910,50), (7296,34), (7305,42), (7291,26), (39795,123), (52758,82), (1181,512)] (by decide +kernel)
private theorem r59415 : OptReplay.Span certDb 59415 59416 :=
  OptReplay.advanceRup certDb 59415 [(36060,405), (7430,480), (53809,392), (2652,457), (1741,505), (7415,460), (14006,412), (56275,437), (42928,509), (34369,477), (258,469), (139,493), (48928,389), (290,397), (37762,75), (59414,379), (7524,506), (22389,458), (28597,418), (53609,491), (16854,499), (53602,474), (1260,106), (56927,512)] (by decide +kernel)
private theorem r59416 : OptReplay.Span certDb 59416 59417 :=
  OptReplay.advanceRup certDb 59416 [(7438,500), (36060,405), (59366,421), (59412,440), (40381,433), (19094,385), (21379,306), (21378,258), (59413,445), (59415,484), (26412,461), (25932,397), (7415,456), (7359,392), (2652,481), (47703,464), (58174,512)] (by decide +kernel)
private theorem r59417 : OptReplay.Span certDb 59417 59418 :=
  OptReplay.advanceRup certDb 59417 [(7359,396), (59412,440), (25932,485), (53809,481), (7430,512)] (by decide +kernel)
private theorem r59418 : OptReplay.Span certDb 59418 59419 :=
  OptReplay.advanceRup certDb 59418 [(7381,166), (922,191), (35967,150), (47013,111), (1261,236), (49344,212), (59338,78), (37002,87), (56611,39), (44986,31), (47592,133), (36405,137), (5496,193), (41271,176), (44779,145), (44778,185), (46813,201), (803,225), (57728,205), (59396,172), (56118,141), (873,189), (49548,221), (789,253), (55206,47), (59406,400), (59408,425), (59411,449), (7408,452), (59416,496), (121,465), (123,433), (125,393), (7558,456), (59417,501), (42958,480), (34717,385), (23608,512)] (by decide +kernel)
private theorem r59419 : OptReplay.Span certDb 59419 59420 :=
  OptReplay.advanceRup certDb 59419 [(47013,111), (1261,236), (41797,23), (7381,166), (35967,150), (922,191), (7443,248), (49344,212), (57405,197), (59338,78), (37002,87), (56063,71), (7272,6), (59418,228), (56106,253), (5974,173), (5848,141), (56929,221), (55000,94), (40848,127), (49647,47), (21632,512)] (by decide +kernel)
private theorem r59420 : OptReplay.Span certDb 59420 59421 :=
  OptReplay.advanceRup certDb 59420 [(47013,111), (1261,236), (7381,166), (35967,150), (59419,244), (5651,189), (42057,205), (1249,78), (44986,31), (37002,87), (58933,512)] (by decide +kernel)
private theorem r59421 : OptReplay.Span certDb 59421 59422 :=
  OptReplay.advanceRup certDb 59421 [(48790,172), (869,205), (873,189), (1249,78), (37002,87), (1252,212), (54976,229), (49548,221), (57612,512)] (by decide +kernel)
private theorem r59422 : OptReplay.Span certDb 59422 59423 :=
  OptReplay.advanceRup certDb 59422 [(47013,111), (1261,236), (41797,23), (7381,166), (35967,150), (922,191), (59421,164), (59420,180), (837,245), (980,205), (5476,253), (55675,173), (57273,141), (47084,221), (1249,78), (55000,94), (47540,39), (32527,127), (49647,47), (21632,512)] (by decide +kernel)
private theorem r59423 : OptReplay.Span certDb 59423 59424 :=
  OptReplay.advanceRup certDb 59423 [(7381,166), (41268,230), (817,247), (40421,207), (41271,176), (7443,248), (46813,201), (59060,159), (5929,215), (5778,239), (59262,149), (44778,185), (922,191), (7405,318), (511,367), (7435,232), (808,209), (7420,342), (4745,351), (14081,216), (36405,137), (5496,193), (35967,150), (59337,62), (47013,111), (1261,236), (59422,157), (1237,30), (45066,15), (55989,95), (44986,79), (50000,87), (34038,512)] (by decide +kernel)
private theorem r59424 : OptReplay.Span certDb 59424 59425 :=
  OptReplay.advanceRup certDb 59424 [(922,191), (1237,30), (57248,63), (1246,188), (35967,150), (829,141), (56910,213), (873,173), (5638,221), (1252,86), (35793,127), (39539,38), (21632,46), (56810,110), (1216,15), (6711,95), (8882,512)] (by decide +kernel)
private theorem r59425 : OptReplay.Span certDb 59425 59426 :=
  OptReplay.advanceRup certDb 59425 [(42901,476), (34779,413), (56027,469), (7376,408), (7419,464), (2821,473), (346,433), (56676,481), (42958,512)] (by decide +kernel)
private theorem r59426 : OptReplay.Span certDb 59426 59427 :=
  OptReplay.advanceRup certDb 59426 [(7390,428), (59425,453), (7408,448), (277,465), (312,441), (56044,489), (7419,468), (57140,481), (7559,504), (41778,405), (260,461), (7430,484), (41741,493), (16715,456), (33874,421), (56544,433), (14037,512)] (by decide +kernel)
private theorem r59427 : OptReplay.Span certDb 59427 59428 :=
  OptReplay.advanceRup certDb 59427 [(52048,453), (7430,484), (56743,473), (56672,461), (14047,444), (16715,492), (2262,512)] (by decide +kernel)
private theorem r59428 : OptReplay.Span certDb 59428 59429 :=
  OptReplay.advanceRup certDb 59428 [(277,465), (56044,489), (58953,505), (7419,468), (56675,433), (59369,457), (41778,405), (50023,417), (7380,420), (59427,480), (50021,472), (2664,409), (40370,444), (7376,412), (26812,497), (323,437), (2576,485), (16686,512)] (by decide +kernel)
private theorem r59429 : OptReplay.Span certDb 59429 59430 :=
  OptReplay.advanceRup certDb 59429 [(49552,493), (41778,405), (52048,421), (7542,396), (7380,416), (56515,413), (58297,409), (7376,512)] (by decide +kernel)
private theorem r59430 : OptReplay.Span certDb 59430 59431 :=
  OptReplay.advanceRup certDb 59430 [(7380,420), (16686,436), (52058,512)] (by decide +kernel)
private theorem r59431 : OptReplay.Span certDb 59431 59432 :=
  OptReplay.advanceRup certDb 59431 [(59428,449), (7408,452), (49552,493), (59425,429), (59429,469), (7419,464), (56557,477), (7572,508), (280,433), (121,497), (38001,413), (49051,485), (7376,408), (59430,416), (58297,512)] (by decide +kernel)
private theorem r59432 : OptReplay.Span certDb 59432 59433 :=
  OptReplay.advanceRup certDb 59432 [(59426,424), (59431,512)] (by decide +kernel)
private theorem r59433 : OptReplay.Span certDb 59433 59434 :=
  OptReplay.advanceRup certDb 59433 [(279,433), (7408,452), (47031,497), (56013,413), (42958,480), (7376,408), (32147,512)] (by decide +kernel)
private theorem r59434 : OptReplay.Span certDb 59434 59435 :=
  OptReplay.advanceRup certDb 59434 [(59433,448), (2959,417), (7380,420), (56640,489), (56108,508), (49975,397), (14014,512)] (by decide +kernel)
private theorem r59435 : OptReplay.Span certDb 59435 59436 :=
  OptReplay.advanceRup certDb 59435 [(7380,416), (52835,505), (44742,481), (52020,433), (14037,512)] (by decide +kernel)
private theorem r59436 : OptReplay.Span certDb 59436 59437 :=
  OptReplay.advanceRup certDb 59436 [(59432,401), (7369,404), (41778,469), (7419,464), (59434,425), (7390,428), (40157,421), (59435,449), (7408,452), (49552,493), (36061,445), (56013,413), (42901,476), (35376,397), (57337,411), (3119,437), (26557,461), (35993,509), (1236,26), (36014,114), (36015,442), (52242,123), (36016,59), (7345,378), (24864,75), (7324,330), (57141,3), (1248,458), (7267,258), (21322,82), (44186,106), (37338,307), (42121,99), (49149,512)] (by decide +kernel)
private theorem r59437 : OptReplay.Span certDb 59437 59438 :=
  OptReplay.advanceRup certDb 59437 [(41778,469), (36060,453), (55995,413), (86,493), (7419,464), (7408,448), (7376,408), (52835,505), (278,385), (2644,481), (2962,393), (21378,258), (7430,484), (43646,433), (89,421), (21379,306), (7380,416), (35186,441), (57978,442), (24895,115), (7342,370), (35372,379), (49144,267), (7524,506), (7460,394), (31446,512)] (by decide +kernel)
private theorem r59438 : OptReplay.Span certDb 59438 59439 :=
  OptReplay.advanceRup certDb 59438 [(44742,481), (3150,409), (7430,484), (7376,412), (43652,512)] (by decide +kernel)
private theorem r59439 : OptReplay.Span certDb 59439 59440 :=
  OptReplay.advanceRup certDb 59439 [(277,465), (7419,468), (59438,417), (7380,420), (52048,453), (45496,445), (89,485), (28635,429), (59268,392), (7430,480), (7390,424), (2663,512)] (by decide +kernel)
private theorem r59440 : OptReplay.Span certDb 59440 59441 :=
  OptReplay.advanceRup certDb 59440 [(52048,469), (89,485), (7419,464), (56553,461), (7430,480), (59305,408), (56676,472), (2821,512)] (by decide +kernel)
private theorem r59441 : OptReplay.Span certDb 59441 59442 :=
  OptReplay.advanceRup certDb 59441 [(7408,452), (2966,441), (2648,481), (7430,484), (56288,477), (55968,461), (59217,445), (59305,408), (52942,472), (2821,512)] (by decide +kernel)
private theorem r59442 : OptReplay.Span certDb 59442 59443 :=
  OptReplay.advanceRup certDb 59442 [(7330,86), (1264,244), (922,191), (1246,188), (52303,253), (924,143), (57948,165), (16464,140), (48965,181), (53415,173), (834,221), (53551,197), (21632,46), (1169,79), (1172,55), (38700,71), (1249,204), (33127,213), (48457,229), (59436,500), (59437,405), (7369,400), (59439,449), (7408,452), (59440,421), (7380,416), (59441,465), (7419,468), (36692,445), (258,461), (49791,485), (46899,425), (14071,488), (7430,480), (22997,512)] (by decide +kernel)
private theorem r59443 : OptReplay.Span certDb 59443 59444 :=
  OptReplay.advanceRup certDb 59443 [(7369,400), (36692,445), (258,461), (49791,485), (46899,425), (14071,488), (7430,480), (22997,512)] (by decide +kernel)
private theorem r59444 : OptReplay.Span certDb 59444 59445 :=
  OptReplay.advanceRup certDb 59444 [(7369,400), (7408,452), (59440,421), (7380,416), (59443,469), (7419,464), (2648,481), (58174,393), (7430,484), (7359,396), (25932,512)] (by decide +kernel)
private theorem r59445 : OptReplay.Span certDb 59445 59446 :=
  OptReplay.advanceRup certDb 59445 [(59437,405), (7369,400), (59444,448), (277,465), (7419,468), (59438,417), (7380,420), (52048,453), (45496,445), (89,485), (59268,392), (14047,472), (7430,480), (2633,512)] (by decide +kernel)
private theorem r59446 : OptReplay.Span certDb 59446 59447 :=
  OptReplay.advanceRup certDb 59446 [(277,465), (312,441), (26481,385), (56044,489), (57140,481), (7419,468), (21378,258), (7559,504), (41778,405), (54467,339), (1737,409), (7510,466), (45486,379), (21868,507), (7345,122), (59108,18), (43463,67), (7319,322), (569,355), (59191,90), (19874,282), (43000,51), (44662,307), (7312,512)] (by decide +kernel)
private theorem r59447 : OptReplay.Span certDb 59447 59448 :=
  OptReplay.advanceRup certDb 59447 [(49552,493), (7542,396), (56515,413), (59208,421), (7376,408), (7380,416), (2856,473), (346,433), (56676,481), (14037,512)] (by decide +kernel)
private theorem r59448 : OptReplay.Span certDb 59448 59449 :=
  OptReplay.advanceRup certDb 59448 [(59431,425), (59446,449), (7408,452), (59425,429), (59447,404), (56013,413), (57487,460), (7376,408), (56050,397), (369,393), (7359,512)] (by decide +kernel)
private theorem r59449 : OptReplay.Span certDb 59449 59450 :=
  OptReplay.advanceRup certDb 59449 [(7359,392), (14014,488), (35658,433), (2459,441), (49988,481), (42958,512)] (by decide +kernel)
private theorem r59450 : OptReplay.Span certDb 59450 59451 :=
  OptReplay.advanceRup certDb 59450 [(56013,413), (7376,408), (59449,396), (39768,477), (35687,421), (27675,508), (56751,512)] (by decide +kernel)
private theorem r59451 : OptReplay.Span certDb 59451 59452 :=
  OptReplay.advanceRup certDb 59451 [(1261,110), (47757,127), (56024,23), (37795,103), (1264,244), (922,191), (57248,63), (1246,188), (52303,253), (34916,7), (7330,86), (39539,38), (59442,14), (56204,55), (7070,79), (37347,71), (56025,47), (37313,172), (33393,221), (1249,204), (57930,197), (32915,229), (42470,213), (33418,181), (42463,165), (53415,141), (59445,501), (59448,401), (7369,404), (41778,469), (7419,464), (59450,453), (7408,448), (59435,420), (46489,413), (35687,397), (7376,408), (7359,392), (2962,512)] (by decide +kernel)
private theorem r59452 : OptReplay.Span certDb 59452 59453 :=
  OptReplay.advanceRup certDb 59452 [(1264,244), (59262,149), (41269,174), (35967,150), (922,191), (1237,30), (57248,63), (1246,188), (52303,253), (59424,237), (1261,110), (56024,23), (59451,94), (46560,15), (57369,7), (46559,71), (52837,55), (37796,38), (52194,46), (56033,512)] (by decide +kernel)
private theorem r59453 : OptReplay.Span certDb 59453 59454 :=
  OptReplay.advanceRup certDb 59453 [(1261,110), (1264,244), (934,221), (5690,213), (56482,165), (1252,86), (35467,23), (52019,79), (1249,204), (41316,46), (982,141), (56025,15), (16464,512)] (by decide +kernel)
private theorem r59454 : OptReplay.Span certDb 59454 59455 :=
  OptReplay.advanceRup certDb 59454 [(2644,481), (2962,393), (43646,433), (7359,396), (14037,420), (35687,512)] (by decide +kernel)
private theorem r59455 : OptReplay.Span certDb 59455 59456 :=
  OptReplay.advanceRup certDb 59455 [(59454,409), (32710,417), (33470,392), (7380,420), (2432,489), (35687,397), (14014,512)] (by decide +kernel)
private theorem r59456 : OptReplay.Span certDb 59456 59457 :=
  OptReplay.advanceRup certDb 59456 [(7369,404), (41778,469), (7419,464), (47352,389), (7359,392), (14014,488), (56485,385), (25231,505), (56549,417), (16650,452), (7380,420), (56013,413), (182,485), (14006,512)] (by decide +kernel)
private theorem r59457 : OptReplay.Span certDb 59457 59458 :=
  OptReplay.advanceRup certDb 59457 [(7369,404), (41778,469), (7419,464), (47352,389), (59456,396), (35687,421), (7380,416), (56715,428), (27448,385), (35376,453), (16650,512)] (by decide +kernel)
private theorem r59458 : OptReplay.Span certDb 59458 59459 :=
  OptReplay.advanceRup certDb 59458 [(7369,404), (41778,469), (7419,464), (47352,389), (35687,421), (35665,445), (56715,428), (7404,440), (35376,453), (42273,457), (16650,384), (56539,512)] (by decide +kernel)
private theorem r59459 : OptReplay.Span certDb 59459 59460 :=
  OptReplay.advanceRup certDb 59459 [(7369,404), (41778,469), (47352,389), (7419,464), (59455,449), (59457,408), (59458,397), (7359,392), (14014,488), (59449,453), (56485,385), (16650,512)] (by decide +kernel)
private theorem r59460 : OptReplay.Span certDb 59460 59461 :=
  OptReplay.advanceRup certDb 59460 [(346,433), (41934,441), (2821,473), (40238,488), (56676,481), (7551,416), (7430,484), (14037,420), (24974,461), (2576,413), (45796,512)] (by decide +kernel)
private theorem r59461 : OptReplay.Span certDb 59461 59462 :=
  OptReplay.advanceRup certDb 59461 [(369,393), (41934,441), (346,433), (370,385), (7359,396), (7404,444), (35665,405), (59460,465), (7419,468), (22898,489), (14004,452), (52048,421), (42958,480), (7380,416), (198,457), (22543,512)] (by decide +kernel)
private theorem r59462 : OptReplay.Span certDb 59462 59463 :=
  OptReplay.advanceRup certDb 59462 [(7419,468), (41778,405), (48799,385), (201,433), (2681,393), (21378,258), (45864,461), (14004,452), (57978,442), (54467,339), (7510,466), (59030,403), (25946,451), (1233,18), (53739,418), (19933,459), (48865,114), (1248,74), (50041,512)] (by decide +kernel)
private theorem r59463 : OptReplay.Span certDb 59463 59464 :=
  OptReplay.advanceRup certDb 59463 [(7419,468), (41778,405), (7566,456), (14037,432), (47444,473), (3088,385), (3087,393), (45864,461), (14004,452), (7359,396), (14024,412), (56515,512)] (by decide +kernel)
private theorem r59464 : OptReplay.Span certDb 59464 59465 :=
  OptReplay.advanceRup certDb 59464 [(7419,468), (41778,405), (7380,416), (59463,480), (48799,385), (2681,393), (45864,461), (14004,452), (7359,396), (49552,493), (35376,429), (56515,413), (47528,509), (14024,472), (7563,444), (25621,441), (59462,512)] (by decide +kernel)
private theorem r59465 : OptReplay.Span certDb 59465 59466 :=
  OptReplay.advanceRup certDb 59465 [(427,299), (37338,331), (35878,291), (7305,42), (7324,74), (7296,34), (56441,512)] (by decide +kernel)
private theorem r59466 : OptReplay.Span certDb 59466 59467 :=
  OptReplay.advanceRup certDb 59466 [(49975,509), (31451,461), (350,429), (7419,468), (41778,405), (57357,484), (2576,413), (57351,499), (2262,493), (14024,472), (1263,114), (56516,505), (57179,507), (7524,378), (59465,259), (7267,2), (37808,67), (48709,19), (7319,322), (1233,402), (54482,339), (59125,27), (7510,466), (1236,410), (59233,75), (50212,419), (27421,512)] (by decide +kernel)
private theorem r59467 : OptReplay.Span certDb 59467 59468 :=
  OptReplay.advanceRup certDb 59467 [(7419,468), (41778,405), (59464,420), (52048,453), (14004,384), (27380,393), (23194,433), (7359,396), (21379,306), (59466,445), (7404,440), (45020,417), (42327,456), (14047,472), (39209,512)] (by decide +kernel)
private theorem r59468 : OptReplay.Span certDb 59468 59469 :=
  OptReplay.advanceRup certDb 59468 [(22862,385), (14004,452), (42958,480), (34711,421), (2413,417), (7380,512)] (by decide +kernel)
private theorem r59469 : OptReplay.Span certDb 59469 59470 :=
  OptReplay.advanceRup certDb 59469 [(59461,409), (7419,468), (41778,405), (59467,488), (169,393), (27702,441), (7359,396), (7404,444), (59468,432), (44829,457), (56155,425), (22865,384), (34599,417), (56582,505), (49395,481), (7380,420), (7430,484), (350,429), (31451,461), (2576,413), (57351,499), (2262,493), (1263,114), (57179,507), (25639,259), (7524,378), (7267,2), (37808,67), (48709,19), (7319,322), (1233,402), (54482,339), (59125,27), (7510,466), (1236,410), (59233,75), (50212,419), (27421,512)] (by decide +kernel)
private theorem r59470 : OptReplay.Span certDb 59470 59471 :=
  OptReplay.advanceRup certDb 59470 [(325,429), (121,497), (280,433), (7551,472), (31148,457), (62,505), (2823,393), (7359,396), (57351,499), (52095,493), (1263,114), (57179,507), (59465,379), (7524,512)] (by decide +kernel)
private theorem r59471 : OptReplay.Span certDb 59471 59472 :=
  OptReplay.advanceRup certDb 59471 [(59470,416), (2648,481), (58174,393), (7430,484), (7566,456), (2576,413), (31148,473), (14024,512)] (by decide +kernel)
private theorem r59472 : OptReplay.Span certDb 59472 59473 :=
  OptReplay.advanceRup certDb 59472 [(121,497), (280,433), (7387,196), (7404,444), (34711,453), (59471,460), (48525,508), (24974,485), (40733,437), (7430,480), (16686,416), (2648,512)] (by decide +kernel)
private theorem r59473 : OptReplay.Span certDb 59473 59474 :=
  OptReplay.advanceRup certDb 59473 [(31451,397), (57174,413), (24974,485), (14006,512)] (by decide +kernel)
private theorem r59474 : OptReplay.Span certDb 59474 59475 :=
  OptReplay.advanceRup certDb 59474 [(57357,397), (53378,512)] (by decide +kernel)
private theorem r59475 : OptReplay.Span certDb 59475 59476 :=
  OptReplay.advanceRup certDb 59475 [(45711,389), (27696,385), (34711,453), (325,429), (25132,477), (59473,461), (57487,405), (23601,509), (7533,468), (59474,484), (184,437), (2262,493), (2576,413), (52787,114), (36874,499), (57179,507), (59465,379), (7524,512)] (by decide +kernel)
private theorem r59476 : OptReplay.Span certDb 59476 59477 :=
  OptReplay.advanceRup certDb 59476 [(121,497), (280,433), (59472,440), (56614,392), (2812,473), (2966,417), (1741,505), (59475,445), (14047,452), (59430,484), (182,512)] (by decide +kernel)
private theorem r59477 : OptReplay.Span certDb 59477 59478 :=
  OptReplay.advanceRup certDb 59477 [(59461,409), (59469,464), (280,433), (27696,385), (22894,489), (21379,306), (21378,258), (59476,421), (7380,416), (14037,480), (2648,512)] (by decide +kernel)
private theorem r59478 : OptReplay.Span certDb 59478 59479 :=
  OptReplay.advanceRup certDb 59478 [(59459,400), (59477,448), (277,465), (312,441), (26481,385), (59446,424), (7419,468), (7404,444), (58953,505), (41778,405), (59369,457), (14004,452), (50023,417), (34711,421), (7380,512)] (by decide +kernel)
private theorem r59479 : OptReplay.Span certDb 59479 59480 :=
  OptReplay.advanceRup certDb 59479 [(36692,445), (56869,397), (7404,440), (7359,392), (47703,512)] (by decide +kernel)
private theorem r59480 : OptReplay.Span certDb 59480 59481 :=
  OptReplay.advanceRup certDb 59480 [(7419,468), (41778,405), (27224,477), (21,509), (59479,453), (14004,384), (27380,393), (7359,396), (57063,461), (56051,421), (87,493), (7380,416), (7555,444), (56993,413), (51991,504), (14024,472), (36903,512)] (by decide +kernel)
private theorem r59481 : OptReplay.Span certDb 59481 59482 :=
  OptReplay.advanceRup certDb 59481 [(58174,393), (7430,484), (7359,396), (1901,461), (1910,413), (14024,472), (34725,424), (56743,512)] (by decide +kernel)
private theorem r59482 : OptReplay.Span certDb 59482 59483 :=
  OptReplay.advanceRup certDb 59482 [(59480,464), (280,433), (27696,385), (21379,306), (21378,258), (59481,480), (2648,417), (7380,420), (45496,445), (89,485), (56051,397), (7404,440), (7359,392), (2812,473), (1741,505), (14047,452), (14006,412), (36060,405), (52048,469), (1950,461), (40172,493), (49780,115), (7342,370), (35372,379), (31812,291), (4062,299), (7345,122), (7296,34), (7305,42), (47162,512)] (by decide +kernel)
private theorem r59483 : OptReplay.Span certDb 59483 59484 :=
  OptReplay.advanceRup certDb 59483 [(7380,420), (45496,445), (89,485), (14047,472), (49221,385), (14006,504), (62,512)] (by decide +kernel)
private theorem r59484 : OptReplay.Span certDb 59484 59485 :=
  OptReplay.advanceRup certDb 59484 [(1264,244), (41271,176), (44779,145), (44778,185), (46813,201), (803,225), (808,209), (1261,110), (59453,189), (1246,62), (45839,79), (1050,127), (28772,71), (57402,7), (44270,47), (1114,23), (57248,31), (57380,253), (1249,204), (7272,86), (8889,172), (32915,229), (56664,39), (982,141), (980,181), (929,221), (52073,165), (37117,95), (959,213), (57998,133), (59478,500), (59482,401), (7369,404), (41778,469), (36060,453), (55995,413), (98,397), (7419,464), (7359,392), (59483,416), (2961,449), (362,385), (46537,433), (16650,388), (56014,444), (1906,485), (42165,409), (14006,504), (7546,440), (23597,512)] (by decide +kernel)
private theorem r59485 : OptReplay.Span certDb 59485 59486 :=
  OptReplay.advanceRup certDb 59485 [(59482,401), (7369,404), (41778,469), (41775,413), (36060,453), (98,397), (7359,392), (59483,416), (2961,449), (362,385), (46537,433), (42620,425), (2949,457), (16650,388), (48519,428), (56043,512)] (by decide +kernel)
private theorem r59486 : OptReplay.Span certDb 59486 59487 :=
  OptReplay.advanceRup certDb 59486 [(58174,480), (2648,512)] (by decide +kernel)
private theorem r59487 : OptReplay.Span certDb 59487 59488 :=
  OptReplay.advanceRup certDb 59487 [(2961,449), (362,385), (46537,433), (42620,425), (2949,457), (7415,460), (59486,401), (7369,404), (41778,469), (47352,389), (48519,428), (16650,452), (40157,421), (26557,512)] (by decide +kernel)
private theorem r59488 : OptReplay.Span certDb 59488 59489 :=
  OptReplay.advanceRup certDb 59488 [(7380,420), (49552,493), (222,477), (52048,469), (182,485), (7542,404), (56387,460), (56518,413), (7430,480), (14006,504), (56,497), (1676,449), (38893,433), (59430,512)] (by decide +kernel)
private theorem r59489 : OptReplay.Span certDb 59489 59490 :=
  OptReplay.advanceRup certDb 59489 [(16650,400), (280,433), (2823,473), (58174,480), (48521,456), (7551,440), (2652,512)] (by decide +kernel)
private theorem r59490 : OptReplay.Span certDb 59490 59491 :=
  OptReplay.advanceRup certDb 59490 [(59487,417), (7380,420), (45711,389), (26549,404), (31661,508), (41775,413), (40157,429), (59339,425), (59489,448), (24984,457), (59454,409), (47427,473), (14047,444), (16663,476), (23624,512)] (by decide +kernel)
private theorem r59491 : OptReplay.Span certDb 59491 59492 :=
  OptReplay.advanceRup certDb 59491 [(59487,417), (7380,420), (59488,453), (59490,468), (41778,405), (7369,400), (7542,492), (2823,473), (34571,412), (14047,444), (40191,461), (224,477), (2576,485), (53378,512)] (by decide +kernel)
private theorem r59492 : OptReplay.Span certDb 59492 59493 :=
  OptReplay.advanceRup certDb 59492 [(278,449), (27696,401), (28493,505), (56485,489), (7369,404), (57618,433), (41778,469), (40157,429), (34629,480), (55680,456), (2091,497), (32221,512)] (by decide +kernel)
private theorem r59493 : OptReplay.Span certDb 59493 59494 :=
  OptReplay.advanceRup certDb 59493 [(59487,417), (7380,420), (59492,385), (59491,396), (35687,405), (31451,461), (7369,400), (7415,456), (277,449), (2823,473), (58174,480), (2652,441), (7551,512)] (by decide +kernel)
private theorem r59494 : OptReplay.Span certDb 59494 59495 :=
  OptReplay.advanceRup certDb 59494 [(7359,396), (7380,420), (25526,505), (35687,405), (31451,461), (7369,400), (7415,456), (277,449), (59461,409), (50413,424), (276,512)] (by decide +kernel)
private theorem r59495 : OptReplay.Span certDb 59495 59496 :=
  OptReplay.advanceRup certDb 59495 [(280,433), (277,449), (2966,441), (2648,481), (59461,409), (22894,489), (7404,444), (7430,484), (14037,420), (7566,456), (24974,461), (2576,413), (31148,473), (14024,512)] (by decide +kernel)
private theorem r59496 : OptReplay.Span certDb 59496 59497 :=
  OptReplay.advanceRup certDb 59496 [(47592,133), (1264,244), (777,253), (827,229), (829,141), (48790,172), (39858,213), (869,205), (873,189), (40610,181), (1252,86), (1249,78), (1246,62), (47113,221), (1169,47), (48800,127), (46213,39), (59485,501), (59493,393), (7359,396), (59494,416), (59495,401), (7369,404), (41775,413), (56050,461), (14024,472), (7415,456), (31148,512)] (by decide +kernel)
private theorem r59497 : OptReplay.Span certDb 59497 59498 :=
  OptReplay.advanceRup certDb 59497 [(5651,189), (42057,205), (1246,62), (1249,78), (57248,31), (57780,23), (23484,47), (58933,86), (17620,126), (48800,512)] (by decide +kernel)
private theorem r59498 : OptReplay.Span certDb 59498 59499 :=
  OptReplay.advanceRup certDb 59498 [(59480,501), (7419,468), (41778,405), (39209,385), (25621,441), (244,449), (2428,489), (14004,452), (7404,444), (59464,420), (34711,512)] (by decide +kernel)
private theorem r59499 : OptReplay.Span certDb 59499 59500 :=
  OptReplay.advanceRup certDb 59499 [(56515,453), (14004,384), (45020,441), (48799,481), (3088,433), (7404,444), (7430,484), (14037,420), (22497,492), (2263,512)] (by decide +kernel)
private theorem r59500 : OptReplay.Span certDb 59500 59501 :=
  OptReplay.advanceRup certDb 59500 [(7359,396), (59480,501), (7419,468), (41778,405), (59498,473), (59499,413), (14024,460), (45864,384), (31451,421), (48799,481), (3088,433), (14037,512)] (by decide +kernel)
private theorem r59501 : OptReplay.Span certDb 59501 59502 :=
  OptReplay.advanceRup certDb 59501 [(59500,457), (7415,460), (34599,385), (45864,512)] (by decide +kernel)
private theorem r59502 : OptReplay.Span certDb 59502 59503 :=
  OptReplay.advanceRup certDb 59502 [(7419,468), (41778,405), (7359,396), (59501,417), (7380,420), (31451,461), (59208,453), (7415,456), (14004,384), (39209,473), (14047,444), (14024,412), (19952,484), (22497,492), (2263,512)] (by decide +kernel)
private theorem r59503 : OptReplay.Span certDb 59503 59504 :=
  OptReplay.advanceRup certDb 59503 [(1264,244), (829,141), (827,229), (47592,133), (59497,165), (48790,172), (39858,213), (59496,465), (869,205), (873,189), (40610,181), (1252,86), (7419,468), (1249,78), (1246,62), (47113,221), (1167,71), (1169,47), (48800,127), (41778,405), (7369,400), (59480,501), (59502,392), (47703,441), (27380,385), (169,489), (7404,444), (45864,461), (14004,452), (7415,456), (34711,421), (3079,449), (59464,512)] (by decide +kernel)
private theorem r59504 : OptReplay.Span certDb 59504 59505 :=
  OptReplay.advanceRup certDb 59504 [(57402,7), (24308,512)] (by decide +kernel)
private theorem r59505 : OptReplay.Span certDb 59505 59506 :=
  OptReplay.advanceRup certDb 59505 [(59057,128), (59055,255), (59049,241), (24055,305), (49385,383), (39261,311), (41271,176), (4538,335), (4549,327), (56808,295), (460,375), (743,287), (755,263), (29814,345), (656,337), (539,361), (677,265), (41268,230), (59058,257), (59059,280), (56198,289), (24982,320), (24277,368), (5193,273), (56752,377), (56499,313), (7381,166), (7443,248), (817,247), (40421,207), (808,209), (803,225), (811,169), (46813,201), (44778,185), (44779,145), (59060,159), (59259,222), (924,143), (922,191), (5929,215), (5778,239), (35967,150), (7405,318), (7420,342), (511,367), (5256,303), (4745,351), (7435,232), (14081,216), (5496,193), (36405,137), (59262,149), (59423,119), (1264,244), (59452,156), (59503,237), (1261,110), (59484,54), (56083,71), (34737,15), (56798,127), (59504,63), (1246,188), (934,221), (5690,213), (42109,94), (1252,86), (6974,31), (58821,7), (33941,512)] (by decide +kernel)
private theorem r59506 : OptReplay.Span certDb 59506 59507 :=
  OptReplay.advanceRup certDb 59506 [(59055,255), (59049,241), (24055,305), (49385,383), (39261,311), (41271,176), (4549,327), (460,375), (743,287), (656,337), (539,361), (59057,128), (59505,160), (48787,201), (996,193), (57294,249), (7443,376), (443,313), (445,257), (56680,272), (34719,369), (5193,281), (3725,321), (7377,158), (59059,231), (7409,198), (59037,512)] (by decide +kernel)
private theorem r59507 : OptReplay.Span certDb 59507 59508 :=
  OptReplay.advanceRup certDb 59507 [(24055,305), (49385,383), (39261,311), (41271,176), (59506,152), (912,225), (984,201), (59055,255), (59049,241), (4549,327), (56808,295), (755,263), (29814,345), (656,337), (539,361), (677,265), (7410,232), (45609,137), (56870,249), (7443,376), (443,313), (445,257), (56680,272), (41299,128), (34719,369), (5193,281), (3725,321), (59036,151), (7409,198), (56053,158), (55897,231), (59037,512)] (by decide +kernel)
private theorem r59508 : OptReplay.Span certDb 59508 59509 :=
  OptReplay.advanceRup certDb 59508 [(41299,256), (737,289), (7381,166), (891,199), (49488,191), (5959,151), (45797,223), (49964,342), (7427,350), (16695,318), (4745,512)] (by decide +kernel)
private theorem r59509 : OptReplay.Span certDb 59509 59510 :=
  OptReplay.advanceRup certDb 59509 [(755,263), (38537,129), (41299,256), (737,289), (49385,383), (39261,311), (56808,295), (49964,342), (41280,190), (57292,318), (4745,351), (50040,512)] (by decide +kernel)
private theorem r59510 : OptReplay.Span certDb 59510 59511 :=
  OptReplay.advanceRup certDb 59510 [(29814,345), (656,337), (539,361), (24055,305), (755,263), (460,375), (49385,383), (56808,295), (4549,327), (39261,311), (41271,176), (59049,241), (59055,255), (59506,152), (1012,185), (56939,169), (59507,192), (38537,129), (6092,217), (6201,161), (40340,233), (41299,256), (41268,230), (7393,248), (29419,321), (445,377), (737,289), (33577,312), (55104,209), (7381,166), (891,199), (59508,159), (59509,150), (5792,239), (5956,191), (48998,215), (7435,366), (48668,342), (14081,350), (56819,512)] (by decide +kernel)
private theorem r59511 : OptReplay.Span certDb 59511 59512 :=
  OptReplay.advanceRup certDb 59511 [(49959,143), (806,217), (7381,166), (40421,207), (5792,239), (5956,191), (7368,222), (48998,215), (7435,366), (48668,342), (50219,263), (38967,351), (32522,375), (14081,512)] (by decide +kernel)
private theorem r59512 : OptReplay.Span certDb 59512 59513 :=
  OptReplay.advanceRup certDb 59512 [(49959,143), (810,185), (40524,318), (59511,294), (42421,367), (41989,303), (739,263), (7435,238), (13994,166), (5792,512)] (by decide +kernel)
private theorem r59513 : OptReplay.Span certDb 59513 59514 :=
  OptReplay.advanceRup certDb 59513 [(806,217), (1021,145), (6201,161), (5557,169), (7370,150), (35210,233), (39049,241), (59512,158), (5959,167), (5793,239), (7381,294), (7435,366), (35436,512)] (by decide +kernel)
private theorem r59514 : OptReplay.Span certDb 59514 59515 :=
  OptReplay.advanceRup certDb 59514 [(806,217), (59513,177), (53884,137), (41271,310), (56889,233), (552,295), (39422,351), (44102,263), (21481,367), (7427,222), (7435,238), (48646,151), (5779,159), (36751,512)] (by decide +kernel)
private theorem r59515 : OptReplay.Span certDb 59515 59516 :=
  OptReplay.advanceRup certDb 59515 [(5541,209), (806,217), (41271,310), (39422,351), (7427,222), (56938,151), (7370,144), (5561,169), (56679,201), (7392,512)] (by decide +kernel)
private theorem r59516 : OptReplay.Span certDb 59516 59517 :=
  OptReplay.advanceRup certDb 59516 [(806,217), (59515,176), (1021,145), (6201,161), (5557,169), (7370,150), (39049,241), (56938,223), (7427,350), (26600,295), (22272,375), (41268,512)] (by decide +kernel)
private theorem r59517 : OptReplay.Span certDb 59517 59518 :=
  OptReplay.advanceRup certDb 59517 [(656,337), (29814,345), (445,377), (33577,312), (23674,368), (56202,281), (5283,273), (737,289), (29419,321), (59510,279), (539,361), (677,265), (24055,305), (7443,248), (59516,230), (59513,177), (59514,326), (41271,310), (45557,512)] (by decide +kernel)
private theorem r59518 : OptReplay.Span certDb 59518 59519 :=
  OptReplay.advanceRup certDb 59518 [(39422,351), (44102,263), (21481,367), (7427,216), (7435,232), (943,161), (5904,169), (40340,512)] (by decide +kernel)
private theorem r59519 : OptReplay.Span certDb 59519 59520 :=
  OptReplay.advanceRup certDb 59519 [(763,239), (42847,223), (766,159), (59518,311), (41271,176), (1021,145), (1012,185), (6092,217), (6201,161), (40524,318), (7427,350), (35210,233), (22816,367), (7435,512)] (by decide +kernel)
private theorem r59520 : OptReplay.Span certDb 59520 59521 :=
  OptReplay.advanceRup certDb 59520 [(6092,217), (6201,161), (35210,233), (26600,295), (22272,375), (45048,263), (41268,240), (38967,367), (56157,137), (7435,238), (53553,249), (5820,159), (13998,512)] (by decide +kernel)
private theorem r59521 : OptReplay.Span certDb 59521 59522 :=
  OptReplay.advanceRup certDb 59521 [(6092,217), (6201,161), (35210,233), (54563,150), (49275,206), (59520,351), (7427,222), (770,159), (42061,239), (7435,366), (32522,375), (49976,263), (35436,295), (41268,240), (13998,248), (39049,168), (5557,512)] (by decide +kernel)
private theorem r59522 : OptReplay.Span certDb 59522 59523 :=
  OptReplay.advanceRup certDb 59522 [(49275,206), (984,201), (912,225), (6092,217), (6201,161), (35210,233), (59521,310), (58564,335), (39422,351), (44102,263), (48723,223), (7427,512)] (by decide +kernel)
private theorem r59523 : OptReplay.Span certDb 59523 59524 :=
  OptReplay.advanceRup certDb 59523 [(42061,223), (5820,159), (7427,216), (13998,248), (806,512)] (by decide +kernel)
private theorem r59524 : OptReplay.Span certDb 59524 59525 :=
  OptReplay.advanceRup certDb 59524 [(59510,279), (29814,345), (656,337), (539,361), (24055,305), (29419,321), (445,377), (33577,312), (56202,281), (23674,368), (59517,254), (49275,206), (54563,150), (59519,231), (59522,177), (41271,310), (39422,351), (44102,263), (21481,367), (59523,239), (7435,232), (59518,222), (50132,137), (770,159), (13998,248), (56889,512)] (by decide +kernel)
private theorem r59525 : OptReplay.Span certDb 59525 59526 :=
  OptReplay.advanceRup certDb 59525 [(539,361), (677,265), (24055,305), (54501,287), (44102,311), (46466,342), (45048,351), (7475,318), (41271,176), (49976,367), (1021,145), (6092,217), (6201,161), (7427,222), (35210,233), (7435,238), (36328,247), (37408,143), (14026,368), (34719,273), (25254,289), (7370,150), (50219,512)] (by decide +kernel)
private theorem r59526 : OptReplay.Span certDb 59526 59527 :=
  OptReplay.advanceRup certDb 59526 [(29814,345), (59510,279), (59525,263), (59524,257), (41299,512)] (by decide +kernel)
private theorem r59527 : OptReplay.Span certDb 59527 59528 :=
  OptReplay.advanceRup certDb 59527 [(29814,345), (59510,279), (59525,263), (539,361), (677,265), (24055,305), (59526,128), (812,249), (38537,177), (1041,145), (39282,233), (41271,310), (57268,217), (39422,351), (21481,367), (7427,222), (7435,238), (36328,247), (42061,207), (37408,143), (14026,368), (49275,255), (34719,273), (7443,376), (56680,512)] (by decide +kernel)
private theorem r59528 : OptReplay.Span certDb 59528 59529 :=
  OptReplay.advanceRup certDb 59528 [(39423,351), (56037,367), (656,337), (539,361), (677,265), (24055,305), (812,249), (38537,177), (1041,145), (970,209), (39282,233), (41271,310), (57268,217), (7435,238), (44600,326), (7427,222), (36328,247), (37408,143), (4524,343), (14026,368), (7420,214), (34719,273), (50375,151), (7370,512)] (by decide +kernel)
private theorem r59529 : OptReplay.Span certDb 59529 59530 :=
  OptReplay.advanceRup certDb 59529 [(42061,207), (49275,255), (50375,215), (33564,241), (14081,512)] (by decide +kernel)
private theorem r59530 : OptReplay.Span certDb 59530 59531 :=
  OptReplay.advanceRup certDb 59530 [(41299,256), (5283,273), (7370,144), (41280,158), (969,209), (45870,214), (49964,198), (58072,512)] (by decide +kernel)
private theorem r59531 : OptReplay.Span certDb 59531 59532 :=
  OptReplay.advanceRup certDb 59531 [(41299,256), (737,289), (445,377), (36328,247), (37182,191), (59530,150), (5806,167), (59529,216), (7381,160), (943,512)] (by decide +kernel)
private theorem r59532 : OptReplay.Span certDb 59532 59533 :=
  OptReplay.advanceRup certDb 59532 [(5820,207), (1046,127), (40326,23), (57328,512)] (by decide +kernel)
private theorem r59533 : OptReplay.Span certDb 59533 59534 :=
  OptReplay.advanceRup certDb 59533 [(7419,468), (41778,405), (7369,400), (47703,441), (369,409), (3079,449), (242,473), (7551,416), (34933,433), (2681,481), (7400,436), (14030,444), (7430,484), (47524,453), (93,501), (37493,389), (16644,512)] (by decide +kernel)
private theorem r59534 : OptReplay.Span certDb 59534 59535 :=
  OptReplay.advanceRup certDb 59534 [(196,481), (56544,433), (3077,409), (7430,484), (53064,508), (7400,436), (184,421), (56935,512)] (by decide +kernel)
private theorem r59535 : OptReplay.Span certDb 59535 59536 :=
  OptReplay.advanceRup certDb 59535 [(7419,468), (41778,405), (16644,452), (47528,509), (47524,437), (258,461), (7442,504), (14060,424), (51683,512)] (by decide +kernel)
private theorem r59536 : OptReplay.Span certDb 59536 59537 :=
  OptReplay.advanceRup certDb 59536 [(7419,468), (41778,405), (7369,400), (59533,393), (7359,396), (46235,389), (59535,448), (56544,433), (3077,409), (59534,445), (14030,512)] (by decide +kernel)
private theorem r59537 : OptReplay.Span certDb 59537 59538 :=
  OptReplay.advanceRup certDb 59537 [(7419,468), (41778,405), (7369,400), (59536,384), (27380,393), (370,409), (2446,489), (7359,396), (23194,433), (46235,389), (7400,436), (14030,444), (1494,509), (7442,504), (40443,512)] (by decide +kernel)
private theorem r59538 : OptReplay.Span certDb 59538 59539 :=
  OptReplay.advanceRup certDb 59538 [(27380,393), (34599,417), (7359,396), (7380,420), (45601,505), (49975,509), (7442,512)] (by decide +kernel)
private theorem r59539 : OptReplay.Span certDb 59539 59540 :=
  OptReplay.advanceRup certDb 59539 [(7419,468), (41778,405), (7369,400), (58296,424), (58953,449), (25685,417), (37966,480), (40719,433), (16644,452), (7380,420), (60,409), (14030,444), (34711,512)] (by decide +kernel)
private theorem r59540 : OptReplay.Span certDb 59540 59541 :=
  OptReplay.advanceRup certDb 59540 [(55928,493), (44827,461), (21,501), (28004,429), (38001,413), (47528,453), (56718,437), (49975,421), (38366,444), (54891,512)] (by decide +kernel)
private theorem r59541 : OptReplay.Span certDb 59541 59542 :=
  OptReplay.advanceRup certDb 59541 [(7419,468), (41778,405), (7369,400), (46235,389), (59540,509), (7442,504), (59539,392), (369,409), (39218,432), (53064,480), (34935,512)] (by decide +kernel)
private theorem r59542 : OptReplay.Span certDb 59542 59543 :=
  OptReplay.advanceRup certDb 59542 [(369,409), (7442,504), (39218,432), (34935,481), (7430,484), (13997,388), (45717,512)] (by decide +kernel)
private theorem r59543 : OptReplay.Span certDb 59543 59544 :=
  OptReplay.advanceRup certDb 59543 [(48790,157), (7419,468), (41778,405), (7369,400), (59537,457), (59538,385), (59541,397), (7359,392), (125,497), (59542,508), (44827,461), (26100,389), (47528,453), (58088,437), (16644,448), (14060,424), (42024,504), (58953,512)] (by decide +kernel)
private theorem r59544 : OptReplay.Span certDb 59544 59545 :=
  OptReplay.advanceRup certDb 59544 [(7369,400), (58088,437), (280,433), (7400,512)] (by decide +kernel)
private theorem r59545 : OptReplay.Span certDb 59545 59546 :=
  OptReplay.advanceRup certDb 59545 [(62,473), (277,449), (59486,417), (1741,441), (7551,512)] (by decide +kernel)
private theorem r59546 : OptReplay.Span certDb 59546 59547 :=
  OptReplay.advanceRup certDb 59546 [(59544,404), (51966,413), (44148,389), (41778,469), (1654,489), (23415,409), (59545,401), (13995,448), (2961,417), (1676,481), (7380,420), (7430,484), (55796,441), (184,437), (43613,445), (16679,512)] (by decide +kernel)
private theorem r59547 : OptReplay.Span certDb 59547 59548 :=
  OptReplay.advanceRup certDb 59547 [(41778,469), (13995,448), (2962,409), (33818,433), (7400,436), (7546,440), (324,445), (40479,512)] (by decide +kernel)
private theorem r59548 : OptReplay.Span certDb 59548 59549 :=
  OptReplay.advanceRup certDb 59548 [(59547,400), (280,433), (277,449), (2823,473), (59486,417), (7400,436), (7551,440), (324,445), (3179,425), (14062,512)] (by decide +kernel)
private theorem r59549 : OptReplay.Span certDb 59549 59550 :=
  OptReplay.advanceRup certDb 59549 [(59544,404), (40232,493), (44148,389), (59546,505), (59548,512)] (by decide +kernel)
private theorem r59550 : OptReplay.Span certDb 59550 59551 :=
  OptReplay.advanceRup certDb 59550 [(7359,392), (59549,509), (7442,504), (1654,489), (59545,401), (23415,409), (7369,404), (56108,421), (7380,416), (46537,433), (23597,441), (7546,512)] (by decide +kernel)
private theorem r59551 : OptReplay.Span certDb 59551 59552 :=
  OptReplay.advanceRup certDb 59551 [(59545,401), (7369,404), (41778,469), (35687,421), (373,389), (7380,416), (13995,448), (2961,512)] (by decide +kernel)
private theorem r59552 : OptReplay.Span certDb 59552 59553 :=
  OptReplay.advanceRup certDb 59552 [(58086,456), (2581,485), (56257,481), (7430,512)] (by decide +kernel)
private theorem r59553 : OptReplay.Span certDb 59553 59554 :=
  OptReplay.advanceRup certDb 59553 [(66,385), (34723,425), (59551,393), (31369,433), (7400,436), (45804,493), (53427,389), (59552,405), (7369,400), (1653,489), (22361,481), (40238,409), (7430,484), (13997,508), (56651,512)] (by decide +kernel)
private theorem r59554 : OptReplay.Span certDb 59554 59555 :=
  OptReplay.advanceRup certDb 59554 [(59553,505), (7442,508), (28004,429), (49975,421), (59540,469), (56671,485), (45575,405), (7380,416), (7430,480), (7369,400), (2648,512)] (by decide +kernel)
private theorem r59555 : OptReplay.Span certDb 59555 59556 :=
  OptReplay.advanceRup certDb 59555 [(59550,396), (59554,512)] (by decide +kernel)
private theorem r59556 : OptReplay.Span certDb 59556 59557 :=
  OptReplay.advanceRup certDb 59556 [(777,253), (827,229), (829,141), (868,197), (869,173), (42057,188), (48549,221), (5651,165), (5650,181), (48790,157), (39858,213), (59543,464), (59555,512)] (by decide +kernel)
private theorem r59557 : OptReplay.Span certDb 59557 59558 :=
  OptReplay.advanceRup certDb 59557 [(49959,143), (59556,205), (50121,63), (56469,189), (1246,512)] (by decide +kernel)
private theorem r59558 : OptReplay.Span certDb 59558 59559 :=
  OptReplay.advanceRup certDb 59558 [(59532,119), (1264,244), (5820,207), (49959,143), (50121,204), (34982,71), (50120,79), (50444,46), (44270,111), (1057,127), (33774,94), (57328,22), (50014,512)] (by decide +kernel)
private theorem r59559 : OptReplay.Span certDb 59559 59560 :=
  OptReplay.advanceRup certDb 59559 [(28004,429), (49975,421), (59540,469), (56671,485), (45575,405), (7380,416), (7430,480), (7369,400), (2648,512)] (by decide +kernel)
private theorem r59560 : OptReplay.Span certDb 59560 59561 :=
  OptReplay.advanceRup certDb 59560 [(280,433), (1653,489), (7400,436), (7434,492), (45804,512)] (by decide +kernel)
private theorem r59561 : OptReplay.Span certDb 59561 59562 :=
  OptReplay.advanceRup certDb 59561 [(59559,509), (7442,504), (66,385), (59560,401), (7369,404), (47649,457), (35687,421), (35665,445), (58086,392), (52043,493), (1654,489), (7434,512)] (by decide +kernel)
private theorem r59562 : OptReplay.Span certDb 59562 59563 :=
  OptReplay.advanceRup certDb 59562 [(1654,489), (59545,401), (23415,409), (7434,492), (7369,404), (56016,445), (57480,437), (48452,413), (7400,432), (16679,440), (56197,512)] (by decide +kernel)
private theorem r59563 : OptReplay.Span certDb 59563 59564 :=
  OptReplay.advanceRup certDb 59563 [(55988,283), (7291,26), (37706,11), (51569,83), (1251,466), (27415,427), (50358,403), (27317,451), (7470,274), (7502,322), (690,512)] (by decide +kernel)
private theorem r59564 : OptReplay.Span certDb 59564 59565 :=
  OptReplay.advanceRup certDb 59564 [(51966,413), (41778,469), (16942,507), (7434,492), (56016,445), (57480,437), (40784,420), (23630,460), (55975,501), (34305,477), (24,429), (7400,432), (2271,485), (38517,473), (33818,449), (49759,114), (59563,259), (7267,2), (37808,67), (55859,83), (1251,466), (27415,427), (1242,42), (55923,11), (56576,27), (1076,123), (56597,107), (52191,91), (7280,74), (27804,58), (27772,512)] (by decide +kernel)
private theorem r59565 : OptReplay.Span certDb 59565 59566 :=
  OptReplay.advanceRup certDb 59565 [(168,425), (35658,433), (7400,436), (57480,493), (324,445), (14062,512)] (by decide +kernel)
private theorem r59566 : OptReplay.Span certDb 59566 59567 :=
  OptReplay.advanceRup certDb 59566 [(59561,397), (7359,392), (59562,505), (7442,508), (42714,378), (59544,404), (59565,489), (7434,492), (59564,400), (57480,437), (280,433), (7400,512)] (by decide +kernel)
private theorem r59567 : OptReplay.Span certDb 59567 59568 :=
  OptReplay.advanceRup certDb 59567 [(7442,508), (7559,424), (33576,449), (58088,437), (34740,433), (7400,512)] (by decide +kernel)
private theorem r59568 : OptReplay.Span certDb 59568 59569 :=
  OptReplay.advanceRup certDb 59568 [(41778,405), (7400,436), (14030,444), (56844,512)] (by decide +kernel)
private theorem r59569 : OptReplay.Span certDb 59569 59570 :=
  OptReplay.advanceRup certDb 59569 [(41778,405), (7359,392), (47703,441), (125,497), (169,489), (369,409), (7434,492), (59567,504), (59568,432), (38893,448), (34935,481), (3152,417), (3079,457), (7430,484), (7380,420), (59542,508), (24488,512)] (by decide +kernel)
private theorem r59570 : OptReplay.Span certDb 59570 59571 :=
  OptReplay.advanceRup certDb 59570 [(43562,461), (45804,437), (7400,432), (14060,424), (346,409), (52065,448), (58953,512)] (by decide +kernel)
private theorem r59571 : OptReplay.Span certDb 59571 59572 :=
  OptReplay.advanceRup certDb 59571 [(49959,143), (52864,86), (56248,31), (35681,181), (8901,196), (35259,229), (35700,165), (52308,253), (957,213), (53551,141), (6165,157), (6164,173), (59566,465), (7419,468), (41778,405), (7369,400), (59569,396), (46235,389), (59540,509), (7442,504), (59570,493), (7434,488), (22898,409), (27843,481), (13997,512)] (by decide +kernel)
private theorem r59572 : OptReplay.Span certDb 59572 59573 :=
  OptReplay.advanceRup certDb 59572 [(7369,400), (56044,449), (169,393), (22898,409), (34074,252), (33410,229), (57110,141), (7359,396), (46235,389), (59540,509), (13997,480), (2417,385), (2413,417), (19106,433), (16644,452), (7380,420), (14030,444), (34711,512)] (by decide +kernel)
private theorem r59573 : OptReplay.Span certDb 59573 59574 :=
  OptReplay.advanceRup certDb 59573 [(7369,400), (169,393), (22898,409), (59572,212), (780,253), (5660,229), (58776,141), (7359,396), (46235,389), (59540,509), (7442,504), (13997,480), (27843,512)] (by decide +kernel)
private theorem r59574 : OptReplay.Span certDb 59574 59575 :=
  OptReplay.advanceRup certDb 59574 [(7442,504), (27843,481), (7430,484), (13997,388), (38374,512)] (by decide +kernel)
private theorem r59575 : OptReplay.Span certDb 59575 59576 :=
  OptReplay.advanceRup certDb 59575 [(7369,400), (22898,409), (169,393), (59573,469), (7419,212), (780,253), (5660,229), (58776,141), (7359,396), (59574,508), (49975,421), (56671,485), (7380,416), (7430,480), (2413,512)] (by decide +kernel)
private theorem r59576 : OptReplay.Span certDb 59576 59577 :=
  OptReplay.advanceRup certDb 59576 [(41723,389), (55928,509), (45804,437), (13997,480), (7442,504), (7400,432), (1690,512)] (by decide +kernel)
private theorem r59577 : OptReplay.Span certDb 59577 59578 :=
  OptReplay.advanceRup certDb 59577 [(780,253), (5660,229), (58776,141), (59576,397), (7359,392), (59569,469), (40172,421), (7380,416), (40784,509), (2681,481), (7430,484), (13997,388), (36796,429), (85,501), (46698,444), (37493,512)] (by decide +kernel)
private theorem r59578 : OptReplay.Span certDb 59578 59579 :=
  OptReplay.advanceRup certDb 59578 [(40381,441), (34933,448), (34935,481), (3152,417), (42024,504), (58953,425), (7430,484), (7380,420), (56672,461), (49842,437), (52064,512)] (by decide +kernel)
private theorem r59579 : OptReplay.Span certDb 59579 59580 :=
  OptReplay.advanceRup certDb 59579 [(59575,489), (7434,492), (7369,400), (59577,213), (34074,252), (33410,229), (7419,468), (57110,141), (47445,453), (59568,432), (47323,497), (23194,385), (59578,393), (40278,449), (7359,396), (16644,388), (41723,512)] (by decide +kernel)
private theorem r59580 : OptReplay.Span certDb 59580 59581 :=
  OptReplay.advanceRup certDb 59580 [(57110,253), (34074,212), (5660,229), (58776,512)] (by decide +kernel)
private theorem r59581 : OptReplay.Span certDb 59581 59582 :=
  OptReplay.advanceRup certDb 59581 [(369,401), (31755,417), (7369,404), (7380,420), (57480,437), (2271,485), (7400,432), (7430,480), (56116,512)] (by decide +kernel)
private theorem r59582 : OptReplay.Span certDb 59582 59583 :=
  OptReplay.advanceRup certDb 59582 [(48452,413), (55957,389), (57480,437), (56016,445), (41778,469), (13995,448), (16679,440), (35186,417), (56677,481), (7380,420), (7430,484), (2271,512)] (by decide +kernel)
private theorem r59583 : OptReplay.Span certDb 59583 59584 :=
  OptReplay.advanceRup certDb 59583 [(59581,409), (59579,404), (57480,437), (55957,389), (7400,432), (59582,400), (34935,481), (7430,484), (13997,508), (2271,421), (40784,512)] (by decide +kernel)
private theorem r59584 : OptReplay.Span certDb 59584 59585 :=
  OptReplay.advanceRup certDb 59584 [(59583,493), (7434,488), (169,401), (168,425), (163,457), (59575,404), (7558,432), (45380,441), (56510,409), (49988,481), (56549,417), (7430,484), (7380,420), (2577,445), (46489,413), (184,437), (16679,512)] (by decide +kernel)
private theorem r59585 : OptReplay.Span certDb 59585 59586 :=
  OptReplay.advanceRup certDb 59585 [(59575,404), (41778,469), (35687,421), (56050,461), (373,389), (7380,416), (40127,509), (31773,449), (59574,408), (53570,400), (22898,512)] (by decide +kernel)
private theorem r59586 : OptReplay.Span certDb 59586 59587 :=
  OptReplay.advanceRup certDb 59586 [(59580,141), (780,253), (5660,229), (59584,393), (7359,396), (59585,489), (7434,492), (56119,429), (43562,461), (45804,437), (57487,405), (7400,432), (7369,400), (59579,408), (346,512)] (by decide +kernel)
private theorem r59587 : OptReplay.Span certDb 59587 59588 :=
  OptReplay.advanceRup certDb 59587 [(59580,141), (59586,213), (33410,229), (7419,468), (59584,393), (41778,405), (7359,396), (7369,400), (59575,489), (59579,408), (7434,492), (346,433), (45804,437), (7400,512)] (by decide +kernel)
private theorem r59588 : OptReplay.Span certDb 59588 59589 :=
  OptReplay.advanceRup certDb 59588 [(7434,492), (56757,433), (45804,437), (7400,512)] (by decide +kernel)
private theorem r59589 : OptReplay.Span certDb 59589 59590 :=
  OptReplay.advanceRup certDb 59589 [(56119,429), (45804,437), (36408,405), (7400,432), (7369,400), (280,512)] (by decide +kernel)
private theorem r59590 : OptReplay.Span certDb 59590 59591 :=
  OptReplay.advanceRup certDb 59590 [(280,401), (49605,389), (43646,449), (7369,404), (13995,468), (41778,512)] (by decide +kernel)
private theorem r59591 : OptReplay.Span certDb 59591 59592 :=
  OptReplay.advanceRup certDb 59591 [(7524,506), (23485,451), (31446,395), (7502,322), (7460,266), (25619,512)] (by decide +kernel)
private theorem r59592 : OptReplay.Span certDb 59592 59593 :=
  OptReplay.advanceRup certDb 59592 [(23485,451), (22389,458), (22399,402), (28597,418), (56649,483), (27666,35), (48953,291), (7296,512)] (by decide +kernel)
private theorem r59593 : OptReplay.Span certDb 59593 59594 :=
  OptReplay.advanceRup certDb 59593 [(54482,339), (7328,82), (55859,3), (56092,123), (54479,19), (7267,258), (1233,402), (35372,371), (40781,315), (37338,331), (52924,99), (7342,114), (53918,512)] (by decide +kernel)
private theorem r59594 : OptReplay.Span certDb 59594 59595 :=
  OptReplay.advanceRup certDb 59594 [(7359,396), (59559,509), (59588,488), (59590,433), (21379,306), (7400,436), (55973,413), (56047,421), (53427,389), (18947,453), (7534,484), (7380,416), (39207,501), (2581,405), (40378,468), (56478,429), (7369,400), (36866,444), (277,449), (59560,505), (2648,481), (59591,378), (59593,323), (7502,450), (20431,355), (28486,483), (7518,512)] (by decide +kernel)
private theorem r59595 : OptReplay.Span certDb 59595 59596 :=
  OptReplay.advanceRup certDb 59595 [(41778,469), (324,445), (57480,493), (56014,389), (7434,488), (13995,400), (169,512)] (by decide +kernel)
private theorem r59596 : OptReplay.Span certDb 59596 59597 :=
  OptReplay.advanceRup certDb 59596 [(7369,400), (280,433), (169,489), (369,409), (59486,417), (7434,492), (59568,469), (7380,420), (40172,512)] (by decide +kernel)
private theorem r59597 : OptReplay.Span certDb 59597 59598 :=
  OptReplay.advanceRup certDb 59597 [(41778,469), (59595,437), (7400,432), (280,401), (46537,417), (13995,388), (7380,420), (45711,512)] (by decide +kernel)
private theorem r59598 : OptReplay.Span certDb 59598 59599 :=
  OptReplay.advanceRup certDb 59598 [(59562,505), (59596,404), (59597,448), (2432,489), (33818,433), (7434,492), (7400,436), (57480,512)] (by decide +kernel)
private theorem r59599 : OptReplay.Span certDb 59599 59600 :=
  OptReplay.advanceRup certDb 59599 [(277,401), (43646,433), (7369,404), (7400,436), (56050,461), (2581,485), (40127,509), (57157,512)] (by decide +kernel)
private theorem r59600 : OptReplay.Span certDb 59600 59601 :=
  OptReplay.advanceRup certDb 59600 [(56050,461), (2581,485), (40127,509), (57157,512)] (by decide +kernel)
private theorem r59601 : OptReplay.Span certDb 59601 59602 :=
  OptReplay.advanceRup certDb 59601 [(780,213), (785,229), (59594,512)] (by decide +kernel)
private theorem r59602 : OptReplay.Span certDb 59602 59603 :=
  OptReplay.advanceRup certDb 59602 [(7370,150), (57328,22), (1264,244), (5820,207), (5792,231), (59571,70), (34277,31), (57773,197), (24611,87), (42086,55), (51466,165), (50878,157), (50604,173), (57856,181), (59580,141), (7353,132), (59587,464), (59598,393), (59601,253), (34074,212), (59566,228), (5660,512)] (by decide +kernel)
private theorem r59603 : OptReplay.Span certDb 59603 59604 :=
  OptReplay.advanceRup certDb 59603 [(33410,212), (5660,512)] (by decide +kernel)
private theorem r59604 : OptReplay.Span certDb 59604 59605 :=
  OptReplay.advanceRup certDb 59604 [(21379,306), (7502,322), (54482,339), (49317,266), (7328,82), (55859,3), (56092,123), (54479,19), (7267,258), (1233,402), (24480,355), (35372,371), (35878,291), (52387,490), (100,499), (21409,418), (53031,467), (23230,512)] (by decide +kernel)
private theorem r59605 : OptReplay.Span certDb 59605 59606 :=
  OptReplay.advanceRup certDb 59605 [(7370,150), (59532,119), (1264,244), (7381,166), (56128,175), (50444,46), (5792,231), (59558,63), (1246,188), (49955,7), (41271,310), (41299,256), (57328,22), (56533,15), (38292,94), (59602,110), (44587,55), (37795,31), (35467,87), (51466,165), (50878,157), (33822,197), (50604,173), (57856,181), (59580,141), (59587,464), (59598,393), (7359,396), (59588,488), (59599,449), (59603,229), (59566,252), (59559,509), (780,213), (59589,493), (59590,433), (21379,306), (7400,436), (55973,413), (56047,421), (53427,389), (59600,405), (18947,453), (7534,484), (7380,416), (7369,400), (43724,477), (36866,444), (39207,501), (7533,468), (56478,429), (121,497), (59560,505), (2420,473), (22894,408), (2648,481), (59592,507), (25953,457), (59591,378), (59604,450), (22749,395), (28486,483), (34957,419), (7460,266), (7518,354), (27312,322), (569,259), (565,331), (56852,291), (3553,299), (46269,512)] (by decide +kernel)
private theorem r59606 : OptReplay.Span certDb 59606 59607 :=
  OptReplay.advanceRup certDb 59606 [(7370,150), (7381,166), (56128,175), (5792,231), (59558,63), (1246,188), (59532,119), (49955,7), (1264,244), (5820,207), (59605,126), (1052,31), (49950,111), (47681,71), (35681,181), (8901,196), (35259,229), (35700,165), (957,213), (53425,141), (49282,253), (6165,157), (6164,173), (59566,465), (7419,468), (41778,405), (7369,400), (59569,396), (46235,389), (59540,509), (7442,504), (59570,493), (7434,488), (59574,408), (22898,512)] (by decide +kernel)
private theorem r59607 : OptReplay.Span certDb 59607 59608 :=
  OptReplay.advanceRup certDb 59607 [(7370,150), (7381,166), (6114,191), (50442,102), (59532,119), (1264,244), (50443,39), (56128,175), (50444,46), (59606,78), (52015,23), (23484,512)] (by decide +kernel)
private theorem r59608 : OptReplay.Span certDb 59608 59609 :=
  OptReplay.advanceRup certDb 59608 [(7370,150), (7381,166), (6114,191), (50442,102), (59532,119), (1264,244), (5820,207), (50443,39), (5792,231), (56128,175), (59557,237), (59558,63), (59607,205), (1249,78), (52015,23), (1129,55), (57115,512)] (by decide +kernel)
private theorem r59609 : OptReplay.Span certDb 59609 59610 :=
  OptReplay.advanceRup certDb 59609 [(41299,256), (5283,273), (737,289), (445,377), (7435,238), (59531,223), (7427,216), (943,161), (938,209), (940,201), (806,249), (947,137), (942,185), (6094,145), (7381,166), (7420,214), (58060,240), (7370,150), (41314,158), (56128,175), (5792,231), (52045,247), (6114,191), (50442,102), (50443,39), (5729,225), (59532,119), (1264,244), (59608,148), (828,237), (56764,165), (838,181), (47012,213), (59558,63), (56880,204), (50447,173), (1246,188), (48908,157), (50444,46), (56836,253), (55850,197), (5680,221), (53382,87), (34074,126), (52384,95), (1255,512)] (by decide +kernel)
private theorem r59610 : OptReplay.Span certDb 59610 59611 :=
  OptReplay.advanceRup certDb 59610 [(943,161), (5904,169), (40340,512)] (by decide +kernel)
private theorem r59611 : OptReplay.Span certDb 59611 59612 :=
  OptReplay.advanceRup certDb 59611 [(656,337), (29814,345), (59510,279), (59525,263), (59527,382), (59528,129), (41299,256), (445,377), (33577,312), (23674,368), (56202,281), (5283,273), (737,289), (29419,321), (43938,335), (21497,295), (39423,351), (3283,303), (56072,375), (56037,367), (382,287), (539,361), (677,265), (24055,305), (41271,310), (44600,326), (4524,343), (20122,319), (59609,232), (882,185), (883,145), (7370,150), (40524,158), (59610,217), (7427,222), (50375,215), (770,255), (6049,167), (14081,240), (7420,208), (7381,160), (5755,512)] (by decide +kernel)
private theorem r59612 : OptReplay.Span certDb 59612 59613 :=
  OptReplay.advanceRup certDb 59612 [(59510,279), (29814,345), (656,337), (539,361), (59525,263), (59527,382), (56037,367), (43938,335), (39423,351), (21497,295), (59528,129), (41299,256), (445,377), (737,289), (33577,312), (5283,273), (59611,176), (1021,145), (6092,217), (6201,161), (7370,150), (7427,222), (35210,233), (7381,166), (50375,215), (7435,238), (35486,512)] (by decide +kernel)
private theorem r59613 : OptReplay.Span certDb 59613 59614 :=
  OptReplay.advanceRup certDb 59613 [(7381,166), (6049,151), (5938,231), (7370,144), (41268,240), (852,512)] (by decide +kernel)
private theorem r59614 : OptReplay.Span certDb 59614 59615 :=
  OptReplay.advanceRup certDb 59614 [(925,143), (59613,160), (1020,169), (6202,145), (13994,166), (7370,150), (6049,512)] (by decide +kernel)
private theorem r59615 : OptReplay.Span certDb 59615 59616 :=
  OptReplay.advanceRup certDb 59615 [(382,287), (56072,375), (3283,303), (39423,351), (7377,158), (59614,223), (7427,216), (943,161), (52049,233), (47704,201), (942,185), (6091,169), (7381,166), (7393,248), (14028,142), (56128,175), (52229,145), (49959,151), (7370,512)] (by decide +kernel)
private theorem r59616 : OptReplay.Span certDb 59616 59617 :=
  OptReplay.advanceRup certDb 59616 [(49959,143), (7377,158), (14028,200), (34070,231), (983,169), (41268,240), (7348,136), (21798,512)] (by decide +kernel)
private theorem r59617 : OptReplay.Span certDb 59617 59618 :=
  OptReplay.advanceRup certDb 59617 [(59616,286), (40775,367), (593,351), (7427,216), (52049,233), (942,185), (6091,169), (7393,248), (7435,238), (797,241), (5792,231), (41268,512)] (by decide +kernel)
private theorem r59618 : OptReplay.Span certDb 59618 59619 :=
  OptReplay.advanceRup certDb 59618 [(49959,143), (59617,374), (454,351), (7427,216), (52049,233), (47704,201), (14028,286), (4562,303), (43589,319), (36740,512)] (by decide +kernel)
private theorem r59619 : OptReplay.Span certDb 59619 59620 :=
  OptReplay.advanceRup certDb 59619 [(24055,305), (677,265), (29814,345), (59510,279), (59612,153), (41299,256), (737,289), (656,337), (445,377), (33577,312), (5283,273), (56202,281), (59615,383), (23674,368), (539,361), (7381,166), (59618,151), (54563,255), (7370,144), (7443,248), (6181,201), (6019,225), (5536,217), (7427,350), (51774,142), (593,287), (48823,214), (49944,191), (41304,230), (57239,512)] (by decide +kernel)
private theorem r59620 : OptReplay.Span certDb 59620 59621 :=
  OptReplay.advanceRup certDb 59620 [(656,337), (29814,345), (41299,256), (445,377), (33577,312), (5283,273), (59612,153), (59510,279), (677,265), (59619,160), (911,225), (943,217), (6202,145), (7350,248), (7427,350), (7370,150), (53553,136), (593,287), (49959,143), (6184,201), (14028,512)] (by decide +kernel)
private theorem r59621 : OptReplay.Span certDb 59621 59622 :=
  OptReplay.advanceRup certDb 59621 [(49959,143), (5807,239), (6049,167), (7435,366), (13994,302), (512,512)] (by decide +kernel)
private theorem r59622 : OptReplay.Span certDb 59622 59623 :=
  OptReplay.advanceRup certDb 59622 [(1020,169), (911,225), (6202,145), (7350,248), (7370,150), (53553,136), (49959,143), (39801,233), (59621,159), (7377,286), (40775,367), (4562,303), (7435,238), (13994,166), (5806,512)] (by decide +kernel)
private theorem r59623 : OptReplay.Span certDb 59623 59624 :=
  OptReplay.advanceRup certDb 59623 [(50375,215), (6049,159), (5806,239), (7377,286), (40775,367), (593,351), (4562,303), (7435,232), (36740,318), (52049,217), (43589,375), (35207,241), (41268,230), (14081,254), (42847,512)] (by decide +kernel)
private theorem r59624 : OptReplay.Span certDb 59624 59625 :=
  OptReplay.advanceRup certDb 59624 [(59612,153), (59510,279), (29814,345), (656,337), (539,361), (677,265), (24055,305), (41299,256), (445,377), (737,289), (33577,312), (5283,273), (56202,281), (59615,383), (59620,222), (59622,161), (7381,166), (819,247), (922,191), (59623,151), (54563,255), (7370,144), (35967,158), (45797,231), (59530,342), (6019,225), (59613,374), (41304,286), (3775,512)] (by decide +kernel)
private theorem r59625 : OptReplay.Span certDb 59625 59626 :=
  OptReplay.advanceRup certDb 59625 [(29814,345), (539,361), (677,265), (24055,305), (883,233), (852,241), (6181,201), (7435,238), (41268,230), (59038,247), (5778,167), (7439,368), (7381,288), (34719,273), (25254,512)] (by decide +kernel)
private theorem r59626 : OptReplay.Span certDb 59626 59627 :=
  OptReplay.advanceRup certDb 59626 [(7475,318), (539,361), (24055,305), (25254,289), (59613,159), (7370,150), (7381,166), (7377,280), (50219,232), (922,191), (56202,257), (56499,313), (882,185), (41284,512)] (by decide +kernel)
private theorem r59627 : OptReplay.Span certDb 59627 59628 :=
  OptReplay.advanceRup certDb 59627 [(921,199), (819,247), (14040,216), (14026,232), (52049,512)] (by decide +kernel)
private theorem r59628 : OptReplay.Span certDb 59628 59629 :=
  OptReplay.advanceRup certDb 59628 [(29814,345), (539,361), (677,265), (24055,305), (59625,145), (59626,272), (50453,257), (34719,369), (5193,281), (55883,313), (57240,376), (3725,321), (7377,158), (923,191), (925,143), (59627,167), (41292,174), (5805,239), (7435,232), (52049,217), (35207,241), (41268,230), (59059,512)] (by decide +kernel)
private theorem r59629 : OptReplay.Span certDb 59629 59630 :=
  OptReplay.advanceRup certDb 59629 [(29814,345), (656,337), (539,361), (677,265), (59628,160), (911,225), (851,241), (6202,145), (7350,248), (53553,136), (39801,233), (6184,201), (7435,238), (59038,247), (42061,207), (7439,368), (49275,255), (34719,273), (56680,377), (7370,150), (46775,214), (50375,512)] (by decide +kernel)
private theorem r59630 : OptReplay.Span certDb 59630 59631 :=
  OptReplay.advanceRup certDb 59630 [(59612,153), (59510,279), (29814,345), (539,361), (677,265), (59624,262), (54501,287), (44102,311), (46466,342), (3776,375), (45048,351), (49976,367), (59629,223), (7427,216), (52049,233), (47704,201), (942,185), (6091,169), (7393,248), (7435,238), (14028,142), (797,241), (5536,145), (59038,247), (48822,175), (49959,151), (51542,512)] (by decide +kernel)
private theorem r59631 : OptReplay.Span certDb 59631 59632 :=
  OptReplay.advanceRup certDb 59631 [(59612,153), (59510,279), (29814,345), (656,337), (677,265), (24055,305), (59630,334), (28691,342), (33499,287), (587,351), (665,303), (4523,263), (3779,375), (41299,256), (445,377), (737,289), (33577,312), (5283,273), (56202,281), (7377,158), (59614,223), (7427,216), (943,161), (52049,233), (942,185), (6091,169), (7393,248), (797,241), (5536,145), (41268,230), (7370,150), (34070,512)] (by decide +kernel)
private theorem r59632 : OptReplay.Span certDb 59632 59633 :=
  OptReplay.advanceRup certDb 59632 [(7427,216), (52049,233), (47704,201), (942,185), (6091,169), (7393,248), (14028,142), (5536,145), (49959,151), (7370,512)] (by decide +kernel)
private theorem r59633 : OptReplay.Span certDb 59633 59634 :=
  OptReplay.advanceRup certDb 59633 [(770,255), (925,143), (50375,215), (6049,167), (58889,169), (43888,512)] (by decide +kernel)
private theorem r59634 : OptReplay.Span certDb 59634 59635 :=
  OptReplay.advanceRup certDb 59634 [(59612,153), (59510,279), (29814,345), (656,337), (539,361), (677,265), (59631,294), (592,351), (35436,367), (739,263), (34515,335), (451,375), (35709,287), (41299,256), (21497,383), (445,377), (737,289), (33577,312), (5283,273), (56202,281), (7377,158), (59632,222), (59622,161), (770,255), (7443,248), (59633,151), (7370,144), (45797,231), (6019,225), (41304,512)] (by decide +kernel)
private theorem r59635 : OptReplay.Span certDb 59635 59636 :=
  OptReplay.advanceRup certDb 59635 [(35709,287), (451,375), (24430,327), (656,337), (539,361), (677,265), (50453,257), (34719,369), (5193,281), (55883,313), (57240,376), (7439,246), (49944,191), (52226,215), (59038,239), (53536,248), (7435,232), (48590,512)] (by decide +kernel)
private theorem r59636 : OptReplay.Span certDb 59636 59637 :=
  OptReplay.advanceRup certDb 59636 [(51560,136), (41930,217), (56159,233), (14081,254), (7435,238), (49275,206), (42061,512)] (by decide +kernel)
private theorem r59637 : OptReplay.Span certDb 59637 59638 :=
  OptReplay.advanceRup certDb 59637 [(997,145), (7370,150), (56680,377), (38842,185), (656,337), (539,361), (24055,305), (50375,215), (59636,249), (7443,254), (770,159), (769,191), (7377,280), (41284,312), (56202,257), (56499,512)] (by decide +kernel)
private theorem r59638 : OptReplay.Span certDb 59638 59639 :=
  OptReplay.advanceRup certDb 59638 [(54343,169), (997,145), (677,265), (552,311), (592,351), (35436,367), (24430,327), (34515,335), (451,375), (28382,342), (35709,287), (54604,318), (21497,383), (59635,273), (7370,150), (49959,143), (59637,223), (14028,512)] (by decide +kernel)
private theorem r59639 : OptReplay.Span certDb 59639 59640 :=
  OptReplay.advanceRup certDb 59639 [(7420,342), (51610,351), (52397,327), (16726,382), (7487,318), (43823,512)] (by decide +kernel)
private theorem r59640 : OptReplay.Span certDb 59640 59641 :=
  OptReplay.advanceRup certDb 59640 [(5769,241), (38842,185), (997,145), (24055,305), (382,287), (7377,280), (56202,257), (56499,313), (54394,311), (41284,512)] (by decide +kernel)
private theorem r59641 : OptReplay.Span certDb 59641 59642 :=
  OptReplay.advanceRup certDb 59641 [(970,209), (51559,137), (59639,222), (7443,254), (42847,512)] (by decide +kernel)
private theorem r59642 : OptReplay.Span certDb 59642 59643 :=
  OptReplay.advanceRup certDb 59642 [(59634,128), (996,161), (29814,345), (59510,279), (59612,153), (56931,201), (5769,241), (59638,295), (25254,289), (7381,166), (56680,377), (49959,143), (38842,185), (997,145), (970,209), (656,337), (539,361), (677,265), (24055,305), (41268,230), (817,247), (5956,191), (5792,239), (5959,159), (48998,215), (7420,342), (59640,383), (59641,248), (51560,136), (56159,233), (7435,366), (40775,287), (4222,311), (7377,280), (41284,312), (56202,257), (56499,512)] (by decide +kernel)
private theorem r59643 : OptReplay.Span certDb 59643 59644 :=
  OptReplay.advanceRup certDb 59643 [(51560,136), (41930,217), (56159,233), (7427,222), (7435,238), (5806,512)] (by decide +kernel)
private theorem r59644 : OptReplay.Span certDb 59644 59645 :=
  OptReplay.advanceRup certDb 59644 [(49959,143), (29814,345), (59510,279), (59612,153), (59634,128), (56931,201), (5769,241), (59638,295), (54343,169), (970,209), (996,161), (656,337), (539,361), (677,265), (56680,377), (25254,289), (7381,166), (59642,374), (32522,367), (454,351), (56072,383), (3779,335), (36509,263), (59643,249), (51559,137), (7443,254), (52059,175), (45001,215), (7420,342), (3775,287), (17189,303), (59047,159), (41298,256), (7377,280), (56202,512)] (by decide +kernel)
private theorem r59645 : OptReplay.Span certDb 59645 59646 :=
  OptReplay.advanceRup certDb 59645 [(7377,286), (41281,318), (43589,512)] (by decide +kernel)
private theorem r59646 : OptReplay.Span certDb 59646 59647 :=
  OptReplay.advanceRup certDb 59646 [(49959,143), (19022,374), (56072,383), (3779,335), (59645,158), (6049,223), (5634,247), (14076,342), (14028,286), (3775,512)] (by decide +kernel)
private theorem r59647 : OptReplay.Span certDb 59647 59648 :=
  OptReplay.advanceRup certDb 59647 [(454,351), (56072,383), (3779,335), (59645,158), (3775,287), (5827,239), (17189,303), (49944,191), (53485,512)] (by decide +kernel)
private theorem r59648 : OptReplay.Span certDb 59648 59649 :=
  OptReplay.advanceRup certDb 59648 [(59644,272), (55883,313), (5193,281), (34719,369), (50453,257), (49959,143), (29814,345), (59510,279), (59612,153), (59634,128), (56931,201), (5769,241), (59638,295), (38842,185), (54343,169), (997,145), (910,225), (970,209), (996,161), (656,337), (539,361), (677,265), (24055,305), (59646,167), (41292,174), (56035,215), (7420,342), (59647,375), (41268,230), (7439,246), (59059,286), (44857,191), (814,239), (56446,383), (4562,303), (14055,512)] (by decide +kernel)
private theorem r59649 : OptReplay.Span certDb 59649 59650 :=
  OptReplay.advanceRup certDb 59649 [(29814,345), (24055,305), (41268,230), (7439,246), (59059,286), (50425,350), (593,512)] (by decide +kernel)
private theorem r59650 : OptReplay.Span certDb 59650 59651 :=
  OptReplay.advanceRup certDb 59650 [(29814,345), (59510,279), (59612,153), (59634,128), (56931,201), (5769,241), (59638,295), (997,145), (996,161), (539,361), (677,265), (59644,272), (50453,257), (34719,369), (5193,281), (55883,313), (57240,376), (3725,321), (59648,248), (51560,136), (41930,217), (56159,233), (59649,374), (32522,367), (7435,238), (35864,512)] (by decide +kernel)
private theorem r59651 : OptReplay.Span certDb 59651 59652 :=
  OptReplay.advanceRup certDb 59651 [(48908,157), (54563,255), (52968,141), (874,189), (56055,181), (866,229), (869,173), (48418,221), (1243,46), (48391,512)] (by decide +kernel)
private theorem r59652 : OptReplay.Span certDb 59652 59653 :=
  OptReplay.advanceRup certDb 59652 [(2910,453), (46235,389), (27224,477), (87,493), (1910,485), (46725,512)] (by decide +kernel)
private theorem r59653 : OptReplay.Span certDb 59653 59654 :=
  OptReplay.advanceRup certDb 59653 [(2574,445), (56119,493), (46861,512)] (by decide +kernel)
private theorem r59654 : OptReplay.Span certDb 59654 59655 :=
  OptReplay.advanceRup certDb 59654 [(45717,389), (41778,405), (38464,461), (36866,444), (7543,476), (56235,437), (38473,512)] (by decide +kernel)
private theorem r59655 : OptReplay.Span certDb 59655 59656 :=
  OptReplay.advanceRup certDb 59655 [(56066,107), (7279,512)] (by decide +kernel)
private theorem r59656 : OptReplay.Span certDb 59656 59657 :=
  OptReplay.advanceRup certDb 59656 [(38954,448), (2663,512)] (by decide +kernel)
private theorem r59657 : OptReplay.Span certDb 59657 59658 :=
  OptReplay.advanceRup certDb 59657 [(36855,440), (38954,448), (47692,512)] (by decide +kernel)
private theorem r59658 : OptReplay.Span certDb 59658 59659 :=
  OptReplay.advanceRup certDb 59658 [(2910,453), (55930,477), (56865,484), (59653,512)] (by decide +kernel)
private theorem r59659 : OptReplay.Span certDb 59659 59660 :=
  OptReplay.advanceRup certDb 59659 [(40738,457), (31755,417), (7558,432), (7380,420), (56116,481), (33874,485), (7430,512)] (by decide +kernel)
private theorem r59660 : OptReplay.Span certDb 59660 59661 :=
  OptReplay.advanceRup certDb 59660 [(41778,405), (31181,437), (2552,453), (43652,501), (2574,445), (36796,493), (38366,512)] (by decide +kernel)
private theorem r59661 : OptReplay.Span certDb 59661 59662 :=
  OptReplay.advanceRup certDb 59661 [(59540,397), (44827,461), (27,477), (7543,512)] (by decide +kernel)
private theorem r59662 : OptReplay.Span certDb 59662 59663 :=
  OptReplay.advanceRup certDb 59662 [(784,157), (44738,205), (52973,181), (781,237), (55641,512)] (by decide +kernel)
private theorem r59663 : OptReplay.Span certDb 59663 59664 :=
  OptReplay.advanceRup certDb 59663 [(918,207), (899,205), (903,181), (1249,78), (55327,236), (37002,87), (40102,23), (51588,245), (49344,512)] (by decide +kernel)
private theorem r59664 : OptReplay.Span certDb 59664 59665 :=
  OptReplay.advanceRup certDb 59664 [(874,237), (1007,181), (6173,205), (55327,512)] (by decide +kernel)
private theorem r59665 : OptReplay.Span certDb 59665 59666 :=
  OptReplay.advanceRup certDb 59665 [(897,205), (867,237), (900,165), (58766,86), (54922,253), (50663,172), (58057,79), (1249,512)] (by decide +kernel)
private theorem r59666 : OptReplay.Span certDb 59666 59667 :=
  OptReplay.advanceRup certDb 59666 [(42921,460), (260,512)] (by decide +kernel)
private theorem r59667 : OptReplay.Span certDb 59667 59668 :=
  OptReplay.advanceRup certDb 59667 [(38363,395), (7460,266), (38506,355), (5271,315), (7518,482), (7500,442), (34672,512)] (by decide +kernel)
private theorem r59668 : OptReplay.Span certDb 59668 59669 :=
  OptReplay.advanceRup certDb 59668 [(918,207), (36328,247), (45870,214), (57400,213), (923,191), (904,133), (48535,236), (43653,220), (58110,148), (5859,512)] (by decide +kernel)
private theorem r59669 : OptReplay.Span certDb 59669 59670 :=
  OptReplay.advanceRup certDb 59669 [(123,433), (54,481), (40362,385), (21379,306), (21378,258), (41923,441), (35219,449), (59667,411), (45649,451), (7476,282), (7502,322), (44662,512)] (by decide +kernel)
private theorem r59670 : OptReplay.Span certDb 59670 59671 :=
  OptReplay.advanceRup certDb 59670 [(58074,78), (55366,512)] (by decide +kernel)
private theorem r59671 : OptReplay.Span certDb 59671 59672 :=
  OptReplay.advanceRup certDb 59671 [(830,181), (778,253), (1246,62), (7374,148), (57727,220), (59670,512)] (by decide +kernel)
private theorem r59672 : OptReplay.Span certDb 59672 59673 :=
  OptReplay.advanceRup certDb 59672 [(910,129), (5727,217), (47057,201), (48896,137), (7362,512)] (by decide +kernel)
private theorem r59673 : OptReplay.Span certDb 59673 59674 :=
  OptReplay.advanceRup certDb 59673 [(56106,253), (58110,132), (7424,220), (56117,141), (904,165), (901,197), (51567,180), (14022,392), (7380,416), (5967,189), (1741,441), (3152,449), (14039,512)] (by decide +kernel)
private theorem r59674 : OptReplay.Span certDb 59674 59675 :=
  OptReplay.advanceRup certDb 59674 [(36930,188), (5960,221), (1005,165), (5866,237), (14075,472), (7380,416), (7434,488), (2428,512)] (by decide +kernel)
private theorem r59675 : OptReplay.Span certDb 59675 59676 :=
  OptReplay.advanceRup certDb 59675 [(7359,392), (53417,424), (1752,512)] (by decide +kernel)
private theorem r59676 : OptReplay.Span certDb 59676 59677 :=
  OptReplay.advanceRup certDb 59676 [(1752,393), (56211,512)] (by decide +kernel)
private theorem r59677 : OptReplay.Span certDb 59677 59678 :=
  OptReplay.advanceRup certDb 59677 [(49366,396), (290,413), (22136,429), (87,493), (16712,512)] (by decide +kernel)
private theorem r59678 : OptReplay.Span certDb 59678 59679 :=
  OptReplay.advanceRup certDb 59678 [(45496,421), (5727,241), (878,233), (40360,137), (7361,144), (6021,153), (909,161), (910,129), (7348,168), (5522,249), (939,201), (942,185), (938,209), (280,465), (40381,441), (123,497), (22865,489), (7419,212), (7570,504), (5690,189), (832,221), (780,253), (54884,133), (51508,205), (7346,388), (31284,460), (59676,425), (59677,172), (5691,165), (53415,141), (39858,237), (7434,492), (87,397), (7380,416), (40406,413), (23834,477), (16663,456), (7359,392), (3087,512)] (by decide +kernel)
private theorem r59679 : OptReplay.Span certDb 59679 59680 :=
  OptReplay.advanceRup certDb 59679 [(875,141), (873,189), (52922,500), (53427,397), (93,469), (7359,392), (125,497), (59545,465), (39218,456), (7419,212), (242,473), (49548,221), (5865,197), (14075,244), (7387,164), (5691,512)] (by decide +kernel)
private theorem r59680 : OptReplay.Span certDb 59680 59681 :=
  OptReplay.advanceRup certDb 59680 [(40610,181), (40625,177), (7400,436), (323,413), (321,429), (56234,421), (909,161), (910,129), (47770,133), (875,141), (783,253), (869,205), (938,209), (939,201), (5727,241), (58956,144), (6021,153), (59679,389), (7534,484), (7532,396), (7346,384), (23455,461), (43642,501), (39770,473), (27380,393), (370,409), (61,481), (40362,497), (14024,220), (7376,156), (7438,244), (49863,512)] (by decide +kernel)
private theorem r59681 : OptReplay.Span certDb 59681 59682 :=
  OptReplay.advanceRup certDb 59681 [(47770,133), (49548,213), (56132,197), (7354,512)] (by decide +kernel)
private theorem r59682 : OptReplay.Span certDb 59682 59683 :=
  OptReplay.advanceRup certDb 59682 [(873,189), (57151,212), (7387,164), (5691,512)] (by decide +kernel)
private theorem r59683 : OptReplay.Span certDb 59683 59684 :=
  OptReplay.advanceRup certDb 59683 [(49853,255), (1234,150), (53383,215), (54324,55), (827,229), (56883,127), (37002,79), (47595,47), (59421,206), (33758,38), (57611,102), (1090,15), (50839,512)] (by decide +kernel)
private theorem r59684 : OptReplay.Span certDb 59684 59685 :=
  OptReplay.advanceRup certDb 59684 [(7488,424), (45027,401), (358,393), (33520,489), (34897,497), (7538,512)] (by decide +kernel)
private theorem r59685 : OptReplay.Span certDb 59685 59686 :=
  OptReplay.advanceRup certDb 59685 [(54056,505), (28467,512)] (by decide +kernel)
private theorem r59686 : OptReplay.Span certDb 59686 59687 :=
  OptReplay.advanceRup certDb 59686 [(430,377), (4116,273), (582,281), (578,321), (36493,328), (39287,345), (24300,297), (7502,448), (7516,472), (59685,512)] (by decide +kernel)
private theorem r59687 : OptReplay.Span certDb 59687 59688 :=
  OptReplay.advanceRup certDb 59687 [(37976,466), (41778,405), (55930,477), (93,437), (17823,485), (28635,421), (23508,493), (51532,512)] (by decide +kernel)
private theorem r59688 : OptReplay.Span certDb 59688 59689 :=
  OptReplay.advanceRup certDb 59688 [(1246,188), (7330,118), (41508,230), (1261,236), (817,247), (51503,205), (782,253), (34038,223), (47181,150), (1249,206), (43689,212), (1255,220), (30860,512)] (by decide +kernel)
private theorem r59689 : OptReplay.Span certDb 59689 59690 :=
  OptReplay.advanceRup certDb 59689 [(57328,159), (5806,223), (5792,231), (41478,221), (1255,512)] (by decide +kernel)
private theorem r59690 : OptReplay.Span certDb 59690 59691 :=
  OptReplay.advanceRup certDb 59690 [(5915,201), (39801,137), (1020,169), (6138,209), (51548,512)] (by decide +kernel)
private theorem r59691 : OptReplay.Span certDb 59691 59692 :=
  OptReplay.advanceRup certDb 59691 [(5535,217), (56870,153), (7362,512)] (by decide +kernel)
private theorem r59692 : OptReplay.Span certDb 59692 59693 :=
  OptReplay.advanceRup certDb 59692 [(38059,302), (5256,512)] (by decide +kernel)
private theorem r59693 : OptReplay.Span certDb 59693 59694 :=
  OptReplay.advanceRup certDb 59693 [(33560,329), (34601,512)] (by decide +kernel)
private theorem r59694 : OptReplay.Span certDb 59694 59695 :=
  OptReplay.advanceRup certDb 59694 [(56695,305), (56925,313), (22784,361), (45831,337), (7490,376), (7489,328), (3661,512)] (by decide +kernel)
private theorem r59695 : OptReplay.Span certDb 59695 59696 :=
  OptReplay.advanceRup certDb 59695 [(57087,368), (489,361), (24300,280), (38819,512)] (by decide +kernel)
private theorem r59696 : OptReplay.Span certDb 59696 59697 :=
  OptReplay.advanceRup certDb 59696 [(58907,409), (56197,465), (55559,481), (21388,512)] (by decide +kernel)
private theorem r59697 : OptReplay.Span certDb 59697 59698 :=
  OptReplay.advanceRup certDb 59697 [(54513,395), (486,275), (31812,291), (3978,363), (4018,347), (40838,512)] (by decide +kernel)
private theorem r59698 : OptReplay.Span certDb 59698 59699 :=
  OptReplay.advanceRup certDb 59698 [(44865,303), (3807,375), (58877,383), (13938,262), (57047,366), (4216,512)] (by decide +kernel)
private theorem r59699 : OptReplay.Span certDb 59699 59700 :=
  OptReplay.advanceRup certDb 59699 [(46560,95), (50480,119), (56923,87), (58918,512)] (by decide +kernel)
private theorem r59700 : OptReplay.Span certDb 59700 59701 :=
  OptReplay.advanceRup certDb 59700 [(555,263), (23541,303), (13938,512)] (by decide +kernel)
private theorem r59701 : OptReplay.Span certDb 59701 59702 :=
  OptReplay.advanceRup certDb 59701 [(56082,71), (39402,111), (13987,512)] (by decide +kernel)
private theorem r59702 : OptReplay.Span certDb 59702 59703 :=
  OptReplay.advanceRup certDb 59702 [(23544,477), (23369,405), (46127,501), (48525,421), (23575,493), (43671,512)] (by decide +kernel)
private theorem r59703 : OptReplay.Span certDb 59703 59704 :=
  OptReplay.advanceRup certDb 59703 [(51036,71), (56330,23), (57078,6), (49989,55), (1059,31), (7291,286), (5211,327), (25330,311), (7319,66), (7312,50), (45702,512)] (by decide +kernel)
private theorem r59704 : OptReplay.Span certDb 59704 59705 :=
  OptReplay.advanceRup certDb 59704 [(23569,366), (42421,512)] (by decide +kernel)
private theorem r59705 : OptReplay.Span certDb 59705 59706 :=
  OptReplay.advanceRup certDb 59705 [(6553,119), (57271,63), (57683,512)] (by decide +kernel)
private theorem r59706 : OptReplay.Span certDb 59706 59707 :=
  OptReplay.advanceRup certDb 59706 [(40516,191), (52059,175), (35876,111), (42061,223), (33742,231), (45880,247), (35639,159), (35889,79), (58027,118), (35359,94), (49400,7), (7321,70), (24854,22), (56249,512)] (by decide +kernel)
private theorem r59707 : OptReplay.Span certDb 59707 59708 :=
  OptReplay.advanceRup certDb 59707 [(58017,151), (41285,198), (56053,512)] (by decide +kernel)
private theorem r59708 : OptReplay.Span certDb 59708 59709 :=
  OptReplay.advanceRup certDb 59708 [(56403,445), (37377,501), (35769,512)] (by decide +kernel)
private theorem r59709 : OptReplay.Span certDb 59709 59710 :=
  OptReplay.advanceRup certDb 59709 [(1257,484), (21382,410), (59708,405), (1233,402), (26412,444), (332,443), (24402,475), (34368,500), (1254,476), (49289,512)] (by decide +kernel)
private theorem r59710 : OptReplay.Span certDb 59710 59711 :=
  OptReplay.advanceRup certDb 59710 [(22389,507), (497,305), (31122,377), (4136,321), (56150,329), (7524,504), (7502,448), (32385,512)] (by decide +kernel)
private theorem r59711 : OptReplay.Span certDb 59711 59712 :=
  OptReplay.advanceRup certDb 59711 [(849,177), (798,249), (846,217), (7400,180), (903,229), (47084,221), (835,245), (48507,164), (7426,472), (5476,253), (31200,505), (7442,512)] (by decide +kernel)
private theorem r59712 : OptReplay.Span certDb 59712 59713 :=
  OptReplay.advanceRup certDb 59712 [(39858,245), (48790,172), (40609,220), (49548,512)] (by decide +kernel)
private theorem r59713 : OptReplay.Span certDb 59713 59714 :=
  OptReplay.advanceRup certDb 59713 [(1028,137), (7442,248), (5560,153), (5529,225), (7362,200), (5549,193), (7408,452), (55968,485), (21492,397), (56275,437), (3013,413), (7359,392), (14006,384), (14034,400), (27380,512)] (by decide +kernel)
private theorem r59714 : OptReplay.Span certDb 59714 59715 :=
  OptReplay.advanceRup certDb 59714 [(1028,137), (59713,504), (31043,393), (31200,497), (7359,396), (87,493), (98,405), (21492,453), (54893,153), (7408,192), (7362,200), (909,225), (39429,240), (5764,512)] (by decide +kernel)
private theorem r59715 : OptReplay.Span certDb 59715 59716 :=
  OptReplay.advanceRup certDb 59715 [(569,323), (478,307), (475,363), (7502,320), (21379,304), (7520,360), (658,257), (56292,512)] (by decide +kernel)
private theorem r59716 : OptReplay.Span certDb 59716 59717 :=
  OptReplay.advanceRup certDb 59716 [(60,409), (35701,385), (21378,256), (21675,267), (486,307), (27482,512)] (by decide +kernel)
private theorem r59717 : OptReplay.Span certDb 59717 59718 :=
  OptReplay.advanceRup certDb 59717 [(35701,385), (21378,256), (7460,264), (27482,306), (57077,282), (38966,361), (44589,363), (7520,512)] (by decide +kernel)
private theorem r59718 : OptReplay.Span certDb 59718 59719 :=
  OptReplay.advanceRup certDb 59718 [(477,363), (55991,291), (34723,465), (22389,507), (56840,472), (48542,400), (1673,417), (58953,449), (19480,457), (7502,322), (7508,328), (52952,355), (39970,337), (23618,339), (7510,512)] (by decide +kernel)
private theorem r59719 : OptReplay.Span certDb 59719 59720 :=
  OptReplay.advanceRup certDb 59719 [(909,161), (910,129), (55758,249), (40360,137), (938,209), (7348,168), (55118,512)] (by decide +kernel)
private theorem r59720 : OptReplay.Span certDb 59720 59721 :=
  OptReplay.advanceRup certDb 59720 [(7400,180), (878,233), (909,161), (7434,236), (56055,149), (56645,197), (53746,141), (59719,217), (7426,220), (14039,188), (57478,157), (5638,245), (7376,152), (14022,144), (6021,512)] (by decide +kernel)
private theorem r59721 : OptReplay.Span certDb 59721 59722 :=
  OptReplay.advanceRup certDb 59721 [(7400,180), (59720,193), (7408,196), (56135,221), (53711,213), (48893,237), (7426,216), (7419,208), (7434,232), (804,249), (5996,153), (5888,169), (7376,156), (14054,188), (1006,512)] (by decide +kernel)
private theorem r59722 : OptReplay.Span certDb 59722 59723 :=
  OptReplay.advanceRup certDb 59722 [(52049,128), (799,249), (5893,169), (35992,209), (7419,212), (14075,244), (52644,173), (56644,512)] (by decide +kernel)
private theorem r59723 : OptReplay.Span certDb 59723 59724 :=
  OptReplay.advanceRup certDb 59723 [(911,161), (7426,216), (42507,137), (59722,233), (52641,129), (47642,209), (53397,249), (7348,168), (55115,512)] (by decide +kernel)
private theorem r59724 : OptReplay.Span certDb 59724 59725 :=
  OptReplay.advanceRup certDb 59724 [(59723,220), (927,213), (47593,133), (56132,237), (53685,233), (7434,512)] (by decide +kernel)
private theorem r59725 : OptReplay.Span certDb 59725 59726 :=
  OptReplay.advanceRup certDb 59725 [(37386,473), (35701,385), (34723,465), (38880,393), (7527,400), (7566,456), (7551,416), (56211,433), (40589,409), (2142,497), (59721,176), (911,161), (912,153), (7376,156), (59724,197), (7408,192), (878,233), (40625,248), (7434,236), (5516,209), (53553,136), (7419,212), (40360,217), (59712,164), (7426,220), (14039,188), (933,512)] (by decide +kernel)
private theorem r59726 : OptReplay.Span certDb 59726 59727 :=
  OptReplay.advanceRup certDb 59726 [(477,363), (7520,360), (44873,321), (38966,265), (488,275), (55991,291), (42645,347), (35701,385), (34723,465), (22389,507), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (37976,426), (46595,395), (37386,473), (59725,448), (58953,401), (58947,457), (52747,283), (14095,368), (55379,281), (25685,417), (4092,289), (7476,408), (22555,337), (7478,418), (1751,393), (7510,338), (38360,443), (4029,331), (40056,312), (16771,344), (4073,512)] (by decide +kernel)
private theorem r59727 : OptReplay.Span certDb 59727 59728 :=
  OptReplay.advanceRup certDb 59727 [(488,275), (56840,472), (48542,400), (59718,330), (58953,449), (674,283), (57100,258), (7502,322), (42251,512)] (by decide +kernel)
private theorem r59728 : OptReplay.Span certDb 59728 59729 :=
  OptReplay.advanceRup certDb 59728 [(7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (477,363), (7520,360), (44873,321), (59727,481), (7430,224), (59726,512)] (by decide +kernel)
private theorem r59729 : OptReplay.Span certDb 59729 59730 :=
  OptReplay.advanceRup certDb 59729 [(38966,265), (14095,368), (55379,281), (4092,289), (7476,282), (22555,337), (45536,291), (56213,339), (7510,512)] (by decide +kernel)
private theorem r59730 : OptReplay.Span certDb 59730 59731 :=
  OptReplay.advanceRup certDb 59730 [(59729,274), (55960,339), (4044,323), (56795,283), (3998,355), (7510,336), (7476,280), (45765,353), (56501,329), (16824,512)] (by decide +kernel)
private theorem r59731 : OptReplay.Span certDb 59731 59732 :=
  OptReplay.advanceRup certDb 59731 [(49485,377), (38966,265), (22389,507), (59730,331), (7508,328), (56501,281), (23672,337), (7476,282), (55462,259), (7510,338), (54904,275), (56786,315), (14095,368), (21389,304), (36496,312), (4086,512)] (by decide +kernel)
private theorem r59732 : OptReplay.Span certDb 59732 59733 :=
  OptReplay.advanceRup certDb 59732 [(7419,212), (7392,168), (7349,144), (47012,149), (54144,133), (16635,512)] (by decide +kernel)
private theorem r59733 : OptReplay.Span certDb 59733 59734 :=
  OptReplay.advanceRup certDb 59733 [(7369,148), (47012,213), (47069,133), (14004,512)] (by decide +kernel)
private theorem r59734 : OptReplay.Span certDb 59734 59735 :=
  OptReplay.advanceRup certDb 59734 [(37386,473), (7430,224), (7426,216), (5887,177), (5891,185), (5996,153), (7371,512)] (by decide +kernel)
private theorem r59735 : OptReplay.Span certDb 59735 59736 :=
  OptReplay.advanceRup certDb 59735 [(56840,472), (48542,512)] (by decide +kernel)
private theorem r59736 : OptReplay.Span certDb 59736 59737 :=
  OptReplay.advanceRup certDb 59736 [(58953,401), (7369,148), (47012,213), (59735,481), (7430,224), (58947,457), (25685,417), (35701,385), (59,489), (34723,465), (878,193), (799,249), (5888,169), (59733,237), (36898,197), (14004,132), (14054,188), (7413,204), (56802,165), (1007,181), (7380,160), (51567,244), (59734,220), (5680,512)] (by decide +kernel)
private theorem r59737 : OptReplay.Span certDb 59737 59738 :=
  OptReplay.advanceRup certDb 59737 [(58953,401), (59735,481), (7430,224), (37386,473), (58947,457), (25685,417), (35701,385), (59,489), (34723,465), (7369,148), (59736,233), (7434,236), (59733,192), (54250,221), (938,217), (7426,512)] (by decide +kernel)
private theorem r59738 : OptReplay.Span certDb 59738 59739 :=
  OptReplay.advanceRup certDb 59738 [(58947,457), (25685,417), (58953,401), (59735,481), (7430,224), (6009,161), (7380,164), (972,177), (969,193), (37386,473), (59,489), (7434,236), (14067,204), (54146,496), (870,141), (868,197), (56759,133), (56744,433), (55050,253), (7400,180), (7355,156), (980,512)] (by decide +kernel)
private theorem r59739 : OptReplay.Span certDb 59739 59740 :=
  OptReplay.advanceRup certDb 59739 [(58953,401), (59735,481), (7430,224), (59737,144), (6009,161), (974,129), (59738,232), (5888,169), (887,137), (7348,512)] (by decide +kernel)
private theorem r59740 : OptReplay.Span certDb 59740 59741 :=
  OptReplay.advanceRup certDb 59740 [(7419,212), (47012,149), (7369,144), (878,193), (799,249), (841,241), (877,201), (56525,129), (7421,216), (40417,177), (7392,168), (5895,161), (5904,153), (7380,164), (14034,188), (47538,197), (6117,205), (59732,237), (7413,512)] (by decide +kernel)
private theorem r59741 : OptReplay.Span certDb 59741 59742 :=
  OptReplay.advanceRup certDb 59741 [(7419,212), (47012,149), (14067,204), (16635,196), (868,512)] (by decide +kernel)
private theorem r59742 : OptReplay.Span certDb 59742 59743 :=
  OptReplay.advanceRup certDb 59742 [(59,489), (41723,493), (45711,421), (46235,469), (55845,441), (368,413), (53427,437), (373,405), (46013,460), (56552,453), (34723,465), (35701,385), (58953,401), (58947,457), (25685,417), (59735,481), (38374,485), (7430,224), (352,429), (46217,477), (52269,509), (59739,209), (59740,233), (7434,236), (7419,212), (47012,149), (7369,144), (37386,473), (56070,500), (48928,444), (47020,177), (57407,216), (6094,153), (5522,249), (54113,245), (14034,188), (933,221), (1005,181), (5461,253), (14075,496), (45462,392), (1638,512)] (by decide +kernel)
private theorem r59743 : OptReplay.Span certDb 59743 59744 :=
  OptReplay.advanceRup certDb 59743 [(7419,212), (57126,156), (47592,133), (47012,149), (14067,204), (59741,128), (6117,189), (52967,177), (914,153), (14034,512)] (by decide +kernel)
private theorem r59744 : OptReplay.Span certDb 59744 59745 :=
  OptReplay.advanceRup certDb 59744 [(59,489), (41723,493), (45711,421), (46235,469), (55845,441), (368,413), (53427,437), (373,405), (46013,460), (56552,453), (34723,465), (35701,385), (58953,401), (58947,457), (25685,417), (59735,481), (38374,485), (7430,224), (352,429), (46217,477), (52269,509), (59739,209), (59740,233), (7434,236), (7419,212), (47012,149), (7369,144), (7380,164), (59743,192), (910,129), (47020,177), (48895,137), (59742,169), (7348,512)] (by decide +kernel)
private theorem r59745 : OptReplay.Span certDb 59745 59746 :=
  OptReplay.advanceRup certDb 59745 [(58953,401), (59735,481), (58947,457), (25685,417), (35701,385), (59,489), (34723,465), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (368,413), (55845,441), (46235,469), (46217,477), (352,429), (45711,421), (7430,224), (59739,209), (7419,212), (59740,233), (7434,236), (59744,160), (909,193), (14067,204), (59743,165), (958,181), (39858,245), (7386,512)] (by decide +kernel)
private theorem r59746 : OptReplay.Span certDb 59746 59747 :=
  OptReplay.advanceRup certDb 59746 [(44821,161), (52967,177), (914,153), (7380,164), (14034,188), (5846,141), (52172,512)] (by decide +kernel)
private theorem r59747 : OptReplay.Span certDb 59747 59748 :=
  OptReplay.advanceRup certDb 59747 [(7419,212), (56481,133), (47012,149), (7369,144), (36811,197), (59746,129), (16635,192), (909,161), (47020,177), (6021,153), (7380,164), (14034,188), (5846,141), (52172,512)] (by decide +kernel)
private theorem r59748 : OptReplay.Span certDb 59748 59749 :=
  OptReplay.advanceRup certDb 59748 [(7380,164), (56929,221), (7426,216), (939,201), (6094,153), (21809,240), (7350,248), (52921,512)] (by decide +kernel)
private theorem r59749 : OptReplay.Span certDb 59749 59750 :=
  OptReplay.advanceRup certDb 59749 [(56481,133), (47012,149), (5961,165), (55935,141), (59681,173), (7353,512)] (by decide +kernel)
private theorem r59750 : OptReplay.Span certDb 59750 59751 :=
  OptReplay.advanceRup certDb 59750 [(7419,212), (47012,149), (943,193), (44681,129), (16635,512)] (by decide +kernel)
private theorem r59751 : OptReplay.Span certDb 59751 59752 :=
  OptReplay.advanceRup certDb 59751 [(7419,212), (47012,149), (7369,144), (36811,197), (7434,236), (56481,133), (59747,225), (59749,221), (7426,216), (59750,161), (53832,169), (45686,185), (7393,248), (797,241), (5536,177), (7382,512)] (by decide +kernel)
private theorem r59752 : OptReplay.Span certDb 59752 59753 :=
  OptReplay.advanceRup certDb 59752 [(34723,465), (7419,212), (47012,149), (7369,144), (883,193), (36811,197), (59735,481), (37386,473), (35701,385), (827,245), (866,205), (56481,133), (59749,221), (16635,128), (39865,181), (7426,216), (56525,225), (1041,153), (48511,201), (41913,249), (49936,176), (14075,496), (56523,169), (56744,433), (14052,512)] (by decide +kernel)
private theorem r59753 : OptReplay.Span certDb 59753 59754 :=
  OptReplay.advanceRup certDb 59753 [(34723,465), (7419,212), (47012,149), (56106,253), (25685,417), (56525,225), (1041,153), (48511,201), (41913,249), (49936,176), (50410,161), (56523,169), (7380,164), (902,181), (831,245), (37368,205), (14052,432), (14075,496), (56744,512)] (by decide +kernel)
private theorem r59754 : OptReplay.Span certDb 59754 59755 :=
  OptReplay.advanceRup certDb 59754 [(47012,149), (56701,245), (7365,512)] (by decide +kernel)
private theorem r59755 : OptReplay.Span certDb 59755 59756 :=
  OptReplay.advanceRup certDb 59755 [(59735,481), (37386,473), (25685,417), (35701,385), (59,489), (34723,465), (7419,212), (47012,149), (36811,197), (7369,144), (59751,232), (883,193), (842,241), (59752,237), (59754,140), (56117,133), (16635,128), (41913,249), (50410,161), (7380,164), (57132,216), (59753,220), (56929,512)] (by decide +kernel)
private theorem r59756 : OptReplay.Span certDb 59756 59757 :=
  OptReplay.advanceRup certDb 59756 [(887,137), (974,129), (5888,169), (6009,161), (7348,512)] (by decide +kernel)
private theorem r59757 : OptReplay.Span certDb 59757 59758 :=
  OptReplay.advanceRup certDb 59757 [(59754,140), (5961,165), (56017,181), (14045,496), (7400,432), (56744,512)] (by decide +kernel)
private theorem r59758 : OptReplay.Span certDb 59758 59759 :=
  OptReplay.advanceRup certDb 59758 [(33956,205), (33109,245), (56106,253), (59757,213), (36412,172), (58110,156), (57639,512)] (by decide +kernel)
private theorem r59759 : OptReplay.Span certDb 59759 59760 :=
  OptReplay.advanceRup certDb 59759 [(59735,481), (37386,473), (7369,144), (972,177), (59756,225), (56914,217), (7426,220), (56929,165), (59758,236), (55935,141), (59681,173), (7353,512)] (by decide +kernel)
private theorem r59760 : OptReplay.Span certDb 59760 59761 :=
  OptReplay.advanceRup certDb 59760 [(56055,181), (55343,496), (7400,432), (56744,512)] (by decide +kernel)
private theorem r59761 : OptReplay.Span certDb 59761 59762 :=
  OptReplay.advanceRup certDb 59761 [(5658,189), (5683,157), (32820,153), (7376,512)] (by decide +kernel)
private theorem r59762 : OptReplay.Span certDb 59762 59763 :=
  OptReplay.advanceRup certDb 59762 [(58947,457), (25685,417), (59760,237), (59,489), (34728,392), (56744,497), (1751,409), (59761,245), (14045,164), (933,189), (43535,157), (32820,153), (7376,512)] (by decide +kernel)
private theorem r59763 : OptReplay.Span certDb 59763 59764 :=
  OptReplay.advanceRup certDb 59763 [(58947,457), (25685,417), (59,489), (59756,225), (59760,237), (59762,433), (7400,180), (1007,189), (32820,153), (49936,200), (7350,248), (5498,512)] (by decide +kernel)
private theorem r59764 : OptReplay.Span certDb 59764 59765 :=
  OptReplay.advanceRup certDb 59764 [(878,225), (39429,240), (40766,160), (5725,512)] (by decide +kernel)
private theorem r59765 : OptReplay.Span certDb 59765 59766 :=
  OptReplay.advanceRup certDb 59765 [(47012,213), (58953,401), (59735,481), (58947,457), (25685,417), (35701,385), (59,489), (34723,465), (54325,172), (59763,145), (14004,192), (878,225), (50132,137), (59760,237), (56889,249), (59764,169), (58954,165), (14054,188), (1007,181), (5680,245), (7400,432), (14045,496), (56744,512)] (by decide +kernel)
private theorem r59766 : OptReplay.Span certDb 59766 59767 :=
  OptReplay.advanceRup certDb 59766 [(58953,401), (59735,481), (37386,473), (58947,457), (25685,417), (35701,385), (34723,465), (59759,148), (47012,213), (53685,177), (48887,129), (59765,221), (7426,216), (938,193), (14004,144), (59756,225), (56914,512)] (by decide +kernel)
private theorem r59767 : OptReplay.Span certDb 59767 59768 :=
  OptReplay.advanceRup certDb 59767 [(58953,401), (58947,457), (59755,208), (59735,481), (37386,473), (25685,417), (34723,465), (59766,132), (47058,149), (904,165), (7369,144), (7380,160), (972,177), (59756,225), (56914,217), (7426,220), (33109,245), (33956,205), (57219,180), (53195,173), (14045,496), (5960,213), (5967,189), (56744,433), (14034,152), (6135,201), (6209,169), (16700,512)] (by decide +kernel)
private theorem r59768 : OptReplay.Span certDb 59768 59769 :=
  OptReplay.advanceRup certDb 59768 [(972,177), (59735,481), (37386,473), (56914,217), (7426,220), (59760,149), (55935,141), (14034,188), (52172,512)] (by decide +kernel)
private theorem r59769 : OptReplay.Span certDb 59769 59770 :=
  OptReplay.advanceRup certDb 59769 [(866,205), (35701,385), (34723,465), (969,193), (974,129), (40346,153), (59768,224), (6009,161), (7380,164), (904,133), (54899,148), (55198,220), (5859,512)] (by decide +kernel)
private theorem r59770 : OptReplay.Span certDb 59770 59771 :=
  OptReplay.advanceRup certDb 59770 [(35701,385), (59,489), (34723,465), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (46217,477), (56070,500), (48928,444), (373,405), (41723,493), (368,413), (55845,441), (46235,469), (352,429), (45711,421), (58953,401), (58947,457), (25685,417), (59745,228), (59755,208), (59767,233), (7434,236), (866,205), (59769,145), (7369,148), (59733,192), (55198,220), (40367,161), (5859,165), (7380,512)] (by decide +kernel)
private theorem r59771 : OptReplay.Span certDb 59771 59772 :=
  OptReplay.advanceRup certDb 59771 [(59,489), (7434,236), (867,197), (7408,192), (40367,161), (938,217), (14039,188), (52172,140), (55935,221), (5846,165), (7426,472), (7380,416), (2830,457), (30697,512)] (by decide +kernel)
private theorem r59772 : OptReplay.Span certDb 59772 59773 :=
  OptReplay.advanceRup certDb 59772 [(867,197), (39865,181), (7408,192), (7400,176), (5909,512)] (by decide +kernel)
private theorem r59773 : OptReplay.Span certDb 59773 59774 :=
  OptReplay.advanceRup certDb 59773 [(878,225), (970,129), (5909,177), (7350,152), (59764,169), (7400,180), (49060,160), (14054,188), (1005,165), (903,157), (830,245), (46123,512)] (by decide +kernel)
private theorem r59774 : OptReplay.Span certDb 59774 59775 :=
  OptReplay.advanceRup certDb 59774 [(59772,237), (55078,249), (59773,193), (7408,196), (36811,213), (901,133), (54922,253), (53685,177), (7424,244), (7400,180), (830,512)] (by decide +kernel)
private theorem r59775 : OptReplay.Span certDb 59775 59776 :=
  OptReplay.advanceRup certDb 59775 [(36811,213), (901,133), (56135,181), (53685,177), (7400,512)] (by decide +kernel)
private theorem r59776 : OptReplay.Span certDb 59776 59777 :=
  OptReplay.advanceRup certDb 59776 [(59774,220), (59775,197), (7408,192), (878,225), (969,145), (5909,177), (882,185), (59764,169), (7400,180), (7371,152), (49060,160), (57478,157), (55714,165), (830,245), (46123,512)] (by decide +kernel)
private theorem r59777 : OptReplay.Span certDb 59777 59778 :=
  OptReplay.advanceRup certDb 59777 [(38880,393), (56211,433), (35701,385), (59,489), (34723,465), (7566,480), (25685,417), (60,409), (54,497), (36263,205), (59776,512)] (by decide +kernel)
private theorem r59778 : OptReplay.Span certDb 59778 59779 :=
  OptReplay.advanceRup certDb 59778 [(7551,472), (19480,512)] (by decide +kernel)
private theorem r59779 : OptReplay.Span certDb 59779 59780 :=
  OptReplay.advanceRup certDb 59779 [(38966,265), (44873,321), (7460,266), (7360,270), (7502,322), (42645,347), (42251,259), (4052,315), (7333,350), (7267,262), (7315,318), (42344,512)] (by decide +kernel)
private theorem r59780 : OptReplay.Span certDb 59780 59781 :=
  OptReplay.advanceRup certDb 59780 [(43511,379), (477,267), (476,275), (475,355), (7345,382), (7278,270), (7286,278), (7336,358), (49385,512)] (by decide +kernel)
private theorem r59781 : OptReplay.Span certDb 59781 59782 :=
  OptReplay.advanceRup certDb 59781 [(59780,363), (7520,360), (59779,257), (41299,262), (53410,264), (21378,258), (36684,321), (491,369), (55099,323), (7502,512)] (by decide +kernel)
private theorem r59782 : OptReplay.Span certDb 59782 59783 :=
  OptReplay.advanceRup certDb 59782 [(489,353), (491,265), (7431,358), (53410,256), (7360,270), (4091,297), (4092,289), (7391,302), (22555,337), (665,335), (4556,311), (14064,512)] (by decide +kernel)
private theorem r59783 : OptReplay.Span certDb 59783 59784 :=
  OptReplay.advanceRup certDb 59783 [(7460,266), (7360,270), (21675,275), (56850,331), (7286,278), (7324,334), (5092,319), (755,263), (4538,359), (587,351), (7315,314), (7267,258), (7336,354), (7333,346), (4637,512)] (by decide +kernel)
private theorem r59784 : OptReplay.Span certDb 59784 59785 :=
  OptReplay.advanceRup certDb 59784 [(59783,264), (25752,305), (754,281), (28492,321), (21379,306), (7476,282), (7502,322), (31771,512)] (by decide +kernel)
private theorem r59785 : OptReplay.Span certDb 59785 59786 :=
  OptReplay.advanceRup certDb 59785 [(59778,416), (2142,497), (36884,409), (38880,393), (56211,433), (35701,385), (59,489), (34723,465), (1233,402), (57582,82), (55859,3), (46595,395), (59775,197), (7408,192), (47385,201), (970,129), (5909,177), (50132,137), (59764,169), (7400,180), (56889,249), (49060,160), (57478,157), (55714,165), (5960,213), (830,245), (52973,253), (5967,189), (5755,241), (14054,236), (56055,149), (40610,173), (57947,79), (40769,23), (1249,206), (1234,150), (57985,247), (49959,143), (50012,215), (40768,86), (1264,118), (38393,7), (1048,127), (57230,15), (36951,39), (34619,95), (56465,111), (43580,63), (57231,103), (57078,70), (1240,166), (40704,231), (56127,175), (59781,371), (7522,368), (59782,361), (7520,362), (59784,257), (53410,264), (21378,258), (55340,283), (7476,280), (49376,337), (56727,296), (7510,338), (3633,377), (48258,355), (44660,512)] (by decide +kernel)
private theorem r59786 : OptReplay.Span certDb 59786 59787 :=
  OptReplay.advanceRup certDb 59786 [(38880,393), (56211,433), (35701,385), (59,489), (34723,465), (56070,500), (48928,444), (45711,421), (49053,123), (45723,451), (1260,106), (1236,26), (56076,19), (1233,402), (57582,82), (40493,75), (50358,467), (18505,99), (59771,232), (59777,456), (36884,409), (36263,205), (59778,416), (2653,481), (2830,473), (59725,225), (59785,221), (7426,216), (938,193), (56914,145), (7408,196), (36811,213), (901,133), (14004,512)] (by decide +kernel)
private theorem r59787 : OptReplay.Span certDb 59787 59788 :=
  OptReplay.advanceRup certDb 59787 [(7419,212), (36811,197), (7408,192), (7426,216), (59610,153), (5496,249), (7376,156), (14075,244), (55118,169), (827,237), (5690,189), (14054,512)] (by decide +kernel)
private theorem r59788 : OptReplay.Span certDb 59788 59789 :=
  OptReplay.advanceRup certDb 59788 [(34723,465), (7419,212), (36811,197), (7408,192), (38880,393), (56211,433), (59,489), (36884,409), (59778,416), (2142,497), (2653,481), (2830,473), (59787,220), (5960,181), (59749,237), (7400,176), (59754,140), (59690,161), (5918,169), (936,157), (40340,153), (7376,512)] (by decide +kernel)
private theorem r59789 : OptReplay.Span certDb 59789 59790 :=
  OptReplay.advanceRup certDb 59789 [(878,225), (801,249), (5918,177), (57687,240), (7400,180), (5725,161), (902,165), (7380,512)] (by decide +kernel)
private theorem r59790 : OptReplay.Span certDb 59790 59791 :=
  OptReplay.advanceRup certDb 59790 [(34723,465), (7419,212), (36811,197), (7408,192), (38880,393), (56211,433), (879,201), (59788,457), (25685,417), (59789,169), (7392,176), (14052,180), (59690,161), (902,165), (7380,512)] (by decide +kernel)
private theorem r59791 : OptReplay.Span certDb 59791 59792 :=
  OptReplay.advanceRup certDb 59791 [(59,489), (7434,236), (34723,465), (7419,212), (59749,221), (39865,181), (827,245), (38880,393), (56211,433), (7566,480), (25685,417), (14052,168), (49008,145), (54,497), (1020,161), (14022,140), (7380,164), (5846,512)] (by decide +kernel)
private theorem r59792 : OptReplay.Span certDb 59792 59793 :=
  OptReplay.advanceRup certDb 59792 [(34723,465), (7419,212), (36811,197), (7408,192), (38880,393), (56211,433), (59,489), (59790,233), (7434,236), (827,245), (59749,221), (39865,181), (7400,176), (59791,456), (36884,409), (59778,416), (2142,497), (2830,473), (35388,248), (7426,216), (806,153), (5536,145), (7376,156), (14022,140), (5848,512)] (by decide +kernel)
private theorem r59793 : OptReplay.Span certDb 59793 59794 :=
  OptReplay.advanceRup certDb 59793 [(34723,465), (35701,385), (7527,400), (31211,473), (40589,512)] (by decide +kernel)
private theorem r59794 : OptReplay.Span certDb 59794 59795 :=
  OptReplay.advanceRup certDb 59794 [(59793,409), (38880,393), (56211,433), (59,489), (45711,421), (59786,209), (36263,205), (59792,512)] (by decide +kernel)
private theorem r59795 : OptReplay.Span certDb 59795 59796 :=
  OptReplay.advanceRup certDb 59795 [(59,489), (59725,225), (7430,512)] (by decide +kernel)
private theorem r59796 : OptReplay.Span certDb 59796 59797 :=
  OptReplay.advanceRup certDb 59796 [(55197,150), (53383,215), (44857,191), (1246,62), (54993,79), (55027,255), (1249,206), (43519,158), (58012,512)] (by decide +kernel)
private theorem r59797 : OptReplay.Span certDb 59797 59798 :=
  OptReplay.advanceRup certDb 59797 [(26790,289), (49376,337), (4163,313), (7381,294), (7420,342), (7405,318), (53536,512)] (by decide +kernel)
private theorem r59798 : OptReplay.Span certDb 59798 59799 :=
  OptReplay.advanceRup certDb 59798 [(7460,266), (7360,270), (21675,275), (54896,279), (7286,512)] (by decide +kernel)
private theorem r59799 : OptReplay.Span certDb 59799 59800 :=
  OptReplay.advanceRup certDb 59799 [(751,283), (56850,331), (52911,306), (7476,280), (7508,328), (56172,339), (24149,337), (7510,512)] (by decide +kernel)
private theorem r59800 : OptReplay.Span certDb 59800 59801 :=
  OptReplay.advanceRup certDb 59800 [(754,281), (28492,321), (7476,282), (7502,322), (31771,512)] (by decide +kernel)
private theorem r59801 : OptReplay.Span certDb 59801 59802 :=
  OptReplay.advanceRup certDb 59801 [(49376,337), (678,329), (7510,338), (7508,330), (24082,512)] (by decide +kernel)
private theorem r59802 : OptReplay.Span certDb 59802 59803 :=
  OptReplay.advanceRup certDb 59802 [(3977,323), (56854,283), (48593,339), (7502,320), (7476,280), (7510,336), (52805,512)] (by decide +kernel)
private theorem r59803 : OptReplay.Span certDb 59803 59804 :=
  OptReplay.advanceRup certDb 59803 [(59802,363), (7520,360), (36684,321), (56074,305), (7502,322), (21379,306), (49317,379), (24063,298), (37926,512)] (by decide +kernel)
private theorem r59804 : OptReplay.Span certDb 59804 59805 :=
  OptReplay.advanceRup certDb 59804 [(54,497), (59793,409), (38880,393), (56211,433), (59,489), (34723,465), (59803,259), (59716,275), (59717,512)] (by decide +kernel)
private theorem r59805 : OptReplay.Span certDb 59805 59806 :=
  OptReplay.advanceRup certDb 59805 [(835,245), (53711,197), (5866,189), (53746,141), (7408,192), (14039,216), (14022,144), (6094,512)] (by decide +kernel)
private theorem r59806 : OptReplay.Span certDb 59806 59807 :=
  OptReplay.advanceRup certDb 59806 [(53425,197), (56732,189), (14039,512)] (by decide +kernel)
private theorem r59807 : OptReplay.Span certDb 59807 59808 :=
  OptReplay.advanceRup certDb 59807 [(59801,281), (7476,282), (4401,331), (52934,323), (7508,328), (7502,320), (36561,296), (23444,512)] (by decide +kernel)
private theorem r59808 : OptReplay.Span certDb 59808 59809 :=
  OptReplay.advanceRup certDb 59808 [(56840,472), (1673,417), (19480,457), (59793,409), (38880,393), (35701,385), (59,489), (34723,465), (7460,264), (491,361), (7520,362), (59807,259), (21378,256), (27482,306), (59800,512)] (by decide +kernel)
private theorem r59809 : OptReplay.Span certDb 59809 59810 :=
  OptReplay.advanceRup certDb 59809 [(491,361), (25752,305), (7520,362), (21379,306), (59800,512)] (by decide +kernel)
private theorem r59810 : OptReplay.Span certDb 59810 59811 :=
  OptReplay.advanceRup certDb 59810 [(56850,331), (7508,328), (29419,321), (7502,322), (19551,378), (31785,306), (47723,337), (41369,339), (7510,512)] (by decide +kernel)
private theorem r59811 : OptReplay.Span certDb 59811 59812 :=
  OptReplay.advanceRup certDb 59811 [(59810,363), (7520,360), (44873,321), (4092,289), (7502,322), (22555,337), (7510,338), (56667,283), (645,331), (7476,280), (7508,328), (38613,512)] (by decide +kernel)
private theorem r59812 : OptReplay.Span certDb 59812 59813 :=
  OptReplay.advanceRup certDb 59812 [(56132,221), (43682,253), (872,149), (53425,141), (5865,173), (57612,164), (56644,245), (57405,214), (54986,151), (1234,22), (58063,246), (55165,118), (45537,512)] (by decide +kernel)
private theorem r59813 : OptReplay.Span certDb 59813 59814 :=
  OptReplay.advanceRup certDb 59813 [(56022,87), (45537,215), (40106,206), (41797,63), (58911,174), (42465,512)] (by decide +kernel)
private theorem r59814 : OptReplay.Span certDb 59814 59815 :=
  OptReplay.advanceRup certDb 59814 [(4011,355), (751,283), (42251,323), (48154,307), (23618,339), (7476,280), (7502,320), (21379,304), (7510,336), (5052,512)] (by decide +kernel)
private theorem r59815 : OptReplay.Span certDb 59815 59816 :=
  OptReplay.advanceRup certDb 59815 [(38880,393), (7460,264), (59804,512)] (by decide +kernel)
private theorem r59816 : OptReplay.Span certDb 59816 59817 :=
  OptReplay.advanceRup certDb 59816 [(59795,480), (59793,409), (38880,393), (56211,433), (35701,385), (59,489), (34723,465), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (46595,395), (59815,266), (59728,257), (59814,259), (21378,512)] (by decide +kernel)
private theorem r59817 : OptReplay.Span certDb 59817 59818 :=
  OptReplay.advanceRup certDb 59817 [(368,413), (352,429), (46217,477), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (41723,493), (40574,411), (1236,26), (373,405), (1260,106), (56076,19), (1233,402), (50358,467), (46235,469), (53427,437), (45711,421), (46013,460), (46595,395), (7541,474), (53457,34), (22407,59), (18505,99), (56552,453), (48928,444), (49053,123), (38374,485), (52269,509), (57582,82), (40493,75), (52457,11), (55859,3), (53454,91), (22389,507), (57205,499), (55845,441), (34723,465), (59,489), (35701,385), (59770,449), (59793,409), (59794,229), (59795,480), (54,497), (56840,472), (1673,417), (19480,457), (59816,371), (7522,368), (59808,266), (59811,257), (21378,258), (56429,331), (7508,328), (49382,361), (7520,362), (59799,512)] (by decide +kernel)
private theorem r59818 : OptReplay.Span certDb 59818 59819 :=
  OptReplay.advanceRup certDb 59818 [(52911,306), (48399,339), (22750,304), (7510,336), (497,512)] (by decide +kernel)
private theorem r59819 : OptReplay.Span certDb 59819 59820 :=
  OptReplay.advanceRup certDb 59819 [(24540,275), (51184,299), (22389,507), (59818,363), (40813,347), (7520,360), (429,377), (14127,336), (497,305), (21379,306), (21391,338), (26803,512)] (by decide +kernel)
private theorem r59820 : OptReplay.Span certDb 59820 59821 :=
  OptReplay.advanceRup certDb 59820 [(27843,489), (54,497), (61,385), (27486,473), (7522,368), (7527,400), (1690,433), (59819,328), (38613,361), (24149,337), (676,305), (7510,338), (21379,306), (56172,512)] (by decide +kernel)
private theorem r59821 : OptReplay.Span certDb 59821 59822 :=
  OptReplay.advanceRup certDb 59821 [(38613,361), (24149,337), (7520,362), (7510,338), (52911,306), (56172,512)] (by decide +kernel)
private theorem r59822 : OptReplay.Span certDb 59822 59823 :=
  OptReplay.advanceRup certDb 59822 [(7510,338), (14127,472), (649,323), (56172,307), (52816,433), (7502,320), (21379,304), (52909,512)] (by decide +kernel)
private theorem r59823 : OptReplay.Span certDb 59823 59824 :=
  OptReplay.advanceRup certDb 59823 [(59820,481), (24540,275), (22389,507), (7522,368), (59821,329), (59818,363), (40813,347), (7520,360), (429,377), (59822,336), (49274,257), (4077,321), (34849,379), (7502,322), (29148,512)] (by decide +kernel)
private theorem r59824 : OptReplay.Span certDb 59824 59825 :=
  OptReplay.advanceRup certDb 59824 [(49274,257), (497,305), (40519,307), (21379,512)] (by decide +kernel)
private theorem r59825 : OptReplay.Span certDb 59825 59826 :=
  OptReplay.advanceRup certDb 59825 [(22389,507), (59821,329), (59818,363), (7520,360), (429,377), (59824,337), (7510,338), (649,323), (56172,307), (7502,320), (21379,304), (52909,512)] (by decide +kernel)
private theorem r59826 : OptReplay.Span certDb 59826 59827 :=
  OptReplay.advanceRup certDb 59826 [(7510,338), (649,323), (56172,307), (7502,320), (52911,363), (21379,304), (36624,257), (7520,360), (56893,512)] (by decide +kernel)
private theorem r59827 : OptReplay.Span certDb 59827 59828 :=
  OptReplay.advanceRup certDb 59827 [(56429,331), (51184,299), (53606,379), (52911,363), (31072,323), (21379,304), (52346,377), (7502,320), (49412,512)] (by decide +kernel)
private theorem r59828 : OptReplay.Span certDb 59828 59829 :=
  OptReplay.advanceRup certDb 59828 [(5065,257), (55970,377), (21388,512)] (by decide +kernel)
private theorem r59829 : OptReplay.Span certDb 59829 59830 :=
  OptReplay.advanceRup certDb 59829 [(31834,257), (42252,512)] (by decide +kernel)
private theorem r59830 : OptReplay.Span certDb 59830 59831 :=
  OptReplay.advanceRup certDb 59830 [(751,283), (7476,280), (59820,481), (51184,299), (22389,507), (7566,456), (59778,416), (47651,400), (59823,496), (123,433), (59825,369), (59826,336), (59827,306), (56172,339), (56171,355), (59829,329), (21391,304), (25732,273), (40616,265), (59828,361), (7461,512)] (by decide +kernel)
private theorem r59831 : OptReplay.Span certDb 59831 59832 :=
  OptReplay.advanceRup certDb 59831 [(25749,497), (22389,507), (31122,377), (49274,257), (59824,432), (52734,456), (19329,384), (39227,512)] (by decide +kernel)
private theorem r59832 : OptReplay.Span certDb 59832 59833 :=
  OptReplay.advanceRup certDb 59832 [(25231,393), (19329,384), (39227,457), (1748,401), (7508,328), (35699,256), (29419,512)] (by decide +kernel)
private theorem r59833 : OptReplay.Span certDb 59833 59834 :=
  OptReplay.advanceRup certDb 59833 [(22389,507), (751,283), (56429,331), (7476,280), (59820,481), (59830,488), (25749,497), (25231,393), (7522,368), (59831,337), (7510,338), (649,323), (56172,307), (56849,347), (7502,320), (59832,433), (7546,400), (7550,416), (21379,304), (2428,473), (3629,377), (14127,512)] (by decide +kernel)
private theorem r59834 : OptReplay.Span certDb 59834 59835 :=
  OptReplay.advanceRup certDb 59834 [(7510,338), (25749,497), (25231,393), (22862,385), (2428,473), (21378,256), (55536,377), (14127,346), (48557,307), (55992,283), (21379,304), (7476,280), (4167,512)] (by decide +kernel)
private theorem r59835 : OptReplay.Span certDb 59835 59836 :=
  OptReplay.advanceRup certDb 59835 [(4167,257), (21378,384), (57043,361), (56516,473), (42315,354), (7520,362), (14127,346), (4343,512)] (by decide +kernel)
private theorem r59836 : OptReplay.Span certDb 59836 59837 :=
  OptReplay.advanceRup certDb 59836 [(59835,305), (21379,306), (48399,363), (48557,347), (7520,360), (14127,472), (38613,329), (39209,385), (7489,296), (21378,256), (4091,512)] (by decide +kernel)
private theorem r59837 : OptReplay.Span certDb 59837 59838 :=
  OptReplay.advanceRup certDb 59837 [(429,361), (3629,305), (56752,329), (7520,362), (21379,306), (22750,512)] (by decide +kernel)
private theorem r59838 : OptReplay.Span certDb 59838 59839 :=
  OptReplay.advanceRup certDb 59838 [(52560,321), (56678,345), (4167,305), (23901,297), (21379,306), (7489,328), (48399,363), (38613,361), (7520,512)] (by decide +kernel)
private theorem r59839 : OptReplay.Span certDb 59839 59840 :=
  OptReplay.advanceRup certDb 59839 [(59837,377), (7558,456), (7510,338), (22389,507), (55126,273), (59838,257), (21378,384), (40362,497), (56516,473), (59836,282), (14127,346), (55992,512)] (by decide +kernel)
private theorem r59840 : OptReplay.Span certDb 59840 59841 :=
  OptReplay.advanceRup certDb 59840 [(7510,338), (22389,507), (59837,377), (59839,392), (27380,385), (46530,346), (21378,256), (48557,307), (4167,305), (21379,512)] (by decide +kernel)
private theorem r59841 : OptReplay.Span certDb 59841 59842 :=
  OptReplay.advanceRup certDb 59841 [(7510,338), (22389,507), (7546,400), (7558,456), (59778,416), (59834,489), (59840,281), (7476,282), (674,331), (23106,299), (56667,323), (34746,307), (7502,320), (21379,304), (38553,329), (18545,297), (21413,512)] (by decide +kernel)
private theorem r59842 : OptReplay.Span certDb 59842 59843 :=
  OptReplay.advanceRup certDb 59842 [(48921,497), (38893,393), (7510,338), (7538,400), (52816,473), (1748,385), (21378,256), (55536,377), (14127,346), (23039,363), (606,323), (7520,360), (7502,320), (44873,512)] (by decide +kernel)
private theorem r59843 : OptReplay.Span certDb 59843 59844 :=
  OptReplay.advanceRup certDb 59843 [(29419,329), (26490,273), (693,289), (34562,313), (42072,305), (7508,330), (32585,379), (674,283), (646,307), (23238,275), (5009,291), (21406,442), (7478,418), (234,512)] (by decide +kernel)
private theorem r59844 : OptReplay.Span certDb 59844 59845 :=
  OptReplay.advanceRup certDb 59844 [(7408,192), (909,161), (47020,177), (14039,216), (938,209), (5727,241), (58956,144), (7419,212), (6094,153), (47012,149), (14034,512)] (by decide +kernel)
private theorem r59845 : OptReplay.Span certDb 59845 59846 :=
  OptReplay.advanceRup certDb 59845 [(868,237), (48936,156), (52073,512)] (by decide +kernel)
private theorem r59846 : OptReplay.Span certDb 59846 59847 :=
  OptReplay.advanceRup certDb 59846 [(59844,196), (928,221), (59845,165), (54170,148), (993,133), (48908,157), (56836,253), (7355,512)] (by decide +kernel)
private theorem r59847 : OptReplay.Span certDb 59847 59848 :=
  OptReplay.advanceRup certDb 59847 [(957,213), (990,165), (6165,157), (6164,173), (7419,208), (49288,169), (7390,512)] (by decide +kernel)
private theorem r59848 : OptReplay.Span certDb 59848 59849 :=
  OptReplay.advanceRup certDb 59848 [(59846,188), (59847,197), (7408,192), (909,161), (7380,164), (42167,173), (6117,213), (48917,157), (7390,168), (7419,208), (7376,152), (6008,512)] (by decide +kernel)
private theorem r59849 : OptReplay.Span certDb 59849 59850 :=
  OptReplay.advanceRup certDb 59849 [(7430,224), (7408,192), (7413,236), (909,161), (47020,177), (874,149), (56469,245), (7380,164), (7369,144), (1005,181), (6021,153), (16692,240), (59672,512)] (by decide +kernel)
private theorem r59850 : OptReplay.Span certDb 59850 59851 :=
  OptReplay.advanceRup certDb 59850 [(7430,224), (59849,196), (47538,213), (991,149), (990,165), (7419,208), (7369,144), (7380,160), (6009,512)] (by decide +kernel)
private theorem r59851 : OptReplay.Span certDb 59851 59852 :=
  OptReplay.advanceRup certDb 59851 [(7380,160), (909,193), (911,177), (14067,232), (48937,148), (5895,169), (7390,172), (45994,244), (57408,512)] (by decide +kernel)
private theorem r59852 : OptReplay.Span certDb 59852 59853 :=
  OptReplay.advanceRup certDb 59852 [(911,177), (48937,512)] (by decide +kernel)
private theorem r59853 : OptReplay.Span certDb 59853 59854 :=
  OptReplay.advanceRup certDb 59853 [(6021,193), (56493,233), (14067,512)] (by decide +kernel)
private theorem r59854 : OptReplay.Span certDb 59854 59855 :=
  OptReplay.advanceRup certDb 59854 [(7430,224), (59848,205), (59850,189), (59844,196), (59851,164), (48936,156), (43535,149), (7369,144), (59852,161), (59853,153), (14034,176), (47020,193), (48934,129), (14067,232), (22861,512)] (by decide +kernel)
private theorem r59855 : OptReplay.Span certDb 59855 59856 :=
  OptReplay.advanceRup certDb 59855 [(7419,208), (44821,129), (911,177), (59852,148), (5517,249), (41299,262), (41271,310), (57408,245), (48527,382), (58067,335), (3227,375), (7324,78), (7342,118), (37002,87), (40102,23), (58059,512)] (by decide +kernel)
private theorem r59856 : OptReplay.Span certDb 59856 59857 :=
  OptReplay.advanceRup certDb 59856 [(900,165), (57408,245), (867,237), (36811,213), (897,205), (58766,86), (34967,95), (56059,127), (58058,103), (56038,7), (7273,30), (59665,206), (25096,119), (58056,512)] (by decide +kernel)
private theorem r59857 : OptReplay.Span certDb 59857 59858 :=
  OptReplay.advanceRup certDb 59857 [(54922,253), (867,237), (7397,172), (36811,213), (900,165), (897,205), (43566,220), (5987,157), (6195,181), (57408,245), (55333,176), (7376,152), (53158,249), (6146,129), (48527,382), (41299,262), (383,359), (7431,230), (59856,22), (40770,119), (36979,38), (55150,191), (1264,246), (35810,78), (46155,214), (49037,512)] (by decide +kernel)
private theorem r59858 : OptReplay.Span certDb 59858 59859 :=
  OptReplay.advanceRup certDb 59858 [(897,205), (900,165), (36811,213), (867,237), (901,133), (54922,253), (7380,160), (7419,208), (7397,172), (59855,225), (59857,149), (7369,144), (58110,156), (56914,217), (56809,185), (969,193), (5966,221), (16697,512)] (by decide +kernel)
private theorem r59859 : OptReplay.Span certDb 59859 59860 :=
  OptReplay.advanceRup certDb 59859 [(7369,144), (56106,253), (969,209), (7419,212), (48931,177), (36930,181), (54976,164), (14034,152), (52069,133), (7374,156), (831,245), (5974,173), (6094,217), (57394,141), (7390,168), (14039,160), (59714,512)] (by decide +kernel)
private theorem r59860 : OptReplay.Span certDb 59860 59861 :=
  OptReplay.advanceRup certDb 59860 [(59858,197), (7408,192), (59844,225), (41970,129), (41299,262), (59859,148), (47012,213), (7419,208), (969,145), (938,217), (14039,160), (40367,232), (6138,177), (6140,169), (994,185), (49522,137), (41271,310), (7390,172), (56889,249), (43566,220), (55343,237), (48527,382), (58067,335), (3227,375), (7324,78), (38541,295), (7342,118), (55274,319), (56882,238), (45591,279), (7405,190), (7370,150), (863,512)] (by decide +kernel)
private theorem r59861 : OptReplay.Span certDb 59861 59862 :=
  OptReplay.advanceRup certDb 59861 [(47012,213), (5990,165), (7419,208), (7380,160), (49868,172), (6138,177), (909,225), (5668,245), (14045,512)] (by decide +kernel)
private theorem r59862 : OptReplay.Span certDb 59862 59863 :=
  OptReplay.advanceRup certDb 59862 [(883,233), (45711,421), (5974,165), (55557,249), (7380,160), (943,217), (43934,512)] (by decide +kernel)
private theorem r59863 : OptReplay.Span certDb 59863 59864 :=
  OptReplay.advanceRup certDb 59863 [(943,217), (6209,153), (40368,240), (7362,200), (5764,512)] (by decide +kernel)
private theorem r59864 : OptReplay.Span certDb 59864 59865 :=
  OptReplay.advanceRup certDb 59864 [(53427,437), (46013,460), (56552,453), (373,405), (41723,493), (368,413), (38374,485), (46235,469), (352,429), (45711,421), (7408,192), (59861,149), (7369,144), (56106,253), (969,209), (883,233), (7419,212), (48931,177), (48895,137), (59862,173), (7390,168), (59863,161), (7380,164), (37368,205), (56929,221), (5989,157), (57354,237), (7376,152), (6021,225), (6190,201), (16721,512)] (by decide +kernel)
private theorem r59865 : OptReplay.Span certDb 59865 59866 :=
  OptReplay.advanceRup certDb 59865 [(59864,196), (36811,213), (54922,253), (931,221), (56857,172), (7424,244), (5668,512)] (by decide +kernel)
private theorem r59866 : OptReplay.Span certDb 59866 59867 :=
  OptReplay.advanceRup certDb 59866 [(54922,253), (53551,141), (36811,213), (897,205), (867,237), (50663,172), (7419,208), (900,165), (7380,160), (7424,244), (43566,149), (53826,217), (7369,144), (59852,225), (969,193), (56809,185), (16697,512)] (by decide +kernel)
private theorem r59867 : OptReplay.Span certDb 59867 59868 :=
  OptReplay.advanceRup certDb 59867 [(972,177), (6009,225), (55333,512)] (by decide +kernel)
private theorem r59868 : OptReplay.Span certDb 59868 59869 :=
  OptReplay.advanceRup certDb 59868 [(7510,338), (21387,274), (59860,50), (5039,291), (1214,43), (7478,418), (31996,442), (34005,512)] (by decide +kernel)
private theorem r59869 : OptReplay.Span certDb 59869 59870 :=
  OptReplay.advanceRup certDb 59869 [(7510,338), (59868,322), (24629,275), (56667,283), (38303,291), (21406,442), (7478,418), (234,512)] (by decide +kernel)
private theorem r59870 : OptReplay.Span certDb 59870 59871 :=
  OptReplay.advanceRup certDb 59870 [(7510,338), (59869,306), (651,275), (25619,323), (21387,512)] (by decide +kernel)
private theorem r59871 : OptReplay.Span certDb 59871 59872 :=
  OptReplay.advanceRup certDb 59871 [(7510,338), (59843,257), (22389,507), (7508,328), (574,353), (36561,296), (55979,305), (33575,313), (38553,280), (34719,273), (56752,377), (45520,289), (59870,378), (25294,307), (34797,275), (28708,323), (21387,512)] (by decide +kernel)
private theorem r59872 : OptReplay.Span certDb 59872 59873 :=
  OptReplay.advanceRup certDb 59872 [(7510,338), (59843,257), (59871,330), (645,323), (3573,379), (23238,275), (21387,512)] (by decide +kernel)
private theorem r59873 : OptReplay.Span certDb 59873 59874 :=
  OptReplay.advanceRup certDb 59873 [(36811,213), (900,165), (897,205), (40770,23), (36108,87), (58766,512)] (by decide +kernel)
private theorem r59874 : OptReplay.Span certDb 59874 59875 :=
  OptReplay.advanceRup certDb 59874 [(897,205), (900,165), (36811,213), (867,237), (54922,253), (59866,220), (7380,160), (7419,208), (50663,172), (5966,157), (56135,181), (56804,245), (36976,148), (53158,249), (48527,382), (59873,119), (7342,374), (56072,359), (377,351), (7333,94), (36429,39), (36979,23), (13971,310), (7286,278), (27624,512)] (by decide +kernel)
private theorem r59875 : OptReplay.Span certDb 59875 59876 :=
  OptReplay.advanceRup certDb 59875 [(43566,220), (55343,237), (47012,213), (14045,244), (5696,205), (55445,23), (7286,278), (27624,375), (3294,351), (7342,118), (7333,94), (7427,222), (36108,87), (36429,39), (1047,127), (48362,191), (37326,151), (43689,207), (57999,512)] (by decide +kernel)
private theorem r59876 : OptReplay.Span certDb 59876 59877 :=
  OptReplay.advanceRup certDb 59876 [(36108,87), (1252,214), (49928,175), (50012,151), (7391,302), (55641,223), (3292,351), (7427,512)] (by decide +kernel)
private theorem r59877 : OptReplay.Span certDb 59877 59878 :=
  OptReplay.advanceRup certDb 59877 [(45723,451), (55845,441), (352,429), (46217,477), (56070,500), (57205,499), (57227,459), (57226,491), (7567,482), (41723,493), (40574,411), (368,413), (1236,26), (373,405), (1260,106), (56076,19), (1233,402), (50358,467), (59817,425), (59833,259), (45711,421), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (46235,469), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (46595,395), (18505,99), (55859,3), (53454,91), (7541,474), (53457,34), (37976,426), (36387,115), (7510,338), (59841,432), (38893,393), (48921,497), (59842,488), (27843,481), (19329,384), (36810,417), (39227,457), (1748,401), (41573,472), (59854,228), (59865,189), (59872,321), (7502,322), (24629,275), (56667,283), (645,331), (606,347), (38303,291), (7476,280), (7508,328), (56752,377), (38613,361), (676,305), (55996,345), (45520,289), (23901,297), (23300,354), (7478,418), (3537,379), (38360,443), (25619,307), (31996,42), (21525,51), (59874,197), (7408,192), (59844,225), (59859,148), (47012,213), (47058,133), (7419,208), (938,217), (14039,160), (40367,232), (6138,177), (6140,169), (49522,137), (41271,310), (7390,172), (56889,249), (55533,253), (43566,220), (55343,237), (48527,382), (59875,164), (902,181), (831,245), (37368,205), (43535,157), (1025,141), (59876,119), (1264,246), (54972,215), (1252,86), (45999,23), (55335,78), (52026,512)] (by decide +kernel)
private theorem r59878 : OptReplay.Span certDb 59878 59879 :=
  OptReplay.advanceRup certDb 59878 [(23566,347), (25619,307), (19551,363), (7512,338), (49679,291), (31769,283), (645,331), (7476,280), (7508,328), (38613,361), (24149,512)] (by decide +kernel)
private theorem r59879 : OptReplay.Span certDb 59879 59880 :=
  OptReplay.advanceRup certDb 59879 [(494,345), (497,305), (31122,377), (22389,507), (59878,323), (7502,320), (4136,265), (658,257), (4077,361), (32084,329), (58788,330), (57587,289), (674,283), (56394,347), (673,299), (22751,307), (7452,354), (24936,314), (7512,338), (4642,275), (32526,291), (37626,442), (7478,418), (234,512)] (by decide +kernel)
private theorem r59880 : OptReplay.Span certDb 59880 59881 :=
  OptReplay.advanceRup certDb 59880 [(497,305), (7551,472), (19480,457), (31043,393), (27486,481), (7558,432), (50018,401), (7526,384), (59879,378), (32585,328), (32084,321), (31915,289), (41724,256), (7502,322), (22555,361), (49274,281), (28708,306), (7476,282), (571,355), (674,331), (14123,512)] (by decide +kernel)
private theorem r59881 : OptReplay.Span certDb 59881 59882 :=
  OptReplay.advanceRup certDb 59881 [(902,181), (900,197), (56929,148), (5859,237), (5432,253), (7400,176), (38839,172), (7408,192), (972,145), (5909,233), (53619,512)] (by decide +kernel)
private theorem r59882 : OptReplay.Span certDb 59882 59883 :=
  OptReplay.advanceRup certDb 59882 [(47058,133), (7419,208), (972,145), (849,241), (53685,233), (14004,192), (7361,136), (40367,161), (47642,217), (6141,153), (7376,156), (1009,189), (5987,197), (14039,512)] (by decide +kernel)
private theorem r59883 : OptReplay.Span certDb 59883 59884 :=
  OptReplay.advanceRup certDb 59883 [(969,145), (979,205), (53613,141), (43579,191), (48944,87), (1252,214), (50226,232), (45001,255), (49928,175), (50012,151), (59764,169), (7443,382), (7391,302), (7370,278), (719,295), (3344,271), (391,263), (50340,512)] (by decide +kernel)
private theorem r59884 : OptReplay.Span certDb 59884 59885 :=
  OptReplay.advanceRup certDb 59884 [(7419,208), (47058,133), (54325,172), (59882,177), (7400,180), (41271,310), (903,157), (830,245), (56135,197), (1007,189), (7376,152), (7408,192), (5541,249), (52973,253), (56055,237), (59883,512)] (by decide +kernel)
private theorem r59885 : OptReplay.Span certDb 59885 59886 :=
  OptReplay.advanceRup certDb 59885 [(33109,245), (56106,253), (903,157), (56135,197), (5967,189), (53613,141), (58110,132), (7408,192), (7365,236), (47770,173), (938,217), (7390,168), (14039,160), (6140,512)] (by decide +kernel)
private theorem r59886 : OptReplay.Span certDb 59886 59887 :=
  OptReplay.advanceRup certDb 59886 [(7419,208), (59881,165), (59884,149), (56106,253), (33109,245), (33956,205), (59885,181), (51567,133), (7396,172), (58110,156), (57639,512)] (by decide +kernel)
private theorem r59887 : OptReplay.Span certDb 59887 59888 :=
  OptReplay.advanceRup certDb 59887 [(7419,208), (59886,221), (7426,216), (938,193), (7408,196), (901,133), (54922,253), (14004,144), (7424,244), (972,177), (830,181), (7400,512)] (by decide +kernel)
private theorem r59888 : OptReplay.Span certDb 59888 59889 :=
  OptReplay.advanceRup certDb 59888 [(938,217), (7426,220), (5960,181), (49548,173), (7400,176), (7390,168), (971,512)] (by decide +kernel)
private theorem r59889 : OptReplay.Span certDb 59889 59890 :=
  OptReplay.advanceRup certDb 59889 [(45001,255), (49928,175), (45812,351), (52983,39), (43673,279), (7427,222), (1240,166), (7370,150), (56938,230), (5929,512)] (by decide +kernel)
private theorem r59890 : OptReplay.Span certDb 59890 59891 :=
  OptReplay.advanceRup certDb 59890 [(59889,215), (48823,143), (7360,270), (47697,351), (7333,94), (7427,222), (36429,39), (36147,263), (1240,166), (7267,6), (819,247), (922,191), (35486,239), (40848,127), (1264,118), (8889,46), (6531,512)] (by decide +kernel)
private theorem r59891 : OptReplay.Span certDb 59891 59892 :=
  OptReplay.advanceRup certDb 59891 [(59890,383), (7443,254), (52059,175), (55922,143), (56125,247), (1243,46), (7360,270), (1264,118), (45557,327), (39261,279), (56577,87), (29041,6), (7286,22), (55951,512)] (by decide +kernel)
private theorem r59892 : OptReplay.Span certDb 59892 59893 :=
  OptReplay.advanceRup certDb 59892 [(7443,254), (52059,175), (55922,143), (49275,206), (54563,150), (56125,247), (1243,46), (7360,270), (1264,118), (56577,87), (58269,6), (58066,78), (56089,103), (56882,238), (35889,512)] (by decide +kernel)
private theorem r59893 : OptReplay.Span certDb 59893 59894 :=
  OptReplay.advanceRup certDb 59893 [(55892,375), (56628,303), (47697,351), (56625,327), (41437,367), (7342,118), (7333,94), (7427,222), (7435,238), (45018,191), (42061,207), (57689,79), (1249,512)] (by decide +kernel)
private theorem r59894 : OptReplay.Span certDb 59894 59895 :=
  OptReplay.advanceRup certDb 59894 [(47012,149), (56106,253), (926,205), (5960,181), (59749,237), (49548,173), (5961,165), (832,245), (7400,176), (59754,140), (7390,168), (936,157), (5918,233), (1010,185), (1020,161), (6091,217), (6200,145), (7376,152), (39288,225), (5557,249), (50131,137), (59891,311), (59892,382), (59893,271), (7360,142), (48822,175), (49959,151), (53444,247), (1243,46), (1234,22), (49549,63), (7370,278), (55951,7), (7315,318), (7267,262), (56632,294), (3332,512)] (by decide +kernel)
private theorem r59895 : OptReplay.Span certDb 59895 59896 :=
  OptReplay.advanceRup certDb 59895 [(36811,197), (6092,153), (6091,169), (7376,156), (7390,172), (56118,141), (57376,189), (5974,165), (54976,512)] (by decide +kernel)
private theorem r59896 : OptReplay.Span certDb 59896 59897 :=
  OptReplay.advanceRup certDb 59896 [(28708,306), (494,345), (497,305), (31122,377), (38017,273), (1260,106), (1236,26), (56076,19), (56150,265), (32084,321), (656,297), (31915,289), (41724,256), (32183,353), (22555,361), (25761,312), (49274,281), (47723,488), (38940,393), (7476,282), (25749,497), (36810,433), (56472,385), (40699,400), (674,331), (25076,275), (55992,347), (3584,339), (426,315), (2428,473), (59887,212), (36811,197), (7408,192), (59888,209), (59894,221), (7426,216), (59895,177), (7400,180), (55758,249), (830,245), (14075,512)] (by decide +kernel)
private theorem r59897 : OptReplay.Span certDb 59897 59898 :=
  OptReplay.advanceRup certDb 59897 [(497,305), (31122,377), (22389,507), (28708,306), (59896,329), (23662,257), (32585,456), (21378,384), (47651,400), (39227,433), (40362,497), (61,481), (37512,331), (25294,339), (55860,298), (4883,347), (45435,512)] (by decide +kernel)
private theorem r59898 : OptReplay.Span certDb 59898 59899 :=
  OptReplay.advanceRup certDb 59898 [(7567,482), (40574,411), (1260,106), (1236,26), (56076,19), (1233,402), (46595,395), (7541,474), (50358,467), (59833,259), (59880,416), (497,305), (59897,323), (7502,320), (27312,307), (44594,363), (4077,361), (21379,432), (7520,488), (36810,512)] (by decide +kernel)
private theorem r59899 : OptReplay.Span certDb 59899 59900 :=
  OptReplay.advanceRup certDb 59899 [(38893,393), (48921,497), (36810,489), (40117,473), (31174,456), (46679,385), (21378,256), (49274,281), (658,321), (21675,275), (7476,282), (7502,322), (42096,338), (56667,512)] (by decide +kernel)
private theorem r59900 : OptReplay.Span certDb 59900 59901 :=
  OptReplay.advanceRup certDb 59900 [(497,305), (59899,433), (21379,306), (25079,283), (31147,338), (25619,323), (7476,280), (48399,363), (7502,320), (49274,257), (4077,361), (21378,384), (7520,488), (56472,512)] (by decide +kernel)
private theorem r59901 : OptReplay.Span certDb 59901 59902 :=
  OptReplay.advanceRup certDb 59901 [(497,305), (658,257), (4077,361), (32084,329), (21378,384), (22750,363), (56472,489), (7520,512)] (by decide +kernel)
private theorem r59902 : OptReplay.Span certDb 59902 59903 :=
  OptReplay.advanceRup certDb 59902 [(497,305), (21379,306), (7546,400), (31122,377), (22389,507), (21378,384), (41724,329), (40362,497), (61,481), (37512,331), (25294,339), (55860,298), (4883,347), (45435,512)] (by decide +kernel)
private theorem r59903 : OptReplay.Span certDb 59903 59904 :=
  OptReplay.advanceRup certDb 59903 [(40625,248), (54933,512)] (by decide +kernel)
private theorem r59904 : OptReplay.Span certDb 59904 59905 :=
  OptReplay.advanceRup certDb 59904 [(42507,137), (799,233), (53397,512)] (by decide +kernel)
private theorem r59905 : OptReplay.Span certDb 59905 59906 :=
  OptReplay.advanceRup certDb 59905 [(7397,172), (5691,165), (47012,149), (55122,22), (48823,214), (49959,151), (55134,191), (54403,79), (56073,207), (1249,512)] (by decide +kernel)
private theorem r59906 : OptReplay.Span certDb 59906 59907 :=
  OptReplay.advanceRup certDb 59906 [(40102,119), (49401,7), (7342,374), (7267,262), (52107,512)] (by decide +kernel)
private theorem r59907 : OptReplay.Span certDb 59907 59908 :=
  OptReplay.advanceRup certDb 59907 [(7426,216), (47012,149), (911,161), (912,153), (42507,137), (59903,193), (7408,196), (957,205), (47538,189), (54917,253), (53711,181), (53574,141), (59812,237), (7365,244), (7397,172), (5691,165), (55122,22), (55847,87), (59905,143), (7360,270), (59906,79), (1249,206), (7324,334), (46154,247), (56137,199), (33499,287), (7409,326), (7377,158), (547,359), (56661,310), (3822,375), (46587,295), (52055,230), (890,512)] (by decide +kernel)
private theorem r59908 : OptReplay.Span certDb 59908 59909 :=
  OptReplay.advanceRup certDb 59908 [(7426,216), (59907,177), (7400,180), (53711,197), (835,245), (7408,192), (54933,249), (938,209), (14075,512)] (by decide +kernel)
private theorem r59909 : OptReplay.Span certDb 59909 59910 :=
  OptReplay.advanceRup certDb 59909 [(59908,220), (53812,141), (832,245), (927,197), (7408,192), (878,233), (59903,177), (14022,144), (7400,180), (6021,153), (57478,157), (7376,512)] (by decide +kernel)
private theorem r59910 : OptReplay.Span certDb 59910 59911 :=
  OptReplay.advanceRup certDb 59910 [(878,233), (969,145), (14022,512)] (by decide +kernel)
private theorem r59911 : OptReplay.Span certDb 59911 59912 :=
  OptReplay.advanceRup certDb 59911 [(53812,141), (59910,193), (7408,196), (928,205), (56132,237), (32833,149), (7365,512)] (by decide +kernel)
private theorem r59912 : OptReplay.Span certDb 59912 59913 :=
  OptReplay.advanceRup certDb 59912 [(7408,196), (56135,181), (53182,133), (7400,176), (14004,144), (972,512)] (by decide +kernel)
private theorem r59913 : OptReplay.Span certDb 59913 59914 :=
  OptReplay.advanceRup certDb 59913 [(59911,244), (59912,192), (909,161), (938,217), (5515,249), (35389,177), (7400,180), (56135,197), (5673,205), (56775,189), (14039,512)] (by decide +kernel)
private theorem r59914 : OptReplay.Span certDb 59914 59915 :=
  OptReplay.advanceRup certDb 59914 [(7424,244), (56087,141), (7400,180), (41271,310), (56766,172), (837,165), (56803,149), (48893,237), (50157,189), (980,205), (55122,22), (45670,63), (55847,87), (1246,190), (7315,318), (1252,214), (56113,255), (37191,94), (38458,287), (695,303), (696,295), (698,279), (7443,382), (36147,263), (49944,334), (38702,374), (47558,512)] (by decide +kernel)
private theorem r59915 : OptReplay.Span certDb 59915 59916 :=
  OptReplay.advanceRup certDb 59915 [(494,345), (497,305), (31122,377), (1260,106), (1236,26), (56076,19), (7546,400), (21379,306), (27312,322), (59901,321), (59902,256), (49274,281), (23662,328), (39962,312), (47723,488), (4103,353), (56848,265), (58326,275), (7476,282), (38940,393), (27843,481), (25749,497), (56472,385), (2428,473), (674,331), (3584,339), (426,315), (7430,224), (59909,213), (7419,208), (52265,201), (59913,221), (7426,216), (938,193), (804,249), (5996,153), (7408,196), (7376,156), (54917,253), (59914,176), (5887,233), (47642,512)] (by decide +kernel)
private theorem r59916 : OptReplay.Span certDb 59916 59917 :=
  OptReplay.advanceRup certDb 59916 [(59915,432), (38893,393), (36810,489), (40117,473), (31174,456), (46679,385), (21378,256), (49274,281), (47723,307), (7476,282), (25707,512)] (by decide +kernel)
private theorem r59917 : OptReplay.Span certDb 59917 59918 :=
  OptReplay.advanceRup certDb 59917 [(45723,451), (55845,441), (352,429), (46217,477), (56070,500), (57205,499), (57227,459), (57226,491), (7567,482), (41723,493), (40574,411), (368,413), (1236,26), (373,405), (1260,106), (56076,19), (1233,402), (50358,467), (59817,425), (59833,259), (46235,469), (53427,437), (45711,421), (46013,460), (46595,395), (7541,474), (53457,34), (22407,59), (56552,453), (38374,485), (52269,509), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (55859,3), (53454,91), (36387,115), (59877,336), (59880,416), (59900,378), (59898,229), (59916,512)] (by decide +kernel)
private theorem r59918 : OptReplay.Span certDb 59918 59919 :=
  OptReplay.advanceRup certDb 59918 [(7419,208), (938,193), (5996,153), (7408,196), (7376,156), (55110,244), (54917,253), (55113,173), (56643,189), (35952,237), (7397,512)] (by decide +kernel)
private theorem r59919 : OptReplay.Span certDb 59919 59920 :=
  OptReplay.advanceRup certDb 59919 [(957,205), (47538,189), (53711,181), (7400,176), (59812,237), (59904,249), (7434,232), (14054,168), (5893,512)] (by decide +kernel)
private theorem r59920 : OptReplay.Span certDb 59920 59921 :=
  OptReplay.advanceRup certDb 59920 [(7430,224), (59918,212), (47012,149), (59919,197), (7408,192), (55092,249), (878,233), (59903,177), (942,185), (5727,241), (7434,236), (7400,180), (58956,144), (40610,173), (5866,189), (55801,253), (16712,512)] (by decide +kernel)
private theorem r59921 : OptReplay.Span certDb 59921 59922 :=
  OptReplay.advanceRup certDb 59921 [(926,205), (49548,173), (927,197), (7413,236), (7390,168), (7408,192), (39288,177), (909,161), (7400,180), (14039,188), (5866,512)] (by decide +kernel)
private theorem r59922 : OptReplay.Span certDb 59922 59923 :=
  OptReplay.advanceRup certDb 59922 [(5515,249), (35389,177), (7400,180), (57478,157), (53354,168), (7376,152), (6008,512)] (by decide +kernel)
private theorem r59923 : OptReplay.Span certDb 59923 59924 :=
  OptReplay.advanceRup certDb 59923 [(7430,224), (59920,217), (7426,220), (59921,213), (7419,208), (59922,193), (7408,196), (59912,245), (55110,512)] (by decide +kernel)
private theorem r59924 : OptReplay.Span certDb 59924 59925 :=
  OptReplay.advanceRup certDb 59924 [(7408,196), (59912,245), (55110,512)] (by decide +kernel)
private theorem r59925 : OptReplay.Span certDb 59925 59926 :=
  OptReplay.advanceRup certDb 59925 [(867,237), (59775,233), (7434,512)] (by decide +kernel)
private theorem r59926 : OptReplay.Span certDb 59926 59927 :=
  OptReplay.advanceRup certDb 59926 [(5909,177), (59764,169), (50132,137), (56889,249), (7400,180), (53354,512)] (by decide +kernel)
private theorem r59927 : OptReplay.Span certDb 59927 59928 :=
  OptReplay.advanceRup certDb 59927 [(59925,197), (7419,208), (59924,192), (938,217), (59926,233), (7434,236), (40367,161), (52968,141), (52172,189), (14039,512)] (by decide +kernel)
private theorem r59928 : OptReplay.Span certDb 59928 59929 :=
  OptReplay.advanceRup certDb 59928 [(59925,197), (59927,212), (7408,192), (49548,173), (5960,181), (59749,237), (7390,168), (7400,176), (7434,232), (5918,512)] (by decide +kernel)
private theorem r59929 : OptReplay.Span certDb 59929 59930 :=
  OptReplay.advanceRup certDb 59929 [(36811,197), (7408,192), (59895,177), (942,185), (883,145), (59610,153), (7371,512)] (by decide +kernel)
private theorem r59930 : OptReplay.Span certDb 59930 59931 :=
  OptReplay.advanceRup certDb 59930 [(7419,208), (59918,225), (938,193), (56914,145), (7408,196), (14004,132), (901,512)] (by decide +kernel)
private theorem r59931 : OptReplay.Span certDb 59931 59932 :=
  OptReplay.advanceRup certDb 59931 [(59923,228), (59928,221), (7426,216), (59930,212), (36811,197), (59929,233), (7408,192), (7434,236), (59895,177), (39865,181), (7400,512)] (by decide +kernel)
private theorem r59932 : OptReplay.Span certDb 59932 59933 :=
  OptReplay.advanceRup certDb 59932 [(48921,433), (31200,473), (25749,489), (54,481), (36645,385), (59931,512)] (by decide +kernel)
private theorem r59933 : OptReplay.Span certDb 59933 59934 :=
  OptReplay.advanceRup certDb 59933 [(39865,181), (59895,177), (7400,512)] (by decide +kernel)
private theorem r59934 : OptReplay.Span certDb 59934 59935 :=
  OptReplay.advanceRup certDb 59934 [(938,209), (7400,180), (55758,249), (835,245), (14075,512)] (by decide +kernel)
private theorem r59935 : OptReplay.Span certDb 59935 59936 :=
  OptReplay.advanceRup certDb 59935 [(942,185), (59934,176), (6091,169), (6092,153), (7390,172), (7393,248), (7376,156), (875,141), (5536,145), (14022,244), (5865,197), (59682,512)] (by decide +kernel)
private theorem r59936 : OptReplay.Span certDb 59936 59937 :=
  OptReplay.advanceRup certDb 59936 [(59935,193), (7408,196), (36811,229), (957,205), (47538,189), (53711,181), (59812,512)] (by decide +kernel)
private theorem r59937 : OptReplay.Span certDb 59937 59938 :=
  OptReplay.advanceRup certDb 59937 [(7434,236), (59936,213), (7419,208), (938,193), (47642,177), (7408,196), (7400,180), (872,149), (56645,512)] (by decide +kernel)
private theorem r59938 : OptReplay.Span certDb 59938 59939 :=
  OptReplay.advanceRup certDb 59938 [(872,149), (56645,181), (54892,133), (7400,176), (53685,512)] (by decide +kernel)
private theorem r59939 : OptReplay.Span certDb 59939 59940 :=
  OptReplay.advanceRup certDb 59939 [(59938,237), (7419,208), (7400,176), (971,169), (53685,132), (7390,172), (14054,188), (57362,157), (56615,512)] (by decide +kernel)
private theorem r59940 : OptReplay.Span certDb 59940 59941 :=
  OptReplay.advanceRup certDb 59940 [(7419,208), (938,193), (804,249), (7408,196), (59939,180), (53354,168), (40766,160), (56725,512)] (by decide +kernel)
private theorem r59941 : OptReplay.Span certDb 59941 59942 :=
  OptReplay.advanceRup certDb 59941 [(804,249), (971,169), (14054,512)] (by decide +kernel)
private theorem r59942 : OptReplay.Span certDb 59942 59943 :=
  OptReplay.advanceRup certDb 59942 [(22389,507), (55988,283), (424,339), (427,299), (7476,280), (44666,305), (21391,512)] (by decide +kernel)
private theorem r59943 : OptReplay.Span certDb 59943 59944 :=
  OptReplay.advanceRup certDb 59943 [(40102,79), (1079,111), (41797,63), (49951,39), (1249,206), (1246,190), (51367,215), (53705,512)] (by decide +kernel)
private theorem r59944 : OptReplay.Span certDb 59944 59945 :=
  OptReplay.advanceRup certDb 59944 [(1249,78), (52002,238), (57342,512)] (by decide +kernel)
private theorem r59945 : OptReplay.Span certDb 59945 59946 :=
  OptReplay.advanceRup certDb 59945 [(55122,22), (59944,206), (53705,191), (1246,62), (51604,55), (1114,111), (55124,512)] (by decide +kernel)
private theorem r59946 : OptReplay.Span certDb 59946 59947 :=
  OptReplay.advanceRup certDb 59946 [(54986,151), (55017,244), (47012,149), (51553,253), (7397,172), (55122,22), (55847,87), (886,137), (53832,145), (7370,278), (460,271), (7278,14), (55136,191), (46560,95), (52785,31), (1246,62), (54403,79), (43556,512)] (by decide +kernel)
private theorem r59947 : OptReplay.Span certDb 59947 59948 :=
  OptReplay.advanceRup certDb 59947 [(352,429), (368,413), (53427,437), (46013,460), (56552,453), (46235,469), (41723,493), (373,405), (38374,485), (52269,509), (46217,477), (7426,216), (59937,232), (55845,441), (59940,212), (59929,229), (47012,149), (56070,500), (57226,491), (57205,499), (7522,368), (1260,106), (57227,459), (45723,451), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (46595,395), (50358,467), (55126,273), (45711,421), (7541,474), (53457,34), (22407,59), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (55859,3), (53454,91), (36387,115), (7408,196), (957,205), (47538,189), (53711,181), (53574,141), (59919,225), (7400,176), (59812,237), (52049,128), (55017,244), (51553,253), (7397,172), (50371,161), (5687,165), (59905,143), (55122,22), (55847,87), (59943,119), (7342,374), (59945,214), (54986,151), (50028,247), (7367,238), (57217,158), (59946,169), (14054,248), (55069,145), (797,241), (41895,201), (36405,137), (7370,278), (55145,191), (460,271), (1246,62), (54403,79), (7278,14), (39588,31), (43556,94), (46560,512)] (by decide +kernel)
private theorem r59948 : OptReplay.Span certDb 59948 59949 :=
  OptReplay.advanceRup certDb 59948 [(53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (368,413), (55845,441), (46235,469), (46217,477), (352,429), (7426,216), (59937,232), (59940,212), (59947,192), (938,209), (5496,249), (59934,176), (14075,244), (6091,169), (7390,172), (52644,512)] (by decide +kernel)
private theorem r59949 : OptReplay.Span certDb 59949 59950 :=
  OptReplay.advanceRup certDb 59949 [(49548,173), (7390,168), (786,253), (6091,177), (942,185), (7400,180), (55758,249), (57478,157), (5866,189), (7376,152), (16712,232), (5904,512)] (by decide +kernel)
private theorem r59950 : OptReplay.Span certDb 59950 59951 :=
  OptReplay.advanceRup certDb 59950 [(5918,177), (7400,180), (39429,240), (5866,189), (5725,161), (14039,512)] (by decide +kernel)
private theorem r59951 : OptReplay.Span certDb 59951 59952 :=
  OptReplay.advanceRup certDb 59951 [(53812,141), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (368,413), (55845,441), (46217,477), (352,429), (45711,421), (49548,173), (832,245), (927,197), (7390,168), (55017,236), (7408,192), (59949,217), (59921,225), (59950,233), (14022,144), (55070,249), (997,129), (6200,177), (43933,161), (7350,152), (7400,180), (59805,512)] (by decide +kernel)
private theorem r59952 : OptReplay.Span certDb 59952 59953 :=
  OptReplay.advanceRup certDb 59952 [(55845,441), (7546,400), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (368,413), (46235,469), (46217,477), (352,429), (45711,421), (59931,480), (2681,393), (59948,220), (59928,229), (53812,141), (59951,213), (7419,208), (59924,192), (938,217), (59926,233), (40367,161), (969,145), (7434,236), (14022,244), (56132,197), (5638,189), (14039,512)] (by decide +kernel)
private theorem r59953 : OptReplay.Span certDb 59953 59954 :=
  OptReplay.advanceRup certDb 59953 [(7419,208), (59928,229), (7430,224), (59913,512)] (by decide +kernel)
private theorem r59954 : OptReplay.Span certDb 59954 59955 :=
  OptReplay.advanceRup certDb 59954 [(837,165), (48893,197), (50153,189), (7387,512)] (by decide +kernel)
private theorem r59955 : OptReplay.Span certDb 59955 59956 :=
  OptReplay.advanceRup certDb 59955 [(59954,181), (7400,176), (39288,169), (5516,249), (972,145), (7390,172), (35389,193), (14004,132), (47770,512)] (by decide +kernel)
private theorem r59956 : OptReplay.Span certDb 59956 59957 :=
  OptReplay.advanceRup certDb 59956 [(7419,208), (5888,169), (59926,193), (799,249), (53354,181), (7408,196), (59939,512)] (by decide +kernel)
private theorem r59957 : OptReplay.Span certDb 59957 59958 :=
  OptReplay.advanceRup certDb 59957 [(59954,181), (59955,216), (7400,176), (47642,512)] (by decide +kernel)
private theorem r59958 : OptReplay.Span certDb 59958 59959 :=
  OptReplay.advanceRup certDb 59958 [(7419,208), (59956,233), (7434,236), (52968,141), (59957,245), (59910,193), (55110,197), (7408,512)] (by decide +kernel)
private theorem r59959 : OptReplay.Span certDb 59959 59960 :=
  OptReplay.advanceRup certDb 59959 [(7419,208), (59953,221), (59958,225), (7430,228), (33008,237), (7434,232), (59926,193), (7408,196), (55110,244), (901,133), (830,181), (53685,177), (7400,512)] (by decide +kernel)
private theorem r59960 : OptReplay.Span certDb 59960 59961 :=
  OptReplay.advanceRup certDb 59960 [(835,181), (53415,173), (7400,176), (7390,168), (5918,512)] (by decide +kernel)
private theorem r59961 : OptReplay.Span certDb 59961 59962 :=
  OptReplay.advanceRup certDb 59961 [(59690,161), (5918,169), (35210,153), (14039,188), (7390,172), (7376,156), (6127,512)] (by decide +kernel)
private theorem r59962 : OptReplay.Span certDb 59962 59963 :=
  OptReplay.advanceRup certDb 59962 [(822,247), (53046,119), (1264,512)] (by decide +kernel)
private theorem r59963 : OptReplay.Span certDb 59963 59964 :=
  OptReplay.advanceRup certDb 59963 [(52983,39), (59962,151), (1234,22), (7370,278), (59699,15), (755,271), (7278,512)] (by decide +kernel)
private theorem r59964 : OptReplay.Span certDb 59964 59965 :=
  OptReplay.advanceRup certDb 59964 [(497,305), (49376,281), (4136,321), (21379,306), (7476,282), (7502,322), (31771,512)] (by decide +kernel)
private theorem r59965 : OptReplay.Span certDb 59965 59966 :=
  OptReplay.advanceRup certDb 59965 [(47012,149), (59928,221), (36811,197), (59929,217), (59754,140), (7408,192), (59926,209), (883,145), (59960,245), (59961,177), (7400,180), (53923,129), (962,173), (41299,262), (59963,215), (7420,342), (635,279), (631,327), (36020,383), (7319,70), (7286,22), (7345,126), (56100,79), (42663,95), (46259,39), (56330,512)] (by decide +kernel)
private theorem r59966 : OptReplay.Span certDb 59966 59967 :=
  OptReplay.advanceRup certDb 59966 [(59965,229), (7430,224), (55017,244), (878,193), (835,181), (7408,196), (7400,176), (59919,217), (40417,128), (36878,512)] (by decide +kernel)
private theorem r59967 : OptReplay.Span certDb 59967 59968 :=
  OptReplay.advanceRup certDb 59967 [(7430,224), (878,193), (7408,196), (957,205), (47538,189), (53711,181), (59812,512)] (by decide +kernel)
private theorem r59968 : OptReplay.Span certDb 59968 59969 :=
  OptReplay.advanceRup certDb 59968 [(59966,236), (59967,228), (59928,221), (36811,197), (59929,217), (39865,181), (7408,192), (7400,176), (59961,512)] (by decide +kernel)
private theorem r59969 : OptReplay.Span certDb 59969 59970 :=
  OptReplay.advanceRup certDb 59969 [(7374,156), (14039,160), (57172,141), (6202,145), (14022,512)] (by decide +kernel)
private theorem r59970 : OptReplay.Span certDb 59970 59971 :=
  OptReplay.advanceRup certDb 59970 [(7342,118), (58062,512)] (by decide +kernel)
private theorem r59971 : OptReplay.Span certDb 59971 59972 :=
  OptReplay.advanceRup certDb 59971 [(7434,236), (47012,149), (59928,221), (36811,197), (827,245), (39865,181), (7408,192), (7400,176), (59933,217), (59969,188), (873,173), (52172,140), (7390,168), (5848,157), (971,209), (1020,161), (6200,145), (7376,152), (38537,129), (41299,262), (59963,215), (7420,342), (635,279), (7286,22), (59970,374), (39288,225), (53043,512)] (by decide +kernel)
private theorem r59972 : OptReplay.Span certDb 59972 59973 :=
  OptReplay.advanceRup certDb 59972 [(635,279), (631,327), (36020,383), (7286,22), (7319,70), (7345,126), (56100,79), (42663,95), (46259,39), (56330,512)] (by decide +kernel)
private theorem r59973 : OptReplay.Span certDb 59973 59974 :=
  OptReplay.advanceRup certDb 59973 [(46466,359), (40476,327), (7336,102), (55476,383), (7319,70), (47681,127), (7345,512)] (by decide +kernel)
private theorem r59974 : OptReplay.Span certDb 59974 59975 :=
  OptReplay.advanceRup certDb 59974 [(59970,374), (59973,271), (7278,14), (59699,38), (38699,71), (6910,103), (7319,326), (7336,358), (24431,512)] (by decide +kernel)
private theorem r59975 : OptReplay.Span certDb 59975 59976 :=
  OptReplay.advanceRup certDb 59975 [(59972,343), (59974,23), (1234,150), (7286,278), (755,271), (682,327), (7278,14), (7319,70), (46560,95), (45746,7), (38791,87), (48877,103), (50255,47), (7336,358), (50442,215), (53877,255), (554,295), (58688,367), (7381,166), (7435,238), (5826,175), (48533,512)] (by decide +kernel)
private theorem r59976 : OptReplay.Span certDb 59976 59977 :=
  OptReplay.advanceRup certDb 59976 [(910,193), (52967,177), (7408,196), (7400,180), (53711,512)] (by decide +kernel)
private theorem r59977 : OptReplay.Span certDb 59977 59978 :=
  OptReplay.advanceRup certDb 59977 [(7558,456), (352,429), (46217,477), (56070,500), (57205,499), (7522,368), (41723,493), (45711,421), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (46235,469), (373,405), (48928,444), (368,413), (49053,123), (45723,451), (57226,491), (1260,106), (57227,459), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (50358,467), (37976,426), (46595,395), (36387,115), (55845,441), (59952,472), (27481,481), (37920,393), (7460,264), (55126,273), (491,361), (26790,289), (59809,257), (24065,329), (7520,362), (21378,258), (59942,379), (59959,212), (47012,149), (59964,337), (7510,338), (25357,353), (653,275), (24082,331), (649,323), (48258,355), (59968,233), (59971,229), (7430,224), (59976,129), (41299,262), (59975,160), (911,177), (909,193), (7400,180), (7408,196), (53711,512)] (by decide +kernel)
private theorem r59978 : OptReplay.Span certDb 59978 59979 :=
  OptReplay.advanceRup certDb 59978 [(7426,216), (59937,512)] (by decide +kernel)
private theorem r59979 : OptReplay.Span certDb 59979 59980 :=
  OptReplay.advanceRup certDb 59979 [(59951,228), (59749,512)] (by decide +kernel)
private theorem r59980 : OptReplay.Span certDb 59980 59981 :=
  OptReplay.advanceRup certDb 59980 [(53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (368,413), (55845,441), (46235,469), (46217,477), (352,429), (45711,421), (7434,236), (59978,220), (56132,197), (55935,141), (7408,192), (59979,213), (7419,208), (40367,161), (969,145), (938,217), (59922,225), (14039,188), (14022,244), (7430,228), (5658,512)] (by decide +kernel)
private theorem r59981 : OptReplay.Span certDb 59981 59982 :=
  OptReplay.advanceRup certDb 59981 [(56132,221), (872,149), (56645,181), (7426,216), (7400,176), (52049,512)] (by decide +kernel)
private theorem r59982 : OptReplay.Span certDb 59982 59983 :=
  OptReplay.advanceRup certDb 59982 [(846,241), (804,249), (52049,177), (7400,180), (59721,225), (53354,168), (7382,160), (56725,512)] (by decide +kernel)
private theorem r59983 : OptReplay.Span certDb 59983 59984 :=
  OptReplay.advanceRup certDb 59983 [(59926,193), (7408,196), (59981,237), (59982,217), (7426,220), (931,189), (56135,181), (7400,176), (971,169), (39807,249), (14054,512)] (by decide +kernel)
private theorem r59984 : OptReplay.Span certDb 59984 59985 :=
  OptReplay.advanceRup certDb 59984 [(55118,248), (801,512)] (by decide +kernel)
private theorem r59985 : OptReplay.Span certDb 59985 59986 :=
  OptReplay.advanceRup certDb 59985 [(59983,209), (7419,212), (59984,169), (7390,172), (49548,221), (962,181), (7426,216), (7400,176), (52049,512)] (by decide +kernel)
private theorem r59986 : OptReplay.Span certDb 59986 59987 :=
  OptReplay.advanceRup certDb 59986 [(7419,212), (59984,169), (7390,172), (49548,221), (962,181), (959,205), (7426,216), (59787,229), (7400,176), (7430,224), (59967,237), (7413,196), (59722,512)] (by decide +kernel)
private theorem r59987 : OptReplay.Span certDb 59987 59988 :=
  OptReplay.advanceRup certDb 59987 [(59985,128), (59986,208), (59926,193), (35992,225), (973,169), (808,249), (7408,196), (7430,228), (7390,172), (36811,213), (867,237), (54922,253), (14054,188), (931,221), (5668,245), (7424,512)] (by decide +kernel)
private theorem r59988 : OptReplay.Span certDb 59988 59989 :=
  OptReplay.advanceRup certDb 59988 [(55845,441), (59817,425), (7558,456), (59778,416), (352,429), (46217,477), (56070,500), (57205,499), (45711,421), (46235,469), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59932,497), (7522,368), (59917,267), (59977,384), (61,481), (362,393), (19931,473), (59980,232), (59987,512)] (by decide +kernel)
private theorem r59989 : OptReplay.Span certDb 59989 59990 :=
  OptReplay.advanceRup certDb 59989 [(938,193), (7430,228), (56914,145), (901,133), (14004,512)] (by decide +kernel)
private theorem r59990 : OptReplay.Span certDb 59990 59991 :=
  OptReplay.advanceRup certDb 59990 [(938,193), (59989,224), (59756,145), (5887,177), (14004,132), (7400,180), (55775,512)] (by decide +kernel)
private theorem r59991 : OptReplay.Span certDb 59991 59992 :=
  OptReplay.advanceRup certDb 59991 [(59990,212), (36811,229), (962,181), (7430,224), (7400,176), (5887,512)] (by decide +kernel)
private theorem r59992 : OptReplay.Span certDb 59992 59993 :=
  OptReplay.advanceRup certDb 59992 [(938,193), (7408,196), (59991,512)] (by decide +kernel)
private theorem r59993 : OptReplay.Span certDb 59993 59994 :=
  OptReplay.advanceRup certDb 59993 [(7430,224), (59913,512)] (by decide +kernel)
private theorem r59994 : OptReplay.Span certDb 59994 59995 :=
  OptReplay.advanceRup certDb 59994 [(7426,220), (5960,229), (7430,224), (59921,512)] (by decide +kernel)
private theorem r59995 : OptReplay.Span certDb 59995 59996 :=
  OptReplay.advanceRup certDb 59995 [(7408,192), (7546,400), (7400,180), (958,205), (835,245), (59994,216), (943,161), (55758,249), (59934,220), (59674,229), (57478,157), (7413,236), (7376,152), (59805,512)] (by decide +kernel)
private theorem r59996 : OptReplay.Span certDb 59996 59997 :=
  OptReplay.advanceRup certDb 59996 [(59699,15), (55951,7), (7278,270), (755,263), (7267,258), (41299,256), (28492,321), (754,281), (25752,305), (7502,322), (7476,282), (21379,306), (44662,512)] (by decide +kernel)
private theorem r59997 : OptReplay.Span certDb 59997 59998 :=
  OptReplay.advanceRup certDb 59997 [(45001,255), (49928,175), (52983,39), (1243,46), (1240,166), (59996,23), (1234,150), (50442,102), (48998,238), (48310,95), (56460,127), (5792,231), (57328,159), (41279,512)] (by decide +kernel)
private theorem r59998 : OptReplay.Span certDb 59998 59999 :=
  OptReplay.advanceRup certDb 59998 [(858,207), (35772,230), (1249,78), (57901,512)] (by decide +kernel)
private theorem r59999 : OptReplay.Span certDb 59999 60000 :=
  OptReplay.advanceRup certDb 59999 [(58522,323), (7502,320), (4136,337), (28492,257), (7510,338), (21378,258), (653,512)] (by decide +kernel)
private theorem r60000 : OptReplay.Span certDb 60000 60001 :=
  OptReplay.advanceRup certDb 60000 [(25752,305), (59800,307), (21379,512)] (by decide +kernel)
private theorem r60001 : OptReplay.Span certDb 60001 60002 :=
  OptReplay.advanceRup certDb 60001 [(912,153), (47642,217), (971,169), (5516,249), (972,145), (7376,156), (7426,220), (7390,172), (40625,193), (47593,133), (49548,213), (14004,512)] (by decide +kernel)
private theorem r60002 : OptReplay.Span certDb 60002 60003 :=
  OptReplay.advanceRup certDb 60002 [(57108,377), (21379,306), (40518,512)] (by decide +kernel)
private theorem r60003 : OptReplay.Span certDb 60003 60004 :=
  OptReplay.advanceRup certDb 60003 [(352,429), (46217,477), (56070,500), (57205,499), (45711,421), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (59932,497), (7522,368), (59917,267), (57227,459), (22389,507), (45723,451), (57226,491), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (37976,426), (46595,395), (7546,400), (7558,456), (59778,416), (59988,488), (27843,481), (25231,393), (56472,385), (7460,264), (59999,275), (7463,362), (59964,337), (7510,338), (60000,257), (21378,258), (24065,329), (59942,379), (652,299), (24082,331), (60002,304), (25755,376), (4164,297), (3629,281), (21413,306), (7476,282), (56875,291), (57364,512)] (by decide +kernel)
private theorem r60004 : OptReplay.Span certDb 60004 60005 :=
  OptReplay.advanceRup certDb 60004 [(7476,282), (14098,346), (4855,512)] (by decide +kernel)
private theorem r60005 : OptReplay.Span certDb 60005 60006 :=
  OptReplay.advanceRup certDb 60005 [(24065,329), (22389,507), (649,323), (48258,355), (7502,320), (4136,337), (60004,280), (56727,296), (3633,377), (55462,283), (21388,512)] (by decide +kernel)
private theorem r60006 : OptReplay.Span certDb 60006 60007 :=
  OptReplay.advanceRup certDb 60006 [(21378,258), (24065,329), (60005,339), (7510,336), (23914,346), (497,305), (4136,321), (21391,298), (7502,322), (4871,512)] (by decide +kernel)
private theorem r60007 : OptReplay.Span certDb 60007 60008 :=
  OptReplay.advanceRup certDb 60007 [(38893,393), (7460,264), (26790,289), (496,345), (491,361), (22389,507), (7527,400), (22865,489), (59999,275), (1690,481), (52816,473), (7520,362), (60006,256), (55536,377), (28492,321), (754,281), (7502,322), (7480,312), (7476,282), (50174,328), (43485,347), (56150,337), (14127,512)] (by decide +kernel)
private theorem r60008 : OptReplay.Span certDb 60008 60009 :=
  OptReplay.advanceRup certDb 60008 [(26790,289), (496,345), (491,361), (28492,321), (754,281), (7502,322), (7480,312), (7476,282), (50174,328), (56508,355), (56150,337), (52455,330), (7510,338), (645,512)] (by decide +kernel)
private theorem r60009 : OptReplay.Span certDb 60009 60010 :=
  OptReplay.advanceRup certDb 60009 [(7510,338), (22388,259), (645,323), (647,299), (7450,290), (21387,274), (38644,355), (37958,283), (7476,280), (43175,376), (3629,305), (31115,512)] (by decide +kernel)
private theorem r60010 : OptReplay.Span certDb 60010 60011 :=
  OptReplay.advanceRup certDb 60010 [(45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (59932,497), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (46595,395), (22389,507), (57205,499), (7522,368), (59917,267), (60003,432), (38893,393), (7460,264), (60007,384), (39227,457), (61,481), (1748,401), (60008,257), (24065,329), (7508,330), (60009,336), (49376,281), (4136,321), (7476,282), (7502,322), (56837,379), (607,347), (527,363), (32120,512)] (by decide +kernel)
private theorem r60011 : OptReplay.Span certDb 60011 60012 :=
  OptReplay.advanceRup certDb 60011 [(24065,329), (7508,330), (49293,336), (31122,377), (497,305), (49376,281), (46042,259), (7476,282), (56432,315), (56795,275), (21389,512)] (by decide +kernel)
private theorem r60012 : OptReplay.Span certDb 60012 60013 :=
  OptReplay.advanceRup certDb 60012 [(26790,289), (496,345), (28492,321), (754,281), (7480,312), (7476,282), (50174,328), (56150,337), (7510,338), (414,379), (55960,275), (483,307), (56786,315), (49246,512)] (by decide +kernel)
private theorem r60013 : OptReplay.Span certDb 60013 60014 :=
  OptReplay.advanceRup certDb 60013 [(22389,507), (60012,257), (61,481), (56516,488), (35702,401), (34995,457), (60011,512)] (by decide +kernel)
private theorem r60014 : OptReplay.Span certDb 60014 60015 :=
  OptReplay.advanceRup certDb 60014 [(60010,370), (45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (59932,497), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (61,481), (60013,473), (31049,456), (57619,489), (39227,433), (59980,232), (59987,512)] (by decide +kernel)
private theorem r60015 : OptReplay.Span certDb 60015 60016 :=
  OptReplay.advanceRup certDb 60015 [(26790,289), (496,345), (43511,379), (59802,259), (57077,282), (21378,256), (44589,307), (28492,321), (58995,322), (7480,312), (57263,298), (50174,328), (4387,339), (56150,337), (7510,512)] (by decide +kernel)
private theorem r60016 : OptReplay.Span certDb 60016 60017 :=
  OptReplay.advanceRup certDb 60016 [(26790,289), (496,345), (28492,321), (25752,305), (7480,312), (21379,306), (50174,328), (483,339), (56150,337), (7510,512)] (by decide +kernel)
private theorem r60017 : OptReplay.Span certDb 60017 60018 :=
  OptReplay.advanceRup certDb 60017 [(60016,257), (24065,329), (22389,507), (7510,338), (56278,355), (56458,283), (60002,304), (60004,280), (21388,376), (3629,512)] (by decide +kernel)
private theorem r60018 : OptReplay.Span certDb 60018 60019 :=
  OptReplay.advanceRup certDb 60018 [(60016,257), (24065,329), (22389,507), (60017,336), (31122,377), (49376,281), (20217,347), (14098,512)] (by decide +kernel)
private theorem r60019 : OptReplay.Span certDb 60019 60020 :=
  OptReplay.advanceRup certDb 60019 [(60010,370), (59817,425), (368,413), (352,429), (46217,477), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (41723,493), (40574,411), (1236,26), (373,405), (1260,106), (56076,19), (1233,402), (50358,467), (46595,395), (7460,264), (491,361), (60014,385), (7527,400), (7526,416), (58296,456), (59999,275), (60015,363), (7520,488), (44829,433), (60016,257), (21378,258), (2428,473), (27843,481), (60018,512)] (by decide +kernel)
private theorem r60020 : OptReplay.Span certDb 60020 60021 :=
  OptReplay.advanceRup certDb 60020 [(38893,433), (25231,489), (28493,385), (23255,400), (39218,456), (31043,473), (59931,480), (59778,416), (2681,512)] (by decide +kernel)
private theorem r60021 : OptReplay.Span certDb 60021 60022 :=
  OptReplay.advanceRup certDb 60021 [(477,363), (7520,360), (488,275), (55991,291), (42645,347), (52560,321), (4091,297), (4092,289), (7502,322), (22555,337), (4052,315), (7510,338), (32583,379), (32068,512)] (by decide +kernel)
private theorem r60022 : OptReplay.Span certDb 60022 60023 :=
  OptReplay.advanceRup certDb 60022 [(45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (60020,393), (60019,266), (60010,370), (59932,497), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (46595,395), (59814,259), (60021,257), (21378,384), (61,481), (56516,473), (59980,232), (59987,512)] (by decide +kernel)
private theorem r60023 : OptReplay.Span certDb 60023 60024 :=
  OptReplay.advanceRup certDb 60023 [(21378,258), (4011,355), (751,283), (21388,512)] (by decide +kernel)
private theorem r60024 : OptReplay.Span certDb 60024 60025 :=
  OptReplay.advanceRup certDb 60024 [(488,275), (55991,291), (42645,347), (44873,321), (4091,297), (4092,289), (7502,322), (22555,337), (4052,315), (7510,338), (32583,379), (32068,512)] (by decide +kernel)
private theorem r60025 : OptReplay.Span certDb 60025 60026 :=
  OptReplay.advanceRup certDb 60025 [(60010,370), (45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (60020,393), (60019,266), (477,363), (59932,497), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (22389,507), (7538,400), (7520,360), (429,377), (60022,432), (1690,481), (60024,257), (1748,385), (60023,512)] (by decide +kernel)
private theorem r60026 : OptReplay.Span certDb 60026 60027 :=
  OptReplay.advanceRup certDb 60026 [(4039,283), (483,307), (7476,280), (21379,304), (4167,512)] (by decide +kernel)
private theorem r60027 : OptReplay.Span certDb 60027 60028 :=
  OptReplay.advanceRup certDb 60027 [(7527,400), (22865,433), (59814,259), (21378,256), (60026,339), (7510,336), (497,305), (49274,281), (21379,306), (7476,282), (56141,512)] (by decide +kernel)
private theorem r60028 : OptReplay.Span certDb 60028 60029 :=
  OptReplay.advanceRup certDb 60028 [(488,275), (49274,281), (39962,312), (52751,314), (7476,282), (39995,512)] (by decide +kernel)
private theorem r60029 : OptReplay.Span certDb 60029 60030 :=
  OptReplay.advanceRup certDb 60029 [(60028,337), (7510,338), (23618,354), (59843,321), (52952,323), (7502,512)] (by decide +kernel)
private theorem r60030 : OptReplay.Span certDb 60030 60031 :=
  OptReplay.advanceRup certDb 60030 [(7510,338), (23618,354), (41980,512)] (by decide +kernel)
private theorem r60031 : OptReplay.Span certDb 60031 60032 :=
  OptReplay.advanceRup certDb 60031 [(45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (60020,393), (60010,370), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (40574,411), (1260,106), (1236,26), (56076,19), (1233,402), (46595,395), (7541,474), (50358,467), (60019,266), (60025,488), (27843,481), (60027,384), (56472,417), (34995,457), (45601,401), (60029,257), (60030,336), (31122,377), (497,305), (41724,329), (46042,259), (7508,330), (32584,512)] (by decide +kernel)
private theorem r60032 : OptReplay.Span certDb 60032 60033 :=
  OptReplay.advanceRup certDb 60032 [(46560,95), (7333,350), (45824,271), (377,375), (56495,263), (32568,7), (7267,512)] (by decide +kernel)
private theorem r60033 : OptReplay.Span certDb 60033 60034 :=
  OptReplay.advanceRup certDb 60033 [(41970,193), (7408,196), (59866,220), (5966,157), (55528,208), (7376,152), (6146,512)] (by decide +kernel)
private theorem r60034 : OptReplay.Span certDb 60034 60035 :=
  OptReplay.advanceRup certDb 60034 [(391,303), (35988,327), (55476,271), (7391,174), (7360,142), (48822,512)] (by decide +kernel)
private theorem r60035 : OptReplay.Span certDb 60035 60036 :=
  OptReplay.advanceRup certDb 60035 [(22861,145), (7369,148), (47012,213), (7419,208), (971,169), (5909,193), (39802,137), (7390,172), (7408,196), (43566,220), (60034,383), (54913,249), (56132,237), (48527,512)] (by decide +kernel)
private theorem r60036 : OptReplay.Span certDb 60036 60037 :=
  OptReplay.advanceRup certDb 60036 [(849,241), (971,169), (972,145), (7361,136), (7390,172), (7369,148), (47529,161), (53619,165), (7380,512)] (by decide +kernel)
private theorem r60037 : OptReplay.Span certDb 60037 60038 :=
  OptReplay.advanceRup certDb 60037 [(61,481), (40699,417), (47648,457), (7539,472), (59854,228), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (60030,336), (7546,432), (488,275), (46595,395), (7541,474), (18505,99), (22389,507), (7508,328), (49292,305), (32084,321), (656,297), (7502,322), (4052,315), (52952,355), (21389,280), (42256,442), (23618,339), (59829,282), (23300,360), (678,265), (26424,288), (57567,43), (56141,307), (4483,273), (31674,377), (29138,379), (58606,311), (41271,176), (60033,129), (41299,262), (60035,233), (60036,209), (7419,212), (36811,197), (48931,193), (7408,512)] (by decide +kernel)
private theorem r60038 : OptReplay.Span certDb 60038 60039 :=
  OptReplay.advanceRup certDb 60038 [(61,481), (60031,369), (45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (60020,393), (60010,370), (59932,497), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (46595,395), (7541,474), (53457,34), (22407,59), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (55859,3), (53454,91), (36387,115), (57205,499), (47648,457), (40699,417), (60030,336), (7539,472), (59854,228), (59865,189), (60037,330), (674,283), (32584,258), (7476,280), (4011,355), (42251,323), (43175,376), (7502,320), (44876,512)] (by decide +kernel)
private theorem r60039 : OptReplay.Span certDb 60039 60040 :=
  OptReplay.advanceRup certDb 60039 [(61,481), (45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (60020,393), (59932,497), (1748,433), (35702,473), (22862,489), (59980,232), (59987,512)] (by decide +kernel)
private theorem r60040 : OptReplay.Span certDb 60040 60041 :=
  OptReplay.advanceRup certDb 60040 [(60010,370), (488,275), (60031,369), (45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (60020,393), (59932,497), (56070,500), (57227,459), (22389,507), (45723,451), (57226,491), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (37976,426), (60039,401), (47648,457), (60038,256), (36624,321), (7502,322), (42251,259), (4052,315), (52952,355), (32584,331), (23618,339), (52752,337), (7510,512)] (by decide +kernel)
private theorem r60041 : OptReplay.Span certDb 60041 60042 :=
  OptReplay.advanceRup certDb 60041 [(7476,280), (23660,299), (5065,305), (58285,512)] (by decide +kernel)
private theorem r60042 : OptReplay.Span certDb 60042 60043 :=
  OptReplay.advanceRup certDb 60042 [(31834,329), (23618,339), (477,363), (41588,433), (2428,489), (7520,360), (4473,313), (7500,442), (234,419), (60041,282), (56141,307), (21379,304), (14107,288), (5063,512)] (by decide +kernel)
private theorem r60043 : OptReplay.Span certDb 60043 60044 :=
  OptReplay.advanceRup certDb 60043 [(47012,149), (36811,197), (59929,217), (7408,192), (7426,220), (878,225), (50132,137), (33109,245), (59749,237), (49548,173), (56889,249), (59892,382), (383,359), (56495,351), (35988,327), (7336,102), (7431,230), (7333,94), (55476,271), (48310,22), (7360,142), (41485,119), (53444,247), (1264,512)] (by decide +kernel)
private theorem r60044 : OptReplay.Span certDb 60044 60045 :=
  OptReplay.advanceRup certDb 60044 [(50132,137), (59764,169), (56889,249), (60034,383), (7390,172), (48527,236), (873,512)] (by decide +kernel)
private theorem r60045 : OptReplay.Span certDb 60045 60046 :=
  OptReplay.advanceRup certDb 60045 [(60043,213), (7419,208), (60044,193), (7408,196), (54922,253), (931,221), (56857,172), (7424,244), (5668,512)] (by decide +kernel)
private theorem r60046 : OptReplay.Span certDb 60046 60047 :=
  OptReplay.advanceRup certDb 60046 [(971,169), (5909,193), (7390,172), (7408,196), (55112,212), (56585,156), (6127,512)] (by decide +kernel)
private theorem r60047 : OptReplay.Span certDb 60047 60048 :=
  OptReplay.advanceRup certDb 60047 [(60046,209), (7419,212), (36811,197), (59929,217), (7408,192), (59961,512)] (by decide +kernel)
private theorem r60048 : OptReplay.Span certDb 60048 60049 :=
  OptReplay.advanceRup certDb 60048 [(48822,175), (49959,151), (1243,46), (1234,22), (55951,512)] (by decide +kernel)
private theorem r60049 : OptReplay.Span certDb 60049 60050 :=
  OptReplay.advanceRup certDb 60049 [(42645,347), (47012,149), (36811,197), (59929,217), (7408,192), (7426,220), (50132,137), (59749,237), (49548,173), (832,245), (56889,249), (59892,382), (60048,143), (7360,270), (45824,351), (55892,375), (7333,94), (40848,127), (23103,86), (58821,512)] (by decide +kernel)
private theorem r60050 : OptReplay.Span certDb 60050 60051 :=
  OptReplay.advanceRup certDb 60050 [(56857,197), (7390,168), (7408,192), (59764,512)] (by decide +kernel)
private theorem r60051 : OptReplay.Span certDb 60051 60052 :=
  OptReplay.advanceRup certDb 60051 [(45824,351), (56628,303), (55892,375), (7333,94), (7391,174), (7439,246), (36429,39), (54337,167), (1240,512)] (by decide +kernel)
private theorem r60052 : OptReplay.Span certDb 60052 60053 :=
  OptReplay.advanceRup certDb 60052 [(661,297), (662,273), (23618,339), (42645,347), (60047,177), (60045,263), (7267,6), (60049,213), (7419,208), (60050,172), (1004,181), (873,237), (5668,245), (791,253), (1008,165), (53195,133), (7424,220), (931,197), (934,157), (57246,141), (34390,205), (7408,192), (39812,148), (7376,152), (883,145), (882,185), (50132,137), (59764,169), (5541,249), (40340,160), (48527,382), (5755,241), (60051,271), (7360,142), (48822,175), (48823,214), (49959,151), (7391,302), (7370,278), (49040,319), (55398,246), (7405,190), (7315,62), (818,223), (40725,207), (55182,87), (50242,512)] (by decide +kernel)
private theorem r60053 : OptReplay.Span certDb 60053 60054 :=
  OptReplay.advanceRup certDb 60053 [(49343,157), (55922,255), (48822,175), (48823,214), (7443,382), (7391,302), (58004,191), (49040,319), (7405,512)] (by decide +kernel)
private theorem r60054 : OptReplay.Span certDb 60054 60055 :=
  OptReplay.advanceRup certDb 60054 [(878,225), (883,145), (882,185), (938,217), (50132,137), (59764,169), (49060,160), (7371,152), (7426,220), (56889,249), (5755,241), (52025,236), (59681,148), (869,205), (5859,165), (60053,143), (7360,270), (60051,383), (7345,126), (49022,254), (58660,87), (45001,215), (1252,512)] (by decide +kernel)
private theorem r60055 : OptReplay.Span certDb 60055 60056 :=
  OptReplay.advanceRup certDb 60055 [(7408,196), (901,133), (867,237), (14004,144), (59756,225), (32820,153), (59989,217), (7376,156), (7426,220), (5966,512)] (by decide +kernel)
private theorem r60056 : OptReplay.Span certDb 60056 60057 :=
  OptReplay.advanceRup certDb 60056 [(7527,400), (7419,208), (60055,192), (5909,177), (59764,169), (60054,173), (7390,512)] (by decide +kernel)
private theorem r60057 : OptReplay.Span certDb 60057 60058 :=
  OptReplay.advanceRup certDb 60057 [(60056,212), (47012,149), (59929,217), (54976,164), (7426,220), (56929,512)] (by decide +kernel)
private theorem r60058 : OptReplay.Span certDb 60058 60059 :=
  OptReplay.advanceRup certDb 60058 [(56141,307), (29138,379), (23113,298), (661,297), (42645,347), (60052,189), (60057,512)] (by decide +kernel)
private theorem r60059 : OptReplay.Span certDb 60059 60060 :=
  OptReplay.advanceRup certDb 60059 [(7430,224), (878,193), (7408,196), (841,241), (799,249), (47012,149), (59967,237), (53711,181), (957,205), (927,221), (53574,141), (51553,253), (55017,244), (7397,172), (52025,168), (5687,165), (59905,143), (55122,22), (59943,119), (886,137), (7360,270), (59945,214), (50028,247), (45001,255), (7439,374), (7443,382), (55892,512)] (by decide +kernel)
private theorem r60060 : OptReplay.Span certDb 60060 60061 :=
  OptReplay.advanceRup certDb 60060 [(7430,224), (878,193), (7408,196), (799,249), (7527,400), (60059,213), (7419,208), (59756,145), (5888,169), (14004,132), (14054,236), (54892,512)] (by decide +kernel)
private theorem r60061 : OptReplay.Span certDb 60061 60062 :=
  OptReplay.advanceRup certDb 60061 [(60058,229), (7430,224), (878,193), (7408,196), (60060,188), (47538,213), (931,221), (7419,208), (7426,216), (59756,145), (5888,169), (35992,129), (52177,137), (54293,161), (7348,512)] (by decide +kernel)
private theorem r60062 : OptReplay.Span certDb 60062 60063 :=
  OptReplay.advanceRup certDb 60062 [(969,145), (41746,241), (7361,512)] (by decide +kernel)
private theorem r60063 : OptReplay.Span certDb 60063 60064 :=
  OptReplay.advanceRup certDb 60063 [(782,253), (7430,224), (5522,249), (6020,137), (60062,209), (7419,212), (41773,133), (7355,156), (934,221), (5690,245), (14075,512)] (by decide +kernel)
private theorem r60064 : OptReplay.Span certDb 60064 60065 :=
  OptReplay.advanceRup certDb 60064 [(871,197), (873,173), (7408,192), (7390,168), (60063,228), (827,245), (52172,140), (55935,221), (7426,216), (938,209), (6091,177), (55758,249), (14075,512)] (by decide +kernel)
private theorem r60065 : OptReplay.Span certDb 60065 60066 :=
  OptReplay.advanceRup certDb 60065 [(827,245), (7419,212), (59749,221), (7426,216), (14075,248), (6091,177), (55758,512)] (by decide +kernel)
private theorem r60066 : OptReplay.Span certDb 60066 60067 :=
  OptReplay.advanceRup certDb 60066 [(40367,161), (938,217), (14039,512)] (by decide +kernel)
private theorem r60067 : OptReplay.Span certDb 60067 60068 :=
  OptReplay.advanceRup certDb 60067 [(867,197), (7408,192), (60066,209), (7419,212), (60065,169), (54976,164), (7390,172), (5974,512)] (by decide +kernel)
private theorem r60068 : OptReplay.Span certDb 60068 60069 :=
  OptReplay.advanceRup certDb 60068 [(49343,149), (59681,221), (875,141), (7408,192), (59682,245), (54119,145), (14022,512)] (by decide +kernel)
private theorem r60069 : OptReplay.Span certDb 60069 60070 :=
  OptReplay.advanceRup certDb 60069 [(7430,224), (7527,400), (7390,172), (56682,156), (47770,133), (40610,181), (783,253), (49343,149), (59681,221), (7426,216), (60068,196), (5865,213), (52022,244), (7419,208), (59678,193), (804,249), (14004,144), (7393,184), (45686,512)] (by decide +kernel)
private theorem r60070 : OptReplay.Span certDb 60070 60071 :=
  OptReplay.advanceRup certDb 60070 [(56132,221), (868,205), (872,149), (56645,181), (59812,213), (43666,156), (7419,208), (7396,172), (49344,244), (807,249), (5877,165), (45680,222), (57760,111), (57378,7), (49853,255), (53407,86), (7267,262), (7443,382), (57312,95), (56495,351), (7333,512)] (by decide +kernel)
private theorem r60071 : OptReplay.Span certDb 60071 60072 :=
  OptReplay.advanceRup certDb 60071 [(1233,402), (50358,467), (23618,339), (7510,336), (7526,416), (7527,400), (42645,347), (56141,307), (29138,379), (16835,344), (31121,304), (4896,289), (36803,265), (48257,353), (56777,313), (7500,442), (234,419), (57567,43), (36185,489), (14107,432), (58606,311), (60061,233), (7434,236), (60064,189), (60067,229), (7430,224), (60069,168), (60070,197), (7408,192), (60066,209), (909,161), (5522,249), (7419,212), (14039,216), (40625,177), (942,185), (5727,241), (58956,144), (6021,153), (7376,156), (59678,245), (14075,220), (786,253), (49548,173), (16712,512)] (by decide +kernel)
private theorem r60072 : OptReplay.Span certDb 60072 60073 :=
  OptReplay.advanceRup certDb 60072 [(7476,280), (23660,299), (5065,305), (21391,512)] (by decide +kernel)
private theorem r60073 : OptReplay.Span certDb 60073 60074 :=
  OptReplay.advanceRup certDb 60073 [(53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (368,413), (55845,441), (46235,469), (46217,477), (352,429), (45711,421), (7434,236), (59978,220), (59928,229), (59979,213), (53812,141), (56132,197), (7419,208), (59924,192), (60066,188), (969,145), (5638,245), (14022,512)] (by decide +kernel)
private theorem r60074 : OptReplay.Span certDb 60074 60075 :=
  OptReplay.advanceRup certDb 60074 [(53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (55845,441), (46235,469), (46217,477), (352,429), (59926,209), (7419,212), (59951,221), (7426,216), (5496,249), (59934,176), (14075,244), (6091,169), (7390,172), (52644,512)] (by decide +kernel)
private theorem r60075 : OptReplay.Span certDb 60075 60076 :=
  OptReplay.advanceRup certDb 60075 [(55069,145), (797,241), (36405,137), (7370,278), (7439,374), (7360,270), (460,512)] (by decide +kernel)
private theorem r60076 : OptReplay.Span certDb 60076 60077 :=
  OptReplay.advanceRup certDb 60076 [(53427,437), (46013,460), (56552,453), (7408,196), (38374,485), (52269,509), (373,405), (55845,441), (46235,469), (46217,477), (352,429), (7426,216), (59940,212), (47012,149), (47538,189), (53711,181), (957,205), (53574,141), (59812,237), (51553,253), (55017,244), (7397,172), (59905,143), (5687,165), (55122,22), (59943,119), (59945,214), (50028,247), (45001,255), (54986,151), (7367,238), (36357,166), (57763,199), (7409,326), (60075,249), (14054,168), (7443,382), (886,137), (56625,271), (7360,512)] (by decide +kernel)
private theorem r60077 : OptReplay.Span certDb 60077 60078 :=
  OptReplay.advanceRup certDb 60077 [(60073,232), (53427,437), (46013,460), (56552,453), (373,405), (41723,493), (46235,469), (352,429), (60074,193), (7408,196), (60076,220), (927,213), (7419,208), (59924,512)] (by decide +kernel)
private theorem r60078 : OptReplay.Span certDb 60078 60079 :=
  OptReplay.advanceRup certDb 60078 [(60010,370), (352,429), (46217,477), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (41723,493), (40574,411), (59817,425), (60031,369), (36624,321), (7502,322), (52952,355), (23618,339), (368,413), (1236,26), (373,405), (1260,106), (56076,19), (1233,402), (50358,467), (7510,336), (31834,329), (60072,282), (56141,307), (29138,379), (662,273), (4052,315), (42251,259), (45711,421), (46235,469), (55845,441), (38374,485), (53427,437), (46013,460), (56552,453), (52269,509), (60020,393), (46595,395), (55536,377), (60040,385), (7527,400), (42645,347), (59932,497), (7541,474), (53457,34), (22407,59), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (55859,3), (53454,91), (36387,115), (57205,499), (60071,480), (16835,344), (27843,489), (49395,433), (31121,304), (36803,265), (56777,313), (7500,442), (57567,43), (58606,311), (60073,232), (60077,228), (59928,221), (7426,216), (59940,212), (59929,512)] (by decide +kernel)
private theorem r60079 : OptReplay.Span certDb 60079 60080 :=
  OptReplay.advanceRup certDb 60079 [(45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (60020,393), (60040,385), (7527,400), (58296,456), (7526,416), (60031,369), (60010,370), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (40574,411), (1260,106), (1236,26), (56076,19), (1233,402), (46595,395), (7541,474), (50358,467), (57205,499), (36624,321), (7502,322), (4052,315), (52952,355), (23618,339), (7510,336), (60078,472), (27481,481), (60042,512)] (by decide +kernel)
private theorem r60080 : OptReplay.Span certDb 60080 60081 :=
  OptReplay.advanceRup certDb 60080 [(45711,421), (352,429), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (59817,425), (60020,393), (60010,370), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (22389,507), (477,363), (60040,385), (7527,400), (7526,416), (60079,257), (21378,258), (59814,432), (4011,355), (751,283), (42251,323), (36810,489), (1690,481), (23618,339), (7476,280), (21388,376), (7502,320), (7520,360), (7510,336), (59828,305), (27420,512)] (by decide +kernel)
private theorem r60081 : OptReplay.Span certDb 60081 60082 :=
  OptReplay.advanceRup certDb 60081 [(32084,329), (52805,281), (36684,361), (7476,282), (7520,488), (4025,347), (2428,473), (14098,512)] (by decide +kernel)
private theorem r60082 : OptReplay.Span certDb 60082 60083 :=
  OptReplay.advanceRup certDb 60082 [(21378,258), (7527,400), (22389,507), (2428,473), (22865,433), (21379,304), (52720,329), (44666,281), (14098,512)] (by decide +kernel)
private theorem r60083 : OptReplay.Span certDb 60083 60084 :=
  OptReplay.advanceRup certDb 60083 [(21378,258), (38774,307), (37735,379), (50173,347), (59802,363), (7527,400), (22389,507), (37976,426), (60082,489), (7520,360), (59803,432), (37700,345), (35131,377), (52816,473), (16835,512)] (by decide +kernel)
private theorem r60084 : OptReplay.Span certDb 60084 60085 :=
  OptReplay.advanceRup certDb 60084 [(21378,258), (60083,338), (649,512)] (by decide +kernel)
private theorem r60085 : OptReplay.Span certDb 60085 60086 :=
  OptReplay.advanceRup certDb 60085 [(59929,213), (7419,208), (59992,173), (7390,168), (56725,161), (40766,512)] (by decide +kernel)
private theorem r60086 : OptReplay.Span certDb 60086 60087 :=
  OptReplay.advanceRup certDb 60086 [(7408,192), (879,201), (883,145), (878,225), (7419,208), (59881,165), (970,129), (5909,177), (41299,262), (7400,180), (59764,169), (52973,253), (903,157), (830,245), (898,205), (59885,148), (5967,189), (56017,141), (7390,172), (49060,160), (47058,133), (56055,237), (5755,241), (43579,191), (48944,87), (1252,214), (50012,151), (54963,512)] (by decide +kernel)
private theorem r60087 : OptReplay.Span certDb 60087 60088 :=
  OptReplay.advanceRup certDb 60087 [(60085,217), (7426,220), (59775,197), (7408,192), (60086,212), (59994,181), (59961,177), (7400,512)] (by decide +kernel)
private theorem r60088 : OptReplay.Span certDb 60088 60089 :=
  OptReplay.advanceRup certDb 60088 [(927,213), (59913,209), (7419,512)] (by decide +kernel)
private theorem r60089 : OptReplay.Span certDb 60089 60090 :=
  OptReplay.advanceRup certDb 60089 [(59992,173), (5888,169), (7390,512)] (by decide +kernel)
private theorem r60090 : OptReplay.Span certDb 60090 60091 :=
  OptReplay.advanceRup certDb 60090 [(726,273), (60087,229), (7430,224), (878,193), (799,249), (841,241), (7408,196), (54917,253), (53551,141), (60088,221), (7426,216), (60089,209), (7419,212), (14075,244), (47012,149), (47538,189), (59967,237), (53711,181), (957,205), (5687,165), (56644,172), (55122,22), (7400,176), (59943,119), (5893,169), (40417,128), (59945,214), (50028,247), (56526,145), (49928,175), (54986,151), (7439,374), (7391,302), (7370,278), (49340,94), (41992,295), (460,271), (50719,512)] (by decide +kernel)
private theorem r60091 : OptReplay.Span certDb 60091 60092 :=
  OptReplay.advanceRup certDb 60091 [(7426,216), (47012,149), (59976,129), (59936,237), (41299,262), (51553,253), (55017,244), (59972,343), (835,181), (7400,176), (912,153), (60001,209), (844,241), (59903,193), (7376,156), (7420,214), (7408,196), (5690,189), (49928,175), (957,205), (5687,165), (56644,172), (55122,22), (59905,143), (41292,166), (36975,247), (7439,374), (59973,271), (49340,94), (7278,14), (46560,512)] (by decide +kernel)
private theorem r60092 : OptReplay.Span certDb 60092 60093 :=
  OptReplay.advanceRup certDb 60092 [(7426,216), (60091,213), (7419,208), (56835,129), (47642,177), (846,241), (938,193), (5996,153), (41299,262), (7400,180), (7408,196), (7376,156), (59972,343), (48893,237), (54916,253), (56766,172), (21633,165), (1006,189), (980,205), (56087,141), (1019,149), (57639,244), (45670,63), (55122,22), (1246,190), (55847,87), (59943,119), (55135,15), (1252,214), (50028,247), (7278,270), (7439,374), (59973,512)] (by decide +kernel)
private theorem r60093 : OptReplay.Span certDb 60093 60094 :=
  OptReplay.advanceRup certDb 60093 [(7419,208), (59993,512)] (by decide +kernel)
private theorem r60094 : OptReplay.Span certDb 60094 60095 :=
  OptReplay.advanceRup certDb 60094 [(7430,224), (60092,220), (60088,197), (7408,192), (60093,212), (832,245), (59903,177), (59911,209), (59995,512)] (by decide +kernel)
private theorem r60095 : OptReplay.Span certDb 60095 60096 :=
  OptReplay.advanceRup certDb 60095 [(47012,149), (36811,197), (59749,237), (49548,173), (5960,181), (5961,165), (7408,192), (59754,140), (7390,168), (7400,176), (59888,209), (936,157), (6200,145), (1010,185), (7376,152), (5557,249), (38537,129), (41299,262), (59972,343), (7420,214), (49928,175), (52983,39), (59997,279), (1243,46), (1240,166), (7370,150), (7286,22), (56533,15), (50375,223), (822,247), (6114,191), (7278,270), (14076,382), (7405,318), (41461,335), (32341,512)] (by decide +kernel)
private theorem r60096 : OptReplay.Span certDb 60096 60097 :=
  OptReplay.advanceRup certDb 60096 [(7419,208), (7408,192), (60066,188), (40367,161), (969,145), (60064,237), (5658,245), (57246,141), (50225,512)] (by decide +kernel)
private theorem r60097 : OptReplay.Span certDb 60097 60098 :=
  OptReplay.advanceRup certDb 60097 [(1233,402), (46595,395), (60020,393), (7460,264), (59932,497), (57582,82), (55859,3), (60095,213), (7419,208), (59881,165), (60096,196), (931,189), (56135,181), (5966,157), (7400,176), (7374,148), (59882,512)] (by decide +kernel)
private theorem r60098 : OptReplay.Span certDb 60098 60099 :=
  OptReplay.advanceRup certDb 60098 [(7419,208), (938,193), (47642,177), (7408,196), (7400,180), (54922,253), (830,245), (7424,512)] (by decide +kernel)
private theorem r60099 : OptReplay.Span certDb 60099 60100 :=
  OptReplay.advanceRup certDb 60099 [(60020,393), (7526,416), (7527,400), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (46595,395), (7460,264), (59932,497), (22389,507), (50358,467), (37976,426), (18505,99), (21378,258), (59802,363), (60084,323), (7502,320), (29417,329), (36684,361), (60081,337), (59942,379), (7520,488), (7510,338), (34256,376), (2428,473), (22865,433), (480,347), (55960,275), (483,307), (56278,355), (60002,304), (60004,280), (26664,345), (444,313), (3726,289), (3732,297), (726,273), (36185,418), (38360,443), (31996,42), (21525,51), (60090,233), (60094,228), (60097,221), (7426,216), (60098,212), (36811,197), (7408,192), (59895,177), (59934,512)] (by decide +kernel)
private theorem r60100 : OptReplay.Span certDb 60100 60101 :=
  OptReplay.advanceRup certDb 60100 [(2428,473), (22865,433), (14098,346), (21379,306), (4868,512)] (by decide +kernel)
private theorem r60101 : OptReplay.Span certDb 60101 60102 :=
  OptReplay.advanceRup certDb 60101 [(7526,416), (7527,400), (7460,264), (55536,377), (36624,321), (38966,361), (754,281), (25752,305), (7502,322), (7476,282), (20215,329), (60100,489), (7520,362), (52563,432), (3963,347), (52816,473), (14098,512)] (by decide +kernel)
private theorem r60102 : OptReplay.Span certDb 60102 60103 :=
  OptReplay.advanceRup certDb 60102 [(1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (46595,395), (60020,393), (7460,264), (59932,497), (50358,467), (7526,416), (60101,257), (21378,258), (60084,323), (60099,480), (59802,363), (7502,320), (27843,489), (36684,361), (7520,512)] (by decide +kernel)
private theorem r60103 : OptReplay.Span certDb 60103 60104 :=
  OptReplay.advanceRup certDb 60103 [(7408,192), (60066,209), (59859,148), (7419,212), (47012,512)] (by decide +kernel)
private theorem r60104 : OptReplay.Span certDb 60104 60105 :=
  OptReplay.advanceRup certDb 60104 [(60020,393), (59932,497), (47648,457), (7539,472), (40699,417), (7538,488), (60103,196), (59866,220), (36811,213), (900,165), (54922,253), (5966,157), (7419,208), (7380,160), (53551,141), (56804,245), (59867,145), (48538,512)] (by decide +kernel)
private theorem r60105 : OptReplay.Span certDb 60105 60106 :=
  OptReplay.advanceRup certDb 60105 [(45999,23), (55183,512)] (by decide +kernel)
private theorem r60106 : OptReplay.Span certDb 60106 60107 :=
  OptReplay.advanceRup certDb 60106 [(900,165), (901,133), (54922,253), (897,205), (867,237), (56135,181), (5966,157), (55851,172), (53551,141), (7374,148), (56804,245), (59873,119), (1264,246), (60105,214), (49928,175), (37092,207), (818,223), (1249,78), (51591,191), (1246,62), (56693,143), (55182,87), (56700,31), (50119,95), (57271,22), (7153,15), (16465,512)] (by decide +kernel)
private theorem r60107 : OptReplay.Span certDb 60107 60108 :=
  OptReplay.advanceRup certDb 60107 [(49928,175), (50012,151), (54972,118), (7391,302), (7370,278), (36108,87), (729,271), (391,383), (34755,358), (4192,367), (49328,335), (7278,14), (7345,126), (23553,311), (13981,46), (48146,512)] (by decide +kernel)
private theorem r60108 : OptReplay.Span certDb 60108 60109 :=
  OptReplay.advanceRup certDb 60108 [(54325,172), (55343,237), (47058,133), (60106,197), (14045,164), (935,141), (42167,205), (60107,215), (1252,86), (52026,79), (36108,119), (55360,22), (1264,246), (56022,512)] (by decide +kernel)
private theorem r60109 : OptReplay.Span certDb 60109 60110 :=
  OptReplay.advanceRup certDb 60109 [(49053,123), (7419,208), (60106,197), (7408,192), (59844,225), (41970,129), (59859,148), (883,145), (5909,177), (41299,262), (54325,172), (55533,253), (59764,169), (60108,244), (55445,23), (7286,278), (682,327), (755,271), (49328,335), (7319,70), (7278,14), (48877,103), (46556,126), (48146,47), (38791,87), (7336,358), (13981,310), (58688,367), (23553,512)] (by decide +kernel)
private theorem r60110 : OptReplay.Span certDb 60110 60111 :=
  OptReplay.advanceRup certDb 60110 [(60109,212), (5961,165), (54976,512)] (by decide +kernel)
private theorem r60111 : OptReplay.Span certDb 60111 60112 :=
  OptReplay.advanceRup certDb 60111 [(59866,197), (7408,192), (59859,148), (55245,217), (47012,213), (43566,173), (14039,160), (7419,208), (7390,168), (6140,512)] (by decide +kernel)
private theorem r60112 : OptReplay.Span certDb 60112 60113 :=
  OptReplay.advanceRup certDb 60112 [(7539,472), (60111,220), (1233,402), (46595,395), (7460,264), (49053,123), (57582,82), (40493,75), (1236,26), (50358,467), (22389,507), (7502,320), (21387,336), (29417,329), (657,273), (52805,281), (43454,297), (7508,330), (7476,282), (50211,291), (567,355), (48339,299), (56213,339), (60110,512)] (by decide +kernel)
private theorem r60113 : OptReplay.Span certDb 60113 60114 :=
  OptReplay.advanceRup certDb 60113 [(56318,363), (57263,258), (32632,330), (40832,291), (31768,283), (38519,376), (7476,280), (54455,512)] (by decide +kernel)
private theorem r60114 : OptReplay.Span certDb 60114 60115 :=
  OptReplay.advanceRup certDb 60114 [(57077,258), (40829,512)] (by decide +kernel)
private theorem r60115 : OptReplay.Span certDb 60115 60116 :=
  OptReplay.advanceRup certDb 60115 [(52455,360), (7508,328), (540,512)] (by decide +kernel)
private theorem r60116 : OptReplay.Span certDb 60116 60117 :=
  OptReplay.advanceRup certDb 60116 [(569,355), (5148,331), (60115,512)] (by decide +kernel)
private theorem r60117 : OptReplay.Span certDb 60117 60118 :=
  OptReplay.advanceRup certDb 60117 [(7508,328), (27442,281), (60115,354), (49292,305), (4000,315), (21389,512)] (by decide +kernel)
private theorem r60118 : OptReplay.Span certDb 60118 60119 :=
  OptReplay.advanceRup certDb 60118 [(49292,305), (32084,321), (42256,512)] (by decide +kernel)
private theorem r60119 : OptReplay.Span certDb 60119 60120 :=
  OptReplay.advanceRup certDb 60119 [(5909,177), (50132,137), (56889,249), (59764,169), (882,185), (879,201), (21389,280), (41271,310), (4493,361), (54455,377), (58601,382), (49305,206), (391,303), (3227,375), (7391,174), (55274,319), (7439,246), (52059,255), (858,239), (40418,191), (16710,366), (46152,512)] (by decide +kernel)
private theorem r60120 : OptReplay.Span certDb 60120 60121 :=
  OptReplay.advanceRup certDb 60120 [(5909,177), (50132,137), (56889,249), (59764,169), (7460,264), (7510,336), (60113,298), (60114,282), (60116,259), (60117,330), (527,363), (36525,315), (565,355), (7500,312), (60118,329), (60119,304), (23737,321), (50087,377), (48527,382), (383,359), (391,303), (7336,102), (7391,174), (49928,215), (1252,86), (55898,157), (56062,71), (56031,31), (54084,111), (1237,158), (57771,231), (34904,512)] (by decide +kernel)
private theorem r60121 : OptReplay.Span certDb 60121 60122 :=
  OptReplay.advanceRup certDb 60121 [(56278,355), (645,331), (60115,512)] (by decide +kernel)
private theorem r60122 : OptReplay.Span certDb 60122 60123 :=
  OptReplay.advanceRup certDb 60122 [(7419,208), (7539,472), (59854,228), (60111,220), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (46595,395), (7460,264), (50358,467), (7541,474), (53457,34), (22407,59), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (55859,3), (37976,426), (36387,115), (8893,418), (21821,443), (60106,197), (7408,192), (59844,225), (41970,129), (59859,148), (55245,217), (5909,177), (41299,262), (14039,160), (55343,237), (5755,241), (60112,322), (60121,339), (7510,336), (60120,296), (60117,330), (659,305), (55391,259), (36525,315), (21389,280), (7500,312), (56878,512)] (by decide +kernel)
private theorem r60123 : OptReplay.Span certDb 60123 60124 :=
  OptReplay.advanceRup certDb 60123 [(7419,208), (60111,220), (7408,192), (59844,225), (41970,129), (59859,148), (879,201), (55245,217), (5909,177), (41299,262), (14039,160), (50132,137), (55343,237), (41271,310), (5755,241), (56889,249), (48527,382), (49305,206), (3227,375), (383,359), (7439,246), (7431,230), (46163,512)] (by decide +kernel)
private theorem r60124 : OptReplay.Span certDb 60124 60125 :=
  OptReplay.advanceRup certDb 60124 [(5966,157), (56804,245), (56135,181), (7374,148), (54922,253), (53551,141), (897,205), (900,165), (55851,172), (867,237), (55333,224), (41271,310), (841,241), (877,201), (35992,129), (41299,262), (49304,246), (49305,206), (40725,215), (60105,512)] (by decide +kernel)
private theorem r60125 : OptReplay.Span certDb 60125 60126 :=
  OptReplay.advanceRup certDb 60125 [(1236,26), (1233,402), (50358,467), (49293,336), (7419,208), (60111,220), (49053,123), (4043,291), (565,355), (7478,288), (56692,377), (736,297), (5062,305), (38519,259), (36525,315), (21389,280), (678,329), (36606,360), (4447,353), (60123,196), (900,165), (54922,253), (897,205), (867,237), (56135,181), (5966,157), (55851,172), (53551,141), (7374,148), (56804,245), (53162,249), (48527,382), (60124,176), (849,241), (971,169), (60033,129), (41299,262), (49304,246), (391,303), (60105,214), (7391,174), (49928,512)] (by decide +kernel)
private theorem r60126 : OptReplay.Span certDb 60126 60127 :=
  OptReplay.advanceRup certDb 60126 [(1236,26), (1233,402), (50358,467), (49293,336), (60125,323), (7502,320), (52805,281), (5054,289), (7476,282), (7478,290), (45536,512)] (by decide +kernel)
private theorem r60127 : OptReplay.Span certDb 60127 60128 :=
  OptReplay.advanceRup certDb 60127 [(49053,123), (7567,482), (40574,411), (1236,26), (1260,106), (18505,99), (56076,19), (1233,402), (57582,82), (40493,75), (52457,11), (22389,507), (52485,67), (60102,384), (61,481), (59932,497), (60020,393), (40699,417), (47648,457), (7539,472), (59854,228), (60104,232), (7546,432), (46595,395), (7460,264), (7541,474), (53457,34), (55859,3), (50358,467), (60122,50), (1214,43), (57699,419), (60126,331), (7508,328), (7464,282), (60115,354), (49292,305), (678,281), (573,259), (56278,339), (22774,315), (23280,512)] (by decide +kernel)
private theorem r60128 : OptReplay.Span certDb 60128 60129 :=
  OptReplay.advanceRup certDb 60128 [(60020,393), (59932,497), (47648,457), (49053,123), (7567,482), (40574,411), (1236,26), (1260,106), (18505,99), (56076,19), (1233,402), (57582,82), (40493,75), (52457,11), (22389,507), (52485,67), (60102,384), (61,481), (46595,395), (7460,264), (50358,467), (60127,274), (55960,339), (55368,259), (23671,291), (22544,355), (7450,298), (45694,322), (60115,330), (56663,512)] (by decide +kernel)
private theorem r60129 : OptReplay.Span certDb 60129 60130 :=
  OptReplay.advanceRup certDb 60129 [(61,481), (412,355), (414,339), (60115,330), (3481,323), (56609,283), (7502,320), (34299,512)] (by decide +kernel)
private theorem r60130 : OptReplay.Span certDb 60130 60131 :=
  OptReplay.advanceRup certDb 60130 [(56754,323), (672,283), (7502,320), (34299,512)] (by decide +kernel)
private theorem r60131 : OptReplay.Span certDb 60131 60132 :=
  OptReplay.advanceRup certDb 60131 [(7567,482), (40574,411), (1236,26), (1260,106), (56076,19), (1233,402), (50358,467), (49293,336), (46595,395), (60020,393), (7460,264), (49053,123), (18505,99), (57582,82), (40493,75), (52457,11), (22389,507), (52485,67), (60102,384), (59932,497), (47648,457), (60129,379), (61,481), (60128,346), (39234,258), (20217,376), (50124,283), (54455,281), (7476,512)] (by decide +kernel)
private theorem r60132 : OptReplay.Span certDb 60132 60133 :=
  OptReplay.advanceRup certDb 60132 [(49053,123), (7567,482), (40574,411), (1236,26), (1260,106), (18505,99), (56076,19), (1233,402), (57582,82), (40493,75), (52457,11), (22389,507), (52485,67), (60102,384), (46595,395), (60020,393), (7460,264), (50358,467), (60131,306), (483,339), (60130,512)] (by decide +kernel)
private theorem r60133 : OptReplay.Span certDb 60133 60134 :=
  OptReplay.advanceRup certDb 60133 [(46595,395), (7460,264), (7508,328), (60115,354), (29417,321), (678,281), (478,307), (56278,339), (7502,322), (7510,336), (58136,275), (60117,512)] (by decide +kernel)
private theorem r60134 : OptReplay.Span certDb 60134 60135 :=
  OptReplay.advanceRup certDb 60134 [(5961,165), (54976,512)] (by decide +kernel)
private theorem r60135 : OptReplay.Span certDb 60135 60136 :=
  OptReplay.advanceRup certDb 60135 [(59817,425), (41723,493), (45711,421), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (46235,469), (352,429), (46217,477), (373,405), (56070,500), (48928,444), (368,413), (49053,123), (45723,451), (57226,491), (1260,106), (57227,459), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (46595,395), (55859,3), (53454,91), (50358,467), (57205,499), (55845,441), (59932,497), (60010,370), (60020,393), (60031,369), (60080,267), (7460,264), (60102,384), (61,481), (60039,401), (47648,457), (40699,417), (7539,472), (59854,228), (59865,189), (60104,232), (60111,220), (60129,379), (60133,330), (60134,213), (60132,256), (55536,377), (36624,321), (38966,361), (754,281), (25752,305), (738,297), (7490,312), (7502,322), (7476,282), (20215,329), (7489,336), (25059,315), (4044,275), (52751,512)] (by decide +kernel)
private theorem r60136 : OptReplay.Span certDb 60136 60137 :=
  OptReplay.advanceRup certDb 60136 [(47012,149), (59928,221), (36811,197), (36930,181), (54976,164), (7426,216), (7408,192), (7400,176), (7374,156), (831,245), (938,209), (54937,249), (14075,512)] (by decide +kernel)
private theorem r60137 : OptReplay.Span certDb 60137 60138 :=
  OptReplay.advanceRup certDb 60137 [(7426,216), (59919,197), (7408,192), (59934,176), (59903,512)] (by decide +kernel)
private theorem r60138 : OptReplay.Span certDb 60138 60139 :=
  OptReplay.advanceRup certDb 60138 [(60136,229), (7430,224), (60137,220), (927,197), (49548,173), (786,253), (59921,216), (7408,192), (878,233), (54933,249), (942,185), (16712,512)] (by decide +kernel)
private theorem r60139 : OptReplay.Span certDb 60139 60140 :=
  OptReplay.advanceRup certDb 60139 [(7434,236), (60064,512)] (by decide +kernel)
private theorem r60140 : OptReplay.Span certDb 60140 60141 :=
  OptReplay.advanceRup certDb 60140 [(59817,425), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (55845,441), (46235,469), (46217,477), (352,429), (45711,421), (60135,408), (24397,385), (31211,473), (60,481), (56638,393), (22748,497), (7527,400), (38840,489), (346,433), (59959,212), (60138,188), (47538,197), (7408,192), (60139,232), (59926,209), (878,225), (7430,228), (59928,221), (7426,216), (59934,176), (5496,249), (52656,245), (14075,512)] (by decide +kernel)
private theorem r60141 : OptReplay.Span certDb 60141 60142 :=
  OptReplay.advanceRup certDb 60141 [(7426,216), (59934,176), (5536,249), (34317,136), (56687,512)] (by decide +kernel)
private theorem r60142 : OptReplay.Span certDb 60142 60143 :=
  OptReplay.advanceRup certDb 60142 [(7400,176), (49008,512)] (by decide +kernel)
private theorem r60143 : OptReplay.Span certDb 60143 60144 :=
  OptReplay.advanceRup certDb 60143 [(47012,149), (47538,197), (7369,144), (7408,192), (60141,220), (926,205), (49548,173), (60142,180), (933,165), (5866,237), (56017,141), (53694,133), (7353,512)] (by decide +kernel)
private theorem r60144 : OptReplay.Span certDb 60144 60145 :=
  OptReplay.advanceRup certDb 60144 [(23415,488), (1650,457), (1653,401), (56638,393), (60,481), (56,497), (62,473), (66,385), (46595,395), (52709,267), (52698,512)] (by decide +kernel)
private theorem r60145 : OptReplay.Span certDb 60145 60146 :=
  OptReplay.advanceRup certDb 60145 [(5054,289), (56638,393), (60,481), (56125,255), (45968,207), (7416,334), (52728,103), (7336,358), (34520,294), (554,512)] (by decide +kernel)
private theorem r60146 : OptReplay.Span certDb 60146 60147 :=
  OptReplay.advanceRup certDb 60146 [(7522,370), (50518,355), (49336,336), (607,323), (4026,275), (59972,343), (60145,247), (1264,118), (7439,374), (56883,127), (59973,271), (7345,382), (48255,512)] (by decide +kernel)
private theorem r60147 : OptReplay.Span certDb 60147 60148 :=
  OptReplay.advanceRup certDb 60147 [(52081,79), (56883,127), (1249,206), (43689,86), (46391,102), (57231,512)] (by decide +kernel)
private theorem r60148 : OptReplay.Span certDb 60148 60149 :=
  OptReplay.advanceRup certDb 60148 [(24168,418), (38360,443), (31996,42), (21525,51), (60147,119), (1264,246), (56125,255), (45968,207), (1249,78), (7416,334), (53560,214), (49928,175), (50012,151), (52983,39), (52731,270), (1234,22), (24102,55), (40745,311), (7312,512)] (by decide +kernel)
private theorem r60149 : OptReplay.Span certDb 60149 60150 :=
  OptReplay.advanceRup certDb 60149 [(36684,361), (60,481), (7430,224), (909,161), (56638,393), (22389,507), (37976,426), (7522,370), (60146,347), (14098,280), (52805,337), (36606,289), (21893,297), (60148,354), (565,323), (3998,275), (21387,512)] (by decide +kernel)
private theorem r60150 : OptReplay.Span certDb 60150 60151 :=
  OptReplay.advanceRup certDb 60150 [(66,385), (21378,258), (23415,488), (1650,457), (1653,401), (56638,393), (24844,433), (56,497), (62,473), (7460,264), (52713,379), (52720,329), (7508,330), (52721,320), (55812,307), (21379,304), (60149,368), (4136,337), (4164,297), (56894,281), (49336,347), (14098,512)] (by decide +kernel)
private theorem r60151 : OptReplay.Span certDb 60151 60152 :=
  OptReplay.advanceRup certDb 60151 [(4011,355), (56125,255), (45968,207), (7416,334), (52737,103), (7336,358), (34520,294), (554,512)] (by decide +kernel)
private theorem r60152 : OptReplay.Span certDb 60152 60153 :=
  OptReplay.advanceRup certDb 60152 [(997,129), (41299,262), (969,209), (934,157), (787,253), (931,197), (66,385), (21378,258), (23415,488), (1650,457), (1653,401), (60,481), (24844,433), (56,497), (62,473), (22389,507), (37976,426), (5967,229), (6060,205), (1004,173), (7430,224), (7413,236), (56469,245), (7390,168), (6021,153), (57407,216), (6020,137), (59672,241), (939,201), (60150,266), (24540,275), (52733,336), (52734,330), (56429,370), (51597,347), (3594,379), (5161,307), (42251,323), (4011,355), (21379,304), (7502,320), (36069,329), (5052,281), (56936,264), (56391,289), (45130,418), (38360,443), (31996,42), (21525,51), (60151,247), (1264,118), (52081,79), (56883,127), (36108,87), (1249,206), (43689,512)] (by decide +kernel)
private theorem r60153 : OptReplay.Span certDb 60153 60154 :=
  OptReplay.advanceRup certDb 60153 [(931,197), (1233,402), (60144,257), (23415,488), (1653,401), (60,481), (24844,433), (57582,82), (46595,395), (7369,144), (7354,132), (60152,181), (7400,176), (51567,244), (6019,225), (33109,229), (7430,512)] (by decide +kernel)
private theorem r60154 : OptReplay.Span certDb 60154 60155 :=
  OptReplay.advanceRup certDb 60154 [(23415,488), (1650,457), (56638,393), (24844,433), (7567,482), (40574,411), (933,165), (60153,148), (5680,245), (1007,181), (874,237), (48374,228), (43563,141), (54325,172), (6173,205), (7400,176), (60142,145), (50226,232), (5909,209), (5918,169), (43565,512)] (by decide +kernel)
private theorem r60155 : OptReplay.Span certDb 60155 60156 :=
  OptReplay.advanceRup certDb 60155 [(52269,509), (52651,245), (6091,169), (7424,252), (7390,172), (791,512)] (by decide +kernel)
private theorem r60156 : OptReplay.Span certDb 60156 60157 :=
  OptReplay.advanceRup certDb 60156 [(4011,355), (53460,191), (7405,318), (53459,215), (56528,334), (1252,86), (52737,103), (56059,127), (7336,358), (7345,382), (383,512)] (by decide +kernel)
private theorem r60157 : OptReplay.Span certDb 60157 60158 :=
  OptReplay.advanceRup certDb 60157 [(56429,370), (4011,355), (42251,323), (5161,307), (3594,379), (59973,271), (60156,207), (7416,334), (52737,103), (52672,70), (7336,358), (52595,214), (554,295), (49928,175), (41297,512)] (by decide +kernel)
private theorem r60158 : OptReplay.Span certDb 60158 60159 :=
  OptReplay.advanceRup certDb 60158 [(60,481), (22389,507), (37976,426), (24540,275), (52733,336), (52734,330), (56429,370), (3594,379), (5161,307), (42251,323), (4011,355), (21379,304), (7502,320), (59972,343), (36069,329), (497,369), (659,297), (25732,273), (5052,281), (49412,376), (56936,264), (38941,313), (45130,418), (38360,443), (31996,42), (21525,51), (60157,375), (7439,246), (49303,207), (53444,143), (45540,22), (7416,334), (56022,87), (52737,103), (1252,214), (1258,230), (47518,512)] (by decide +kernel)
private theorem r60159 : OptReplay.Span certDb 60159 60160 :=
  OptReplay.advanceRup certDb 60159 [(4136,369), (52805,281), (43454,297), (5054,289), (7522,370), (14098,346), (50518,355), (607,323), (4026,275), (7336,358), (59972,343), (554,295), (555,287), (46466,271), (7381,166), (41297,174), (7377,158), (56128,512)] (by decide +kernel)
private theorem r60160 : OptReplay.Span certDb 60160 60161 :=
  OptReplay.advanceRup certDb 60160 [(352,429), (46217,477), (46235,469), (53427,437), (373,405), (46013,460), (56552,453), (38374,485), (52269,509), (60140,464), (62,473), (56,497), (24844,433), (23415,488), (1653,401), (1650,457), (60143,213), (66,385), (45723,451), (55845,441), (56070,500), (57205,499), (57227,459), (57226,491), (7567,482), (41723,493), (40574,411), (1260,106), (368,413), (1236,26), (56076,19), (1233,402), (59817,425), (60144,257), (21378,258), (56638,393), (60,481), (45711,421), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (46595,395), (55859,3), (53454,91), (50358,467), (60154,221), (7426,216), (938,209), (943,161), (939,201), (942,185), (60155,177), (7400,180), (7392,168), (55758,249), (1006,157), (50153,237), (1005,165), (1004,173), (1007,149), (50882,129), (23604,137), (14075,244), (7369,144), (41299,262), (830,229), (48965,141), (50031,253), (56775,204), (883,233), (6094,153), (53832,224), (5727,241), (60158,267), (7460,264), (52713,379), (52732,103), (52720,329), (7508,330), (52721,320), (55812,307), (21379,304), (60159,337), (49336,347), (31766,376), (49334,214), (52723,207), (14098,280), (3732,297), (49928,175), (52983,39), (50442,151), (7416,334), (52731,270), (1234,22), (32220,383), (53900,127), (7345,512)] (by decide +kernel)
private theorem r60161 : OptReplay.Span certDb 60161 60162 :=
  OptReplay.advanceRup certDb 60161 [(7408,196), (5699,181), (7400,176), (56526,129), (41299,262), (931,221), (7426,216), (52049,233), (911,161), (35116,137), (852,241), (1021,153), (1013,185), (6089,201), (972,209), (49282,253), (991,149), (990,165), (871,237), (60,481), (22389,507), (7567,482), (40574,411), (1236,26), (50358,467), (37976,426), (1260,106), (18505,99), (55851,204), (56643,157), (56857,229), (52717,102), (52732,266), (24540,275), (52733,336), (52734,330), (56429,370), (3594,379), (5161,307), (477,363), (42251,323), (4011,355), (21379,304), (7502,320), (36069,329), (52909,361), (497,369), (659,297), (25732,273), (5052,281), (49412,376), (7461,264), (56391,289), (38941,313), (45130,418), (38360,443), (31996,42), (21525,51), (53431,335), (7416,206), (52739,127), (53460,191), (7345,382), (7405,318), (52738,270), (45534,512)] (by decide +kernel)
private theorem r60162 : OptReplay.Span certDb 60162 60163 :=
  OptReplay.advanceRup certDb 60162 [(60140,464), (23415,488), (1653,401), (373,405), (53427,437), (46013,460), (56552,453), (60160,193), (7408,196), (991,149), (7369,144), (62,473), (46217,477), (931,221), (7426,216), (352,429), (46235,469), (38374,485), (52269,509), (56,497), (24844,433), (1650,457), (60143,213), (66,385), (45723,451), (55845,441), (56070,500), (57205,499), (57227,459), (57226,491), (7567,482), (41723,493), (40574,411), (1260,106), (368,413), (1236,26), (56076,19), (1233,402), (59817,425), (60144,257), (21378,258), (60,481), (45711,421), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (46595,395), (55859,3), (53454,91), (36387,115), (5699,181), (7400,176), (48356,249), (52656,224), (56526,129), (52049,233), (60161,172), (5668,229), (6164,205), (14067,512)] (by decide +kernel)
private theorem r60163 : OptReplay.Span certDb 60163 60164 :=
  OptReplay.advanceRup certDb 60163 [(60140,464), (23415,488), (1650,457), (1653,401), (60,481), (24844,433), (56,497), (62,473), (59817,425), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (46235,469), (46217,477), (352,429), (60143,213), (60160,193), (7408,196), (931,221), (60162,245), (7424,252), (791,173), (49282,180), (52973,229), (7390,168), (6163,205), (7430,224), (49311,209), (14067,232), (14075,248), (799,512)] (by decide +kernel)
private theorem r60164 : OptReplay.Span certDb 60164 60165 :=
  OptReplay.advanceRup certDb 60164 [(38374,485), (54922,229), (7430,224), (46217,477), (7426,216), (53427,437), (46013,460), (56552,453), (41723,493), (368,413), (55845,441), (799,233), (802,153), (48394,144), (5536,177), (48356,180), (14067,204), (14034,148), (46210,140), (57608,512)] (by decide +kernel)
private theorem r60165 : OptReplay.Span certDb 60165 60166 :=
  OptReplay.advanceRup certDb 60165 [(38374,485), (53427,437), (46013,460), (56552,453), (7408,196), (54922,229), (7430,224), (46217,477), (7426,216), (52269,509), (373,405), (41723,493), (368,413), (55845,441), (46235,469), (352,429), (60164,249), (55844,149), (14075,208), (5996,153), (971,177), (14034,512)] (by decide +kernel)
private theorem r60166 : OptReplay.Span certDb 60166 60167 :=
  OptReplay.advanceRup certDb 60166 [(7424,252), (53427,437), (46013,460), (56552,453), (352,429), (7408,196), (54922,229), (43682,237), (50134,157), (60165,169), (7390,172), (39814,180), (40354,204), (979,512)] (by decide +kernel)
private theorem r60167 : OptReplay.Span certDb 60167 60168 :=
  OptReplay.advanceRup certDb 60167 [(46217,477), (7426,216), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (46235,469), (352,429), (7424,252), (60166,192), (938,209), (14075,248), (5496,233), (55758,176), (5536,145), (53553,136), (14022,140), (53555,512)] (by decide +kernel)
private theorem r60168 : OptReplay.Span certDb 60168 60169 :=
  OptReplay.advanceRup certDb 60168 [(53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (368,413), (55845,441), (52651,177), (7400,180), (838,149), (7369,144), (14034,152), (6094,512)] (by decide +kernel)
private theorem r60169 : OptReplay.Span certDb 60169 60170 :=
  OptReplay.advanceRup certDb 60169 [(7400,180), (837,165), (830,229), (838,149), (57356,133), (7430,224), (7369,144), (14034,152), (50200,204), (979,173), (57119,141), (7353,512)] (by decide +kernel)
private theorem r60170 : OptReplay.Span certDb 60170 60171 :=
  OptReplay.advanceRup certDb 60170 [(830,229), (56766,172), (14067,204), (979,512)] (by decide +kernel)
private theorem r60171 : OptReplay.Span certDb 60171 60172 :=
  OptReplay.advanceRup certDb 60171 [(60,481), (7408,196), (7426,216), (56526,129), (52049,233), (60170,181), (41299,262), (972,209), (53551,141), (59904,249), (912,153), (42507,137), (911,161), (844,241), (6000,185), (907,201), (22389,507), (7567,482), (40574,411), (1236,26), (50358,467), (37976,426), (1260,106), (56076,19), (18505,99), (52717,102), (14067,204), (5696,149), (42057,237), (55691,165), (52732,266), (24540,275), (52733,336), (52734,330), (56429,370), (51597,347), (3594,379), (5161,307), (477,363), (42251,323), (4011,355), (21379,304), (7502,320), (36069,329), (52909,361), (497,369), (25732,273), (7461,264), (45130,418), (38360,443), (31996,42), (21525,51), (53431,335), (7416,206), (52739,127), (45669,63), (44785,31), (7345,382), (43689,86), (1246,190), (24483,79), (32667,119), (28791,55), (54084,111), (57614,247), (33472,38), (57113,512)] (by decide +kernel)
private theorem r60172 : OptReplay.Span certDb 60172 60173 :=
  OptReplay.advanceRup certDb 60172 [(897,205), (1249,78), (56100,71), (52733,336), (52734,330), (5161,307), (52672,102), (21379,304), (49166,15), (1129,55), (56030,31), (1106,111), (28826,63), (36069,329), (55814,126), (38815,94), (24109,38), (41374,512)] (by decide +kernel)
private theorem r60173 : OptReplay.Span certDb 60173 60174 :=
  OptReplay.advanceRup certDb 60173 [(56638,393), (60159,102), (52728,512)] (by decide +kernel)
private theorem r60174 : OptReplay.Span certDb 60174 60175 :=
  OptReplay.advanceRup certDb 60174 [(56526,129), (41299,262), (7408,196), (53551,141), (912,153), (62,473), (7426,216), (42507,137), (911,161), (844,241), (907,201), (66,385), (21378,258), (23415,488), (1650,457), (1653,401), (56638,393), (60,481), (24844,433), (56,497), (7567,482), (40574,411), (1236,26), (50358,467), (46595,395), (7541,474), (53457,34), (22407,59), (57582,82), (1260,106), (56076,19), (18505,99), (60171,228), (33008,237), (897,205), (900,165), (57118,149), (7366,156), (52660,207), (1249,78), (52019,87), (1252,214), (49928,175), (56880,151), (1234,22), (59943,119), (56100,71), (50028,247), (60172,267), (7460,264), (52713,379), (52720,329), (7508,330), (7416,334), (52721,320), (55812,307), (21379,304), (60173,337), (35699,339), (49336,347), (31766,376), (7512,370), (14098,280), (52730,274), (3732,297), (56894,369), (690,323), (52731,270), (7439,374), (7319,326), (40476,512)] (by decide +kernel)
private theorem r60175 : OptReplay.Span certDb 60175 60176 :=
  OptReplay.advanceRup certDb 60175 [(7408,196), (53551,141), (62,473), (7426,216), (23415,488), (1650,457), (60,481), (56526,129), (52049,233), (60170,181), (60174,173), (39803,165), (7353,132), (55851,204), (57998,512)] (by decide +kernel)
private theorem r60176 : OptReplay.Span certDb 60176 60177 :=
  OptReplay.advanceRup certDb 60176 [(60163,189), (45723,451), (46235,469), (55845,441), (352,429), (46217,477), (56070,500), (57205,499), (57227,459), (57226,491), (7567,482), (41723,493), (40574,411), (373,405), (1260,106), (368,413), (1236,26), (56076,19), (1233,402), (59817,425), (60140,464), (60144,257), (23415,488), (1650,457), (1653,401), (56638,393), (60,481), (24844,433), (56,497), (62,473), (45711,421), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (46595,395), (55859,3), (53454,91), (36387,115), (7426,216), (60167,244), (60168,193), (7408,196), (60169,176), (52656,224), (52514,253), (60175,145), (7369,148), (993,133), (55850,172), (32948,229), (57408,164), (7355,156), (43535,512)] (by decide +kernel)
private theorem r60177 : OptReplay.Span certDb 60177 60178 :=
  OptReplay.advanceRup certDb 60177 [(56135,181), (928,205), (56804,156), (5677,149), (5966,229), (7369,144), (7430,224), (56526,129), (60142,193), (22861,233), (14067,512)] (by decide +kernel)
private theorem r60178 : OptReplay.Span certDb 60178 60179 :=
  OptReplay.advanceRup certDb 60178 [(52269,509), (60177,197), (7408,192), (52651,217), (14039,160), (6138,209), (6202,145), (1020,169), (7369,148), (7390,172), (43567,512)] (by decide +kernel)
private theorem r60179 : OptReplay.Span certDb 60179 60180 :=
  OptReplay.advanceRup certDb 60179 [(53427,437), (46013,460), (56552,453), (373,405), (41723,493), (38374,485), (55845,441), (46235,469), (46217,477), (352,429), (45711,421), (60178,177), (7400,180), (56135,197), (57478,157), (830,229), (838,149), (7408,192), (55653,173), (7430,224), (7369,144), (60168,217), (7390,168), (57407,512)] (by decide +kernel)
private theorem r60180 : OptReplay.Span certDb 60180 60181 :=
  OptReplay.advanceRup certDb 60180 [(7408,192), (7400,180), (7365,236), (14034,152), (40610,173), (6094,217), (7390,168), (14039,160), (43933,248), (55769,512)] (by decide +kernel)
private theorem r60181 : OptReplay.Span certDb 60181 60182 :=
  OptReplay.advanceRup certDb 60181 [(66,385), (21378,258), (62,473), (49336,347), (31766,376), (14098,280), (7333,350), (25626,353), (56891,313), (7431,358), (7405,318), (4517,512)] (by decide +kernel)
private theorem r60182 : OptReplay.Span certDb 60182 60183 :=
  OptReplay.advanceRup certDb 60182 [(56,497), (24844,433), (66,385), (21378,258), (52720,329), (62,473), (52721,320), (55812,307), (21379,304), (60181,336), (4136,369), (43454,297), (23737,313), (55099,323), (7391,302), (7405,318), (7319,326), (56500,512)] (by decide +kernel)
private theorem r60183 : OptReplay.Span certDb 60183 60184 :=
  OptReplay.advanceRup certDb 60183 [(24540,275), (56429,370), (7286,278), (42251,323), (682,327), (7319,512)] (by decide +kernel)
private theorem r60184 : OptReplay.Span certDb 60184 60185 :=
  OptReplay.advanceRup certDb 60184 [(56,497), (24844,433), (66,385), (21378,258), (52720,329), (7508,330), (7408,192), (997,129), (41299,262), (995,185), (883,233), (16721,200), (939,217), (14039,160), (59863,169), (5761,241), (60182,512)] (by decide +kernel)
private theorem r60185 : OptReplay.Span certDb 60185 60186 :=
  OptReplay.advanceRup certDb 60185 [(7319,326), (682,279), (24431,359), (7286,274), (23238,339), (5165,299), (4866,347), (42030,355), (7512,370), (7333,350), (7336,102), (476,363), (39873,110), (1106,512)] (by decide +kernel)
private theorem r60186 : OptReplay.Span certDb 60186 60187 :=
  OptReplay.advanceRup certDb 60186 [(24844,433), (7400,180), (56135,197), (7408,192), (55714,165), (56017,141), (57478,157), (66,385), (21378,258), (23415,488), (1650,457), (1653,401), (56638,393), (60,481), (56,497), (62,473), (1236,26), (1233,402), (50358,467), (46595,395), (997,129), (48895,137), (41299,262), (60180,148), (48832,133), (6064,205), (56055,237), (48374,228), (7353,172), (52973,253), (43579,191), (1246,62), (48944,87), (1252,214), (45001,255), (49928,175), (50012,151), (54972,118), (7399,238), (41280,158), (40770,23), (54954,199), (43581,78), (56723,166), (43582,31), (56063,71), (55098,247), (7272,6), (58111,95), (55101,143), (55105,231), (53410,264), (52720,329), (7508,330), (60183,267), (52713,379), (52721,320), (55812,307), (21379,304), (60184,224), (6021,153), (59672,241), (60185,322), (607,347), (55099,368), (14098,280), (4164,297), (56894,512)] (by decide +kernel)
private theorem r60187 : OptReplay.Span certDb 60187 60188 :=
  OptReplay.advanceRup certDb 60187 [(66,385), (21378,258), (23415,488), (1650,457), (1653,401), (56638,393), (24844,433), (56,497), (1236,26), (1233,402), (50358,467), (46595,395), (7400,180), (56135,197), (57478,157), (56017,141), (55714,165), (7408,192), (60186,145), (7369,148), (14022,232), (48832,133), (6064,205), (56055,237), (48374,228), (878,225), (882,185), (53923,129), (50132,137), (7353,172), (52973,253), (7371,152), (41299,262), (43579,191), (59610,217), (1246,62), (48944,87), (14039,160), (1252,214), (56616,208), (45001,255), (49928,175), (50012,151), (54972,118), (59764,169), (5755,241), (7399,238), (41280,158), (40770,23), (54954,199), (43581,78), (56723,166), (43582,31), (56063,71), (55098,247), (7272,6), (58111,95), (55101,143), (55105,231), (53410,264), (52720,329), (7508,330), (60183,267), (60182,512)] (by decide +kernel)
private theorem r60188 : OptReplay.Span certDb 60188 60189 :=
  OptReplay.advanceRup certDb 60188 [(29335,31), (56123,103), (25742,111), (54491,512)] (by decide +kernel)
private theorem r60189 : OptReplay.Span certDb 60189 60190 :=
  OptReplay.advanceRup certDb 60189 [(37002,87), (41299,262), (21378,258), (7272,6), (57406,62), (60188,15), (7278,270), (55737,323), (60185,94), (40008,127), (6473,111), (56730,55), (52875,512)] (by decide +kernel)
private theorem r60190 : OptReplay.Span certDb 60190 60191 :=
  OptReplay.advanceRup certDb 60190 [(41299,262), (21378,258), (52081,148), (37002,87), (1252,214), (50012,151), (57759,39), (60189,70), (1128,103), (6553,15), (7278,270), (51036,127), (755,279), (7345,382), (7286,274), (383,359), (5165,299), (42030,355), (7336,512)] (by decide +kernel)
private theorem r60191 : OptReplay.Span certDb 60191 60192 :=
  OptReplay.advanceRup certDb 60191 [(1249,206), (56919,95), (40770,23), (1252,214), (40402,143), (45001,255), (49928,175), (50012,151), (40725,247), (55285,191), (41292,166), (7367,238), (1234,148), (1246,62), (40421,231), (43581,252), (34982,103), (1193,39), (49861,512)] (by decide +kernel)
private theorem r60192 : OptReplay.Span certDb 60192 60193 :=
  OptReplay.advanceRup certDb 60192 [(1249,206), (56919,95), (60191,86), (1048,127), (56062,103), (22384,15), (6538,63), (7345,382), (7278,270), (383,359), (45534,319), (3300,351), (7336,354), (7315,314), (7333,346), (4637,512)] (by decide +kernel)
private theorem r60193 : OptReplay.Span certDb 60193 60194 :=
  OptReplay.advanceRup certDb 60193 [(383,359), (55378,279), (7336,354), (7286,274), (4656,299), (42030,512)] (by decide +kernel)
private theorem r60194 : OptReplay.Span certDb 60194 60195 :=
  OptReplay.advanceRup certDb 60194 [(56105,253), (1048,127), (7345,382), (60193,102), (57231,156), (55898,149), (57639,173), (48790,237), (936,141), (7365,512)] (by decide +kernel)
private theorem r60195 : OptReplay.Span certDb 60195 60196 :=
  OptReplay.advanceRup certDb 60195 [(41299,262), (21378,258), (40770,23), (60190,79), (1249,206), (60192,71), (60194,87), (1252,214), (7272,6), (55285,191), (58066,47), (56058,94), (1246,62), (7308,54), (6526,512)] (by decide +kernel)
private theorem r60196 : OptReplay.Span certDb 60196 60197 :=
  OptReplay.advanceRup certDb 60196 [(1249,206), (45968,172), (40725,215), (43521,174), (5624,151), (56004,223), (43577,191), (43519,158), (5625,167), (45998,148), (1252,86), (54324,55), (58032,62), (1240,38), (43539,157), (37117,95), (50068,127), (1193,71), (37432,181), (7345,382), (8886,30), (60193,102), (49476,512)] (by decide +kernel)
private theorem r60197 : OptReplay.Span certDb 60197 60198 :=
  OptReplay.advanceRup certDb 60197 [(48800,127), (1145,95), (1168,55), (7345,382), (60185,322), (60193,102), (5148,283), (607,347), (56030,31), (46388,311), (7333,350), (56495,512)] (by decide +kernel)
private theorem r60198 : OptReplay.Span certDb 60198 60199 :=
  OptReplay.advanceRup certDb 60198 [(1252,214), (57271,63), (51591,191), (1246,512)] (by decide +kernel)
private theorem r60199 : OptReplay.Span certDb 60199 60200 :=
  OptReplay.advanceRup certDb 60199 [(1264,246), (60196,78), (60198,86), (1167,71), (60197,512)] (by decide +kernel)
private theorem r60200 : OptReplay.Span certDb 60200 60201 :=
  OptReplay.advanceRup certDb 60200 [(41299,262), (66,385), (21378,258), (23415,488), (1650,457), (1653,401), (56638,393), (24844,433), (56,497), (62,473), (7460,264), (52713,379), (52720,329), (7508,330), (52721,320), (55812,307), (60195,119), (1264,246), (56125,255), (60199,22), (36947,87), (1252,214), (40725,207), (1249,78), (56100,71), (49401,7), (49050,158), (51591,191), (57916,38), (1246,62), (42192,126), (36429,95), (6324,15), (1201,55), (20453,31), (56813,111), (28826,103), (53857,237), (53864,512)] (by decide +kernel)
private theorem r60201 : OptReplay.Span certDb 60201 60202 :=
  OptReplay.advanceRup certDb 60201 [(5161,307), (3594,379), (51597,347), (24540,275), (40770,119), (36947,87), (1264,246), (1252,214), (40725,207), (1249,78), (49323,228), (56100,71), (60106,197), (52672,102), (40715,512)] (by decide +kernel)
private theorem r60202 : OptReplay.Span certDb 60202 60203 :=
  OptReplay.advanceRup certDb 60202 [(25125,291), (42663,95), (41954,111), (48252,318), (7333,350), (48715,374), (3799,303), (56498,512)] (by decide +kernel)
private theorem r60203 : OptReplay.Span certDb 60203 60204 :=
  OptReplay.advanceRup certDb 60203 [(41299,262), (66,385), (21378,258), (23415,488), (1650,457), (1653,401), (60,481), (24844,433), (56,497), (62,473), (22389,507), (37976,426), (60200,266), (24540,275), (52733,336), (52734,330), (56429,370), (4029,339), (51597,347), (3594,379), (5161,307), (42251,323), (4011,355), (21379,304), (7502,320), (52909,361), (497,369), (25732,273), (7461,264), (45130,418), (38360,443), (31996,42), (21525,51), (60201,23), (47079,271), (7286,278), (60183,70), (682,327), (60202,127), (7345,382), (46556,15), (47941,111), (54085,367), (45591,294), (7281,118), (41805,351), (46574,86), (36108,512)] (by decide +kernel)
private theorem r60204 : OptReplay.Span certDb 60204 60205 :=
  OptReplay.advanceRup certDb 60204 [(53163,133), (55714,181), (56543,197), (7396,172), (7408,192), (7354,148), (60142,145), (55674,217), (53619,232), (14039,160), (59690,512)] (by decide +kernel)
private theorem r60205 : OptReplay.Span certDb 60205 60206 :=
  OptReplay.advanceRup certDb 60205 [(24540,275), (52733,336), (7286,278), (52734,330), (56429,370), (5161,307), (42251,323), (21379,304), (7319,326), (659,297), (47824,512)] (by decide +kernel)
private theorem r60206 : OptReplay.Span certDb 60206 60207 :=
  OptReplay.advanceRup certDb 60206 [(4136,337), (4164,297), (49336,347), (56727,281), (14098,512)] (by decide +kernel)
private theorem r60207 : OptReplay.Span certDb 60207 60208 :=
  OptReplay.advanceRup certDb 60207 [(1233,402), (46595,395), (7408,192), (970,209), (996,161), (910,225), (997,145), (5769,241), (14039,216), (7430,228), (7369,148), (54343,169), (55674,180), (56160,137), (48832,133), (50228,172), (48519,237), (57478,157), (56017,141), (44743,253), (43579,191), (48944,87), (1246,62), (1252,214), (45001,255), (49928,175), (50012,151), (54972,118), (7399,238), (40770,23), (43581,78), (56063,71), (43582,31), (57759,39), (7272,6), (55098,247), (60188,15), (58111,95), (60205,267), (7460,264), (7278,270), (52720,329), (7508,330), (52721,320), (55812,307), (21379,304), (60206,369), (7522,370), (7439,374), (454,351), (460,279), (7333,346), (7286,274), (4026,512)] (by decide +kernel)
private theorem r60208 : OptReplay.Span certDb 60208 60209 :=
  OptReplay.advanceRup certDb 60208 [(454,351), (460,279), (42678,512)] (by decide +kernel)
private theorem r60209 : OptReplay.Span certDb 60209 60210 :=
  OptReplay.advanceRup certDb 60209 [(849,209), (844,225), (53199,169), (54547,153), (53912,137), (55904,512)] (by decide +kernel)
private theorem r60210 : OptReplay.Span certDb 60210 60211 :=
  OptReplay.advanceRup certDb 60210 [(56135,181), (53425,141), (56132,237), (7365,148), (52094,253), (7396,172), (52022,157), (7386,228), (51567,133), (56125,255), (60105,214), (49928,175), (50012,151), (40725,207), (1249,78), (51591,191), (1246,62), (51541,87), (51538,127), (58059,22), (53566,30), (24439,512)] (by decide +kernel)
private theorem r60211 : OptReplay.Span certDb 60211 60212 :=
  OptReplay.advanceRup certDb 60211 [(7460,264), (52720,329), (7508,330), (52721,320), (55812,307), (21379,304), (60206,369), (7522,370), (7439,374), (7278,270), (60208,512)] (by decide +kernel)
private theorem r60212 : OptReplay.Span certDb 60212 60213 :=
  OptReplay.advanceRup certDb 60212 [(24540,275), (52733,336), (7286,278), (52734,330), (56429,370), (3594,379), (42251,323), (4011,355), (7345,382), (7319,326), (7336,358), (44349,512)] (by decide +kernel)
private theorem r60213 : OptReplay.Span certDb 60213 60214 :=
  OptReplay.advanceRup certDb 60213 [(7567,482), (40574,411), (1236,26), (1260,106), (18505,99), (56076,19), (1233,402), (57582,82), (22389,507), (52485,67), (60144,257), (60187,176), (66,385), (21378,258), (23415,488), (1650,457), (1653,401), (56638,393), (60,481), (24844,433), (56,497), (62,473), (50358,467), (46595,395), (7541,474), (53457,34), (22407,59), (60204,165), (60203,128), (60207,196), (56135,181), (56132,237), (53425,141), (51567,133), (52094,253), (7396,172), (7365,148), (60210,247), (1264,118), (40770,23), (58059,86), (56059,127), (58058,103), (51573,15), (49642,63), (38393,7), (34619,95), (56577,47), (7271,38), (7309,110), (6539,71), (60212,267), (60211,240), (851,161), (60209,512)] (by decide +kernel)
private theorem r60214 : OptReplay.Span certDb 60214 60215 :=
  OptReplay.advanceRup certDb 60214 [(52049,233), (942,185), (6091,169), (14022,144), (7393,248), (5536,512)] (by decide +kernel)
private theorem r60215 : OptReplay.Span certDb 60215 60216 :=
  OptReplay.advanceRup certDb 60215 [(59690,233), (6202,145), (14022,512)] (by decide +kernel)
private theorem r60216 : OptReplay.Span certDb 60216 60217 :=
  OptReplay.advanceRup certDb 60216 [(60163,189), (45723,451), (46235,469), (55845,441), (352,429), (46217,477), (56070,500), (57205,499), (57227,459), (57226,491), (7567,482), (41723,493), (40574,411), (373,405), (1260,106), (368,413), (1236,26), (56076,19), (1233,402), (59817,425), (60140,464), (60144,257), (23415,488), (1650,457), (1653,401), (56638,393), (60,481), (24844,433), (56,497), (45711,421), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (46595,395), (55859,3), (53454,91), (36387,115), (60176,220), (60179,245), (60187,176), (60213,204), (929,157), (930,141), (928,197), (7408,192), (60215,161), (14039,216), (942,185), (6092,153), (6091,169), (60214,128), (7390,172), (997,145), (979,181), (16682,512)] (by decide +kernel)
private theorem r60217 : OptReplay.Span certDb 60217 60218 :=
  OptReplay.advanceRup certDb 60217 [(926,221), (957,197), (60141,193), (7408,512)] (by decide +kernel)
private theorem r60218 : OptReplay.Span certDb 60218 60219 :=
  OptReplay.advanceRup certDb 60218 [(47012,149), (7369,144), (60217,205), (7408,192), (60141,220), (997,129), (60142,180), (59994,216), (56017,141), (60180,176), (60214,512)] (by decide +kernel)
private theorem r60219 : OptReplay.Span certDb 60219 60220 :=
  OptReplay.advanceRup certDb 60219 [(47012,149), (7369,144), (60217,205), (60218,196), (36811,229), (53711,181), (55017,236), (59812,512)] (by decide +kernel)
private theorem r60220 : OptReplay.Span certDb 60220 60221 :=
  OptReplay.advanceRup certDb 60220 [(60140,464), (24844,433), (56,497), (62,473), (59817,425), (53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (373,405), (41723,493), (368,413), (55845,441), (46235,469), (46217,477), (352,429), (45711,421), (60,481), (56638,393), (23415,488), (1653,401), (1650,457), (60163,189), (60216,212), (47012,149), (7369,144), (60217,205), (60219,244), (832,221), (835,181), (7426,216), (60141,193), (7400,176), (52656,224), (7408,196), (56526,129), (36811,229), (52049,233), (14067,512)] (by decide +kernel)
private theorem r60221 : OptReplay.Span certDb 60221 60222 :=
  OptReplay.advanceRup certDb 60221 [(36811,229), (927,221), (7430,224), (60137,512)] (by decide +kernel)
private theorem r60222 : OptReplay.Span certDb 60222 60223 :=
  OptReplay.advanceRup certDb 60222 [(53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (41723,493), (55845,441), (46235,469), (46217,477), (352,429), (7430,224), (59951,221), (60137,512)] (by decide +kernel)
private theorem r60223 : OptReplay.Span certDb 60223 60224 :=
  OptReplay.advanceRup certDb 60223 [(7426,216), (59934,176), (59895,512)] (by decide +kernel)
private theorem r60224 : OptReplay.Span certDb 60224 60225 :=
  OptReplay.advanceRup certDb 60224 [(53427,437), (46013,460), (56552,453), (38374,485), (52269,509), (46217,477), (56070,500), (48928,444), (41723,493), (368,413), (55845,441), (46235,469), (352,429), (60221,197), (7408,192), (60222,228), (60223,220), (60134,188), (49548,173), (832,245), (933,165), (59979,237), (5960,181), (53756,141), (7353,132), (36263,205), (57946,512)] (by decide +kernel)
private theorem r60225 : OptReplay.Span certDb 60225 60226 :=
  OptReplay.advanceRup certDb 60225 [(5967,181), (934,157), (7400,176), (7396,172), (7376,152), (873,237), (6092,217), (6201,161), (7434,232), (35210,512)] (by decide +kernel)
private theorem r60226 : OptReplay.Span certDb 60226 60227 :=
  OptReplay.advanceRup certDb 60226 [(7434,232), (59690,161), (5918,169), (14039,216), (14054,248), (5496,512)] (by decide +kernel)
private theorem r60227 : OptReplay.Span certDb 60227 60228 :=
  OptReplay.advanceRup certDb 60227 [(7400,176), (51567,133), (7354,148), (60226,236), (52968,141), (49343,157), (60215,161), (7376,152), (14039,216), (6092,512)] (by decide +kernel)
private theorem r60228 : OptReplay.Span certDb 60228 60229 :=
  OptReplay.advanceRup certDb 60228 [(52973,253), (56017,141), (7408,192), (56055,149), (59681,173), (59885,209), (7390,168), (54893,161), (14039,216), (942,185), (59610,233), (806,249), (16712,512)] (by decide +kernel)
private theorem r60229 : OptReplay.Span certDb 60229 60230 :=
  OptReplay.advanceRup certDb 60229 [(36263,205), (7408,192), (60225,189), (60227,180), (57478,157), (7376,152), (60228,237), (7434,232), (59926,209), (59610,217), (56616,161), (14039,512)] (by decide +kernel)
private theorem r60230 : OptReplay.Span certDb 60230 60231 :=
  OptReplay.advanceRup certDb 60230 [(36263,205), (45711,421), (7408,192), (60225,189), (60229,244), (33109,148), (56871,157), (830,181), (827,237), (7376,152), (53767,512)] (by decide +kernel)
private theorem r60231 : OptReplay.Span certDb 60231 60232 :=
  OptReplay.advanceRup certDb 60231 [(7546,400), (60230,196), (931,189), (56135,181), (56132,237), (5966,157), (7400,176), (7434,232), (7376,152), (45609,137), (53793,192), (53553,249), (5918,169), (14054,512)] (by decide +kernel)
private theorem r60232 : OptReplay.Span certDb 60232 60233 :=
  OptReplay.advanceRup certDb 60232 [(5918,169), (5496,249), (14054,512)] (by decide +kernel)
private theorem r60233 : OptReplay.Span certDb 60233 60234 :=
  OptReplay.advanceRup certDb 60233 [(1252,214), (57869,191), (7330,94), (1246,62), (50119,512)] (by decide +kernel)
private theorem r60234 : OptReplay.Span certDb 60234 60235 :=
  OptReplay.advanceRup certDb 60234 [(475,355), (3977,323), (7336,358), (7319,326), (547,512)] (by decide +kernel)
private theorem r60235 : OptReplay.Span certDb 60235 60236 :=
  OptReplay.advanceRup certDb 60235 [(7460,264), (7278,270), (52720,329), (7416,334), (665,303), (7391,296), (545,361), (7520,362), (60234,371), (7522,368), (7342,374), (502,273), (460,279), (7370,512)] (by decide +kernel)
private theorem r60236 : OptReplay.Span certDb 60236 60237 :=
  OptReplay.advanceRup certDb 60236 [(44233,355), (4411,323), (7336,358), (7319,326), (547,512)] (by decide +kernel)
private theorem r60237 : OptReplay.Span certDb 60237 60238 :=
  OptReplay.advanceRup certDb 60237 [(7520,360), (17704,347), (429,377), (14127,336), (59824,512)] (by decide +kernel)
private theorem r60238 : OptReplay.Span certDb 60238 60239 :=
  OptReplay.advanceRup certDb 60238 [(52911,306), (4411,323), (60236,335), (40519,376), (7502,320), (7416,328), (3716,512)] (by decide +kernel)
private theorem r60239 : OptReplay.Span certDb 60239 60240 :=
  OptReplay.advanceRup certDb 60239 [(66,385), (21378,258), (24844,433), (56,497), (62,473), (46560,15), (41374,103), (60235,266), (751,283), (7476,280), (60238,363), (7520,360), (42765,377), (60023,371), (7522,368), (60237,512)] (by decide +kernel)
private theorem r60240 : OptReplay.Span certDb 60240 60241 :=
  OptReplay.advanceRup certDb 60240 [(56798,111), (43566,149), (1234,22), (49928,175), (24844,433), (56,497), (62,473), (66,385), (21378,258), (60239,95), (37191,191), (38815,62), (56723,166), (48886,103), (48162,15), (60235,266), (751,283), (7476,280), (60238,363), (7520,360), (42765,377), (60023,371), (7522,368), (60237,512)] (by decide +kernel)
private theorem r60241 : OptReplay.Span certDb 60241 60242 :=
  OptReplay.advanceRup certDb 60241 [(24844,433), (7546,400), (1653,489), (59545,393), (56,497), (46595,395), (7520,360), (38966,265), (44873,321), (7460,266), (7502,322), (17704,347), (42251,371), (53323,337), (47456,512)] (by decide +kernel)
private theorem r60242 : OptReplay.Span certDb 60242 60243 :=
  OptReplay.advanceRup certDb 60242 [(62,473), (7551,416), (24844,433), (7546,400), (2648,481), (59545,393), (46595,395), (36389,377), (60241,362), (60000,265), (7460,266), (751,283), (477,371), (44233,355), (4411,323), (7342,374), (50619,273), (7502,320), (7319,326), (7370,278), (29419,329), (37465,335), (7416,512)] (by decide +kernel)
private theorem r60243 : OptReplay.Span certDb 60243 60244 :=
  OptReplay.advanceRup certDb 60243 [(60000,265), (55639,377), (7460,266), (477,371), (56101,299), (23039,347), (7522,368), (52573,328), (14127,336), (58197,305), (29419,321), (21379,306), (7502,322), (25619,378), (47723,512)] (by decide +kernel)
private theorem r60244 : OptReplay.Span certDb 60244 60245 :=
  OptReplay.advanceRup certDb 60244 [(24844,433), (7546,400), (1653,489), (5668,189), (60232,193), (52049,128), (50371,161), (62,473), (7551,416), (2648,481), (59545,393), (56,497), (66,385), (46595,395), (53372,137), (14054,248), (797,241), (799,225), (48348,145), (46813,201), (60240,256), (60242,259), (7267,262), (60243,363), (7520,360), (38966,265), (44873,321), (7409,326), (24431,359), (682,279), (7370,272), (490,369), (4450,353), (7439,374), (7431,230), (40476,271), (34884,143), (7360,512)] (by decide +kernel)
private theorem r60245 : OptReplay.Span certDb 60245 60246 :=
  OptReplay.advanceRup certDb 60245 [(49275,255), (24844,433), (7546,400), (1653,489), (59545,393), (56,497), (62,473), (66,385), (46595,395), (60242,259), (7267,262), (60243,363), (7520,360), (44873,321), (49485,377), (7409,326), (7443,382), (682,279), (40423,375), (7370,272), (7439,368), (490,512)] (by decide +kernel)
private theorem r60246 : OptReplay.Span certDb 60246 60247 :=
  OptReplay.advanceRup certDb 60246 [(569,355), (690,275), (29148,267), (21388,282), (7460,264), (7463,370), (56462,307), (56074,305), (21379,512)] (by decide +kernel)
private theorem r60247 : OptReplay.Span certDb 60247 60248 :=
  OptReplay.advanceRup certDb 60247 [(66,385), (21378,258), (24844,433), (7520,360), (42765,377), (21421,379), (60246,323), (7502,320), (36684,265), (52909,305), (7460,266), (21379,306), (40519,512)] (by decide +kernel)
private theorem r60248 : OptReplay.Span certDb 60248 60249 :=
  OptReplay.advanceRup certDb 60248 [(66,385), (21378,258), (24844,433), (53268,306), (42765,377), (36684,265), (40519,267), (7460,512)] (by decide +kernel)
private theorem r60249 : OptReplay.Span certDb 60249 60250 :=
  OptReplay.advanceRup certDb 60249 [(52911,306), (40519,512)] (by decide +kernel)
private theorem r60250 : OptReplay.Span certDb 60250 60251 :=
  OptReplay.advanceRup certDb 60250 [(811,249), (7443,382), (880,201), (36025,327), (56072,359), (40455,287), (44963,512)] (by decide +kernel)
private theorem r60251 : OptReplay.Span certDb 60251 60252 :=
  OptReplay.advanceRup certDb 60251 [(880,201), (49275,255), (60249,267), (7460,264), (52720,329), (7416,334), (60250,375), (7342,370), (475,355), (56854,283), (21388,512)] (by decide +kernel)
private theorem r60252 : OptReplay.Span certDb 60252 60253 :=
  OptReplay.advanceRup certDb 60252 [(477,267), (3977,323), (56854,283), (7460,264), (7319,326), (7476,280), (52720,329), (28549,304), (7416,334), (726,273), (3629,369), (7370,278), (7439,374), (37465,512)] (by decide +kernel)
private theorem r60253 : OptReplay.Span certDb 60253 60254 :=
  OptReplay.advanceRup certDb 60253 [(46595,395), (44596,306), (4411,267), (39033,280), (7460,264), (3629,305), (28549,512)] (by decide +kernel)
private theorem r60254 : OptReplay.Span certDb 60254 60255 :=
  OptReplay.advanceRup certDb 60254 [(52720,329), (502,273), (7416,334), (7370,278), (37465,512)] (by decide +kernel)
private theorem r60255 : OptReplay.Span certDb 60255 60256 :=
  OptReplay.advanceRup certDb 60255 [(66,385), (21378,258), (62,473), (7551,416), (24844,433), (7546,400), (2648,481), (59545,393), (56,497), (46595,395), (60252,371), (7522,368), (7342,374), (45761,313), (430,353), (60253,323), (7319,326), (60254,265), (7460,266), (31114,305), (42759,442), (25125,291), (44233,355), (34686,280), (234,419), (3726,289), (21409,512)] (by decide +kernel)
private theorem r60256 : OptReplay.Span certDb 60256 60257 :=
  OptReplay.advanceRup certDb 60256 [(33008,237), (62,473), (7551,416), (24844,433), (7546,400), (2648,481), (1653,489), (59545,393), (56,497), (66,385), (46595,395), (900,165), (54922,253), (50663,172), (7424,244), (53551,141), (5668,189), (43566,149), (830,181), (52660,207), (7366,156), (7400,176), (1249,78), (52019,87), (59941,209), (52049,128), (1252,214), (56880,151), (1234,22), (36356,238), (55535,158), (59943,119), (49401,7), (56100,71), (49217,199), (50028,247), (60232,193), (60233,126), (24109,38), (60244,168), (39028,241), (56523,145), (811,249), (5893,225), (880,201), (60245,257), (21378,258), (60247,362), (60251,376), (60255,321), (7502,322), (7409,326), (4411,267), (3977,371), (7460,264), (7522,368), (7342,374), (60254,512)] (by decide +kernel)
private theorem r60257 : OptReplay.Span certDb 60257 60258 :=
  OptReplay.advanceRup certDb 60257 [(24844,433), (7546,400), (1653,489), (59545,393), (56,497), (62,473), (45711,421), (56070,500), (48928,444), (49053,123), (45723,451), (1260,106), (1236,26), (56076,19), (1233,402), (57582,82), (40493,75), (52485,67), (55859,3), (50358,467), (18505,99), (36387,115), (36263,205), (60231,221), (7426,216), (33008,237), (7434,232), (60256,197), (7408,192), (57374,253), (59610,153), (7424,244), (7376,156), (32948,149), (905,133), (7354,512)] (by decide +kernel)
private theorem r60258 : OptReplay.Span certDb 60258 60259 :=
  OptReplay.advanceRup certDb 60258 [(60254,327), (7319,322), (569,355), (52934,283), (7476,280), (21388,376), (3629,305), (31115,512)] (by decide +kernel)
private theorem r60259 : OptReplay.Span certDb 60259 60260 :=
  OptReplay.advanceRup certDb 60259 [(7342,374), (56,497), (7522,368), (66,385), (21378,258), (1249,78), (53551,141), (7366,156), (877,201), (799,249), (841,241), (62,473), (7551,416), (24844,433), (7546,400), (2648,481), (1653,489), (59545,393), (46595,395), (53354,181), (14054,188), (7400,176), (990,165), (52049,128), (52019,87), (56526,145), (1252,214), (56880,151), (1234,22), (36356,238), (36936,63), (60258,265), (7460,266), (53673,345), (52911,306), (4411,323), (5271,315), (60249,376), (7502,320), (7319,326), (7315,318), (60255,246), (430,353), (588,351), (34968,271), (36310,359), (45019,512)] (by decide +kernel)
private theorem r60260 : OptReplay.Span certDb 60260 60261 :=
  OptReplay.advanceRup certDb 60260 [(66,385), (21378,258), (1249,78), (49275,255), (50663,172), (53551,141), (7366,156), (799,249), (878,193), (24844,433), (7546,400), (59545,393), (56,497), (7522,368), (7342,374), (60259,168), (5888,209), (56725,161), (5893,177), (884,185), (7400,180), (53535,129), (1006,189), (837,165), (57715,63), (41299,262), (55122,22), (52002,238), (52019,87), (1246,190), (59944,214), (49401,7), (52015,151), (57649,247), (49217,199), (55135,15), (37191,94), (55138,223), (55518,383), (8904,126), (7443,376), (24109,38), (45761,313), (41374,103), (52670,320), (60253,323), (7319,326), (24431,359), (40476,271), (7336,354), (7278,266), (44233,512)] (by decide +kernel)
private theorem r60261 : OptReplay.Span certDb 60261 60262 :=
  OptReplay.advanceRup certDb 60261 [(505,367), (46590,343), (52049,177), (41299,262), (7400,180), (682,279), (681,295), (1006,189), (837,165), (53354,168), (34753,374), (52004,214), (56725,161), (886,137), (59973,271), (49928,175), (41297,512)] (by decide +kernel)
private theorem r60262 : OptReplay.Span certDb 60262 60263 :=
  OptReplay.advanceRup certDb 60262 [(1249,78), (7366,156), (877,201), (799,249), (477,267), (43511,379), (475,355), (3977,323), (56854,283), (7460,264), (7502,320), (7319,326), (7476,280), (21388,376), (52720,329), (28549,304), (52805,337), (7416,334), (3732,297), (726,273), (60234,102), (46590,343), (1106,111), (1261,238), (60261,128), (35992,209), (56767,161), (23763,137), (56525,145), (41534,185), (7420,214), (7371,176), (49928,175), (56880,151), (5893,169), (7370,278), (47824,512)] (by decide +kernel)
private theorem r60263 : OptReplay.Span certDb 60263 60264 :=
  OptReplay.advanceRup certDb 60263 [(40102,23), (37002,87), (1234,150), (1252,214), (56880,512)] (by decide +kernel)
private theorem r60264 : OptReplay.Span certDb 60264 60265 :=
  OptReplay.advanceRup certDb 60264 [(66,385), (21378,258), (1249,78), (60263,119), (53551,141), (62,473), (7551,416), (24844,433), (7546,400), (2648,481), (1653,489), (59545,393), (56,497), (46595,395), (60262,371), (60260,512)] (by decide +kernel)
private theorem r60265 : OptReplay.Span certDb 60265 60266 :=
  OptReplay.advanceRup certDb 60265 [(56100,23), (1167,87), (1234,150), (1252,214), (56880,512)] (by decide +kernel)
private theorem r60266 : OptReplay.Span certDb 60266 60267 :=
  OptReplay.advanceRup certDb 60266 [(1249,78), (60265,71), (62,473), (7551,416), (24844,433), (7546,400), (2648,481), (1653,489), (59545,393), (46595,395), (60247,362), (60264,512)] (by decide +kernel)
private theorem r60267 : OptReplay.Span certDb 60267 60268 :=
  OptReplay.advanceRup certDb 60267 [(49275,255), (60000,265), (55639,377), (60243,258), (7460,266), (7443,382), (477,371), (4411,323), (7342,374), (7502,320), (7319,326), (36025,335), (29419,329), (7416,512)] (by decide +kernel)
private theorem r60268 : OptReplay.Span certDb 60268 60269 :=
  OptReplay.advanceRup certDb 60268 [(49485,377), (38966,265), (7522,368), (4091,297), (4092,289), (22555,337), (14127,346), (606,339), (23566,378), (55992,283), (58755,315), (57775,299), (58794,418), (7476,280), (58386,305), (56501,329), (7489,512)] (by decide +kernel)
private theorem r60269 : OptReplay.Span certDb 60269 60270 :=
  OptReplay.advanceRup certDb 60269 [(36025,375), (38692,351), (547,359), (37256,303), (7333,94), (7336,102), (46560,15), (1145,87), (50119,63), (56039,7), (41374,39), (53965,262), (7315,318), (42112,512)] (by decide +kernel)
private theorem r60270 : OptReplay.Span certDb 60270 60271 :=
  OptReplay.advanceRup certDb 60270 [(1249,78), (49021,215), (1252,86), (52019,164), (990,189), (837,181), (52475,512)] (by decide +kernel)
private theorem r60271 : OptReplay.Span certDb 60271 60272 :=
  OptReplay.advanceRup certDb 60271 [(23618,339), (42645,347), (44873,321), (38966,265), (1249,78), (60263,119), (21379,306), (44062,345), (31147,378), (7462,280), (57976,442), (21890,297), (57567,43), (7489,336), (23662,369), (60269,327), (7409,198), (60270,247), (7439,374), (377,351), (56072,359), (7333,94), (7336,102), (1145,87), (50119,63), (52759,278), (7315,318), (3223,512)] (by decide +kernel)
private theorem r60272 : OptReplay.Span certDb 60272 60273 :=
  OptReplay.advanceRup certDb 60272 [(377,351), (56072,359), (7333,94), (7336,102), (1145,87), (50119,63), (52759,278), (7315,318), (3223,512)] (by decide +kernel)
private theorem r60273 : OptReplay.Span certDb 60273 60274 :=
  OptReplay.advanceRup certDb 60273 [(56133,191), (56880,151), (58072,512)] (by decide +kernel)
private theorem r60274 : OptReplay.Span certDb 60274 60275 :=
  OptReplay.advanceRup certDb 60274 [(23618,339), (42645,347), (1249,78), (60263,119), (7366,156), (7409,198), (60270,247), (60272,375), (7439,368), (50174,313), (4167,281), (7500,442), (7476,282), (57567,43), (56141,307), (25707,379), (58606,311), (60032,15), (60273,215), (1252,86), (56884,159), (1145,95), (8882,512)] (by decide +kernel)
private theorem r60275 : OptReplay.Span certDb 60275 60276 :=
  OptReplay.advanceRup certDb 60275 [(23618,339), (42645,347), (44873,321), (1249,78), (60263,119), (7366,156), (7416,334), (60271,304), (60274,326), (38692,351), (547,359), (7333,94), (7336,102), (1145,87), (50119,63), (56039,7), (7315,318), (7267,262), (42112,512)] (by decide +kernel)
private theorem r60276 : OptReplay.Span certDb 60276 60277 :=
  OptReplay.advanceRup certDb 60276 [(50663,172), (53551,141), (877,201), (799,249), (841,241), (878,193), (62,473), (24844,433), (7546,400), (59545,393), (7539,456), (7551,416), (2648,481), (1653,489), (56,497), (66,385), (57582,82), (55859,3), (46595,395), (7541,474), (50358,467), (22389,507), (49275,255), (1249,78), (60263,119), (60265,71), (60266,256), (60267,363), (7520,360), (38966,265), (44873,321), (49485,377), (7460,266), (7502,322), (7443,382), (60241,259), (21675,275), (60268,370), (4052,315), (52952,355), (60275,328), (56471,289), (56501,281), (7476,282), (56141,307), (21379,304), (34693,344), (4118,369), (49295,442), (14107,418), (234,512)] (by decide +kernel)
private theorem r60277 : OptReplay.Span certDb 60277 60278 :=
  OptReplay.advanceRup certDb 60277 [(888,231), (857,239), (1258,102), (1261,110), (1106,512)] (by decide +kernel)
private theorem r60278 : OptReplay.Span certDb 60278 60279 :=
  OptReplay.advanceRup certDb 60278 [(1145,87), (1148,31), (43689,126), (54462,231), (32527,38), (1258,102), (41374,512)] (by decide +kernel)
private theorem r60279 : OptReplay.Span certDb 60279 60280 :=
  OptReplay.advanceRup certDb 60279 [(60263,119), (60277,199), (60278,95), (1255,222), (915,215), (42061,239), (49854,167), (56004,247), (56002,191), (1252,86), (41285,150), (39760,63), (42835,512)] (by decide +kernel)
private theorem r60280 : OptReplay.Span certDb 60280 60281 :=
  OptReplay.advanceRup certDb 60280 [(799,249), (1255,222), (915,215), (42061,239), (49854,167), (56004,247), (1252,86), (1261,110), (55789,23), (51964,189), (14054,168), (55122,164), (5893,177), (837,181), (7400,512)] (by decide +kernel)
private theorem r60281 : OptReplay.Span certDb 60281 60282 :=
  OptReplay.advanceRup certDb 60281 [(42061,239), (49854,167), (56004,247), (51964,111), (1261,512)] (by decide +kernel)
private theorem r60282 : OptReplay.Span certDb 60282 60283 :=
  OptReplay.advanceRup certDb 60282 [(46560,15), (35467,23), (6711,47), (48310,103), (57673,39), (7271,512)] (by decide +kernel)
private theorem r60283 : OptReplay.Span certDb 60283 60284 :=
  OptReplay.advanceRup certDb 60283 [(48823,143), (53705,191), (1246,188), (33813,151), (57217,158), (58901,512)] (by decide +kernel)
private theorem r60284 : OptReplay.Span certDb 60284 60285 :=
  OptReplay.advanceRup certDb 60284 [(24844,433), (7546,400), (1653,489), (59545,393), (46595,395), (7520,360), (60241,259), (38966,265), (7267,262), (7460,266), (7360,270), (32220,335), (674,331), (7324,512)] (by decide +kernel)
private theorem r60285 : OptReplay.Span certDb 60285 60286 :=
  OptReplay.advanceRup certDb 60285 [(45001,255), (7443,382), (7502,322), (24844,433), (7546,400), (1653,489), (59545,393), (56,497), (62,473), (66,385), (46595,395), (54947,281), (7476,282), (60284,362), (60243,258), (52934,512)] (by decide +kernel)
private theorem r60286 : OptReplay.Span certDb 60286 60287 :=
  OptReplay.advanceRup certDb 60286 [(7502,322), (62,473), (7551,416), (24844,433), (7546,400), (2648,481), (1653,489), (59545,393), (66,385), (46595,395), (60285,257), (21378,258), (60247,362), (569,355), (52934,283), (21388,512)] (by decide +kernel)
private theorem r60287 : OptReplay.Span certDb 60287 60288 :=
  OptReplay.advanceRup certDb 60287 [(7502,322), (46560,15), (53551,141), (7366,156), (799,249), (878,193), (24844,433), (7546,400), (1653,489), (66,385), (56059,127), (34619,119), (37117,63), (58821,7), (60282,111), (46591,31), (57252,102), (1261,238), (33442,39), (33941,55), (56781,247), (857,199), (60283,214), (51367,191), (57676,165), (859,143), (47711,188), (7409,326), (56880,151), (56775,181), (7400,176), (52049,128), (5893,169), (36391,137), (56526,145), (60286,376), (42765,361), (7520,362), (55639,257), (527,331), (24206,315), (21378,258), (7324,334), (7315,318), (4411,267), (5074,271), (7278,512)] (by decide +kernel)
private theorem r60288 : OptReplay.Span certDb 60288 60289 :=
  OptReplay.advanceRup certDb 60288 [(46560,15), (60279,79), (799,249), (878,193), (24844,433), (7546,400), (1653,489), (66,385), (7502,322), (60287,87), (1252,214), (43689,126), (56880,151), (948,199), (50372,7), (56798,111), (46259,39), (35024,63), (7409,326), (1261,238), (51367,191), (859,143), (1246,188), (56775,181), (7400,176), (52049,128), (5893,169), (36391,137), (56526,145), (60286,376), (42765,361), (7520,362), (55639,257), (527,331), (24206,315), (21378,258), (7324,334), (7315,318), (4411,267), (5074,271), (7278,512)] (by decide +kernel)
private theorem r60289 : OptReplay.Span certDb 60289 60290 :=
  OptReplay.advanceRup certDb 60289 [(527,331), (4411,267), (52605,270), (3977,371), (7324,334), (7460,264), (665,303), (7522,368), (3633,297), (7391,512)] (by decide +kernel)
private theorem r60290 : OptReplay.Span certDb 60290 60291 :=
  OptReplay.advanceRup certDb 60290 [(665,303), (5085,279), (5074,319), (19516,375), (7391,296), (7439,368), (4164,512)] (by decide +kernel)
private theorem r60291 : OptReplay.Span certDb 60291 60292 :=
  OptReplay.advanceRup certDb 60291 [(27489,257), (7460,264), (7278,270), (28549,304), (60290,335), (7324,330), (47063,280), (3629,369), (726,273), (21893,297), (7370,278), (47824,512)] (by decide +kernel)
private theorem r60292 : OptReplay.Span certDb 60292 60293 :=
  OptReplay.advanceRup certDb 60292 [(56,497), (66,385), (42765,361), (35062,345), (27489,257), (7520,362), (21378,258), (60289,323), (7319,326), (60291,266), (751,283), (477,371), (7476,280), (7522,368), (7342,374), (56429,331), (3716,329), (56427,273), (7324,334), (7370,278), (37465,512)] (by decide +kernel)
private theorem r60293 : OptReplay.Span certDb 60293 60294 :=
  OptReplay.advanceRup certDb 60293 [(7324,334), (36025,375), (7342,370), (7439,368), (488,275), (60023,256), (41928,259), (60026,339), (7451,512)] (by decide +kernel)
private theorem r60294 : OptReplay.Span certDb 60294 60295 :=
  OptReplay.advanceRup certDb 60294 [(62,473), (24844,433), (7546,400), (59545,393), (7539,456), (7551,416), (2648,481), (1653,489), (66,385), (46595,395), (60293,330), (22751,307), (56594,363), (58767,258), (60247,256), (60241,512)] (by decide +kernel)
private theorem r60295 : OptReplay.Span certDb 60295 60296 :=
  OptReplay.advanceRup certDb 60295 [(24844,433), (7546,400), (59545,393), (46595,395), (7319,326), (60294,267), (7460,264), (28492,257), (44112,273), (7370,278), (47824,296), (56019,319), (34474,313), (7405,512)] (by decide +kernel)
private theorem r60296 : OptReplay.Span certDb 60296 60297 :=
  OptReplay.advanceRup certDb 60296 [(66,385), (21378,258), (60247,362), (569,355), (52934,283), (21388,512)] (by decide +kernel)
private theorem r60297 : OptReplay.Span certDb 60297 60298 :=
  OptReplay.advanceRup certDb 60297 [(46560,15), (877,201), (799,249), (841,241), (62,473), (7551,416), (24844,433), (7546,400), (2648,481), (1653,489), (59545,393), (46595,395), (1252,214), (43689,126), (45001,255), (49928,175), (56880,151), (40725,247), (915,223), (56798,111), (46259,39), (1047,119), (35024,63), (1261,238), (51367,191), (859,143), (1246,188), (56775,181), (7400,176), (52049,128), (6000,185), (911,161), (5893,169), (36391,137), (56526,145), (60292,377), (7443,382), (60295,322), (60296,256), (28492,265), (28468,345), (34562,313), (7360,270), (7405,318), (43823,512)] (by decide +kernel)
private theorem r60298 : OptReplay.Span certDb 60298 60299 :=
  OptReplay.advanceRup certDb 60298 [(46560,15), (60279,79), (877,201), (799,249), (841,241), (62,473), (7551,416), (24844,433), (7546,400), (2648,481), (1653,489), (59545,393), (46595,395), (60288,320), (60297,86), (56059,127), (34619,119), (37117,63), (58821,7), (60282,111), (46591,31), (57252,102), (1261,238), (33941,55), (56781,247), (858,175), (56018,191), (859,143), (42061,223), (52657,188), (60283,214), (56775,181), (33813,151), (45001,255), (7400,176), (52049,128), (6000,185), (911,161), (5893,169), (36391,137), (56526,145), (60292,377), (7443,382), (60295,322), (60296,256), (28492,265), (28468,345), (34562,313), (7360,270), (7405,318), (43823,512)] (by decide +kernel)
private theorem r60299 : OptReplay.Span certDb 60299 60300 :=
  OptReplay.advanceRup certDb 60299 [(60298,70), (42663,127), (24611,87), (43689,512)] (by decide +kernel)
private theorem r60300 : OptReplay.Span certDb 60300 60301 :=
  OptReplay.advanceRup certDb 60300 [(50663,172), (53551,141), (7366,156), (24844,433), (7546,400), (1653,489), (57582,82), (55859,3), (46595,395), (7541,474), (50358,467), (22389,507), (60276,206), (60280,94), (60299,512)] (by decide +kernel)
private theorem r60301 : OptReplay.Span certDb 60301 60302 :=
  OptReplay.advanceRup certDb 60301 [(5996,209), (56616,161), (56493,512)] (by decide +kernel)
private theorem r60302 : OptReplay.Span certDb 60302 60303 :=
  OptReplay.advanceRup certDb 60302 [(56087,141), (60301,153), (799,249), (24844,433), (7546,400), (1653,489), (60300,252), (50031,181), (792,189), (7400,176), (14054,168), (5893,512)] (by decide +kernel)
private theorem r60303 : OptReplay.Span certDb 60303 60304 :=
  OptReplay.advanceRup certDb 60303 [(7443,382), (24844,433), (56,497), (60296,256), (37133,353), (59798,264), (56279,328), (36390,512)] (by decide +kernel)
private theorem r60304 : OptReplay.Span certDb 60304 60305 :=
  OptReplay.advanceRup certDb 60304 [(36684,361), (52805,337), (59797,369), (34256,512)] (by decide +kernel)
private theorem r60305 : OptReplay.Span certDb 60305 60306 :=
  OptReplay.advanceRup certDb 60305 [(62,473), (7551,416), (24844,433), (7546,400), (2648,481), (1653,489), (59545,393), (56,497), (66,385), (46595,395), (7443,382), (60303,323), (7502,320), (7319,326), (60294,267), (7460,264), (28492,257), (21378,258), (60247,362), (60304,281), (7476,282), (40801,369), (56854,371), (7522,512)] (by decide +kernel)
private theorem r60306 : OptReplay.Span certDb 60306 60307 :=
  OptReplay.advanceRup certDb 60306 [(7522,370), (7439,374), (43511,379), (476,275), (475,355), (7345,382), (7286,278), (50053,512)] (by decide +kernel)
private theorem r60307 : OptReplay.Span certDb 60307 60308 :=
  OptReplay.advanceRup certDb 60307 [(7522,370), (60306,266), (477,512)] (by decide +kernel)
private theorem r60308 : OptReplay.Span certDb 60308 60309 :=
  OptReplay.advanceRup certDb 60308 [(31122,337), (45761,313), (7420,342), (7405,318), (53538,512)] (by decide +kernel)
private theorem r60309 : OptReplay.Span certDb 60309 60310 :=
  OptReplay.advanceRup certDb 60309 [(49853,255), (24844,433), (7546,400), (1653,489), (56,497), (66,385), (49854,167), (56002,191), (54460,79), (60305,376), (42765,361), (7520,362), (55639,257), (21378,258), (60308,369), (7522,370), (60307,322), (3977,512)] (by decide +kernel)
private theorem r60310 : OptReplay.Span certDb 60310 60311 :=
  OptReplay.advanceRup certDb 60310 [(60267,257), (3977,259), (21378,512)] (by decide +kernel)
private theorem r60311 : OptReplay.Span certDb 60311 60312 :=
  OptReplay.advanceRup certDb 60311 [(56,497), (7520,360), (60247,256), (38966,265), (49485,377), (59798,383), (7443,512)] (by decide +kernel)
private theorem r60312 : OptReplay.Span certDb 60312 60313 :=
  OptReplay.advanceRup certDb 60312 [(66,385), (62,473), (56,497), (24844,433), (60267,257), (60310,371), (60296,376), (7522,368), (42765,361), (60308,512)] (by decide +kernel)
private theorem r60313 : OptReplay.Span certDb 60313 60314 :=
  OptReplay.advanceRup certDb 60313 [(62,473), (7551,416), (24844,433), (7546,400), (2648,481), (7430,224), (878,193), (7408,196), (56087,141), (7426,216), (60301,153), (877,201), (799,249), (841,241), (1653,489), (59545,393), (56,497), (66,385), (46595,395), (7541,474), (50358,467), (22389,507), (60302,236), (871,189), (56645,181), (35952,172), (59981,128), (55199,145), (7400,176), (5877,165), (57760,111), (35992,209), (56767,161), (23763,137), (6000,185), (5893,169), (45680,222), (57378,7), (49853,255), (53407,86), (57383,23), (57312,95), (1234,150), (49959,143), (56880,215), (50376,239), (56938,230), (52299,174), (59683,119), (54458,247), (57766,159), (53412,199), (7281,14), (38791,71), (56396,102), (46591,31), (58959,127), (60309,207), (1249,78), (36841,191), (60311,362), (60267,257), (21378,258), (60312,323), (7502,320), (60307,368), (60248,361), (60308,377), (60249,267), (40801,280), (7460,264), (26785,313), (52805,337), (7405,318), (7420,342), (53538,512)] (by decide +kernel)
private theorem r60314 : OptReplay.Span certDb 60314 60315 :=
  OptReplay.advanceRup certDb 60314 [(55850,172), (55573,165), (57408,512)] (by decide +kernel)
private theorem r60315 : OptReplay.Span certDb 60315 60316 :=
  OptReplay.advanceRup certDb 60315 [(799,249), (980,181), (6165,189), (868,237), (7400,176), (14054,168), (5893,512)] (by decide +kernel)
private theorem r60316 : OptReplay.Span certDb 60316 60317 :=
  OptReplay.advanceRup certDb 60316 [(24844,433), (7546,400), (1653,489), (62,473), (7551,416), (2648,481), (7430,224), (878,193), (7408,196), (7426,216), (60301,153), (7376,156), (60315,205), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (18505,99), (60314,149), (60313,512)] (by decide +kernel)
private theorem r60317 : OptReplay.Span certDb 60317 60318 :=
  OptReplay.advanceRup certDb 60317 [(62,473), (7551,416), (24844,433), (7546,400), (2648,481), (7430,224), (7426,216), (60301,153), (7376,156), (60316,245), (7424,252), (49344,237), (50134,512)] (by decide +kernel)
private theorem r60318 : OptReplay.Span certDb 60318 60319 :=
  OptReplay.advanceRup certDb 60318 [(62,473), (7551,416), (24844,433), (7546,400), (2648,481), (7430,224), (1653,489), (878,193), (799,249), (7408,196), (60317,220), (931,189), (56135,181), (56132,237), (14054,168), (7400,176), (5893,512)] (by decide +kernel)
private theorem r60319 : OptReplay.Span certDb 60319 60320 :=
  OptReplay.advanceRup certDb 60319 [(7434,236), (36449,253), (40625,177), (7400,180), (57478,157), (53354,168), (40610,173), (7376,152), (6021,145), (14022,244), (58763,185), (5638,189), (16712,512)] (by decide +kernel)
private theorem r60320 : OptReplay.Span certDb 60320 60321 :=
  OptReplay.advanceRup certDb 60320 [(7434,236), (56132,197), (7408,192), (60319,248), (5522,169), (7390,172), (59681,148), (56907,512)] (by decide +kernel)
private theorem r60321 : OptReplay.Span certDb 60321 60322 :=
  OptReplay.advanceRup certDb 60321 [(7408,192), (57151,157), (5727,241), (7376,152), (58060,144), (6021,512)] (by decide +kernel)
private theorem r60322 : OptReplay.Span certDb 60322 60323 :=
  OptReplay.advanceRup certDb 60322 [(41299,262), (53410,264), (631,343), (4136,337), (7420,512)] (by decide +kernel)
private theorem r60323 : OptReplay.Span certDb 60323 60324 :=
  OptReplay.advanceRup certDb 60323 [(7502,320), (7319,326), (60307,368), (60322,256), (55639,377), (28492,265), (7443,382), (59798,512)] (by decide +kernel)
private theorem r60324 : OptReplay.Span certDb 60324 60325 :=
  OptReplay.advanceRup certDb 60324 [(49853,255), (60311,362), (24844,433), (56,497), (62,473), (66,385), (60267,206), (55639,377), (49854,167), (60303,512)] (by decide +kernel)
private theorem r60325 : OptReplay.Span certDb 60325 60326 :=
  OptReplay.advanceRup certDb 60325 [(59817,425), (368,413), (352,429), (46217,477), (56070,500), (57227,459), (45723,451), (57226,491), (7567,482), (41723,493), (40574,411), (1236,26), (373,405), (1260,106), (56076,19), (1233,402), (50358,467), (46235,469), (53427,437), (45711,421), (46013,460), (46595,395), (7541,474), (53457,34), (22407,59), (56552,453), (38374,485), (52269,509), (48928,444), (49053,123), (57582,82), (22389,507), (40493,75), (52485,67), (18505,99), (52457,11), (55859,3), (53454,91), (36387,115), (57205,499), (55845,441), (60140,464), (66,385), (62,473), (56,497), (24844,433), (7551,416), (60220,409), (7546,400), (59545,393), (1653,489), (2648,481), (60224,213), (60257,229), (7430,224), (60318,233), (7434,236), (52968,141), (60320,221), (7426,216), (60321,196), (871,189), (868,205), (872,149), (56645,181), (43682,253), (43666,156), (7400,176), (7396,172), (7424,244), (907,201), (844,241), (911,161), (912,153), (42507,137), (47642,209), (52967,129), (59904,249), (5877,165), (57760,111), (59680,193), (45680,222), (57378,7), (49853,255), (53407,86), (57383,23), (57312,95), (1234,150), (49959,143), (56880,215), (50376,239), (56938,230), (52299,174), (59683,119), (54458,247), (57766,159), (53412,199), (7281,14), (60311,362), (38791,71), (56396,102), (58959,127), (60323,322), (60324,257), (21378,258), (41299,262), (53410,264), (3521,379), (53411,383), (7345,512)] (by decide +kernel)
private theorem r60326 : OptReplay.Span certDb 60326 60327 :=
  OptReplay.advanceRup certDb 60326 [(60001,177), (7400,180), (48893,197), (56055,149), (40610,173), (7354,132), (7390,168), (47592,157), (6008,153), (7376,512)] (by decide +kernel)
private theorem r60327 : OptReplay.Span certDb 60327 60328 :=
  OptReplay.advanceRup certDb 60327 [(23599,473), (34728,433), (56470,489), (19060,385), (7538,400), (7434,236), (277,465), (1737,409), (57140,481), (52968,141), (7419,208), (60326,225), (7430,228), (827,245), (49344,157), (14022,144), (7376,152), (40346,512)] (by decide +kernel)
private theorem r60328 : OptReplay.Span certDb 60328 60329 :=
  OptReplay.advanceRup certDb 60328 [(7419,208), (60327,392), (22418,432), (369,409), (3152,417), (56544,457), (56044,489), (57140,481), (7434,236), (7430,228), (827,245), (33008,220), (49344,157), (55407,145), (55406,149), (53825,217), (59681,173), (56929,165), (59673,160), (7390,168), (14045,176), (1020,512)] (by decide +kernel)
private theorem r60329 : OptReplay.Span certDb 60329 60330 :=
  OptReplay.advanceRup certDb 60329 [(1264,118), (49642,63), (37002,79), (1246,190), (1249,206), (56002,512)] (by decide +kernel)
private theorem r60330 : OptReplay.Span certDb 60330 60331 :=
  OptReplay.advanceRup certDb 60330 [(60329,246), (56004,207), (818,215), (36328,239), (819,167), (55997,191), (58032,62), (1249,78), (1240,38), (44621,150), (44986,31), (34844,512)] (by decide +kernel)
private theorem r60331 : OptReplay.Span certDb 60331 60332 :=
  OptReplay.advanceRup certDb 60331 [(1249,78), (37002,119), (1168,55), (1167,71), (57897,111), (7281,14), (46591,31), (7070,39), (44205,215), (1237,158), (1240,166), (51373,198), (45869,512)] (by decide +kernel)
private theorem r60332 : OptReplay.Span certDb 60332 60333 :=
  OptReplay.advanceRup certDb 60332 [(36947,23), (56125,255), (60331,206), (40725,215), (46003,63), (58032,512)] (by decide +kernel)
private theorem r60333 : OptReplay.Span certDb 60333 60334 :=
  OptReplay.advanceRup certDb 60333 [(33008,220), (5859,165), (54325,172), (781,253), (866,205), (872,197), (56055,181), (828,245), (874,189), (52968,141), (36947,23), (60330,223), (60332,247), (1264,118), (49642,63), (37002,79), (57231,103), (1086,55), (36759,38), (1249,206), (36951,151), (53562,512)] (by decide +kernel)
private theorem r60334 : OptReplay.Span certDb 60334 60335 :=
  OptReplay.advanceRup certDb 60334 [(6141,137), (59780,371), (527,331), (526,355), (25250,299), (60115,265), (7336,358), (58796,275), (7360,270), (7286,278), (55737,256), (55104,382), (49385,512)] (by decide +kernel)
private theorem r60335 : OptReplay.Span certDb 60335 60336 :=
  OptReplay.advanceRup certDb 60335 [(7520,360), (43813,265), (49485,377), (44873,321), (7360,270), (7443,382), (59731,371), (43803,279), (7522,368), (7370,272), (490,512)] (by decide +kernel)
private theorem r60336 : OptReplay.Span certDb 60336 60337 :=
  OptReplay.advanceRup certDb 60336 [(6141,137), (35389,177), (938,217), (22389,507), (60334,363), (60335,257), (21378,258), (55737,271), (55173,267), (7278,512)] (by decide +kernel)
private theorem r60337 : OptReplay.Span certDb 60337 60338 :=
  OptReplay.advanceRup certDb 60337 [(7319,326), (22389,507), (7520,360), (60335,257), (41299,262), (55426,279), (55482,377), (681,295), (39873,351), (7370,272), (55336,321), (14040,312), (544,512)] (by decide +kernel)
private theorem r60338 : OptReplay.Span certDb 60338 60339 :=
  OptReplay.advanceRup certDb 60338 [(22389,507), (21378,258), (55426,279), (58957,283), (7286,274), (7370,272), (7476,280), (55368,265), (653,339), (42036,299), (22747,320), (36559,296), (53901,512)] (by decide +kernel)
private theorem r60339 : OptReplay.Span certDb 60339 60340 :=
  OptReplay.advanceRup certDb 60339 [(7286,274), (7370,272), (54902,259), (22747,281), (662,337), (7476,282), (54904,512)] (by decide +kernel)
private theorem r60340 : OptReplay.Span certDb 60340 60341 :=
  OptReplay.advanceRup certDb 60340 [(1252,214), (45001,255), (49928,175), (7399,238), (57628,231), (1249,78), (35389,177), (7382,240), (5758,185), (6141,137), (938,217), (8904,246), (56693,143), (16465,30), (56030,103), (60336,323), (7319,326), (60337,362), (59780,371), (7522,368), (60338,256), (43813,265), (7360,270), (52663,321), (60339,278), (55104,382), (43803,512)] (by decide +kernel)
private theorem r60341 : OptReplay.Span certDb 60341 60342 :=
  OptReplay.advanceRup certDb 60341 [(55104,382), (38056,310), (4549,359), (7431,352), (430,377), (4109,297), (58764,512)] (by decide +kernel)
private theorem r60342 : OptReplay.Span certDb 60342 60343 :=
  OptReplay.advanceRup certDb 60342 [(6141,137), (56019,319), (7405,312), (60341,271), (7360,264), (53844,311), (25752,305), (41271,512)] (by decide +kernel)
private theorem r60343 : OptReplay.Span certDb 60343 60344 :=
  OptReplay.advanceRup certDb 60343 [(59780,371), (60334,323), (7522,368), (7319,326), (60338,256), (60342,279), (7370,272), (60339,320), (753,281), (23532,512)] (by decide +kernel)
private theorem r60344 : OptReplay.Span certDb 60344 60345 :=
  OptReplay.advanceRup certDb 60344 [(7520,360), (49485,377), (44873,321), (38966,265), (7443,382), (59731,371), (7360,270), (7522,368), (489,353), (60339,278), (7431,358), (49385,512)] (by decide +kernel)
private theorem r60345 : OptReplay.Span certDb 60345 60346 :=
  OptReplay.advanceRup certDb 60345 [(7419,208), (7376,152), (50015,249), (35389,177), (40367,161), (7382,240), (5758,185), (49060,168), (6141,137), (56055,181), (828,245), (874,189), (41670,201), (40346,145), (41747,129), (52968,141), (22389,507), (7430,228), (866,205), (33008,220), (781,253), (54325,172), (55406,416), (5859,165), (244,473), (3087,457), (60333,87), (1252,214), (45001,255), (49928,175), (50012,151), (58004,191), (41280,158), (53561,207), (1246,62), (7399,238), (1249,78), (51538,127), (56063,71), (57628,231), (60233,118), (40770,23), (55605,95), (58070,199), (57759,39), (7272,6), (55288,111), (60188,15), (60340,222), (818,247), (57669,143), (54448,31), (34210,54), (46573,103), (60343,363), (7520,360), (60344,257), (21378,258), (41299,262), (55426,279), (55340,283), (55482,377), (7370,272), (7476,280), (21388,354), (490,369), (726,305), (4483,329), (7522,370), (32612,512)] (by decide +kernel)
private theorem r60346 : OptReplay.Span certDb 60346 60347 :=
  OptReplay.advanceRup certDb 60346 [(7419,208), (22418,432), (1236,26), (1233,402), (50358,467), (46595,395), (7376,152), (40346,145), (7369,148), (59733,192), (938,217), (60345,480), (27486,473), (44742,417), (7426,220), (55406,512)] (by decide +kernel)
private theorem r60347 : OptReplay.Span certDb 60347 60348 :=
  OptReplay.advanceRup certDb 60347 [(7419,208), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (18505,99), (7434,236), (60346,156), (49343,149), (49344,244), (42775,205), (7369,144), (56469,189), (972,177), (40346,153), (14034,512)] (by decide +kernel)
private theorem r60348 : OptReplay.Span certDb 60348 60349 :=
  OptReplay.advanceRup certDb 60348 [(7430,228), (40346,153), (56914,217), (7376,156), (7426,220), (905,133), (5966,197), (7354,148), (5683,245), (43535,165), (55451,512)] (by decide +kernel)
private theorem r60349 : OptReplay.Span certDb 60349 60350 :=
  OptReplay.advanceRup certDb 60349 [(54325,172), (42167,205), (43535,157), (55714,181), (56543,197), (5432,253), (935,141), (831,245), (47058,133), (55360,78), (52026,87), (1252,214), (50012,151), (54972,118), (56882,238), (55641,223), (57759,39), (55311,71), (55362,31), (57406,62), (55098,247), (52031,206), (8904,126), (50241,191), (51538,512)] (by decide +kernel)
private theorem r60350 : OptReplay.Span certDb 60350 60351 :=
  OptReplay.advanceRup certDb 60350 [(55453,159), (1237,30), (56024,111), (39588,63), (1261,238), (1246,190), (51602,215), (863,151), (51601,512)] (by decide +kernel)
private theorem r60351 : OptReplay.Span certDb 60351 60352 :=
  OptReplay.advanceRup certDb 60351 [(60328,401), (7419,208), (60327,392), (60347,488), (27843,481), (1658,417), (1649,473), (7430,228), (60348,145), (7369,148), (47058,133), (43931,192), (59861,189), (938,217), (40367,161), (7426,220), (7380,164), (55406,237), (54325,172), (55714,181), (5432,253), (56543,197), (43535,157), (42167,205), (7376,152), (54920,249), (35389,177), (60349,22), (60350,512)] (by decide +kernel)
private theorem r60352 : OptReplay.Span certDb 60352 60353 :=
  OptReplay.advanceRup certDb 60352 [(781,253), (52968,141), (52172,189), (33008,220), (827,245), (866,205), (55441,158), (55452,191), (1246,62), (56800,87), (41797,119), (39588,31), (51604,55), (1114,111), (44853,95), (57243,103), (1252,214), (1264,246), (44771,71), (53853,149), (51611,78), (49110,512)] (by decide +kernel)
private theorem r60353 : OptReplay.Span certDb 60353 60354 :=
  OptReplay.advanceRup certDb 60353 [(7369,144), (58110,132), (54256,512)] (by decide +kernel)
private theorem r60354 : OptReplay.Span certDb 60354 60355 :=
  OptReplay.advanceRup certDb 60354 [(7419,208), (60328,401), (60351,408), (31211,473), (60,481), (1736,417), (38840,489), (7430,228), (7434,236), (827,245), (33008,220), (781,253), (49344,157), (60353,148), (56801,172), (55343,176), (5859,165), (55112,192), (35389,248), (7380,160), (53158,512)] (by decide +kernel)
private theorem r60355 : OptReplay.Span certDb 60355 60356 :=
  OptReplay.advanceRup certDb 60355 [(55343,176), (5859,165), (984,201), (7380,160), (7410,192), (6201,512)] (by decide +kernel)
private theorem r60356 : OptReplay.Span certDb 60356 60357 :=
  OptReplay.advanceRup certDb 60356 [(28581,481), (2962,409), (2961,417), (2432,489), (7430,228), (7434,236), (827,245), (33008,220), (781,253), (49344,157), (7376,152), (60355,149), (58110,132), (56929,165), (55585,512)] (by decide +kernel)
private theorem r60357 : OptReplay.Span certDb 60357 60358 :=
  OptReplay.advanceRup certDb 60357 [(60327,392), (60356,465), (60328,401), (60354,384), (27460,417), (24397,409), (61,481), (2455,489), (2842,473), (7430,228), (7434,236), (827,245), (33008,220), (781,253), (49344,157), (55406,149), (60353,512)] (by decide +kernel)
private theorem r60358 : OptReplay.Span certDb 60358 60359 :=
  OptReplay.advanceRup certDb 60358 [(49325,161), (6008,153), (971,177), (7380,416), (7376,408), (40484,512)] (by decide +kernel)
private theorem r60359 : OptReplay.Span certDb 60359 60360 :=
  OptReplay.advanceRup certDb 60359 [(827,245), (49344,157), (781,253), (52968,141), (52172,189), (33008,220), (58110,132), (59681,173), (56929,165), (7390,168), (60358,209), (7419,464), (2962,409), (55585,512)] (by decide +kernel)
private theorem r60360 : OptReplay.Span certDb 60360 60361 :=
  OptReplay.advanceRup certDb 60360 [(2962,409), (2961,417), (7376,152), (7380,160), (912,177), (908,201), (48941,137), (845,241), (7361,144), (40346,209), (6209,169), (7392,512)] (by decide +kernel)
private theorem r60361 : OptReplay.Span certDb 60361 60362 :=
  OptReplay.advanceRup certDb 60361 [(7376,152), (55406,416), (40346,145), (33529,385), (54195,512)] (by decide +kernel)
private theorem r60362 : OptReplay.Span certDb 60362 60363 :=
  OptReplay.advanceRup certDb 60362 [(827,245), (33008,220), (49344,157), (60359,148), (47058,133), (5859,165), (60360,465), (7419,208), (60361,408), (24397,385), (1737,401), (1736,417), (48887,129), (55447,153), (54900,192), (38840,489), (54250,512)] (by decide +kernel)
private theorem r60363 : OptReplay.Span certDb 60363 60364 :=
  OptReplay.advanceRup certDb 60363 [(969,145), (48932,512)] (by decide +kernel)
private theorem r60364 : OptReplay.Span certDb 60364 60365 :=
  OptReplay.advanceRup certDb 60364 [(22418,432), (60362,237), (7434,488), (56044,401), (1662,409), (1658,417), (2455,385), (35658,465), (1649,473), (7419,208), (60001,177), (55447,153), (7376,156), (899,205), (903,181), (905,133), (7396,172), (56118,141), (60363,193), (43931,144), (54901,149), (6009,161), (7365,244), (7380,164), (831,512)] (by decide +kernel)
private theorem r60365 : OptReplay.Span certDb 60365 60366 :=
  OptReplay.advanceRup certDb 60365 [(56044,401), (1649,473), (59852,161), (60001,177), (7380,164), (14034,188), (990,512)] (by decide +kernel)
private theorem r60366 : OptReplay.Span certDb 60366 60367 :=
  OptReplay.advanceRup certDb 60366 [(7419,208), (22418,432), (60365,489), (7434,236), (56132,221), (871,189), (35952,172), (5877,165), (54170,400), (7380,160), (37918,473), (54293,144), (6009,512)] (by decide +kernel)
private theorem r60367 : OptReplay.Span certDb 60367 60368 :=
  OptReplay.advanceRup certDb 60367 [(47592,237), (54236,165), (7434,488), (7380,160), (56044,401), (6009,145), (7369,512)] (by decide +kernel)
private theorem r60368 : OptReplay.Span certDb 60368 60369 :=
  OptReplay.advanceRup certDb 60368 [(22418,432), (32260,457), (61,481), (27380,401), (2455,489), (7369,144), (7434,236), (969,193), (54146,512)] (by decide +kernel)
private theorem r60369 : OptReplay.Span certDb 60369 60370 :=
  OptReplay.advanceRup certDb 60369 [(7419,208), (60327,392), (60364,229), (60367,133), (7354,196), (60368,385), (60366,152), (802,249), (6008,169), (40346,145), (7393,184), (14004,192), (21745,137), (60062,512)] (by decide +kernel)
private theorem r60370 : OptReplay.Span certDb 60370 60371 :=
  OptReplay.advanceRup certDb 60370 [(22418,432), (1658,489), (44742,481), (3152,401), (3087,457), (7434,236), (7369,144), (42775,205), (969,193), (14067,512)] (by decide +kernel)
private theorem r60371 : OptReplay.Span certDb 60371 60372 :=
  OptReplay.advanceRup certDb 60371 [(60327,392), (60364,229), (7419,208), (60370,417), (60368,385), (60369,408), (60,481), (40738,457), (1737,401), (38840,489), (7369,144), (7434,236), (969,193), (54146,512)] (by decide +kernel)
private theorem r60372 : OptReplay.Span certDb 60372 60373 :=
  OptReplay.advanceRup certDb 60372 [(60327,392), (60364,229), (60371,464), (277,401), (28581,481), (24984,457), (2432,489), (7369,144), (7434,236), (42775,205), (49344,244), (14067,192), (56469,189), (6019,177), (6021,153), (14034,512)] (by decide +kernel)
private theorem r60373 : OptReplay.Span certDb 60373 60374 :=
  OptReplay.advanceRup certDb 60373 [(277,401), (28581,481), (24984,457), (2962,409), (2432,489), (60360,164), (7369,144), (7376,152), (7434,236), (6021,193), (14067,204), (868,197), (56759,133), (7354,512)] (by decide +kernel)
private theorem r60374 : OptReplay.Span certDb 60374 60375 :=
  OptReplay.advanceRup certDb 60374 [(40346,153), (969,193), (7376,408), (24397,385), (60,481), (40738,457), (1736,417), (38840,489), (54146,237), (7434,512)] (by decide +kernel)
private theorem r60375 : OptReplay.Span certDb 60375 60376 :=
  OptReplay.advanceRup certDb 60375 [(60327,392), (60364,229), (60372,157), (60373,465), (7419,208), (60374,145), (7369,400), (369,409), (56044,489), (7376,152), (7434,236), (6008,169), (56682,173), (7390,512)] (by decide +kernel)
private theorem r60376 : OptReplay.Span certDb 60376 60377 :=
  OptReplay.advanceRup certDb 60376 [(56682,173), (47069,133), (7390,168), (6008,153), (971,177), (7376,408), (7371,184), (44009,192), (58763,512)] (by decide +kernel)
private theorem r60377 : OptReplay.Span certDb 60377 60378 :=
  OptReplay.advanceRup certDb 60377 [(22418,432), (60374,145), (60376,237), (7434,488), (56044,401), (1662,409), (2455,385), (55447,153), (7376,512)] (by decide +kernel)
private theorem r60378 : OptReplay.Span certDb 60378 60379 :=
  OptReplay.advanceRup certDb 60378 [(48908,205), (49343,237), (1019,181), (43535,165), (7413,196), (7396,172), (39814,244), (57408,512)] (by decide +kernel)
private theorem r60379 : OptReplay.Span certDb 60379 60380 :=
  OptReplay.advanceRup certDb 60379 [(60378,157), (7419,208), (60377,512)] (by decide +kernel)
private theorem r60380 : OptReplay.Span certDb 60380 60381 :=
  OptReplay.advanceRup certDb 60380 [(1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (22389,507), (52485,67), (60327,392), (60357,224), (60364,229), (60375,148), (60378,157), (60379,464), (52085,473), (2962,409), (2432,489), (60360,164), (7376,152), (7434,236), (5859,221), (802,249), (828,245), (7426,216), (14075,208), (5996,512)] (by decide +kernel)
private theorem r60381 : OptReplay.Span certDb 60381 60382 :=
  OptReplay.advanceRup certDb 60381 [(7419,208), (60001,177), (55447,153), (7376,156), (49343,149), (42775,205), (60363,193), (60359,229), (14067,512)] (by decide +kernel)
private theorem r60382 : OptReplay.Span certDb 60382 60383 :=
  OptReplay.advanceRup certDb 60382 [(60380,496), (56,465), (31200,473), (25749,489), (54,481), (36645,385), (19393,432), (59409,401), (59400,457), (7434,236), (34728,392), (1634,409), (52753,417), (60381,225), (7430,228), (827,245), (33008,220), (781,253), (49344,157), (55406,149), (58110,132), (7369,144), (54145,512)] (by decide +kernel)
private theorem r60383 : OptReplay.Span certDb 60383 60384 :=
  OptReplay.advanceRup certDb 60383 [(47012,149), (31200,473), (25749,489), (54,481), (36645,385), (19393,432), (59409,401), (7434,236), (7430,228), (52753,417), (7369,144), (59749,221), (59751,208), (56914,217), (7426,512)] (by decide +kernel)
private theorem r60384 : OptReplay.Span certDb 60384 60385 :=
  OptReplay.advanceRup certDb 60384 [(7369,144), (56914,209), (14075,248), (797,241), (806,153), (5536,177), (7382,160), (14034,188), (55758,193), (873,173), (7410,200), (7390,168), (6090,512)] (by decide +kernel)
private theorem r60385 : OptReplay.Span certDb 60385 60386 :=
  OptReplay.advanceRup certDb 60385 [(352,429), (46235,469), (55845,441), (368,413), (53427,437), (373,405), (46013,460), (56552,453), (38374,485), (52269,509), (59817,425), (45711,421), (45723,451), (46217,477), (56070,500), (57205,499), (57227,459), (57226,491), (41723,493), (48928,444), (49053,123), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (40493,75), (18505,99), (52457,11), (60325,448), (60382,212), (47012,149), (59749,221), (827,245), (7426,216), (60384,400), (39865,181), (56914,209), (14075,248), (48356,432), (797,241), (5536,177), (34728,392), (7382,160), (55758,193), (3152,417), (7410,200), (54283,173), (6090,169), (7390,512)] (by decide +kernel)
private theorem r60386 : OptReplay.Span certDb 60386 60387 :=
  OptReplay.advanceRup certDb 60386 [(827,245), (59749,221), (14075,248), (47773,129), (797,241), (7349,192), (58956,176), (59895,512)] (by decide +kernel)
private theorem r60387 : OptReplay.Span certDb 60387 60388 :=
  OptReplay.advanceRup certDb 60387 [(827,245), (45711,421), (45723,451), (352,429), (46217,477), (46235,469), (55845,441), (56070,500), (57205,499), (57227,459), (57226,491), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (48928,444), (49053,123), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (40493,75), (18505,99), (52457,11), (59817,425), (60325,448), (60382,212), (59749,221), (47012,149), (7426,216), (60384,400), (1737,409), (60385,145), (60386,208), (938,193), (937,201), (7410,512)] (by decide +kernel)
private theorem r60388 : OptReplay.Span certDb 60388 60389 :=
  OptReplay.advanceRup certDb 60388 [(7369,144), (827,245), (866,205), (55451,164), (40346,153), (972,177), (57354,156), (14034,188), (5989,512)] (by decide +kernel)
private theorem r60389 : OptReplay.Span certDb 60389 60390 :=
  OptReplay.advanceRup certDb 60389 [(47012,149), (7369,144), (827,245), (866,205), (56481,133), (59749,221), (56106,253), (36811,197), (14045,164), (5974,173), (57354,156), (7390,168), (5989,189), (54173,161), (53830,201), (14034,152), (7410,192), (1015,185), (5561,249), (59677,512)] (by decide +kernel)
private theorem r60390 : OptReplay.Span certDb 60390 60391 :=
  OptReplay.advanceRup certDb 60390 [(45711,421), (45723,451), (352,429), (46217,477), (46235,469), (55845,441), (56070,500), (57205,499), (57227,459), (57226,491), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (48928,444), (49053,123), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (40493,75), (18505,99), (52457,11), (59817,425), (60325,448), (60382,212), (56481,133), (59749,221), (36811,197), (60383,497), (47012,149), (60387,472), (244,417), (31211,409), (23599,392), (27486,481), (242,457), (56516,385), (50018,401), (7369,144), (60388,209), (60389,176), (48931,193), (852,241), (7410,200), (16635,128), (37388,512)] (by decide +kernel)
private theorem r60391 : OptReplay.Span certDb 60391 60392 :=
  OptReplay.advanceRup certDb 60391 [(45711,421), (46217,477), (46235,469), (55845,441), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (59817,425), (60325,448), (45723,451), (352,429), (56070,500), (57205,499), (57227,459), (57226,491), (52269,509), (48928,444), (49053,123), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (40493,75), (18505,99), (52457,11), (60382,212), (60383,497), (47012,149), (59749,221), (827,245), (60390,488), (56044,401), (56470,392), (1649,473), (60384,217), (7426,512)] (by decide +kernel)
private theorem r60392 : OptReplay.Span certDb 60392 60393 :=
  OptReplay.advanceRup certDb 60392 [(45711,421), (45723,451), (352,429), (46217,477), (46235,469), (55845,441), (56070,500), (57205,499), (57227,459), (57226,491), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (48928,444), (49053,123), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (40493,75), (18505,99), (52457,11), (59817,425), (60325,448), (60382,212), (47012,149), (36811,197), (60391,237), (7434,488), (59754,140), (56044,401), (56470,392), (1658,417), (2455,385), (1649,473), (56117,133), (7369,144), (56911,409), (55455,221), (7426,216), (56914,209), (59750,161), (7380,164), (53832,169), (5974,173), (7390,512)] (by decide +kernel)
private theorem r60393 : OptReplay.Span certDb 60393 60394 :=
  OptReplay.advanceRup certDb 60393 [(47012,149), (7369,144), (7426,216), (60384,244), (56914,209), (56910,156), (39858,164), (54884,133), (5687,197), (5691,173), (59750,161), (7390,168), (53832,512)] (by decide +kernel)
private theorem r60394 : OptReplay.Span certDb 60394 60395 :=
  OptReplay.advanceRup certDb 60394 [(56914,209), (53832,160), (59750,132), (1020,177), (53163,165), (14045,512)] (by decide +kernel)
private theorem r60395 : OptReplay.Span certDb 60395 60396 :=
  OptReplay.advanceRup certDb 60395 [(7390,168), (7434,236), (41773,189), (47592,157), (16712,248), (7376,152), (5561,512)] (by decide +kernel)
private theorem r60396 : OptReplay.Span certDb 60396 60397 :=
  OptReplay.advanceRup certDb 60396 [(45711,421), (45723,451), (352,429), (46217,477), (46235,469), (55845,441), (56070,500), (57205,499), (57227,459), (57226,491), (38374,485), (368,413), (53427,437), (41723,493), (373,405), (46013,460), (56552,453), (52269,509), (48928,444), (49053,123), (1260,106), (7567,482), (40574,411), (1236,26), (56076,19), (1233,402), (57582,82), (40493,75), (18505,99), (52457,11), (59817,425), (60325,448), (60382,212), (47012,149), (60383,497), (60392,229), (7430,480), (60,409), (27843,489), (61,385), (57140,401), (27486,473), (44742,417), (7434,236), (7369,144), (60393,220), (927,197), (49548,173), (832,245), (786,253), (7390,168), (60394,217), (43641,185), (56834,137), (60395,133), (7355,156), (934,189), (16712,248), (5561,153), (48824,160), (14034,176), (1020,512)] (by decide +kernel)
private theorem r60397 : OptReplay.Span certDb 60397 60398 :=
  OptReplay.advanceRup certDb 60397 [(56470,392), (1654,512)] (by decide +kernel)
private theorem r60398 : OptReplay.Span certDb 60398 60399 :=
  OptReplay.advanceRup certDb 60398 [(60325,448), (59817,425), (41723,493), (38374,485), (55845,441), (60396,464), (52085,473), (28581,481), (56,497), (7430,228), (60397,489), (7434,236), (60387,512)] (by decide +kernel)
private theorem r60399 : OptReplay.Span certDb 60399 60400 :=
  OptReplay.advanceRup certDb 60399 [(6000,185), (59904,249), (16712,512)] (by decide +kernel)
private theorem r60400 : OptReplay.Span certDb 60400 60401 :=
  OptReplay.advanceRup certDb 60400 [(60399,177), (14034,152), (802,249), (35183,185), (16712,512)] (by decide +kernel)
private theorem r60401 : OptReplay.Span certDb 60401 60402 :=
  OptReplay.advanceRup certDb 60401 [(56468,253), (7355,512)] (by decide +kernel)
private theorem r60402 : OptReplay.Span certDb 60402 60403 :=
  OptReplay.advanceRup certDb 60402 [(52922,500), (41729,444), (31284,460), (48709,3), (46217,477), (57226,491), (368,413), (53427,437), (56821,509), (46235,469), (56991,35), (1260,106), (41450,418), (56666,51), (37853,512)] (by decide +kernel)
private theorem r60403 : OptReplay.Span certDb 60403 60404 :=
  OptReplay.advanceRup certDb 60403 [(56065,83), (26675,59), (56076,27), (57479,51), (1251,466), (57280,35), (1236,410), (27421,418), (37853,512)] (by decide +kernel)
private theorem r60404 : OptReplay.Span certDb 60404 60405 :=
  OptReplay.advanceRup certDb 60404 [(56797,319), (26875,512)] (by decide +kernel)
private theorem r60405 : OptReplay.Span certDb 60405 60406 :=
  OptReplay.advanceRup certDb 60405 [(45746,71), (56166,111), (38649,512)] (by decide +kernel)
private theorem r60406 : OptReplay.Span certDb 60406 60407 :=
  OptReplay.advanceRup certDb 60406 [(7305,42), (56576,115), (34783,3), (28625,75), (7269,18), (13981,50), (56122,512)] (by decide +kernel)
private theorem r60407 : OptReplay.Span certDb 60407 60408 :=
  OptReplay.advanceRup certDb 60407 [(243,441), (119,497), (28467,504), (27486,481), (242,457), (54216,229), (14067,512)] (by decide +kernel)
private theorem r60408 : OptReplay.Span certDb 60408 60409 :=
  OptReplay.advanceRup certDb 60408 [(877,225), (5902,161), (7382,512)] (by decide +kernel)
private theorem r60409 : OptReplay.Span certDb 60409 60410 :=
  OptReplay.advanceRup certDb 60409 [(59756,225), (56914,512)] (by decide +kernel)
private theorem r60410 : OptReplay.Span certDb 60410 60411 :=
  OptReplay.advanceRup certDb 60410 [(55962,421), (58087,404), (56068,429), (45575,512)] (by decide +kernel)
private theorem r60411 : OptReplay.Span certDb 60411 60412 :=
  OptReplay.advanceRup certDb 60411 [(27317,451), (7567,458), (7561,506), (49027,499), (57179,115), (1263,512)] (by decide +kernel)
private theorem r60412 : OptReplay.Span certDb 60412 60413 :=
  OptReplay.advanceRup certDb 60412 [(27317,451), (25342,258), (662,273), (26552,377), (7470,274), (14116,314), (56534,346), (49315,512)] (by decide +kernel)
private theorem r60413 : OptReplay.Span certDb 60413 60414 :=
  OptReplay.advanceRup certDb 60413 [(56646,75), (1254,90), (56972,18), (38984,35), (56740,51), (38983,27), (1239,420), (25332,98), (1236,412), (56234,492), (56872,512)] (by decide +kernel)
private theorem r60414 : OptReplay.Span certDb 60414 60415 :=
  OptReplay.advanceRup certDb 60414 [(27415,427), (19984,499), (19967,403), (49155,419), (34747,475), (38363,411), (25214,491), (37526,509), (41460,482), (54513,442), (56646,75), (60413,476), (47487,453), (55962,421), (56069,413), (56235,445), (1239,34), (36866,404), (16982,91), (47164,123), (41778,469), (43684,501), (52861,106), (27683,512)] (by decide +kernel)
private theorem r60415 : OptReplay.Span certDb 60415 60416 :=
  OptReplay.advanceRup certDb 60415 [(7383,160), (43933,512)] (by decide +kernel)
private theorem r60416 : OptReplay.Span certDb 60416 60417 :=
  OptReplay.advanceRup certDb 60416 [(41778,469), (27317,451), (35665,445), (56050,461), (59600,437), (56297,493), (35687,421), (40127,509), (57204,476), (39768,453), (44764,115), (1263,498), (48865,443), (56966,459), (27712,512)] (by decide +kernel)
private theorem r60417 : OptReplay.Span certDb 60417 60418 :=
  OptReplay.advanceRup certDb 60417 [(56911,416), (31755,512)] (by decide +kernel)
private theorem r60418 : OptReplay.Span certDb 60418 60419 :=
  OptReplay.advanceRup certDb 60418 [(44742,449), (2681,401), (7527,512)] (by decide +kernel)
private theorem r60419 : OptReplay.Span certDb 60419 60420 :=
  OptReplay.advanceRup certDb 60419 [(7400,180), (55775,173), (835,213), (14060,512)] (by decide +kernel)
private theorem r60420 : OptReplay.Span certDb 60420 60421 :=
  OptReplay.advanceRup certDb 60420 [(662,257), (25732,305), (21378,258), (50204,280), (51654,376), (3711,512)] (by decide +kernel)
private theorem r60421 : OptReplay.Span certDb 60421 60422 :=
  OptReplay.advanceRup certDb 60421 [(31122,369), (444,313), (44876,321), (56876,265), (55865,443), (14110,512)] (by decide +kernel)
private theorem r60422 : OptReplay.Span certDb 60422 60423 :=
  OptReplay.advanceRup certDb 60422 [(22389,458), (32168,475), (2608,443), (148,491), (25628,499), (7516,344), (37626,369), (49374,512)] (by decide +kernel)
private theorem r60423 : OptReplay.Span certDb 60423 60424 :=
  OptReplay.advanceRup certDb 60423 [(25229,491), (56681,361), (7520,512)] (by decide +kernel)
private theorem r60424 : OptReplay.Span certDb 60424 60425 :=
  OptReplay.advanceRup certDb 60424 [(707,307), (532,363), (711,291), (45649,451), (1752,401), (59735,481), (37386,473), (34736,432), (67,441), (1751,409), (358,385), (168,489), (42620,417), (21378,258), (37929,347), (45061,355), (21313,330), (56534,275), (5164,283), (7476,280), (60421,377), (45206,506), (22389,458), (60422,483), (7518,352), (56088,305), (60423,313), (23531,321), (21406,442), (26808,475), (156,491), (7516,344), (7520,360), (50465,512)] (by decide +kernel)
private theorem r60425 : OptReplay.Span certDb 60425 60426 :=
  OptReplay.advanceRup certDb 60425 [(707,307), (532,363), (45649,451), (21381,402), (46540,395), (1752,401), (59735,481), (37386,473), (34723,465), (67,441), (1751,409), (168,489), (37929,347), (45061,355), (21313,330), (652,339), (56534,275), (5164,283), (7510,336), (7476,280), (60422,483), (7518,352), (582,257), (60424,272), (4904,345), (23595,512)] (by decide +kernel)
private theorem r60426 : OptReplay.Span certDb 60426 60427 :=
  OptReplay.advanceRup certDb 60426 [(446,377), (582,353), (753,273), (754,265), (57857,321), (21390,304), (21890,297), (56894,369), (715,313), (55865,443), (48299,512)] (by decide +kernel)
private theorem r60427 : OptReplay.Span certDb 60427 60428 :=
  OptReplay.advanceRup certDb 60427 [(22389,458), (707,307), (532,363), (711,291), (56121,379), (45649,451), (7476,280), (32109,266), (23660,371), (60426,482), (60422,337), (148,491), (25628,499), (54909,512)] (by decide +kernel)
private theorem r60428 : OptReplay.Span certDb 60428 60429 :=
  OptReplay.advanceRup certDb 60428 [(23106,370), (39995,512)] (by decide +kernel)
private theorem r60429 : OptReplay.Span certDb 60429 60430 :=
  OptReplay.advanceRup certDb 60429 [(754,265), (753,273), (7470,402), (56424,467), (7510,336), (658,321), (5061,313), (49274,369), (14110,442), (55865,512)] (by decide +kernel)
private theorem r60430 : OptReplay.Span certDb 60430 60431 :=
  OptReplay.advanceRup certDb 60430 [(38747,321), (21381,402), (7510,336), (38043,289), (7478,418), (2350,491), (2617,443), (7520,360), (14110,312), (4473,512)] (by decide +kernel)
private theorem r60431 : OptReplay.Span certDb 60431 60432 :=
  OptReplay.advanceRup certDb 60431 [(56107,459), (26607,475), (2342,419), (7508,328), (7516,344), (7478,288), (4914,512)] (by decide +kernel)
private theorem r60432 : OptReplay.Span certDb 60432 60433 :=
  OptReplay.advanceRup certDb 60432 [(21378,256), (45649,451), (60429,281), (38747,321), (60430,466), (56424,403), (45655,442), (14087,272), (48803,394), (60431,491), (7520,360), (49485,377), (54050,512)] (by decide +kernel)
private theorem r60433 : OptReplay.Span certDb 60433 60434 :=
  OptReplay.advanceRup certDb 60433 [(21378,256), (22774,355), (60432,483), (21382,506), (7518,352), (21868,467), (582,281), (7510,336), (45765,361), (48257,305), (23661,345), (58203,475), (7516,512)] (by decide +kernel)
private theorem r60434 : OptReplay.Span certDb 60434 60435 :=
  OptReplay.advanceRup certDb 60434 [(21378,256), (32331,331), (532,363), (711,291), (45649,451), (60433,338), (28490,266), (56892,323), (49165,283), (45040,371), (7476,280), (60426,482), (753,273), (446,377), (7470,402), (46595,395), (56424,467), (60427,507), (14127,336), (5061,313), (5065,305), (36766,512)] (by decide +kernel)
private theorem r60435 : OptReplay.Span certDb 60435 60436 :=
  OptReplay.advanceRup certDb 60435 [(60434,346), (610,323), (4844,339), (7451,512)] (by decide +kernel)
private theorem r60436 : OptReplay.Span certDb 60436 60437 :=
  OptReplay.advanceRup certDb 60436 [(5061,313), (5065,305), (36766,512)] (by decide +kernel)
private theorem r60437 : OptReplay.Span certDb 60437 60438 :=
  OptReplay.advanceRup certDb 60437 [(21378,256), (60436,337), (753,273), (45649,451), (7510,466), (45655,442), (49439,305), (59030,403), (36766,312), (14087,320), (34562,512)] (by decide +kernel)
private theorem r60438 : OptReplay.Span certDb 60438 60439 :=
  OptReplay.advanceRup certDb 60438 [(532,363), (711,291), (32331,331), (60435,274), (56741,371), (712,283), (7476,280), (60437,338), (28490,266), (5038,512)] (by decide +kernel)
private theorem r60439 : OptReplay.Span certDb 60439 60440 :=
  OptReplay.advanceRup certDb 60439 [(60429,483), (582,353), (7518,512)] (by decide +kernel)
private theorem r60440 : OptReplay.Span certDb 60440 60441 :=
  OptReplay.advanceRup certDb 60440 [(42620,417), (168,489), (358,385), (47083,457), (1751,409), (67,441), (34723,465), (1752,401), (1638,497), (34736,432), (59735,481), (37386,473), (60438,258), (21868,467), (60425,512)] (by decide +kernel)
private theorem r60441 : OptReplay.Span certDb 60441 60442 :=
  OptReplay.advanceRup certDb 60441 [(60440,507), (42620,417), (168,489), (34723,465), (1752,401), (59735,481), (37386,473), (45649,451), (711,291), (532,363), (358,385), (47083,457), (1751,409), (67,441), (1638,497), (34736,432), (60438,258), (37929,347), (45061,355), (652,339), (56534,275), (21313,330), (5164,283), (7476,280), (60439,257), (46540,395), (21381,402), (7510,336), (60424,272), (60420,512)] (by decide +kernel)
private theorem r60442 : OptReplay.Span certDb 60442 60443 :=
  OptReplay.advanceRup certDb 60442 [(45649,451), (1752,401), (59735,481), (37386,473), (34736,432), (1638,497), (38880,448), (34723,465), (67,441), (1751,409), (47083,457), (358,385), (168,489), (42620,417), (711,291), (532,363), (60438,258), (37929,347), (45061,355), (21313,330), (652,339), (56534,275), (5164,283), (7476,280), (60439,257), (60440,507), (21382,482), (51654,376), (26664,345), (56034,353), (7516,474), (60441,466), (27415,427), (56424,403), (50462,360), (7470,272), (25627,336), (60420,512)] (by decide +kernel)
private theorem r60443 : OptReplay.Span certDb 60443 60444 :=
  OptReplay.advanceRup certDb 60443 [(25732,305), (38017,369), (50204,280), (4904,345), (3711,377), (57240,329), (7508,458), (34747,475), (19984,499), (7516,346), (7522,370), (58903,512)] (by decide +kernel)
private theorem r60444 : OptReplay.Span certDb 60444 60445 :=
  OptReplay.advanceRup certDb 60444 [(656,329), (7508,458), (19984,499), (148,491), (7522,368), (7520,360), (23610,320), (4077,512)] (by decide +kernel)
private theorem r60445 : OptReplay.Span certDb 60445 60446 :=
  OptReplay.advanceRup certDb 60445 [(24966,331), (45655,442), (59030,403), (21868,507), (21382,482), (27415,427), (59735,481), (37386,473), (67,441), (60443,273), (7470,274), (42036,363), (56534,346), (47018,283), (58903,371), (7476,280), (60444,297), (32466,376), (31122,369), (44876,321), (44222,305), (39050,329), (7522,498), (7508,458), (23491,512)] (by decide +kernel)
private theorem r60446 : OptReplay.Span certDb 60446 60447 :=
  OptReplay.advanceRup certDb 60446 [(56034,353), (446,257), (21868,507), (19984,499), (24205,419), (7522,368), (7478,288), (57657,296), (23873,512)] (by decide +kernel)
private theorem r60447 : OptReplay.Span certDb 60447 60448 :=
  OptReplay.advanceRup certDb 60447 [(52772,291), (27415,427), (25627,361), (60446,459), (7508,328), (3716,321), (56752,369), (7522,498), (45704,491), (7520,362), (14123,354), (4361,512)] (by decide +kernel)
private theorem r60448 : OptReplay.Span certDb 60448 60449 :=
  OptReplay.advanceRup certDb 60448 [(45655,442), (59030,403), (21868,507), (42036,275), (4361,355), (7470,272), (50619,512)] (by decide +kernel)
private theorem r60449 : OptReplay.Span certDb 60449 60450 :=
  OptReplay.advanceRup certDb 60449 [(99,499), (56107,459), (2342,419), (7522,368), (7508,328), (7478,288), (45520,512)] (by decide +kernel)
private theorem r60450 : OptReplay.Span certDb 60450 60451 :=
  OptReplay.advanceRup certDb 60450 [(24966,331), (52772,291), (21868,507), (21382,482), (45655,442), (27415,427), (45649,451), (58903,371), (4888,283), (60447,377), (60448,363), (14116,296), (60449,491), (7520,360), (56817,273), (543,313), (56200,305), (539,329), (36766,257), (7508,458), (45808,368), (24205,419), (23875,289), (7478,512)] (by decide +kernel)
private theorem r60451 : OptReplay.Span certDb 60451 60452 :=
  OptReplay.advanceRup certDb 60451 [(49013,296), (56817,512)] (by decide +kernel)
private theorem r60452 : OptReplay.Span certDb 60452 60453 :=
  OptReplay.advanceRup certDb 60452 [(24966,331), (45655,442), (59030,403), (60450,347), (57288,322), (56534,275), (56853,363), (7470,272), (60451,361), (7520,490), (56107,459), (26607,475), (7508,328), (7516,344), (55996,512)] (by decide +kernel)
private theorem r60453 : OptReplay.Span certDb 60453 60454 :=
  OptReplay.advanceRup certDb 60453 [(7520,490), (52090,257), (56107,459), (26607,475), (7508,328), (7516,344), (575,353), (56722,512)] (by decide +kernel)
private theorem r60454 : OptReplay.Span certDb 60454 60455 :=
  OptReplay.advanceRup certDb 60454 [(45655,442), (59030,403), (21868,507), (21382,482), (48803,394), (52772,291), (652,339), (24966,331), (60452,281), (50204,304), (7476,282), (47018,275), (4888,347), (45742,370), (7470,272), (57288,322), (3977,363), (31091,369), (60453,360), (55970,377), (54050,257), (56893,512)] (by decide +kernel)
private theorem r60455 : OptReplay.Span certDb 60455 60456 :=
  OptReplay.advanceRup certDb 60455 [(49485,377), (27415,427), (21868,507), (4450,353), (41919,304), (22895,297), (32466,362), (528,331), (54050,290), (58382,370), (56167,339), (56352,512)] (by decide +kernel)
private theorem r60456 : OptReplay.Span certDb 60456 60457 :=
  OptReplay.advanceRup certDb 60456 [(7470,274), (14087,338), (5036,512)] (by decide +kernel)
private theorem r60457 : OptReplay.Span certDb 60457 60458 :=
  OptReplay.advanceRup certDb 60457 [(31091,369), (52090,512)] (by decide +kernel)
private theorem r60458 : OptReplay.Span certDb 60458 60459 :=
  OptReplay.advanceRup certDb 60458 [(5036,339), (49426,323), (58974,512)] (by decide +kernel)
private theorem r60459 : OptReplay.Span certDb 60459 60460 :=
  OptReplay.advanceRup certDb 60459 [(36766,370), (60431,346), (4024,512)] (by decide +kernel)
private theorem r60460 : OptReplay.Span certDb 60460 60461 :=
  OptReplay.advanceRup certDb 60460 [(99,499), (56320,313), (60459,330), (7522,370), (56795,512)] (by decide +kernel)
private theorem r60461 : OptReplay.Span certDb 60461 60462 :=
  OptReplay.advanceRup certDb 60461 [(21378,256), (45655,442), (59030,403), (21868,507), (21382,482), (48803,394), (45649,451), (59735,481), (37386,473), (34723,465), (67,441), (7476,282), (38747,321), (60456,272), (60455,361), (60457,305), (21389,274), (37880,291), (60458,363), (7520,490), (2342,419), (7478,288), (60460,368), (4173,512)] (by decide +kernel)
private theorem r60462 : OptReplay.Span certDb 60462 60463 :=
  OptReplay.advanceRup certDb 60462 [(7470,274), (21378,256), (60456,320), (37880,291), (60458,363), (44873,361), (7478,418), (7520,490), (2342,512)] (by decide +kernel)
private theorem r60463 : OptReplay.Span certDb 60463 60464 :=
  OptReplay.advanceRup certDb 60463 [(33969,289), (446,377), (14116,296), (5313,305), (56202,329), (57269,345), (57295,361), (7520,490), (56107,459), (26607,475), (2342,419), (7508,330), (7516,346), (7478,290), (56704,355), (25780,512)] (by decide +kernel)
private theorem r60464 : OptReplay.Span certDb 60464 60465 :=
  OptReplay.advanceRup certDb 60464 [(45655,442), (59030,403), (21868,507), (21382,482), (27415,427), (45649,451), (59735,481), (37386,473), (34723,465), (67,441), (60454,259), (21378,256), (60461,280), (753,273), (582,353), (33969,289), (7470,274), (60462,283), (60463,362), (528,331), (42336,371), (38288,291), (30139,339), (49439,305), (20028,459), (14087,320), (7508,328), (29419,512)] (by decide +kernel)
private theorem r60465 : OptReplay.Span certDb 60465 60466 :=
  OptReplay.advanceRup certDb 60465 [(21378,256), (25342,338), (662,273), (658,321), (30139,282), (60456,512)] (by decide +kernel)
private theorem r60466 : OptReplay.Span certDb 60466 60467 :=
  OptReplay.advanceRup certDb 60466 [(45655,442), (59030,403), (45649,451), (34723,465), (60465,258), (652,339), (60445,256), (42036,275), (662,273), (7470,512)] (by decide +kernel)
private theorem r60467 : OptReplay.Span certDb 60467 60468 :=
  OptReplay.advanceRup certDb 60467 [(60412,296), (661,512)] (by decide +kernel)
private theorem r60468 : OptReplay.Span certDb 60468 60469 :=
  OptReplay.advanceRup certDb 60468 [(60466,363), (45655,442), (59030,403), (27415,427), (21868,507), (34723,465), (67,441), (652,339), (60445,256), (60467,512)] (by decide +kernel)
private theorem r60469 : OptReplay.Span certDb 60469 60470 :=
  OptReplay.advanceRup certDb 60469 [(21868,507), (27415,427), (60464,336), (60466,363), (60468,259), (21378,256), (661,297), (26552,377), (32466,512)] (by decide +kernel)
private theorem r60470 : OptReplay.Span certDb 60470 60471 :=
  OptReplay.advanceRup certDb 60470 [(58303,459), (37976,426), (647,331), (52752,274), (7508,328), (52199,291), (39970,512)] (by decide +kernel)
private theorem r60471 : OptReplay.Span certDb 60471 60472 :=
  OptReplay.advanceRup certDb 60471 [(23662,369), (7508,330), (7522,370), (56663,323), (53542,512)] (by decide +kernel)
private theorem r60472 : OptReplay.Span certDb 60472 60473 :=
  OptReplay.advanceRup certDb 60472 [(60471,328), (38038,289), (39970,290), (40833,281), (37880,283), (7476,512)] (by decide +kernel)
private theorem r60473 : OptReplay.Span certDb 60473 60474 :=
  OptReplay.advanceRup certDb 60473 [(60470,339), (58303,459), (37976,426), (21382,482), (45649,451), (21381,402), (58976,499), (60472,275), (52752,330), (7451,322), (25203,291), (607,347), (60429,281), (60430,512)] (by decide +kernel)
private theorem r60474 : OptReplay.Span certDb 60474 60475 :=
  OptReplay.advanceRup certDb 60474 [(58303,459), (60473,258), (52772,291), (24966,331), (39970,329), (7508,512)] (by decide +kernel)
private theorem r60475 : OptReplay.Span certDb 60475 60476 :=
  OptReplay.advanceRup certDb 60475 [(41978,355), (4062,307), (7504,322), (54320,512)] (by decide +kernel)
private theorem r60476 : OptReplay.Span certDb 60476 60477 :=
  OptReplay.advanceRup certDb 60476 [(42620,417), (168,489), (47083,457), (1751,409), (67,441), (34723,465), (1752,401), (1638,497), (59735,481), (37386,473), (60442,315), (358,385), (60469,467), (60474,506), (38362,427), (26552,377), (661,297), (34736,432), (427,379), (24966,331), (60475,371), (32090,346), (60436,281), (4888,283), (7476,512)] (by decide +kernel)
private theorem r60477 : OptReplay.Span certDb 60477 60478 :=
  OptReplay.advanceRup certDb 60477 [(58311,312), (7522,368), (4473,361), (497,305), (4103,353), (7520,490), (21390,482), (148,512)] (by decide +kernel)
private theorem r60478 : OptReplay.Span certDb 60478 60479 :=
  OptReplay.advanceRup certDb 60478 [(49274,281), (497,305), (494,345), (7476,282), (58203,475), (21389,274), (7516,346), (4024,512)] (by decide +kernel)
private theorem r60479 : OptReplay.Span certDb 60479 60480 :=
  OptReplay.advanceRup certDb 60479 [(31121,345), (7476,282), (58203,475), (21389,274), (4024,347), (7516,512)] (by decide +kernel)
private theorem r60480 : OptReplay.Span certDb 60480 60481 :=
  OptReplay.advanceRup certDb 60480 [(60478,369), (45649,451), (21381,402), (58976,499), (46540,395), (31121,345), (60479,280), (754,265), (582,353), (5061,313), (14095,274), (7500,442), (2617,483), (234,475), (7518,354), (58770,282), (37810,512)] (by decide +kernel)
private theorem r60481 : OptReplay.Span certDb 60481 60482 :=
  OptReplay.advanceRup certDb 60481 [(60478,369), (31834,329), (658,321), (45649,451), (21381,402), (58976,499), (46540,395), (60480,304), (5065,281), (48257,353), (25752,265), (7476,282), (22888,313), (14095,274), (25076,267), (4024,347), (26808,475), (16767,512)] (by decide +kernel)
private theorem r60482 : OptReplay.Span certDb 60482 60483 :=
  OptReplay.advanceRup certDb 60482 [(42620,417), (168,489), (47083,457), (1751,409), (67,441), (34723,465), (1752,401), (1638,497), (59735,481), (37386,473), (60442,315), (358,385), (60469,467), (60474,506), (28597,418), (22389,458), (26552,377), (661,297), (45649,451), (21381,402), (58976,499), (46540,395), (60476,259), (60477,370), (60478,369), (60481,330), (53542,322), (4044,275), (52751,313), (14095,264), (7490,360), (38966,512)] (by decide +kernel)
private theorem r60483 : OptReplay.Span certDb 60483 60484 :=
  OptReplay.advanceRup certDb 60483 [(52772,259), (28597,418), (58976,499), (50525,347), (36797,355), (4066,275), (54109,475), (52751,313), (7516,344), (7500,442), (39962,369), (49374,490), (156,512)] (by decide +kernel)
private theorem r60484 : OptReplay.Span certDb 60484 60485 :=
  OptReplay.advanceRup certDb 60484 [(45649,451), (42620,417), (168,489), (358,385), (47083,457), (1751,409), (1752,401), (1638,497), (60442,315), (60469,467), (21381,402), (46540,395), (59735,481), (37386,473), (34723,465), (67,441), (60474,506), (22389,458), (60482,290), (733,267), (60483,371), (58311,312), (7463,274), (5061,281), (37880,283), (7476,512)] (by decide +kernel)
private theorem r60485 : OptReplay.Span certDb 60485 60486 :=
  OptReplay.advanceRup certDb 60485 [(7476,280), (45649,451), (21381,402), (46540,395), (31711,368), (624,345), (57120,328), (58770,474), (38613,361), (2366,491), (7520,512)] (by decide +kernel)
private theorem r60486 : OptReplay.Span certDb 60486 60487 :=
  OptReplay.advanceRup certDb 60486 [(647,331), (56351,323), (7504,354), (56738,283), (7476,280), (57080,291), (33969,289), (7478,418), (60485,313), (36766,304), (5313,297), (58386,512)] (by decide +kernel)
private theorem r60487 : OptReplay.Span certDb 60487 60488 :=
  OptReplay.advanceRup certDb 60487 [(7500,442), (47029,265), (22942,499), (156,491), (14095,368), (7520,360), (55379,281), (36496,329), (44873,321), (7508,458), (16767,474), (26808,512)] (by decide +kernel)
private theorem r60488 : OptReplay.Span certDb 60488 60489 :=
  OptReplay.advanceRup certDb 60488 [(25752,265), (714,289), (56825,353), (7478,418), (7518,482), (58753,491), (102,499), (7520,360), (14095,368), (4086,512)] (by decide +kernel)
private theorem r60489 : OptReplay.Span certDb 60489 60490 :=
  OptReplay.advanceRup certDb 60489 [(45649,451), (42620,417), (168,489), (358,385), (47083,457), (1751,409), (1752,401), (1638,497), (60442,315), (60469,467), (21381,402), (46540,395), (59735,481), (37386,473), (34723,465), (67,441), (60484,337), (7510,338), (647,331), (650,307), (60486,370), (56167,291), (55960,275), (23196,282), (4039,267), (56278,355), (480,347), (60487,312), (34562,321), (60488,305), (21389,280), (582,353), (33969,289), (31711,368), (7518,482), (7478,418), (57120,328), (2350,491), (50347,512)] (by decide +kernel)
private theorem r60490 : OptReplay.Span certDb 60490 60491 :=
  OptReplay.advanceRup certDb 60490 [(24966,331), (652,339), (427,379), (1752,401), (59735,481), (37386,473), (34736,432), (1638,497), (34723,465), (67,441), (47083,457), (168,489), (58903,347), (60475,426), (54321,512)] (by decide +kernel)
private theorem r60491 : OptReplay.Span certDb 60491 60492 :=
  OptReplay.advanceRup certDb 60491 [(358,385), (21378,258), (24966,331), (427,379), (52772,291), (1638,497), (1751,409), (47083,457), (168,489), (444,377), (624,345), (56499,329), (7508,458), (57733,369), (56878,297), (60490,371), (32090,346), (7522,498), (4888,283), (55931,475), (100,491), (14096,264), (7520,360), (4493,512)] (by decide +kernel)
private theorem r60492 : OptReplay.Span certDb 60492 60493 :=
  OptReplay.advanceRup certDb 60492 [(34723,465), (42620,417), (168,489), (358,385), (47083,457), (1751,409), (1752,401), (1638,497), (60442,315), (60469,467), (60489,257), (21378,258), (652,339), (7510,336), (51184,267), (45649,451), (21381,402), (46540,395), (67,441), (60491,281), (50204,304), (7476,282), (36761,345), (36069,329), (659,297), (38941,377), (47018,275), (60490,371), (7463,512)] (by decide +kernel)
private theorem r60493 : OptReplay.Span certDb 60493 60494 :=
  OptReplay.advanceRup certDb 60493 [(652,339), (50204,304), (50977,512)] (by decide +kernel)
private theorem r60494 : OptReplay.Span certDb 60494 60495 :=
  OptReplay.advanceRup certDb 60494 [(358,385), (21378,258), (1638,497), (36761,345), (36069,329), (659,297), (497,369), (55970,377), (60490,371), (7522,512)] (by decide +kernel)
private theorem r60495 : OptReplay.Span certDb 60495 60496 :=
  OptReplay.advanceRup certDb 60495 [(24966,331), (427,379), (52772,291), (32090,346), (7522,368), (4888,283), (49376,265), (41724,329), (494,345), (14096,474), (7508,458), (26809,512)] (by decide +kernel)
private theorem r60496 : OptReplay.Span certDb 60496 60497 :=
  OptReplay.advanceRup certDb 60496 [(45649,451), (42620,417), (168,489), (358,385), (47083,457), (1751,409), (1752,401), (1638,497), (60442,315), (60469,467), (21381,402), (46540,395), (59735,481), (37386,473), (38880,448), (34723,465), (67,441), (60489,257), (21378,258), (51184,267), (427,379), (652,339), (24966,331), (7510,336), (60492,313), (7500,442), (22942,499), (156,491), (7520,360), (60493,280), (60494,305), (60495,370), (41978,355), (58903,347), (38619,275), (54319,345), (38965,377), (7516,474), (234,419), (26809,459), (21380,426), (7508,328), (54322,512)] (by decide +kernel)
private theorem r60497 : OptReplay.Span certDb 60497 60498 :=
  OptReplay.advanceRup certDb 60497 [(36069,305), (32084,321), (41724,369), (42256,442), (7522,498), (22942,512)] (by decide +kernel)
private theorem r60498 : OptReplay.Span certDb 60498 60499 :=
  OptReplay.advanceRup certDb 60498 [(23491,443), (25628,483), (7500,312), (7518,352), (56681,512)] (by decide +kernel)
private theorem r60499 : OptReplay.Span certDb 60499 60500 :=
  OptReplay.advanceRup certDb 60499 [(60498,499), (7522,368), (60495,443), (429,377), (57733,313), (7500,512)] (by decide +kernel)
private theorem r60500 : OptReplay.Span certDb 60500 60501 :=
  OptReplay.advanceRup certDb 60500 [(7522,368), (60495,443), (31122,377), (7500,312), (57733,512)] (by decide +kernel)
private theorem r60501 : OptReplay.Span certDb 60501 60502 :=
  OptReplay.advanceRup certDb 60501 [(528,331), (45649,451), (21381,402), (46540,395), (21378,258), (652,339), (42036,275), (4361,355), (29655,306), (7510,336), (56327,346), (4062,371), (4888,283), (7476,280), (60497,329), (7508,458), (60499,361), (60500,498), (23491,443), (100,491), (7500,312), (14123,320), (5050,512)] (by decide +kernel)
private theorem r60502 : OptReplay.Span certDb 60502 60503 :=
  OptReplay.advanceRup certDb 60502 [(7500,442), (48700,353), (52750,370), (476,275), (475,355), (52752,427), (7518,482), (21380,418), (2617,512)] (by decide +kernel)
private theorem r60503 : OptReplay.Span certDb 60503 60504 :=
  OptReplay.advanceRup certDb 60503 [(528,331), (45649,451), (21381,402), (46540,395), (7500,442), (22942,499), (60502,337), (7510,338), (4349,355), (4387,323), (28504,371), (7522,368), (36496,329), (36493,353), (7508,458), (7518,482), (2608,512)] (by decide +kernel)
private theorem r60504 : OptReplay.Span certDb 60504 60505 :=
  OptReplay.advanceRup certDb 60504 [(34562,321), (35985,377), (25752,265), (4086,361), (56825,353), (14127,506), (14123,490), (7518,482), (22389,458), (148,512)] (by decide +kernel)
private theorem r60505 : OptReplay.Span certDb 60505 60506 :=
  OptReplay.advanceRup certDb 60505 [(21389,280), (57269,345), (582,353), (446,377), (7516,474), (7518,482), (14127,506), (32168,512)] (by decide +kernel)
private theorem r60506 : OptReplay.Span certDb 60506 60507 :=
  OptReplay.advanceRup certDb 60506 [(528,331), (45649,451), (30139,282), (4369,347), (4349,355), (4387,323), (5036,275), (28504,371), (52751,337), (60505,304), (35985,377), (25752,265), (56825,353), (60504,369), (14127,506), (7518,482), (7522,498), (28597,418), (102,512)] (by decide +kernel)
private theorem r60507 : OptReplay.Span certDb 60507 60508 :=
  OptReplay.advanceRup certDb 60507 [(1752,401), (59735,481), (37386,473), (1638,497), (34723,465), (67,441), (1751,409), (47083,457), (358,385), (168,489), (42620,417), (60442,315), (60469,467), (60496,362), (60501,256), (60503,312), (60506,339), (7510,336), (52751,274), (5061,281), (60458,283), (7476,512)] (by decide +kernel)
private theorem r60508 : OptReplay.Span certDb 60508 60509 :=
  OptReplay.advanceRup certDb 60508 [(43561,461), (56221,501), (1248,74), (1263,114), (6666,512)] (by decide +kernel)
private theorem r60509 : OptReplay.Span certDb 60509 60510 :=
  OptReplay.advanceRup certDb 60509 [(7542,404), (32745,428), (18012,512)] (by decide +kernel)
private theorem r60510 : OptReplay.Span certDb 60510 60511 :=
  OptReplay.advanceRup certDb 60510 [(46573,55), (56039,95), (20463,87), (49480,23), (55739,63), (56697,512)] (by decide +kernel)
private theorem r60511 : OptReplay.Span certDb 60511 60512 :=
  OptReplay.advanceRup certDb 60511 [(547,335), (24432,382), (450,375), (38709,270), (39423,351), (36668,303), (7342,118), (7333,94), (7305,46), (6531,512)] (by decide +kernel)
private theorem r60512 : OptReplay.Span certDb 60512 60513 :=
  OptReplay.advanceRup certDb 60512 [(25132,421), (224,413), (22765,437), (1239,34), (1236,26), (57153,469), (22407,428), (56110,99), (6676,115), (1208,51), (33999,501), (1263,512)] (by decide +kernel)
private theorem r60513 : OptReplay.Span certDb 60513 60514 :=
  OptReplay.advanceRup certDb 60513 [(55942,19), (55859,3), (56110,99), (50363,75), (57257,106), (50469,34), (1248,460), (57012,512)] (by decide +kernel)
private theorem r60514 : OptReplay.Span certDb 60514 60515 :=
  OptReplay.advanceRup certDb 60514 [(45655,467), (1251,82), (55859,3), (57488,123), (56861,51), (31686,67), (18016,43), (60513,27), (7270,98), (1236,412), (57980,107), (35907,461), (56069,437), (1248,74), (7562,428), (26022,115), (34477,512)] (by decide +kernel)
private theorem r60515 : OptReplay.Span certDb 60515 60516 :=
  OptReplay.advanceRup certDb 60515 [(46560,95), (25334,87), (7333,350), (7328,342), (584,512)] (by decide +kernel)
private theorem r60516 : OptReplay.Span certDb 60516 60517 :=
  OptReplay.advanceRup certDb 60516 [(56061,63), (58821,126), (35793,512)] (by decide +kernel)
private theorem r60517 : OptReplay.Span certDb 60517 60518 :=
  OptReplay.advanceRup certDb 60517 [(55980,279), (584,351), (23500,383), (7333,94), (46560,15), (46555,71), (7278,270), (33856,295), (60404,303), (23538,367), (28378,103), (13969,62), (7305,46), (24116,79), (52846,512)] (by decide +kernel)
private theorem r60518 : OptReplay.Span certDb 60518 60519 :=
  OptReplay.advanceRup certDb 60518 [(1086,119), (34439,30), (56575,512)] (by decide +kernel)
private theorem r60519 : OptReplay.Span certDb 60519 60520 :=
  OptReplay.advanceRup certDb 60519 [(60516,7), (27462,23), (1172,47), (60518,71), (52837,95), (7319,326), (7333,350), (46561,271), (589,295), (13942,512)] (by decide +kernel)
private theorem r60520 : OptReplay.Span certDb 60520 60521 :=
  OptReplay.advanceRup certDb 60520 [(37347,15), (46559,95), (7278,270), (7333,350), (38059,302), (46557,512)] (by decide +kernel)
private theorem r60521 : OptReplay.Span certDb 60521 60522 :=
  OptReplay.advanceRup certDb 60521 [(584,351), (55980,279), (7333,94), (46560,15), (34619,119), (13954,512)] (by decide +kernel)
private theorem r60522 : OptReplay.Span certDb 60522 60523 :=
  OptReplay.advanceRup certDb 60522 [(7278,270), (13954,118), (46561,351), (33856,295), (28360,512)] (by decide +kernel)
private theorem r60523 : OptReplay.Span certDb 60523 60524 :=
  OptReplay.advanceRup certDb 60523 [(60516,7), (1086,119), (27462,23), (60518,71), (52837,95), (7319,326), (7333,350), (584,343), (38692,335), (13990,382), (32529,286), (33723,512)] (by decide +kernel)
private theorem r60524 : OptReplay.Span certDb 60524 60525 :=
  OptReplay.advanceRup certDb 60524 [(55980,279), (1081,119), (44587,111), (46575,63), (13954,366), (13979,302), (4218,512)] (by decide +kernel)
private theorem r60525 : OptReplay.Span certDb 60525 60526 :=
  OptReplay.advanceRup certDb 60525 [(584,351), (23500,383), (7333,94), (46560,15), (46555,71), (60524,103), (7336,358), (24430,295), (504,367), (4525,303), (13969,62), (7339,110), (7305,46), (44270,512)] (by decide +kernel)
private theorem r60526 : OptReplay.Span certDb 60526 60527 :=
  OptReplay.advanceRup certDb 60526 [(1236,412), (156,443), (51650,509), (45655,467), (43194,35), (56094,122), (1239,420), (40348,492), (47986,445), (1245,58), (6669,115), (6444,75), (57785,512)] (by decide +kernel)
private theorem r60527 : OptReplay.Span certDb 60527 60528 :=
  OptReplay.advanceRup certDb 60527 [(7319,70), (13944,6), (45746,512)] (by decide +kernel)
private theorem r60528 : OptReplay.Span certDb 60528 60529 :=
  OptReplay.advanceRup certDb 60528 [(4217,367), (60521,512)] (by decide +kernel)
private theorem r60529 : OptReplay.Span certDb 60529 60530 :=
  OptReplay.advanceRup certDb 60529 [(46560,15), (34619,119), (13954,512)] (by decide +kernel)
private theorem r60530 : OptReplay.Span certDb 60530 60531 :=
  OptReplay.advanceRup certDb 60530 [(56062,103), (38791,15), (24611,95), (7336,358), (7278,270), (7333,350), (39422,512)] (by decide +kernel)
private theorem r60531 : OptReplay.Span certDb 60531 60532 :=
  OptReplay.advanceRup certDb 60531 [(37117,63), (1246,188), (52308,253), (46560,15), (47012,213), (43544,157), (828,237), (838,181), (56764,165), (6173,173), (991,197), (53388,512)] (by decide +kernel)
private theorem r60532 : OptReplay.Span certDb 60532 60533 :=
  OptReplay.advanceRup certDb 60532 [(49959,143), (14028,222), (34409,239), (918,207), (33816,512)] (by decide +kernel)
private theorem r60533 : OptReplay.Span certDb 60533 60534 :=
  OptReplay.advanceRup certDb 60533 [(47180,207), (814,151), (54837,512)] (by decide +kernel)
private theorem r60534 : OptReplay.Span certDb 60534 60535 :=
  OptReplay.advanceRup certDb 60534 [(1237,158), (56703,63), (57615,221), (43516,238), (828,237), (838,181), (50214,204), (56916,214), (5696,173), (60531,190), (49928,175), (55850,197), (56115,143), (47608,167), (41292,512)] (by decide +kernel)
private theorem r60535 : OptReplay.Span certDb 60535 60536 :=
  OptReplay.advanceRup certDb 60535 [(899,205), (905,133), (7415,200), (7346,128), (48511,512)] (by decide +kernel)
private theorem r60536 : OptReplay.Span certDb 60536 60537 :=
  OptReplay.advanceRup certDb 60536 [(7336,358), (56204,15), (48031,271), (7278,512)] (by decide +kernel)
private theorem r60537 : OptReplay.Span certDb 60537 60538 :=
  OptReplay.advanceRup certDb 60537 [(60516,7), (1172,47), (60518,71), (7305,302), (7319,326), (60536,102), (44587,111), (7339,366), (512,271), (4218,343), (56353,295), (13942,512)] (by decide +kernel)
private theorem r60538 : OptReplay.Span certDb 60538 60539 :=
  OptReplay.advanceRup certDb 60538 [(55980,279), (504,367), (4525,303), (7339,110), (7305,46), (56025,15), (23493,6), (13954,118), (37852,512)] (by decide +kernel)
private theorem r60539 : OptReplay.Span certDb 60539 60540 :=
  OptReplay.advanceRup certDb 60539 [(35467,23), (7288,62), (47370,215), (42023,47), (1237,158), (47425,167), (1240,164), (837,181), (57245,149), (7374,188), (58901,239), (52308,253), (1008,173), (37313,512)] (by decide +kernel)
private theorem r60540 : OptReplay.Span certDb 60540 60541 :=
  OptReplay.advanceRup certDb 60540 [(33776,205), (7321,102), (53463,238), (51623,229), (42038,151), (17273,173), (51584,512)] (by decide +kernel)
private theorem r60541 : OptReplay.Span certDb 60541 60542 :=
  OptReplay.advanceRup certDb 60541 [(35356,173), (47012,213), (43539,157), (45968,207), (1237,158), (1249,204), (33778,236), (56055,181), (33777,151), (8886,512)] (by decide +kernel)
private theorem r60542 : OptReplay.Span certDb 60542 60543 :=
  OptReplay.advanceRup certDb 60542 [(34911,343), (55476,383), (13990,512)] (by decide +kernel)
private theorem r60543 : OptReplay.Span certDb 60543 60544 :=
  OptReplay.advanceRup certDb 60543 [(7339,110), (46555,71), (46560,15), (13954,118), (28359,23), (38055,47), (6526,63), (16551,326), (16612,382), (36699,512)] (by decide +kernel)
private theorem r60544 : OptReplay.Span certDb 60544 60545 :=
  OptReplay.advanceRup certDb 60544 [(7336,358), (57292,318), (7312,54), (46555,71), (24881,375), (4530,295), (50072,62), (16593,118), (23559,78), (56730,512)] (by decide +kernel)
private theorem r60545 : OptReplay.Span certDb 60545 60546 :=
  OptReplay.advanceRup certDb 60545 [(7267,6), (46573,103), (7336,358), (46555,71), (46560,15), (7328,342), (7339,110), (28359,23), (60543,302), (16551,326), (25743,375), (57133,512)] (by decide +kernel)
private theorem r60546 : OptReplay.Span certDb 60546 60547 :=
  OptReplay.advanceRup certDb 60546 [(47012,213), (1009,189), (55898,221), (60378,228), (39211,253), (1019,181), (57727,512)] (by decide +kernel)
private theorem r60547 : OptReplay.Span certDb 60547 60548 :=
  OptReplay.advanceRup certDb 60547 [(1178,75), (18016,59), (46260,35), (1248,460), (1245,444), (48112,512)] (by decide +kernel)
private theorem r60548 : OptReplay.Span certDb 60548 60549 :=
  OptReplay.advanceRup certDb 60548 [(47986,493), (38742,114), (38611,512)] (by decide +kernel)
private theorem r60549 : OptReplay.Span certDb 60549 60550 :=
  OptReplay.advanceRup certDb 60549 [(46560,15), (34505,6), (45746,71), (7319,326), (32420,263), (46257,279), (22897,382), (38967,367), (35487,359), (25941,303), (13954,118), (7305,46), (6531,512)] (by decide +kernel)
private theorem r60550 : OptReplay.Span certDb 60550 60551 :=
  OptReplay.advanceRup certDb 60550 [(46560,15), (44270,63), (6531,119), (13969,294), (13954,278), (56415,334), (46587,512)] (by decide +kernel)
private theorem r60551 : OptReplay.Span certDb 60551 60552 :=
  OptReplay.advanceRup certDb 60551 [(46560,15), (7339,110), (60550,47), (7305,302), (44736,279), (41989,295), (13954,118), (13969,62), (6473,79), (23559,512)] (by decide +kernel)
private theorem r60552 : OptReplay.Span certDb 60552 60553 :=
  OptReplay.advanceRup certDb 60552 [(7438,240), (1264,246), (854,137), (53444,143), (7360,512)] (by decide +kernel)
private theorem r60553 : OptReplay.Span certDb 60553 60554 :=
  OptReplay.advanceRup certDb 60553 [(55922,255), (48822,175), (56115,191), (46578,239), (7399,512)] (by decide +kernel)
private theorem r60554 : OptReplay.Span certDb 60554 60555 :=
  OptReplay.advanceRup certDb 60554 [(48832,188), (50237,173), (47069,237), (33431,150), (57765,239), (1261,512)] (by decide +kernel)
private theorem r60555 : OptReplay.Span certDb 60555 60556 :=
  OptReplay.advanceRup certDb 60555 [(38353,127), (38791,15), (56062,103), (28772,111), (6538,119), (25993,512)] (by decide +kernel)
private theorem r60556 : OptReplay.Span certDb 60556 60557 :=
  OptReplay.advanceRup certDb 60556 [(56627,327), (23539,287), (663,335), (13956,512)] (by decide +kernel)

theorem solution : OptReplay.Span certDb 57997 60557 :=
  (OptReplay.join certDb 57997 59277 60557 (OptReplay.join certDb 57997 58637 59277 (OptReplay.join certDb 57997 58317 58637 (OptReplay.join certDb 57997 58157 58317 (OptReplay.join certDb 57997 58077 58157 (OptReplay.join certDb 57997 58037 58077 (OptReplay.join certDb 57997 58017 58037 (OptReplay.join certDb 57997 58007 58017 (OptReplay.join certDb 57997 58002 58007 (OptReplay.join certDb 57997 57999 58002 (OptReplay.join certDb 57997 57998 57999 r57997 r57998) (OptReplay.join certDb 57999 58000 58002 r57999 (OptReplay.join certDb 58000 58001 58002 r58000 r58001))) (OptReplay.join certDb 58002 58004 58007 (OptReplay.join certDb 58002 58003 58004 r58002 r58003) (OptReplay.join certDb 58004 58005 58007 r58004 (OptReplay.join certDb 58005 58006 58007 r58005 r58006)))) (OptReplay.join certDb 58007 58012 58017 (OptReplay.join certDb 58007 58009 58012 (OptReplay.join certDb 58007 58008 58009 r58007 r58008) (OptReplay.join certDb 58009 58010 58012 r58009 (OptReplay.join certDb 58010 58011 58012 r58010 r58011))) (OptReplay.join certDb 58012 58014 58017 (OptReplay.join certDb 58012 58013 58014 r58012 r58013) (OptReplay.join certDb 58014 58015 58017 r58014 (OptReplay.join certDb 58015 58016 58017 r58015 r58016))))) (OptReplay.join certDb 58017 58027 58037 (OptReplay.join certDb 58017 58022 58027 (OptReplay.join certDb 58017 58019 58022 (OptReplay.join certDb 58017 58018 58019 r58017 r58018) (OptReplay.join certDb 58019 58020 58022 r58019 (OptReplay.join certDb 58020 58021 58022 r58020 r58021))) (OptReplay.join certDb 58022 58024 58027 (OptReplay.join certDb 58022 58023 58024 r58022 r58023) (OptReplay.join certDb 58024 58025 58027 r58024 (OptReplay.join certDb 58025 58026 58027 r58025 r58026)))) (OptReplay.join certDb 58027 58032 58037 (OptReplay.join certDb 58027 58029 58032 (OptReplay.join certDb 58027 58028 58029 r58027 r58028) (OptReplay.join certDb 58029 58030 58032 r58029 (OptReplay.join certDb 58030 58031 58032 r58030 r58031))) (OptReplay.join certDb 58032 58034 58037 (OptReplay.join certDb 58032 58033 58034 r58032 r58033) (OptReplay.join certDb 58034 58035 58037 r58034 (OptReplay.join certDb 58035 58036 58037 r58035 r58036)))))) (OptReplay.join certDb 58037 58057 58077 (OptReplay.join certDb 58037 58047 58057 (OptReplay.join certDb 58037 58042 58047 (OptReplay.join certDb 58037 58039 58042 (OptReplay.join certDb 58037 58038 58039 r58037 r58038) (OptReplay.join certDb 58039 58040 58042 r58039 (OptReplay.join certDb 58040 58041 58042 r58040 r58041))) (OptReplay.join certDb 58042 58044 58047 (OptReplay.join certDb 58042 58043 58044 r58042 r58043) (OptReplay.join certDb 58044 58045 58047 r58044 (OptReplay.join certDb 58045 58046 58047 r58045 r58046)))) (OptReplay.join certDb 58047 58052 58057 (OptReplay.join certDb 58047 58049 58052 (OptReplay.join certDb 58047 58048 58049 r58047 r58048) (OptReplay.join certDb 58049 58050 58052 r58049 (OptReplay.join certDb 58050 58051 58052 r58050 r58051))) (OptReplay.join certDb 58052 58054 58057 (OptReplay.join certDb 58052 58053 58054 r58052 r58053) (OptReplay.join certDb 58054 58055 58057 r58054 (OptReplay.join certDb 58055 58056 58057 r58055 r58056))))) (OptReplay.join certDb 58057 58067 58077 (OptReplay.join certDb 58057 58062 58067 (OptReplay.join certDb 58057 58059 58062 (OptReplay.join certDb 58057 58058 58059 r58057 r58058) (OptReplay.join certDb 58059 58060 58062 r58059 (OptReplay.join certDb 58060 58061 58062 r58060 r58061))) (OptReplay.join certDb 58062 58064 58067 (OptReplay.join certDb 58062 58063 58064 r58062 r58063) (OptReplay.join certDb 58064 58065 58067 r58064 (OptReplay.join certDb 58065 58066 58067 r58065 r58066)))) (OptReplay.join certDb 58067 58072 58077 (OptReplay.join certDb 58067 58069 58072 (OptReplay.join certDb 58067 58068 58069 r58067 r58068) (OptReplay.join certDb 58069 58070 58072 r58069 (OptReplay.join certDb 58070 58071 58072 r58070 r58071))) (OptReplay.join certDb 58072 58074 58077 (OptReplay.join certDb 58072 58073 58074 r58072 r58073) (OptReplay.join certDb 58074 58075 58077 r58074 (OptReplay.join certDb 58075 58076 58077 r58075 r58076))))))) (OptReplay.join certDb 58077 58117 58157 (OptReplay.join certDb 58077 58097 58117 (OptReplay.join certDb 58077 58087 58097 (OptReplay.join certDb 58077 58082 58087 (OptReplay.join certDb 58077 58079 58082 (OptReplay.join certDb 58077 58078 58079 r58077 r58078) (OptReplay.join certDb 58079 58080 58082 r58079 (OptReplay.join certDb 58080 58081 58082 r58080 r58081))) (OptReplay.join certDb 58082 58084 58087 (OptReplay.join certDb 58082 58083 58084 r58082 r58083) (OptReplay.join certDb 58084 58085 58087 r58084 (OptReplay.join certDb 58085 58086 58087 r58085 r58086)))) (OptReplay.join certDb 58087 58092 58097 (OptReplay.join certDb 58087 58089 58092 (OptReplay.join certDb 58087 58088 58089 r58087 r58088) (OptReplay.join certDb 58089 58090 58092 r58089 (OptReplay.join certDb 58090 58091 58092 r58090 r58091))) (OptReplay.join certDb 58092 58094 58097 (OptReplay.join certDb 58092 58093 58094 r58092 r58093) (OptReplay.join certDb 58094 58095 58097 r58094 (OptReplay.join certDb 58095 58096 58097 r58095 r58096))))) (OptReplay.join certDb 58097 58107 58117 (OptReplay.join certDb 58097 58102 58107 (OptReplay.join certDb 58097 58099 58102 (OptReplay.join certDb 58097 58098 58099 r58097 r58098) (OptReplay.join certDb 58099 58100 58102 r58099 (OptReplay.join certDb 58100 58101 58102 r58100 r58101))) (OptReplay.join certDb 58102 58104 58107 (OptReplay.join certDb 58102 58103 58104 r58102 r58103) (OptReplay.join certDb 58104 58105 58107 r58104 (OptReplay.join certDb 58105 58106 58107 r58105 r58106)))) (OptReplay.join certDb 58107 58112 58117 (OptReplay.join certDb 58107 58109 58112 (OptReplay.join certDb 58107 58108 58109 r58107 r58108) (OptReplay.join certDb 58109 58110 58112 r58109 (OptReplay.join certDb 58110 58111 58112 r58110 r58111))) (OptReplay.join certDb 58112 58114 58117 (OptReplay.join certDb 58112 58113 58114 r58112 r58113) (OptReplay.join certDb 58114 58115 58117 r58114 (OptReplay.join certDb 58115 58116 58117 r58115 r58116)))))) (OptReplay.join certDb 58117 58137 58157 (OptReplay.join certDb 58117 58127 58137 (OptReplay.join certDb 58117 58122 58127 (OptReplay.join certDb 58117 58119 58122 (OptReplay.join certDb 58117 58118 58119 r58117 r58118) (OptReplay.join certDb 58119 58120 58122 r58119 (OptReplay.join certDb 58120 58121 58122 r58120 r58121))) (OptReplay.join certDb 58122 58124 58127 (OptReplay.join certDb 58122 58123 58124 r58122 r58123) (OptReplay.join certDb 58124 58125 58127 r58124 (OptReplay.join certDb 58125 58126 58127 r58125 r58126)))) (OptReplay.join certDb 58127 58132 58137 (OptReplay.join certDb 58127 58129 58132 (OptReplay.join certDb 58127 58128 58129 r58127 r58128) (OptReplay.join certDb 58129 58130 58132 r58129 (OptReplay.join certDb 58130 58131 58132 r58130 r58131))) (OptReplay.join certDb 58132 58134 58137 (OptReplay.join certDb 58132 58133 58134 r58132 r58133) (OptReplay.join certDb 58134 58135 58137 r58134 (OptReplay.join certDb 58135 58136 58137 r58135 r58136))))) (OptReplay.join certDb 58137 58147 58157 (OptReplay.join certDb 58137 58142 58147 (OptReplay.join certDb 58137 58139 58142 (OptReplay.join certDb 58137 58138 58139 r58137 r58138) (OptReplay.join certDb 58139 58140 58142 r58139 (OptReplay.join certDb 58140 58141 58142 r58140 r58141))) (OptReplay.join certDb 58142 58144 58147 (OptReplay.join certDb 58142 58143 58144 r58142 r58143) (OptReplay.join certDb 58144 58145 58147 r58144 (OptReplay.join certDb 58145 58146 58147 r58145 r58146)))) (OptReplay.join certDb 58147 58152 58157 (OptReplay.join certDb 58147 58149 58152 (OptReplay.join certDb 58147 58148 58149 r58147 r58148) (OptReplay.join certDb 58149 58150 58152 r58149 (OptReplay.join certDb 58150 58151 58152 r58150 r58151))) (OptReplay.join certDb 58152 58154 58157 (OptReplay.join certDb 58152 58153 58154 r58152 r58153) (OptReplay.join certDb 58154 58155 58157 r58154 (OptReplay.join certDb 58155 58156 58157 r58155 r58156)))))))) (OptReplay.join certDb 58157 58237 58317 (OptReplay.join certDb 58157 58197 58237 (OptReplay.join certDb 58157 58177 58197 (OptReplay.join certDb 58157 58167 58177 (OptReplay.join certDb 58157 58162 58167 (OptReplay.join certDb 58157 58159 58162 (OptReplay.join certDb 58157 58158 58159 r58157 r58158) (OptReplay.join certDb 58159 58160 58162 r58159 (OptReplay.join certDb 58160 58161 58162 r58160 r58161))) (OptReplay.join certDb 58162 58164 58167 (OptReplay.join certDb 58162 58163 58164 r58162 r58163) (OptReplay.join certDb 58164 58165 58167 r58164 (OptReplay.join certDb 58165 58166 58167 r58165 r58166)))) (OptReplay.join certDb 58167 58172 58177 (OptReplay.join certDb 58167 58169 58172 (OptReplay.join certDb 58167 58168 58169 r58167 r58168) (OptReplay.join certDb 58169 58170 58172 r58169 (OptReplay.join certDb 58170 58171 58172 r58170 r58171))) (OptReplay.join certDb 58172 58174 58177 (OptReplay.join certDb 58172 58173 58174 r58172 r58173) (OptReplay.join certDb 58174 58175 58177 r58174 (OptReplay.join certDb 58175 58176 58177 r58175 r58176))))) (OptReplay.join certDb 58177 58187 58197 (OptReplay.join certDb 58177 58182 58187 (OptReplay.join certDb 58177 58179 58182 (OptReplay.join certDb 58177 58178 58179 r58177 r58178) (OptReplay.join certDb 58179 58180 58182 r58179 (OptReplay.join certDb 58180 58181 58182 r58180 r58181))) (OptReplay.join certDb 58182 58184 58187 (OptReplay.join certDb 58182 58183 58184 r58182 r58183) (OptReplay.join certDb 58184 58185 58187 r58184 (OptReplay.join certDb 58185 58186 58187 r58185 r58186)))) (OptReplay.join certDb 58187 58192 58197 (OptReplay.join certDb 58187 58189 58192 (OptReplay.join certDb 58187 58188 58189 r58187 r58188) (OptReplay.join certDb 58189 58190 58192 r58189 (OptReplay.join certDb 58190 58191 58192 r58190 r58191))) (OptReplay.join certDb 58192 58194 58197 (OptReplay.join certDb 58192 58193 58194 r58192 r58193) (OptReplay.join certDb 58194 58195 58197 r58194 (OptReplay.join certDb 58195 58196 58197 r58195 r58196)))))) (OptReplay.join certDb 58197 58217 58237 (OptReplay.join certDb 58197 58207 58217 (OptReplay.join certDb 58197 58202 58207 (OptReplay.join certDb 58197 58199 58202 (OptReplay.join certDb 58197 58198 58199 r58197 r58198) (OptReplay.join certDb 58199 58200 58202 r58199 (OptReplay.join certDb 58200 58201 58202 r58200 r58201))) (OptReplay.join certDb 58202 58204 58207 (OptReplay.join certDb 58202 58203 58204 r58202 r58203) (OptReplay.join certDb 58204 58205 58207 r58204 (OptReplay.join certDb 58205 58206 58207 r58205 r58206)))) (OptReplay.join certDb 58207 58212 58217 (OptReplay.join certDb 58207 58209 58212 (OptReplay.join certDb 58207 58208 58209 r58207 r58208) (OptReplay.join certDb 58209 58210 58212 r58209 (OptReplay.join certDb 58210 58211 58212 r58210 r58211))) (OptReplay.join certDb 58212 58214 58217 (OptReplay.join certDb 58212 58213 58214 r58212 r58213) (OptReplay.join certDb 58214 58215 58217 r58214 (OptReplay.join certDb 58215 58216 58217 r58215 r58216))))) (OptReplay.join certDb 58217 58227 58237 (OptReplay.join certDb 58217 58222 58227 (OptReplay.join certDb 58217 58219 58222 (OptReplay.join certDb 58217 58218 58219 r58217 r58218) (OptReplay.join certDb 58219 58220 58222 r58219 (OptReplay.join certDb 58220 58221 58222 r58220 r58221))) (OptReplay.join certDb 58222 58224 58227 (OptReplay.join certDb 58222 58223 58224 r58222 r58223) (OptReplay.join certDb 58224 58225 58227 r58224 (OptReplay.join certDb 58225 58226 58227 r58225 r58226)))) (OptReplay.join certDb 58227 58232 58237 (OptReplay.join certDb 58227 58229 58232 (OptReplay.join certDb 58227 58228 58229 r58227 r58228) (OptReplay.join certDb 58229 58230 58232 r58229 (OptReplay.join certDb 58230 58231 58232 r58230 r58231))) (OptReplay.join certDb 58232 58234 58237 (OptReplay.join certDb 58232 58233 58234 r58232 r58233) (OptReplay.join certDb 58234 58235 58237 r58234 (OptReplay.join certDb 58235 58236 58237 r58235 r58236))))))) (OptReplay.join certDb 58237 58277 58317 (OptReplay.join certDb 58237 58257 58277 (OptReplay.join certDb 58237 58247 58257 (OptReplay.join certDb 58237 58242 58247 (OptReplay.join certDb 58237 58239 58242 (OptReplay.join certDb 58237 58238 58239 r58237 r58238) (OptReplay.join certDb 58239 58240 58242 r58239 (OptReplay.join certDb 58240 58241 58242 r58240 r58241))) (OptReplay.join certDb 58242 58244 58247 (OptReplay.join certDb 58242 58243 58244 r58242 r58243) (OptReplay.join certDb 58244 58245 58247 r58244 (OptReplay.join certDb 58245 58246 58247 r58245 r58246)))) (OptReplay.join certDb 58247 58252 58257 (OptReplay.join certDb 58247 58249 58252 (OptReplay.join certDb 58247 58248 58249 r58247 r58248) (OptReplay.join certDb 58249 58250 58252 r58249 (OptReplay.join certDb 58250 58251 58252 r58250 r58251))) (OptReplay.join certDb 58252 58254 58257 (OptReplay.join certDb 58252 58253 58254 r58252 r58253) (OptReplay.join certDb 58254 58255 58257 r58254 (OptReplay.join certDb 58255 58256 58257 r58255 r58256))))) (OptReplay.join certDb 58257 58267 58277 (OptReplay.join certDb 58257 58262 58267 (OptReplay.join certDb 58257 58259 58262 (OptReplay.join certDb 58257 58258 58259 r58257 r58258) (OptReplay.join certDb 58259 58260 58262 r58259 (OptReplay.join certDb 58260 58261 58262 r58260 r58261))) (OptReplay.join certDb 58262 58264 58267 (OptReplay.join certDb 58262 58263 58264 r58262 r58263) (OptReplay.join certDb 58264 58265 58267 r58264 (OptReplay.join certDb 58265 58266 58267 r58265 r58266)))) (OptReplay.join certDb 58267 58272 58277 (OptReplay.join certDb 58267 58269 58272 (OptReplay.join certDb 58267 58268 58269 r58267 r58268) (OptReplay.join certDb 58269 58270 58272 r58269 (OptReplay.join certDb 58270 58271 58272 r58270 r58271))) (OptReplay.join certDb 58272 58274 58277 (OptReplay.join certDb 58272 58273 58274 r58272 r58273) (OptReplay.join certDb 58274 58275 58277 r58274 (OptReplay.join certDb 58275 58276 58277 r58275 r58276)))))) (OptReplay.join certDb 58277 58297 58317 (OptReplay.join certDb 58277 58287 58297 (OptReplay.join certDb 58277 58282 58287 (OptReplay.join certDb 58277 58279 58282 (OptReplay.join certDb 58277 58278 58279 r58277 r58278) (OptReplay.join certDb 58279 58280 58282 r58279 (OptReplay.join certDb 58280 58281 58282 r58280 r58281))) (OptReplay.join certDb 58282 58284 58287 (OptReplay.join certDb 58282 58283 58284 r58282 r58283) (OptReplay.join certDb 58284 58285 58287 r58284 (OptReplay.join certDb 58285 58286 58287 r58285 r58286)))) (OptReplay.join certDb 58287 58292 58297 (OptReplay.join certDb 58287 58289 58292 (OptReplay.join certDb 58287 58288 58289 r58287 r58288) (OptReplay.join certDb 58289 58290 58292 r58289 (OptReplay.join certDb 58290 58291 58292 r58290 r58291))) (OptReplay.join certDb 58292 58294 58297 (OptReplay.join certDb 58292 58293 58294 r58292 r58293) (OptReplay.join certDb 58294 58295 58297 r58294 (OptReplay.join certDb 58295 58296 58297 r58295 r58296))))) (OptReplay.join certDb 58297 58307 58317 (OptReplay.join certDb 58297 58302 58307 (OptReplay.join certDb 58297 58299 58302 (OptReplay.join certDb 58297 58298 58299 r58297 r58298) (OptReplay.join certDb 58299 58300 58302 r58299 (OptReplay.join certDb 58300 58301 58302 r58300 r58301))) (OptReplay.join certDb 58302 58304 58307 (OptReplay.join certDb 58302 58303 58304 r58302 r58303) (OptReplay.join certDb 58304 58305 58307 r58304 (OptReplay.join certDb 58305 58306 58307 r58305 r58306)))) (OptReplay.join certDb 58307 58312 58317 (OptReplay.join certDb 58307 58309 58312 (OptReplay.join certDb 58307 58308 58309 r58307 r58308) (OptReplay.join certDb 58309 58310 58312 r58309 (OptReplay.join certDb 58310 58311 58312 r58310 r58311))) (OptReplay.join certDb 58312 58314 58317 (OptReplay.join certDb 58312 58313 58314 r58312 r58313) (OptReplay.join certDb 58314 58315 58317 r58314 (OptReplay.join certDb 58315 58316 58317 r58315 r58316))))))))) (OptReplay.join certDb 58317 58477 58637 (OptReplay.join certDb 58317 58397 58477 (OptReplay.join certDb 58317 58357 58397 (OptReplay.join certDb 58317 58337 58357 (OptReplay.join certDb 58317 58327 58337 (OptReplay.join certDb 58317 58322 58327 (OptReplay.join certDb 58317 58319 58322 (OptReplay.join certDb 58317 58318 58319 r58317 r58318) (OptReplay.join certDb 58319 58320 58322 r58319 (OptReplay.join certDb 58320 58321 58322 r58320 r58321))) (OptReplay.join certDb 58322 58324 58327 (OptReplay.join certDb 58322 58323 58324 r58322 r58323) (OptReplay.join certDb 58324 58325 58327 r58324 (OptReplay.join certDb 58325 58326 58327 r58325 r58326)))) (OptReplay.join certDb 58327 58332 58337 (OptReplay.join certDb 58327 58329 58332 (OptReplay.join certDb 58327 58328 58329 r58327 r58328) (OptReplay.join certDb 58329 58330 58332 r58329 (OptReplay.join certDb 58330 58331 58332 r58330 r58331))) (OptReplay.join certDb 58332 58334 58337 (OptReplay.join certDb 58332 58333 58334 r58332 r58333) (OptReplay.join certDb 58334 58335 58337 r58334 (OptReplay.join certDb 58335 58336 58337 r58335 r58336))))) (OptReplay.join certDb 58337 58347 58357 (OptReplay.join certDb 58337 58342 58347 (OptReplay.join certDb 58337 58339 58342 (OptReplay.join certDb 58337 58338 58339 r58337 r58338) (OptReplay.join certDb 58339 58340 58342 r58339 (OptReplay.join certDb 58340 58341 58342 r58340 r58341))) (OptReplay.join certDb 58342 58344 58347 (OptReplay.join certDb 58342 58343 58344 r58342 r58343) (OptReplay.join certDb 58344 58345 58347 r58344 (OptReplay.join certDb 58345 58346 58347 r58345 r58346)))) (OptReplay.join certDb 58347 58352 58357 (OptReplay.join certDb 58347 58349 58352 (OptReplay.join certDb 58347 58348 58349 r58347 r58348) (OptReplay.join certDb 58349 58350 58352 r58349 (OptReplay.join certDb 58350 58351 58352 r58350 r58351))) (OptReplay.join certDb 58352 58354 58357 (OptReplay.join certDb 58352 58353 58354 r58352 r58353) (OptReplay.join certDb 58354 58355 58357 r58354 (OptReplay.join certDb 58355 58356 58357 r58355 r58356)))))) (OptReplay.join certDb 58357 58377 58397 (OptReplay.join certDb 58357 58367 58377 (OptReplay.join certDb 58357 58362 58367 (OptReplay.join certDb 58357 58359 58362 (OptReplay.join certDb 58357 58358 58359 r58357 r58358) (OptReplay.join certDb 58359 58360 58362 r58359 (OptReplay.join certDb 58360 58361 58362 r58360 r58361))) (OptReplay.join certDb 58362 58364 58367 (OptReplay.join certDb 58362 58363 58364 r58362 r58363) (OptReplay.join certDb 58364 58365 58367 r58364 (OptReplay.join certDb 58365 58366 58367 r58365 r58366)))) (OptReplay.join certDb 58367 58372 58377 (OptReplay.join certDb 58367 58369 58372 (OptReplay.join certDb 58367 58368 58369 r58367 r58368) (OptReplay.join certDb 58369 58370 58372 r58369 (OptReplay.join certDb 58370 58371 58372 r58370 r58371))) (OptReplay.join certDb 58372 58374 58377 (OptReplay.join certDb 58372 58373 58374 r58372 r58373) (OptReplay.join certDb 58374 58375 58377 r58374 (OptReplay.join certDb 58375 58376 58377 r58375 r58376))))) (OptReplay.join certDb 58377 58387 58397 (OptReplay.join certDb 58377 58382 58387 (OptReplay.join certDb 58377 58379 58382 (OptReplay.join certDb 58377 58378 58379 r58377 r58378) (OptReplay.join certDb 58379 58380 58382 r58379 (OptReplay.join certDb 58380 58381 58382 r58380 r58381))) (OptReplay.join certDb 58382 58384 58387 (OptReplay.join certDb 58382 58383 58384 r58382 r58383) (OptReplay.join certDb 58384 58385 58387 r58384 (OptReplay.join certDb 58385 58386 58387 r58385 r58386)))) (OptReplay.join certDb 58387 58392 58397 (OptReplay.join certDb 58387 58389 58392 (OptReplay.join certDb 58387 58388 58389 r58387 r58388) (OptReplay.join certDb 58389 58390 58392 r58389 (OptReplay.join certDb 58390 58391 58392 r58390 r58391))) (OptReplay.join certDb 58392 58394 58397 (OptReplay.join certDb 58392 58393 58394 r58392 r58393) (OptReplay.join certDb 58394 58395 58397 r58394 (OptReplay.join certDb 58395 58396 58397 r58395 r58396))))))) (OptReplay.join certDb 58397 58437 58477 (OptReplay.join certDb 58397 58417 58437 (OptReplay.join certDb 58397 58407 58417 (OptReplay.join certDb 58397 58402 58407 (OptReplay.join certDb 58397 58399 58402 (OptReplay.join certDb 58397 58398 58399 r58397 r58398) (OptReplay.join certDb 58399 58400 58402 r58399 (OptReplay.join certDb 58400 58401 58402 r58400 r58401))) (OptReplay.join certDb 58402 58404 58407 (OptReplay.join certDb 58402 58403 58404 r58402 r58403) (OptReplay.join certDb 58404 58405 58407 r58404 (OptReplay.join certDb 58405 58406 58407 r58405 r58406)))) (OptReplay.join certDb 58407 58412 58417 (OptReplay.join certDb 58407 58409 58412 (OptReplay.join certDb 58407 58408 58409 r58407 r58408) (OptReplay.join certDb 58409 58410 58412 r58409 (OptReplay.join certDb 58410 58411 58412 r58410 r58411))) (OptReplay.join certDb 58412 58414 58417 (OptReplay.join certDb 58412 58413 58414 r58412 r58413) (OptReplay.join certDb 58414 58415 58417 r58414 (OptReplay.join certDb 58415 58416 58417 r58415 r58416))))) (OptReplay.join certDb 58417 58427 58437 (OptReplay.join certDb 58417 58422 58427 (OptReplay.join certDb 58417 58419 58422 (OptReplay.join certDb 58417 58418 58419 r58417 r58418) (OptReplay.join certDb 58419 58420 58422 r58419 (OptReplay.join certDb 58420 58421 58422 r58420 r58421))) (OptReplay.join certDb 58422 58424 58427 (OptReplay.join certDb 58422 58423 58424 r58422 r58423) (OptReplay.join certDb 58424 58425 58427 r58424 (OptReplay.join certDb 58425 58426 58427 r58425 r58426)))) (OptReplay.join certDb 58427 58432 58437 (OptReplay.join certDb 58427 58429 58432 (OptReplay.join certDb 58427 58428 58429 r58427 r58428) (OptReplay.join certDb 58429 58430 58432 r58429 (OptReplay.join certDb 58430 58431 58432 r58430 r58431))) (OptReplay.join certDb 58432 58434 58437 (OptReplay.join certDb 58432 58433 58434 r58432 r58433) (OptReplay.join certDb 58434 58435 58437 r58434 (OptReplay.join certDb 58435 58436 58437 r58435 r58436)))))) (OptReplay.join certDb 58437 58457 58477 (OptReplay.join certDb 58437 58447 58457 (OptReplay.join certDb 58437 58442 58447 (OptReplay.join certDb 58437 58439 58442 (OptReplay.join certDb 58437 58438 58439 r58437 r58438) (OptReplay.join certDb 58439 58440 58442 r58439 (OptReplay.join certDb 58440 58441 58442 r58440 r58441))) (OptReplay.join certDb 58442 58444 58447 (OptReplay.join certDb 58442 58443 58444 r58442 r58443) (OptReplay.join certDb 58444 58445 58447 r58444 (OptReplay.join certDb 58445 58446 58447 r58445 r58446)))) (OptReplay.join certDb 58447 58452 58457 (OptReplay.join certDb 58447 58449 58452 (OptReplay.join certDb 58447 58448 58449 r58447 r58448) (OptReplay.join certDb 58449 58450 58452 r58449 (OptReplay.join certDb 58450 58451 58452 r58450 r58451))) (OptReplay.join certDb 58452 58454 58457 (OptReplay.join certDb 58452 58453 58454 r58452 r58453) (OptReplay.join certDb 58454 58455 58457 r58454 (OptReplay.join certDb 58455 58456 58457 r58455 r58456))))) (OptReplay.join certDb 58457 58467 58477 (OptReplay.join certDb 58457 58462 58467 (OptReplay.join certDb 58457 58459 58462 (OptReplay.join certDb 58457 58458 58459 r58457 r58458) (OptReplay.join certDb 58459 58460 58462 r58459 (OptReplay.join certDb 58460 58461 58462 r58460 r58461))) (OptReplay.join certDb 58462 58464 58467 (OptReplay.join certDb 58462 58463 58464 r58462 r58463) (OptReplay.join certDb 58464 58465 58467 r58464 (OptReplay.join certDb 58465 58466 58467 r58465 r58466)))) (OptReplay.join certDb 58467 58472 58477 (OptReplay.join certDb 58467 58469 58472 (OptReplay.join certDb 58467 58468 58469 r58467 r58468) (OptReplay.join certDb 58469 58470 58472 r58469 (OptReplay.join certDb 58470 58471 58472 r58470 r58471))) (OptReplay.join certDb 58472 58474 58477 (OptReplay.join certDb 58472 58473 58474 r58472 r58473) (OptReplay.join certDb 58474 58475 58477 r58474 (OptReplay.join certDb 58475 58476 58477 r58475 r58476)))))))) (OptReplay.join certDb 58477 58557 58637 (OptReplay.join certDb 58477 58517 58557 (OptReplay.join certDb 58477 58497 58517 (OptReplay.join certDb 58477 58487 58497 (OptReplay.join certDb 58477 58482 58487 (OptReplay.join certDb 58477 58479 58482 (OptReplay.join certDb 58477 58478 58479 r58477 r58478) (OptReplay.join certDb 58479 58480 58482 r58479 (OptReplay.join certDb 58480 58481 58482 r58480 r58481))) (OptReplay.join certDb 58482 58484 58487 (OptReplay.join certDb 58482 58483 58484 r58482 r58483) (OptReplay.join certDb 58484 58485 58487 r58484 (OptReplay.join certDb 58485 58486 58487 r58485 r58486)))) (OptReplay.join certDb 58487 58492 58497 (OptReplay.join certDb 58487 58489 58492 (OptReplay.join certDb 58487 58488 58489 r58487 r58488) (OptReplay.join certDb 58489 58490 58492 r58489 (OptReplay.join certDb 58490 58491 58492 r58490 r58491))) (OptReplay.join certDb 58492 58494 58497 (OptReplay.join certDb 58492 58493 58494 r58492 r58493) (OptReplay.join certDb 58494 58495 58497 r58494 (OptReplay.join certDb 58495 58496 58497 r58495 r58496))))) (OptReplay.join certDb 58497 58507 58517 (OptReplay.join certDb 58497 58502 58507 (OptReplay.join certDb 58497 58499 58502 (OptReplay.join certDb 58497 58498 58499 r58497 r58498) (OptReplay.join certDb 58499 58500 58502 r58499 (OptReplay.join certDb 58500 58501 58502 r58500 r58501))) (OptReplay.join certDb 58502 58504 58507 (OptReplay.join certDb 58502 58503 58504 r58502 r58503) (OptReplay.join certDb 58504 58505 58507 r58504 (OptReplay.join certDb 58505 58506 58507 r58505 r58506)))) (OptReplay.join certDb 58507 58512 58517 (OptReplay.join certDb 58507 58509 58512 (OptReplay.join certDb 58507 58508 58509 r58507 r58508) (OptReplay.join certDb 58509 58510 58512 r58509 (OptReplay.join certDb 58510 58511 58512 r58510 r58511))) (OptReplay.join certDb 58512 58514 58517 (OptReplay.join certDb 58512 58513 58514 r58512 r58513) (OptReplay.join certDb 58514 58515 58517 r58514 (OptReplay.join certDb 58515 58516 58517 r58515 r58516)))))) (OptReplay.join certDb 58517 58537 58557 (OptReplay.join certDb 58517 58527 58537 (OptReplay.join certDb 58517 58522 58527 (OptReplay.join certDb 58517 58519 58522 (OptReplay.join certDb 58517 58518 58519 r58517 r58518) (OptReplay.join certDb 58519 58520 58522 r58519 (OptReplay.join certDb 58520 58521 58522 r58520 r58521))) (OptReplay.join certDb 58522 58524 58527 (OptReplay.join certDb 58522 58523 58524 r58522 r58523) (OptReplay.join certDb 58524 58525 58527 r58524 (OptReplay.join certDb 58525 58526 58527 r58525 r58526)))) (OptReplay.join certDb 58527 58532 58537 (OptReplay.join certDb 58527 58529 58532 (OptReplay.join certDb 58527 58528 58529 r58527 r58528) (OptReplay.join certDb 58529 58530 58532 r58529 (OptReplay.join certDb 58530 58531 58532 r58530 r58531))) (OptReplay.join certDb 58532 58534 58537 (OptReplay.join certDb 58532 58533 58534 r58532 r58533) (OptReplay.join certDb 58534 58535 58537 r58534 (OptReplay.join certDb 58535 58536 58537 r58535 r58536))))) (OptReplay.join certDb 58537 58547 58557 (OptReplay.join certDb 58537 58542 58547 (OptReplay.join certDb 58537 58539 58542 (OptReplay.join certDb 58537 58538 58539 r58537 r58538) (OptReplay.join certDb 58539 58540 58542 r58539 (OptReplay.join certDb 58540 58541 58542 r58540 r58541))) (OptReplay.join certDb 58542 58544 58547 (OptReplay.join certDb 58542 58543 58544 r58542 r58543) (OptReplay.join certDb 58544 58545 58547 r58544 (OptReplay.join certDb 58545 58546 58547 r58545 r58546)))) (OptReplay.join certDb 58547 58552 58557 (OptReplay.join certDb 58547 58549 58552 (OptReplay.join certDb 58547 58548 58549 r58547 r58548) (OptReplay.join certDb 58549 58550 58552 r58549 (OptReplay.join certDb 58550 58551 58552 r58550 r58551))) (OptReplay.join certDb 58552 58554 58557 (OptReplay.join certDb 58552 58553 58554 r58552 r58553) (OptReplay.join certDb 58554 58555 58557 r58554 (OptReplay.join certDb 58555 58556 58557 r58555 r58556))))))) (OptReplay.join certDb 58557 58597 58637 (OptReplay.join certDb 58557 58577 58597 (OptReplay.join certDb 58557 58567 58577 (OptReplay.join certDb 58557 58562 58567 (OptReplay.join certDb 58557 58559 58562 (OptReplay.join certDb 58557 58558 58559 r58557 r58558) (OptReplay.join certDb 58559 58560 58562 r58559 (OptReplay.join certDb 58560 58561 58562 r58560 r58561))) (OptReplay.join certDb 58562 58564 58567 (OptReplay.join certDb 58562 58563 58564 r58562 r58563) (OptReplay.join certDb 58564 58565 58567 r58564 (OptReplay.join certDb 58565 58566 58567 r58565 r58566)))) (OptReplay.join certDb 58567 58572 58577 (OptReplay.join certDb 58567 58569 58572 (OptReplay.join certDb 58567 58568 58569 r58567 r58568) (OptReplay.join certDb 58569 58570 58572 r58569 (OptReplay.join certDb 58570 58571 58572 r58570 r58571))) (OptReplay.join certDb 58572 58574 58577 (OptReplay.join certDb 58572 58573 58574 r58572 r58573) (OptReplay.join certDb 58574 58575 58577 r58574 (OptReplay.join certDb 58575 58576 58577 r58575 r58576))))) (OptReplay.join certDb 58577 58587 58597 (OptReplay.join certDb 58577 58582 58587 (OptReplay.join certDb 58577 58579 58582 (OptReplay.join certDb 58577 58578 58579 r58577 r58578) (OptReplay.join certDb 58579 58580 58582 r58579 (OptReplay.join certDb 58580 58581 58582 r58580 r58581))) (OptReplay.join certDb 58582 58584 58587 (OptReplay.join certDb 58582 58583 58584 r58582 r58583) (OptReplay.join certDb 58584 58585 58587 r58584 (OptReplay.join certDb 58585 58586 58587 r58585 r58586)))) (OptReplay.join certDb 58587 58592 58597 (OptReplay.join certDb 58587 58589 58592 (OptReplay.join certDb 58587 58588 58589 r58587 r58588) (OptReplay.join certDb 58589 58590 58592 r58589 (OptReplay.join certDb 58590 58591 58592 r58590 r58591))) (OptReplay.join certDb 58592 58594 58597 (OptReplay.join certDb 58592 58593 58594 r58592 r58593) (OptReplay.join certDb 58594 58595 58597 r58594 (OptReplay.join certDb 58595 58596 58597 r58595 r58596)))))) (OptReplay.join certDb 58597 58617 58637 (OptReplay.join certDb 58597 58607 58617 (OptReplay.join certDb 58597 58602 58607 (OptReplay.join certDb 58597 58599 58602 (OptReplay.join certDb 58597 58598 58599 r58597 r58598) (OptReplay.join certDb 58599 58600 58602 r58599 (OptReplay.join certDb 58600 58601 58602 r58600 r58601))) (OptReplay.join certDb 58602 58604 58607 (OptReplay.join certDb 58602 58603 58604 r58602 r58603) (OptReplay.join certDb 58604 58605 58607 r58604 (OptReplay.join certDb 58605 58606 58607 r58605 r58606)))) (OptReplay.join certDb 58607 58612 58617 (OptReplay.join certDb 58607 58609 58612 (OptReplay.join certDb 58607 58608 58609 r58607 r58608) (OptReplay.join certDb 58609 58610 58612 r58609 (OptReplay.join certDb 58610 58611 58612 r58610 r58611))) (OptReplay.join certDb 58612 58614 58617 (OptReplay.join certDb 58612 58613 58614 r58612 r58613) (OptReplay.join certDb 58614 58615 58617 r58614 (OptReplay.join certDb 58615 58616 58617 r58615 r58616))))) (OptReplay.join certDb 58617 58627 58637 (OptReplay.join certDb 58617 58622 58627 (OptReplay.join certDb 58617 58619 58622 (OptReplay.join certDb 58617 58618 58619 r58617 r58618) (OptReplay.join certDb 58619 58620 58622 r58619 (OptReplay.join certDb 58620 58621 58622 r58620 r58621))) (OptReplay.join certDb 58622 58624 58627 (OptReplay.join certDb 58622 58623 58624 r58622 r58623) (OptReplay.join certDb 58624 58625 58627 r58624 (OptReplay.join certDb 58625 58626 58627 r58625 r58626)))) (OptReplay.join certDb 58627 58632 58637 (OptReplay.join certDb 58627 58629 58632 (OptReplay.join certDb 58627 58628 58629 r58627 r58628) (OptReplay.join certDb 58629 58630 58632 r58629 (OptReplay.join certDb 58630 58631 58632 r58630 r58631))) (OptReplay.join certDb 58632 58634 58637 (OptReplay.join certDb 58632 58633 58634 r58632 r58633) (OptReplay.join certDb 58634 58635 58637 r58634 (OptReplay.join certDb 58635 58636 58637 r58635 r58636)))))))))) (OptReplay.join certDb 58637 58957 59277 (OptReplay.join certDb 58637 58797 58957 (OptReplay.join certDb 58637 58717 58797 (OptReplay.join certDb 58637 58677 58717 (OptReplay.join certDb 58637 58657 58677 (OptReplay.join certDb 58637 58647 58657 (OptReplay.join certDb 58637 58642 58647 (OptReplay.join certDb 58637 58639 58642 (OptReplay.join certDb 58637 58638 58639 r58637 r58638) (OptReplay.join certDb 58639 58640 58642 r58639 (OptReplay.join certDb 58640 58641 58642 r58640 r58641))) (OptReplay.join certDb 58642 58644 58647 (OptReplay.join certDb 58642 58643 58644 r58642 r58643) (OptReplay.join certDb 58644 58645 58647 r58644 (OptReplay.join certDb 58645 58646 58647 r58645 r58646)))) (OptReplay.join certDb 58647 58652 58657 (OptReplay.join certDb 58647 58649 58652 (OptReplay.join certDb 58647 58648 58649 r58647 r58648) (OptReplay.join certDb 58649 58650 58652 r58649 (OptReplay.join certDb 58650 58651 58652 r58650 r58651))) (OptReplay.join certDb 58652 58654 58657 (OptReplay.join certDb 58652 58653 58654 r58652 r58653) (OptReplay.join certDb 58654 58655 58657 r58654 (OptReplay.join certDb 58655 58656 58657 r58655 r58656))))) (OptReplay.join certDb 58657 58667 58677 (OptReplay.join certDb 58657 58662 58667 (OptReplay.join certDb 58657 58659 58662 (OptReplay.join certDb 58657 58658 58659 r58657 r58658) (OptReplay.join certDb 58659 58660 58662 r58659 (OptReplay.join certDb 58660 58661 58662 r58660 r58661))) (OptReplay.join certDb 58662 58664 58667 (OptReplay.join certDb 58662 58663 58664 r58662 r58663) (OptReplay.join certDb 58664 58665 58667 r58664 (OptReplay.join certDb 58665 58666 58667 r58665 r58666)))) (OptReplay.join certDb 58667 58672 58677 (OptReplay.join certDb 58667 58669 58672 (OptReplay.join certDb 58667 58668 58669 r58667 r58668) (OptReplay.join certDb 58669 58670 58672 r58669 (OptReplay.join certDb 58670 58671 58672 r58670 r58671))) (OptReplay.join certDb 58672 58674 58677 (OptReplay.join certDb 58672 58673 58674 r58672 r58673) (OptReplay.join certDb 58674 58675 58677 r58674 (OptReplay.join certDb 58675 58676 58677 r58675 r58676)))))) (OptReplay.join certDb 58677 58697 58717 (OptReplay.join certDb 58677 58687 58697 (OptReplay.join certDb 58677 58682 58687 (OptReplay.join certDb 58677 58679 58682 (OptReplay.join certDb 58677 58678 58679 r58677 r58678) (OptReplay.join certDb 58679 58680 58682 r58679 (OptReplay.join certDb 58680 58681 58682 r58680 r58681))) (OptReplay.join certDb 58682 58684 58687 (OptReplay.join certDb 58682 58683 58684 r58682 r58683) (OptReplay.join certDb 58684 58685 58687 r58684 (OptReplay.join certDb 58685 58686 58687 r58685 r58686)))) (OptReplay.join certDb 58687 58692 58697 (OptReplay.join certDb 58687 58689 58692 (OptReplay.join certDb 58687 58688 58689 r58687 r58688) (OptReplay.join certDb 58689 58690 58692 r58689 (OptReplay.join certDb 58690 58691 58692 r58690 r58691))) (OptReplay.join certDb 58692 58694 58697 (OptReplay.join certDb 58692 58693 58694 r58692 r58693) (OptReplay.join certDb 58694 58695 58697 r58694 (OptReplay.join certDb 58695 58696 58697 r58695 r58696))))) (OptReplay.join certDb 58697 58707 58717 (OptReplay.join certDb 58697 58702 58707 (OptReplay.join certDb 58697 58699 58702 (OptReplay.join certDb 58697 58698 58699 r58697 r58698) (OptReplay.join certDb 58699 58700 58702 r58699 (OptReplay.join certDb 58700 58701 58702 r58700 r58701))) (OptReplay.join certDb 58702 58704 58707 (OptReplay.join certDb 58702 58703 58704 r58702 r58703) (OptReplay.join certDb 58704 58705 58707 r58704 (OptReplay.join certDb 58705 58706 58707 r58705 r58706)))) (OptReplay.join certDb 58707 58712 58717 (OptReplay.join certDb 58707 58709 58712 (OptReplay.join certDb 58707 58708 58709 r58707 r58708) (OptReplay.join certDb 58709 58710 58712 r58709 (OptReplay.join certDb 58710 58711 58712 r58710 r58711))) (OptReplay.join certDb 58712 58714 58717 (OptReplay.join certDb 58712 58713 58714 r58712 r58713) (OptReplay.join certDb 58714 58715 58717 r58714 (OptReplay.join certDb 58715 58716 58717 r58715 r58716))))))) (OptReplay.join certDb 58717 58757 58797 (OptReplay.join certDb 58717 58737 58757 (OptReplay.join certDb 58717 58727 58737 (OptReplay.join certDb 58717 58722 58727 (OptReplay.join certDb 58717 58719 58722 (OptReplay.join certDb 58717 58718 58719 r58717 r58718) (OptReplay.join certDb 58719 58720 58722 r58719 (OptReplay.join certDb 58720 58721 58722 r58720 r58721))) (OptReplay.join certDb 58722 58724 58727 (OptReplay.join certDb 58722 58723 58724 r58722 r58723) (OptReplay.join certDb 58724 58725 58727 r58724 (OptReplay.join certDb 58725 58726 58727 r58725 r58726)))) (OptReplay.join certDb 58727 58732 58737 (OptReplay.join certDb 58727 58729 58732 (OptReplay.join certDb 58727 58728 58729 r58727 r58728) (OptReplay.join certDb 58729 58730 58732 r58729 (OptReplay.join certDb 58730 58731 58732 r58730 r58731))) (OptReplay.join certDb 58732 58734 58737 (OptReplay.join certDb 58732 58733 58734 r58732 r58733) (OptReplay.join certDb 58734 58735 58737 r58734 (OptReplay.join certDb 58735 58736 58737 r58735 r58736))))) (OptReplay.join certDb 58737 58747 58757 (OptReplay.join certDb 58737 58742 58747 (OptReplay.join certDb 58737 58739 58742 (OptReplay.join certDb 58737 58738 58739 r58737 r58738) (OptReplay.join certDb 58739 58740 58742 r58739 (OptReplay.join certDb 58740 58741 58742 r58740 r58741))) (OptReplay.join certDb 58742 58744 58747 (OptReplay.join certDb 58742 58743 58744 r58742 r58743) (OptReplay.join certDb 58744 58745 58747 r58744 (OptReplay.join certDb 58745 58746 58747 r58745 r58746)))) (OptReplay.join certDb 58747 58752 58757 (OptReplay.join certDb 58747 58749 58752 (OptReplay.join certDb 58747 58748 58749 r58747 r58748) (OptReplay.join certDb 58749 58750 58752 r58749 (OptReplay.join certDb 58750 58751 58752 r58750 r58751))) (OptReplay.join certDb 58752 58754 58757 (OptReplay.join certDb 58752 58753 58754 r58752 r58753) (OptReplay.join certDb 58754 58755 58757 r58754 (OptReplay.join certDb 58755 58756 58757 r58755 r58756)))))) (OptReplay.join certDb 58757 58777 58797 (OptReplay.join certDb 58757 58767 58777 (OptReplay.join certDb 58757 58762 58767 (OptReplay.join certDb 58757 58759 58762 (OptReplay.join certDb 58757 58758 58759 r58757 r58758) (OptReplay.join certDb 58759 58760 58762 r58759 (OptReplay.join certDb 58760 58761 58762 r58760 r58761))) (OptReplay.join certDb 58762 58764 58767 (OptReplay.join certDb 58762 58763 58764 r58762 r58763) (OptReplay.join certDb 58764 58765 58767 r58764 (OptReplay.join certDb 58765 58766 58767 r58765 r58766)))) (OptReplay.join certDb 58767 58772 58777 (OptReplay.join certDb 58767 58769 58772 (OptReplay.join certDb 58767 58768 58769 r58767 r58768) (OptReplay.join certDb 58769 58770 58772 r58769 (OptReplay.join certDb 58770 58771 58772 r58770 r58771))) (OptReplay.join certDb 58772 58774 58777 (OptReplay.join certDb 58772 58773 58774 r58772 r58773) (OptReplay.join certDb 58774 58775 58777 r58774 (OptReplay.join certDb 58775 58776 58777 r58775 r58776))))) (OptReplay.join certDb 58777 58787 58797 (OptReplay.join certDb 58777 58782 58787 (OptReplay.join certDb 58777 58779 58782 (OptReplay.join certDb 58777 58778 58779 r58777 r58778) (OptReplay.join certDb 58779 58780 58782 r58779 (OptReplay.join certDb 58780 58781 58782 r58780 r58781))) (OptReplay.join certDb 58782 58784 58787 (OptReplay.join certDb 58782 58783 58784 r58782 r58783) (OptReplay.join certDb 58784 58785 58787 r58784 (OptReplay.join certDb 58785 58786 58787 r58785 r58786)))) (OptReplay.join certDb 58787 58792 58797 (OptReplay.join certDb 58787 58789 58792 (OptReplay.join certDb 58787 58788 58789 r58787 r58788) (OptReplay.join certDb 58789 58790 58792 r58789 (OptReplay.join certDb 58790 58791 58792 r58790 r58791))) (OptReplay.join certDb 58792 58794 58797 (OptReplay.join certDb 58792 58793 58794 r58792 r58793) (OptReplay.join certDb 58794 58795 58797 r58794 (OptReplay.join certDb 58795 58796 58797 r58795 r58796)))))))) (OptReplay.join certDb 58797 58877 58957 (OptReplay.join certDb 58797 58837 58877 (OptReplay.join certDb 58797 58817 58837 (OptReplay.join certDb 58797 58807 58817 (OptReplay.join certDb 58797 58802 58807 (OptReplay.join certDb 58797 58799 58802 (OptReplay.join certDb 58797 58798 58799 r58797 r58798) (OptReplay.join certDb 58799 58800 58802 r58799 (OptReplay.join certDb 58800 58801 58802 r58800 r58801))) (OptReplay.join certDb 58802 58804 58807 (OptReplay.join certDb 58802 58803 58804 r58802 r58803) (OptReplay.join certDb 58804 58805 58807 r58804 (OptReplay.join certDb 58805 58806 58807 r58805 r58806)))) (OptReplay.join certDb 58807 58812 58817 (OptReplay.join certDb 58807 58809 58812 (OptReplay.join certDb 58807 58808 58809 r58807 r58808) (OptReplay.join certDb 58809 58810 58812 r58809 (OptReplay.join certDb 58810 58811 58812 r58810 r58811))) (OptReplay.join certDb 58812 58814 58817 (OptReplay.join certDb 58812 58813 58814 r58812 r58813) (OptReplay.join certDb 58814 58815 58817 r58814 (OptReplay.join certDb 58815 58816 58817 r58815 r58816))))) (OptReplay.join certDb 58817 58827 58837 (OptReplay.join certDb 58817 58822 58827 (OptReplay.join certDb 58817 58819 58822 (OptReplay.join certDb 58817 58818 58819 r58817 r58818) (OptReplay.join certDb 58819 58820 58822 r58819 (OptReplay.join certDb 58820 58821 58822 r58820 r58821))) (OptReplay.join certDb 58822 58824 58827 (OptReplay.join certDb 58822 58823 58824 r58822 r58823) (OptReplay.join certDb 58824 58825 58827 r58824 (OptReplay.join certDb 58825 58826 58827 r58825 r58826)))) (OptReplay.join certDb 58827 58832 58837 (OptReplay.join certDb 58827 58829 58832 (OptReplay.join certDb 58827 58828 58829 r58827 r58828) (OptReplay.join certDb 58829 58830 58832 r58829 (OptReplay.join certDb 58830 58831 58832 r58830 r58831))) (OptReplay.join certDb 58832 58834 58837 (OptReplay.join certDb 58832 58833 58834 r58832 r58833) (OptReplay.join certDb 58834 58835 58837 r58834 (OptReplay.join certDb 58835 58836 58837 r58835 r58836)))))) (OptReplay.join certDb 58837 58857 58877 (OptReplay.join certDb 58837 58847 58857 (OptReplay.join certDb 58837 58842 58847 (OptReplay.join certDb 58837 58839 58842 (OptReplay.join certDb 58837 58838 58839 r58837 r58838) (OptReplay.join certDb 58839 58840 58842 r58839 (OptReplay.join certDb 58840 58841 58842 r58840 r58841))) (OptReplay.join certDb 58842 58844 58847 (OptReplay.join certDb 58842 58843 58844 r58842 r58843) (OptReplay.join certDb 58844 58845 58847 r58844 (OptReplay.join certDb 58845 58846 58847 r58845 r58846)))) (OptReplay.join certDb 58847 58852 58857 (OptReplay.join certDb 58847 58849 58852 (OptReplay.join certDb 58847 58848 58849 r58847 r58848) (OptReplay.join certDb 58849 58850 58852 r58849 (OptReplay.join certDb 58850 58851 58852 r58850 r58851))) (OptReplay.join certDb 58852 58854 58857 (OptReplay.join certDb 58852 58853 58854 r58852 r58853) (OptReplay.join certDb 58854 58855 58857 r58854 (OptReplay.join certDb 58855 58856 58857 r58855 r58856))))) (OptReplay.join certDb 58857 58867 58877 (OptReplay.join certDb 58857 58862 58867 (OptReplay.join certDb 58857 58859 58862 (OptReplay.join certDb 58857 58858 58859 r58857 r58858) (OptReplay.join certDb 58859 58860 58862 r58859 (OptReplay.join certDb 58860 58861 58862 r58860 r58861))) (OptReplay.join certDb 58862 58864 58867 (OptReplay.join certDb 58862 58863 58864 r58862 r58863) (OptReplay.join certDb 58864 58865 58867 r58864 (OptReplay.join certDb 58865 58866 58867 r58865 r58866)))) (OptReplay.join certDb 58867 58872 58877 (OptReplay.join certDb 58867 58869 58872 (OptReplay.join certDb 58867 58868 58869 r58867 r58868) (OptReplay.join certDb 58869 58870 58872 r58869 (OptReplay.join certDb 58870 58871 58872 r58870 r58871))) (OptReplay.join certDb 58872 58874 58877 (OptReplay.join certDb 58872 58873 58874 r58872 r58873) (OptReplay.join certDb 58874 58875 58877 r58874 (OptReplay.join certDb 58875 58876 58877 r58875 r58876))))))) (OptReplay.join certDb 58877 58917 58957 (OptReplay.join certDb 58877 58897 58917 (OptReplay.join certDb 58877 58887 58897 (OptReplay.join certDb 58877 58882 58887 (OptReplay.join certDb 58877 58879 58882 (OptReplay.join certDb 58877 58878 58879 r58877 r58878) (OptReplay.join certDb 58879 58880 58882 r58879 (OptReplay.join certDb 58880 58881 58882 r58880 r58881))) (OptReplay.join certDb 58882 58884 58887 (OptReplay.join certDb 58882 58883 58884 r58882 r58883) (OptReplay.join certDb 58884 58885 58887 r58884 (OptReplay.join certDb 58885 58886 58887 r58885 r58886)))) (OptReplay.join certDb 58887 58892 58897 (OptReplay.join certDb 58887 58889 58892 (OptReplay.join certDb 58887 58888 58889 r58887 r58888) (OptReplay.join certDb 58889 58890 58892 r58889 (OptReplay.join certDb 58890 58891 58892 r58890 r58891))) (OptReplay.join certDb 58892 58894 58897 (OptReplay.join certDb 58892 58893 58894 r58892 r58893) (OptReplay.join certDb 58894 58895 58897 r58894 (OptReplay.join certDb 58895 58896 58897 r58895 r58896))))) (OptReplay.join certDb 58897 58907 58917 (OptReplay.join certDb 58897 58902 58907 (OptReplay.join certDb 58897 58899 58902 (OptReplay.join certDb 58897 58898 58899 r58897 r58898) (OptReplay.join certDb 58899 58900 58902 r58899 (OptReplay.join certDb 58900 58901 58902 r58900 r58901))) (OptReplay.join certDb 58902 58904 58907 (OptReplay.join certDb 58902 58903 58904 r58902 r58903) (OptReplay.join certDb 58904 58905 58907 r58904 (OptReplay.join certDb 58905 58906 58907 r58905 r58906)))) (OptReplay.join certDb 58907 58912 58917 (OptReplay.join certDb 58907 58909 58912 (OptReplay.join certDb 58907 58908 58909 r58907 r58908) (OptReplay.join certDb 58909 58910 58912 r58909 (OptReplay.join certDb 58910 58911 58912 r58910 r58911))) (OptReplay.join certDb 58912 58914 58917 (OptReplay.join certDb 58912 58913 58914 r58912 r58913) (OptReplay.join certDb 58914 58915 58917 r58914 (OptReplay.join certDb 58915 58916 58917 r58915 r58916)))))) (OptReplay.join certDb 58917 58937 58957 (OptReplay.join certDb 58917 58927 58937 (OptReplay.join certDb 58917 58922 58927 (OptReplay.join certDb 58917 58919 58922 (OptReplay.join certDb 58917 58918 58919 r58917 r58918) (OptReplay.join certDb 58919 58920 58922 r58919 (OptReplay.join certDb 58920 58921 58922 r58920 r58921))) (OptReplay.join certDb 58922 58924 58927 (OptReplay.join certDb 58922 58923 58924 r58922 r58923) (OptReplay.join certDb 58924 58925 58927 r58924 (OptReplay.join certDb 58925 58926 58927 r58925 r58926)))) (OptReplay.join certDb 58927 58932 58937 (OptReplay.join certDb 58927 58929 58932 (OptReplay.join certDb 58927 58928 58929 r58927 r58928) (OptReplay.join certDb 58929 58930 58932 r58929 (OptReplay.join certDb 58930 58931 58932 r58930 r58931))) (OptReplay.join certDb 58932 58934 58937 (OptReplay.join certDb 58932 58933 58934 r58932 r58933) (OptReplay.join certDb 58934 58935 58937 r58934 (OptReplay.join certDb 58935 58936 58937 r58935 r58936))))) (OptReplay.join certDb 58937 58947 58957 (OptReplay.join certDb 58937 58942 58947 (OptReplay.join certDb 58937 58939 58942 (OptReplay.join certDb 58937 58938 58939 r58937 r58938) (OptReplay.join certDb 58939 58940 58942 r58939 (OptReplay.join certDb 58940 58941 58942 r58940 r58941))) (OptReplay.join certDb 58942 58944 58947 (OptReplay.join certDb 58942 58943 58944 r58942 r58943) (OptReplay.join certDb 58944 58945 58947 r58944 (OptReplay.join certDb 58945 58946 58947 r58945 r58946)))) (OptReplay.join certDb 58947 58952 58957 (OptReplay.join certDb 58947 58949 58952 (OptReplay.join certDb 58947 58948 58949 r58947 r58948) (OptReplay.join certDb 58949 58950 58952 r58949 (OptReplay.join certDb 58950 58951 58952 r58950 r58951))) (OptReplay.join certDb 58952 58954 58957 (OptReplay.join certDb 58952 58953 58954 r58952 r58953) (OptReplay.join certDb 58954 58955 58957 r58954 (OptReplay.join certDb 58955 58956 58957 r58955 r58956))))))))) (OptReplay.join certDb 58957 59117 59277 (OptReplay.join certDb 58957 59037 59117 (OptReplay.join certDb 58957 58997 59037 (OptReplay.join certDb 58957 58977 58997 (OptReplay.join certDb 58957 58967 58977 (OptReplay.join certDb 58957 58962 58967 (OptReplay.join certDb 58957 58959 58962 (OptReplay.join certDb 58957 58958 58959 r58957 r58958) (OptReplay.join certDb 58959 58960 58962 r58959 (OptReplay.join certDb 58960 58961 58962 r58960 r58961))) (OptReplay.join certDb 58962 58964 58967 (OptReplay.join certDb 58962 58963 58964 r58962 r58963) (OptReplay.join certDb 58964 58965 58967 r58964 (OptReplay.join certDb 58965 58966 58967 r58965 r58966)))) (OptReplay.join certDb 58967 58972 58977 (OptReplay.join certDb 58967 58969 58972 (OptReplay.join certDb 58967 58968 58969 r58967 r58968) (OptReplay.join certDb 58969 58970 58972 r58969 (OptReplay.join certDb 58970 58971 58972 r58970 r58971))) (OptReplay.join certDb 58972 58974 58977 (OptReplay.join certDb 58972 58973 58974 r58972 r58973) (OptReplay.join certDb 58974 58975 58977 r58974 (OptReplay.join certDb 58975 58976 58977 r58975 r58976))))) (OptReplay.join certDb 58977 58987 58997 (OptReplay.join certDb 58977 58982 58987 (OptReplay.join certDb 58977 58979 58982 (OptReplay.join certDb 58977 58978 58979 r58977 r58978) (OptReplay.join certDb 58979 58980 58982 r58979 (OptReplay.join certDb 58980 58981 58982 r58980 r58981))) (OptReplay.join certDb 58982 58984 58987 (OptReplay.join certDb 58982 58983 58984 r58982 r58983) (OptReplay.join certDb 58984 58985 58987 r58984 (OptReplay.join certDb 58985 58986 58987 r58985 r58986)))) (OptReplay.join certDb 58987 58992 58997 (OptReplay.join certDb 58987 58989 58992 (OptReplay.join certDb 58987 58988 58989 r58987 r58988) (OptReplay.join certDb 58989 58990 58992 r58989 (OptReplay.join certDb 58990 58991 58992 r58990 r58991))) (OptReplay.join certDb 58992 58994 58997 (OptReplay.join certDb 58992 58993 58994 r58992 r58993) (OptReplay.join certDb 58994 58995 58997 r58994 (OptReplay.join certDb 58995 58996 58997 r58995 r58996)))))) (OptReplay.join certDb 58997 59017 59037 (OptReplay.join certDb 58997 59007 59017 (OptReplay.join certDb 58997 59002 59007 (OptReplay.join certDb 58997 58999 59002 (OptReplay.join certDb 58997 58998 58999 r58997 r58998) (OptReplay.join certDb 58999 59000 59002 r58999 (OptReplay.join certDb 59000 59001 59002 r59000 r59001))) (OptReplay.join certDb 59002 59004 59007 (OptReplay.join certDb 59002 59003 59004 r59002 r59003) (OptReplay.join certDb 59004 59005 59007 r59004 (OptReplay.join certDb 59005 59006 59007 r59005 r59006)))) (OptReplay.join certDb 59007 59012 59017 (OptReplay.join certDb 59007 59009 59012 (OptReplay.join certDb 59007 59008 59009 r59007 r59008) (OptReplay.join certDb 59009 59010 59012 r59009 (OptReplay.join certDb 59010 59011 59012 r59010 r59011))) (OptReplay.join certDb 59012 59014 59017 (OptReplay.join certDb 59012 59013 59014 r59012 r59013) (OptReplay.join certDb 59014 59015 59017 r59014 (OptReplay.join certDb 59015 59016 59017 r59015 r59016))))) (OptReplay.join certDb 59017 59027 59037 (OptReplay.join certDb 59017 59022 59027 (OptReplay.join certDb 59017 59019 59022 (OptReplay.join certDb 59017 59018 59019 r59017 r59018) (OptReplay.join certDb 59019 59020 59022 r59019 (OptReplay.join certDb 59020 59021 59022 r59020 r59021))) (OptReplay.join certDb 59022 59024 59027 (OptReplay.join certDb 59022 59023 59024 r59022 r59023) (OptReplay.join certDb 59024 59025 59027 r59024 (OptReplay.join certDb 59025 59026 59027 r59025 r59026)))) (OptReplay.join certDb 59027 59032 59037 (OptReplay.join certDb 59027 59029 59032 (OptReplay.join certDb 59027 59028 59029 r59027 r59028) (OptReplay.join certDb 59029 59030 59032 r59029 (OptReplay.join certDb 59030 59031 59032 r59030 r59031))) (OptReplay.join certDb 59032 59034 59037 (OptReplay.join certDb 59032 59033 59034 r59032 r59033) (OptReplay.join certDb 59034 59035 59037 r59034 (OptReplay.join certDb 59035 59036 59037 r59035 r59036))))))) (OptReplay.join certDb 59037 59077 59117 (OptReplay.join certDb 59037 59057 59077 (OptReplay.join certDb 59037 59047 59057 (OptReplay.join certDb 59037 59042 59047 (OptReplay.join certDb 59037 59039 59042 (OptReplay.join certDb 59037 59038 59039 r59037 r59038) (OptReplay.join certDb 59039 59040 59042 r59039 (OptReplay.join certDb 59040 59041 59042 r59040 r59041))) (OptReplay.join certDb 59042 59044 59047 (OptReplay.join certDb 59042 59043 59044 r59042 r59043) (OptReplay.join certDb 59044 59045 59047 r59044 (OptReplay.join certDb 59045 59046 59047 r59045 r59046)))) (OptReplay.join certDb 59047 59052 59057 (OptReplay.join certDb 59047 59049 59052 (OptReplay.join certDb 59047 59048 59049 r59047 r59048) (OptReplay.join certDb 59049 59050 59052 r59049 (OptReplay.join certDb 59050 59051 59052 r59050 r59051))) (OptReplay.join certDb 59052 59054 59057 (OptReplay.join certDb 59052 59053 59054 r59052 r59053) (OptReplay.join certDb 59054 59055 59057 r59054 (OptReplay.join certDb 59055 59056 59057 r59055 r59056))))) (OptReplay.join certDb 59057 59067 59077 (OptReplay.join certDb 59057 59062 59067 (OptReplay.join certDb 59057 59059 59062 (OptReplay.join certDb 59057 59058 59059 r59057 r59058) (OptReplay.join certDb 59059 59060 59062 r59059 (OptReplay.join certDb 59060 59061 59062 r59060 r59061))) (OptReplay.join certDb 59062 59064 59067 (OptReplay.join certDb 59062 59063 59064 r59062 r59063) (OptReplay.join certDb 59064 59065 59067 r59064 (OptReplay.join certDb 59065 59066 59067 r59065 r59066)))) (OptReplay.join certDb 59067 59072 59077 (OptReplay.join certDb 59067 59069 59072 (OptReplay.join certDb 59067 59068 59069 r59067 r59068) (OptReplay.join certDb 59069 59070 59072 r59069 (OptReplay.join certDb 59070 59071 59072 r59070 r59071))) (OptReplay.join certDb 59072 59074 59077 (OptReplay.join certDb 59072 59073 59074 r59072 r59073) (OptReplay.join certDb 59074 59075 59077 r59074 (OptReplay.join certDb 59075 59076 59077 r59075 r59076)))))) (OptReplay.join certDb 59077 59097 59117 (OptReplay.join certDb 59077 59087 59097 (OptReplay.join certDb 59077 59082 59087 (OptReplay.join certDb 59077 59079 59082 (OptReplay.join certDb 59077 59078 59079 r59077 r59078) (OptReplay.join certDb 59079 59080 59082 r59079 (OptReplay.join certDb 59080 59081 59082 r59080 r59081))) (OptReplay.join certDb 59082 59084 59087 (OptReplay.join certDb 59082 59083 59084 r59082 r59083) (OptReplay.join certDb 59084 59085 59087 r59084 (OptReplay.join certDb 59085 59086 59087 r59085 r59086)))) (OptReplay.join certDb 59087 59092 59097 (OptReplay.join certDb 59087 59089 59092 (OptReplay.join certDb 59087 59088 59089 r59087 r59088) (OptReplay.join certDb 59089 59090 59092 r59089 (OptReplay.join certDb 59090 59091 59092 r59090 r59091))) (OptReplay.join certDb 59092 59094 59097 (OptReplay.join certDb 59092 59093 59094 r59092 r59093) (OptReplay.join certDb 59094 59095 59097 r59094 (OptReplay.join certDb 59095 59096 59097 r59095 r59096))))) (OptReplay.join certDb 59097 59107 59117 (OptReplay.join certDb 59097 59102 59107 (OptReplay.join certDb 59097 59099 59102 (OptReplay.join certDb 59097 59098 59099 r59097 r59098) (OptReplay.join certDb 59099 59100 59102 r59099 (OptReplay.join certDb 59100 59101 59102 r59100 r59101))) (OptReplay.join certDb 59102 59104 59107 (OptReplay.join certDb 59102 59103 59104 r59102 r59103) (OptReplay.join certDb 59104 59105 59107 r59104 (OptReplay.join certDb 59105 59106 59107 r59105 r59106)))) (OptReplay.join certDb 59107 59112 59117 (OptReplay.join certDb 59107 59109 59112 (OptReplay.join certDb 59107 59108 59109 r59107 r59108) (OptReplay.join certDb 59109 59110 59112 r59109 (OptReplay.join certDb 59110 59111 59112 r59110 r59111))) (OptReplay.join certDb 59112 59114 59117 (OptReplay.join certDb 59112 59113 59114 r59112 r59113) (OptReplay.join certDb 59114 59115 59117 r59114 (OptReplay.join certDb 59115 59116 59117 r59115 r59116)))))))) (OptReplay.join certDb 59117 59197 59277 (OptReplay.join certDb 59117 59157 59197 (OptReplay.join certDb 59117 59137 59157 (OptReplay.join certDb 59117 59127 59137 (OptReplay.join certDb 59117 59122 59127 (OptReplay.join certDb 59117 59119 59122 (OptReplay.join certDb 59117 59118 59119 r59117 r59118) (OptReplay.join certDb 59119 59120 59122 r59119 (OptReplay.join certDb 59120 59121 59122 r59120 r59121))) (OptReplay.join certDb 59122 59124 59127 (OptReplay.join certDb 59122 59123 59124 r59122 r59123) (OptReplay.join certDb 59124 59125 59127 r59124 (OptReplay.join certDb 59125 59126 59127 r59125 r59126)))) (OptReplay.join certDb 59127 59132 59137 (OptReplay.join certDb 59127 59129 59132 (OptReplay.join certDb 59127 59128 59129 r59127 r59128) (OptReplay.join certDb 59129 59130 59132 r59129 (OptReplay.join certDb 59130 59131 59132 r59130 r59131))) (OptReplay.join certDb 59132 59134 59137 (OptReplay.join certDb 59132 59133 59134 r59132 r59133) (OptReplay.join certDb 59134 59135 59137 r59134 (OptReplay.join certDb 59135 59136 59137 r59135 r59136))))) (OptReplay.join certDb 59137 59147 59157 (OptReplay.join certDb 59137 59142 59147 (OptReplay.join certDb 59137 59139 59142 (OptReplay.join certDb 59137 59138 59139 r59137 r59138) (OptReplay.join certDb 59139 59140 59142 r59139 (OptReplay.join certDb 59140 59141 59142 r59140 r59141))) (OptReplay.join certDb 59142 59144 59147 (OptReplay.join certDb 59142 59143 59144 r59142 r59143) (OptReplay.join certDb 59144 59145 59147 r59144 (OptReplay.join certDb 59145 59146 59147 r59145 r59146)))) (OptReplay.join certDb 59147 59152 59157 (OptReplay.join certDb 59147 59149 59152 (OptReplay.join certDb 59147 59148 59149 r59147 r59148) (OptReplay.join certDb 59149 59150 59152 r59149 (OptReplay.join certDb 59150 59151 59152 r59150 r59151))) (OptReplay.join certDb 59152 59154 59157 (OptReplay.join certDb 59152 59153 59154 r59152 r59153) (OptReplay.join certDb 59154 59155 59157 r59154 (OptReplay.join certDb 59155 59156 59157 r59155 r59156)))))) (OptReplay.join certDb 59157 59177 59197 (OptReplay.join certDb 59157 59167 59177 (OptReplay.join certDb 59157 59162 59167 (OptReplay.join certDb 59157 59159 59162 (OptReplay.join certDb 59157 59158 59159 r59157 r59158) (OptReplay.join certDb 59159 59160 59162 r59159 (OptReplay.join certDb 59160 59161 59162 r59160 r59161))) (OptReplay.join certDb 59162 59164 59167 (OptReplay.join certDb 59162 59163 59164 r59162 r59163) (OptReplay.join certDb 59164 59165 59167 r59164 (OptReplay.join certDb 59165 59166 59167 r59165 r59166)))) (OptReplay.join certDb 59167 59172 59177 (OptReplay.join certDb 59167 59169 59172 (OptReplay.join certDb 59167 59168 59169 r59167 r59168) (OptReplay.join certDb 59169 59170 59172 r59169 (OptReplay.join certDb 59170 59171 59172 r59170 r59171))) (OptReplay.join certDb 59172 59174 59177 (OptReplay.join certDb 59172 59173 59174 r59172 r59173) (OptReplay.join certDb 59174 59175 59177 r59174 (OptReplay.join certDb 59175 59176 59177 r59175 r59176))))) (OptReplay.join certDb 59177 59187 59197 (OptReplay.join certDb 59177 59182 59187 (OptReplay.join certDb 59177 59179 59182 (OptReplay.join certDb 59177 59178 59179 r59177 r59178) (OptReplay.join certDb 59179 59180 59182 r59179 (OptReplay.join certDb 59180 59181 59182 r59180 r59181))) (OptReplay.join certDb 59182 59184 59187 (OptReplay.join certDb 59182 59183 59184 r59182 r59183) (OptReplay.join certDb 59184 59185 59187 r59184 (OptReplay.join certDb 59185 59186 59187 r59185 r59186)))) (OptReplay.join certDb 59187 59192 59197 (OptReplay.join certDb 59187 59189 59192 (OptReplay.join certDb 59187 59188 59189 r59187 r59188) (OptReplay.join certDb 59189 59190 59192 r59189 (OptReplay.join certDb 59190 59191 59192 r59190 r59191))) (OptReplay.join certDb 59192 59194 59197 (OptReplay.join certDb 59192 59193 59194 r59192 r59193) (OptReplay.join certDb 59194 59195 59197 r59194 (OptReplay.join certDb 59195 59196 59197 r59195 r59196))))))) (OptReplay.join certDb 59197 59237 59277 (OptReplay.join certDb 59197 59217 59237 (OptReplay.join certDb 59197 59207 59217 (OptReplay.join certDb 59197 59202 59207 (OptReplay.join certDb 59197 59199 59202 (OptReplay.join certDb 59197 59198 59199 r59197 r59198) (OptReplay.join certDb 59199 59200 59202 r59199 (OptReplay.join certDb 59200 59201 59202 r59200 r59201))) (OptReplay.join certDb 59202 59204 59207 (OptReplay.join certDb 59202 59203 59204 r59202 r59203) (OptReplay.join certDb 59204 59205 59207 r59204 (OptReplay.join certDb 59205 59206 59207 r59205 r59206)))) (OptReplay.join certDb 59207 59212 59217 (OptReplay.join certDb 59207 59209 59212 (OptReplay.join certDb 59207 59208 59209 r59207 r59208) (OptReplay.join certDb 59209 59210 59212 r59209 (OptReplay.join certDb 59210 59211 59212 r59210 r59211))) (OptReplay.join certDb 59212 59214 59217 (OptReplay.join certDb 59212 59213 59214 r59212 r59213) (OptReplay.join certDb 59214 59215 59217 r59214 (OptReplay.join certDb 59215 59216 59217 r59215 r59216))))) (OptReplay.join certDb 59217 59227 59237 (OptReplay.join certDb 59217 59222 59227 (OptReplay.join certDb 59217 59219 59222 (OptReplay.join certDb 59217 59218 59219 r59217 r59218) (OptReplay.join certDb 59219 59220 59222 r59219 (OptReplay.join certDb 59220 59221 59222 r59220 r59221))) (OptReplay.join certDb 59222 59224 59227 (OptReplay.join certDb 59222 59223 59224 r59222 r59223) (OptReplay.join certDb 59224 59225 59227 r59224 (OptReplay.join certDb 59225 59226 59227 r59225 r59226)))) (OptReplay.join certDb 59227 59232 59237 (OptReplay.join certDb 59227 59229 59232 (OptReplay.join certDb 59227 59228 59229 r59227 r59228) (OptReplay.join certDb 59229 59230 59232 r59229 (OptReplay.join certDb 59230 59231 59232 r59230 r59231))) (OptReplay.join certDb 59232 59234 59237 (OptReplay.join certDb 59232 59233 59234 r59232 r59233) (OptReplay.join certDb 59234 59235 59237 r59234 (OptReplay.join certDb 59235 59236 59237 r59235 r59236)))))) (OptReplay.join certDb 59237 59257 59277 (OptReplay.join certDb 59237 59247 59257 (OptReplay.join certDb 59237 59242 59247 (OptReplay.join certDb 59237 59239 59242 (OptReplay.join certDb 59237 59238 59239 r59237 r59238) (OptReplay.join certDb 59239 59240 59242 r59239 (OptReplay.join certDb 59240 59241 59242 r59240 r59241))) (OptReplay.join certDb 59242 59244 59247 (OptReplay.join certDb 59242 59243 59244 r59242 r59243) (OptReplay.join certDb 59244 59245 59247 r59244 (OptReplay.join certDb 59245 59246 59247 r59245 r59246)))) (OptReplay.join certDb 59247 59252 59257 (OptReplay.join certDb 59247 59249 59252 (OptReplay.join certDb 59247 59248 59249 r59247 r59248) (OptReplay.join certDb 59249 59250 59252 r59249 (OptReplay.join certDb 59250 59251 59252 r59250 r59251))) (OptReplay.join certDb 59252 59254 59257 (OptReplay.join certDb 59252 59253 59254 r59252 r59253) (OptReplay.join certDb 59254 59255 59257 r59254 (OptReplay.join certDb 59255 59256 59257 r59255 r59256))))) (OptReplay.join certDb 59257 59267 59277 (OptReplay.join certDb 59257 59262 59267 (OptReplay.join certDb 59257 59259 59262 (OptReplay.join certDb 59257 59258 59259 r59257 r59258) (OptReplay.join certDb 59259 59260 59262 r59259 (OptReplay.join certDb 59260 59261 59262 r59260 r59261))) (OptReplay.join certDb 59262 59264 59267 (OptReplay.join certDb 59262 59263 59264 r59262 r59263) (OptReplay.join certDb 59264 59265 59267 r59264 (OptReplay.join certDb 59265 59266 59267 r59265 r59266)))) (OptReplay.join certDb 59267 59272 59277 (OptReplay.join certDb 59267 59269 59272 (OptReplay.join certDb 59267 59268 59269 r59267 r59268) (OptReplay.join certDb 59269 59270 59272 r59269 (OptReplay.join certDb 59270 59271 59272 r59270 r59271))) (OptReplay.join certDb 59272 59274 59277 (OptReplay.join certDb 59272 59273 59274 r59272 r59273) (OptReplay.join certDb 59274 59275 59277 r59274 (OptReplay.join certDb 59275 59276 59277 r59275 r59276))))))))))) (OptReplay.join certDb 59277 59917 60557 (OptReplay.join certDb 59277 59597 59917 (OptReplay.join certDb 59277 59437 59597 (OptReplay.join certDb 59277 59357 59437 (OptReplay.join certDb 59277 59317 59357 (OptReplay.join certDb 59277 59297 59317 (OptReplay.join certDb 59277 59287 59297 (OptReplay.join certDb 59277 59282 59287 (OptReplay.join certDb 59277 59279 59282 (OptReplay.join certDb 59277 59278 59279 r59277 r59278) (OptReplay.join certDb 59279 59280 59282 r59279 (OptReplay.join certDb 59280 59281 59282 r59280 r59281))) (OptReplay.join certDb 59282 59284 59287 (OptReplay.join certDb 59282 59283 59284 r59282 r59283) (OptReplay.join certDb 59284 59285 59287 r59284 (OptReplay.join certDb 59285 59286 59287 r59285 r59286)))) (OptReplay.join certDb 59287 59292 59297 (OptReplay.join certDb 59287 59289 59292 (OptReplay.join certDb 59287 59288 59289 r59287 r59288) (OptReplay.join certDb 59289 59290 59292 r59289 (OptReplay.join certDb 59290 59291 59292 r59290 r59291))) (OptReplay.join certDb 59292 59294 59297 (OptReplay.join certDb 59292 59293 59294 r59292 r59293) (OptReplay.join certDb 59294 59295 59297 r59294 (OptReplay.join certDb 59295 59296 59297 r59295 r59296))))) (OptReplay.join certDb 59297 59307 59317 (OptReplay.join certDb 59297 59302 59307 (OptReplay.join certDb 59297 59299 59302 (OptReplay.join certDb 59297 59298 59299 r59297 r59298) (OptReplay.join certDb 59299 59300 59302 r59299 (OptReplay.join certDb 59300 59301 59302 r59300 r59301))) (OptReplay.join certDb 59302 59304 59307 (OptReplay.join certDb 59302 59303 59304 r59302 r59303) (OptReplay.join certDb 59304 59305 59307 r59304 (OptReplay.join certDb 59305 59306 59307 r59305 r59306)))) (OptReplay.join certDb 59307 59312 59317 (OptReplay.join certDb 59307 59309 59312 (OptReplay.join certDb 59307 59308 59309 r59307 r59308) (OptReplay.join certDb 59309 59310 59312 r59309 (OptReplay.join certDb 59310 59311 59312 r59310 r59311))) (OptReplay.join certDb 59312 59314 59317 (OptReplay.join certDb 59312 59313 59314 r59312 r59313) (OptReplay.join certDb 59314 59315 59317 r59314 (OptReplay.join certDb 59315 59316 59317 r59315 r59316)))))) (OptReplay.join certDb 59317 59337 59357 (OptReplay.join certDb 59317 59327 59337 (OptReplay.join certDb 59317 59322 59327 (OptReplay.join certDb 59317 59319 59322 (OptReplay.join certDb 59317 59318 59319 r59317 r59318) (OptReplay.join certDb 59319 59320 59322 r59319 (OptReplay.join certDb 59320 59321 59322 r59320 r59321))) (OptReplay.join certDb 59322 59324 59327 (OptReplay.join certDb 59322 59323 59324 r59322 r59323) (OptReplay.join certDb 59324 59325 59327 r59324 (OptReplay.join certDb 59325 59326 59327 r59325 r59326)))) (OptReplay.join certDb 59327 59332 59337 (OptReplay.join certDb 59327 59329 59332 (OptReplay.join certDb 59327 59328 59329 r59327 r59328) (OptReplay.join certDb 59329 59330 59332 r59329 (OptReplay.join certDb 59330 59331 59332 r59330 r59331))) (OptReplay.join certDb 59332 59334 59337 (OptReplay.join certDb 59332 59333 59334 r59332 r59333) (OptReplay.join certDb 59334 59335 59337 r59334 (OptReplay.join certDb 59335 59336 59337 r59335 r59336))))) (OptReplay.join certDb 59337 59347 59357 (OptReplay.join certDb 59337 59342 59347 (OptReplay.join certDb 59337 59339 59342 (OptReplay.join certDb 59337 59338 59339 r59337 r59338) (OptReplay.join certDb 59339 59340 59342 r59339 (OptReplay.join certDb 59340 59341 59342 r59340 r59341))) (OptReplay.join certDb 59342 59344 59347 (OptReplay.join certDb 59342 59343 59344 r59342 r59343) (OptReplay.join certDb 59344 59345 59347 r59344 (OptReplay.join certDb 59345 59346 59347 r59345 r59346)))) (OptReplay.join certDb 59347 59352 59357 (OptReplay.join certDb 59347 59349 59352 (OptReplay.join certDb 59347 59348 59349 r59347 r59348) (OptReplay.join certDb 59349 59350 59352 r59349 (OptReplay.join certDb 59350 59351 59352 r59350 r59351))) (OptReplay.join certDb 59352 59354 59357 (OptReplay.join certDb 59352 59353 59354 r59352 r59353) (OptReplay.join certDb 59354 59355 59357 r59354 (OptReplay.join certDb 59355 59356 59357 r59355 r59356))))))) (OptReplay.join certDb 59357 59397 59437 (OptReplay.join certDb 59357 59377 59397 (OptReplay.join certDb 59357 59367 59377 (OptReplay.join certDb 59357 59362 59367 (OptReplay.join certDb 59357 59359 59362 (OptReplay.join certDb 59357 59358 59359 r59357 r59358) (OptReplay.join certDb 59359 59360 59362 r59359 (OptReplay.join certDb 59360 59361 59362 r59360 r59361))) (OptReplay.join certDb 59362 59364 59367 (OptReplay.join certDb 59362 59363 59364 r59362 r59363) (OptReplay.join certDb 59364 59365 59367 r59364 (OptReplay.join certDb 59365 59366 59367 r59365 r59366)))) (OptReplay.join certDb 59367 59372 59377 (OptReplay.join certDb 59367 59369 59372 (OptReplay.join certDb 59367 59368 59369 r59367 r59368) (OptReplay.join certDb 59369 59370 59372 r59369 (OptReplay.join certDb 59370 59371 59372 r59370 r59371))) (OptReplay.join certDb 59372 59374 59377 (OptReplay.join certDb 59372 59373 59374 r59372 r59373) (OptReplay.join certDb 59374 59375 59377 r59374 (OptReplay.join certDb 59375 59376 59377 r59375 r59376))))) (OptReplay.join certDb 59377 59387 59397 (OptReplay.join certDb 59377 59382 59387 (OptReplay.join certDb 59377 59379 59382 (OptReplay.join certDb 59377 59378 59379 r59377 r59378) (OptReplay.join certDb 59379 59380 59382 r59379 (OptReplay.join certDb 59380 59381 59382 r59380 r59381))) (OptReplay.join certDb 59382 59384 59387 (OptReplay.join certDb 59382 59383 59384 r59382 r59383) (OptReplay.join certDb 59384 59385 59387 r59384 (OptReplay.join certDb 59385 59386 59387 r59385 r59386)))) (OptReplay.join certDb 59387 59392 59397 (OptReplay.join certDb 59387 59389 59392 (OptReplay.join certDb 59387 59388 59389 r59387 r59388) (OptReplay.join certDb 59389 59390 59392 r59389 (OptReplay.join certDb 59390 59391 59392 r59390 r59391))) (OptReplay.join certDb 59392 59394 59397 (OptReplay.join certDb 59392 59393 59394 r59392 r59393) (OptReplay.join certDb 59394 59395 59397 r59394 (OptReplay.join certDb 59395 59396 59397 r59395 r59396)))))) (OptReplay.join certDb 59397 59417 59437 (OptReplay.join certDb 59397 59407 59417 (OptReplay.join certDb 59397 59402 59407 (OptReplay.join certDb 59397 59399 59402 (OptReplay.join certDb 59397 59398 59399 r59397 r59398) (OptReplay.join certDb 59399 59400 59402 r59399 (OptReplay.join certDb 59400 59401 59402 r59400 r59401))) (OptReplay.join certDb 59402 59404 59407 (OptReplay.join certDb 59402 59403 59404 r59402 r59403) (OptReplay.join certDb 59404 59405 59407 r59404 (OptReplay.join certDb 59405 59406 59407 r59405 r59406)))) (OptReplay.join certDb 59407 59412 59417 (OptReplay.join certDb 59407 59409 59412 (OptReplay.join certDb 59407 59408 59409 r59407 r59408) (OptReplay.join certDb 59409 59410 59412 r59409 (OptReplay.join certDb 59410 59411 59412 r59410 r59411))) (OptReplay.join certDb 59412 59414 59417 (OptReplay.join certDb 59412 59413 59414 r59412 r59413) (OptReplay.join certDb 59414 59415 59417 r59414 (OptReplay.join certDb 59415 59416 59417 r59415 r59416))))) (OptReplay.join certDb 59417 59427 59437 (OptReplay.join certDb 59417 59422 59427 (OptReplay.join certDb 59417 59419 59422 (OptReplay.join certDb 59417 59418 59419 r59417 r59418) (OptReplay.join certDb 59419 59420 59422 r59419 (OptReplay.join certDb 59420 59421 59422 r59420 r59421))) (OptReplay.join certDb 59422 59424 59427 (OptReplay.join certDb 59422 59423 59424 r59422 r59423) (OptReplay.join certDb 59424 59425 59427 r59424 (OptReplay.join certDb 59425 59426 59427 r59425 r59426)))) (OptReplay.join certDb 59427 59432 59437 (OptReplay.join certDb 59427 59429 59432 (OptReplay.join certDb 59427 59428 59429 r59427 r59428) (OptReplay.join certDb 59429 59430 59432 r59429 (OptReplay.join certDb 59430 59431 59432 r59430 r59431))) (OptReplay.join certDb 59432 59434 59437 (OptReplay.join certDb 59432 59433 59434 r59432 r59433) (OptReplay.join certDb 59434 59435 59437 r59434 (OptReplay.join certDb 59435 59436 59437 r59435 r59436)))))))) (OptReplay.join certDb 59437 59517 59597 (OptReplay.join certDb 59437 59477 59517 (OptReplay.join certDb 59437 59457 59477 (OptReplay.join certDb 59437 59447 59457 (OptReplay.join certDb 59437 59442 59447 (OptReplay.join certDb 59437 59439 59442 (OptReplay.join certDb 59437 59438 59439 r59437 r59438) (OptReplay.join certDb 59439 59440 59442 r59439 (OptReplay.join certDb 59440 59441 59442 r59440 r59441))) (OptReplay.join certDb 59442 59444 59447 (OptReplay.join certDb 59442 59443 59444 r59442 r59443) (OptReplay.join certDb 59444 59445 59447 r59444 (OptReplay.join certDb 59445 59446 59447 r59445 r59446)))) (OptReplay.join certDb 59447 59452 59457 (OptReplay.join certDb 59447 59449 59452 (OptReplay.join certDb 59447 59448 59449 r59447 r59448) (OptReplay.join certDb 59449 59450 59452 r59449 (OptReplay.join certDb 59450 59451 59452 r59450 r59451))) (OptReplay.join certDb 59452 59454 59457 (OptReplay.join certDb 59452 59453 59454 r59452 r59453) (OptReplay.join certDb 59454 59455 59457 r59454 (OptReplay.join certDb 59455 59456 59457 r59455 r59456))))) (OptReplay.join certDb 59457 59467 59477 (OptReplay.join certDb 59457 59462 59467 (OptReplay.join certDb 59457 59459 59462 (OptReplay.join certDb 59457 59458 59459 r59457 r59458) (OptReplay.join certDb 59459 59460 59462 r59459 (OptReplay.join certDb 59460 59461 59462 r59460 r59461))) (OptReplay.join certDb 59462 59464 59467 (OptReplay.join certDb 59462 59463 59464 r59462 r59463) (OptReplay.join certDb 59464 59465 59467 r59464 (OptReplay.join certDb 59465 59466 59467 r59465 r59466)))) (OptReplay.join certDb 59467 59472 59477 (OptReplay.join certDb 59467 59469 59472 (OptReplay.join certDb 59467 59468 59469 r59467 r59468) (OptReplay.join certDb 59469 59470 59472 r59469 (OptReplay.join certDb 59470 59471 59472 r59470 r59471))) (OptReplay.join certDb 59472 59474 59477 (OptReplay.join certDb 59472 59473 59474 r59472 r59473) (OptReplay.join certDb 59474 59475 59477 r59474 (OptReplay.join certDb 59475 59476 59477 r59475 r59476)))))) (OptReplay.join certDb 59477 59497 59517 (OptReplay.join certDb 59477 59487 59497 (OptReplay.join certDb 59477 59482 59487 (OptReplay.join certDb 59477 59479 59482 (OptReplay.join certDb 59477 59478 59479 r59477 r59478) (OptReplay.join certDb 59479 59480 59482 r59479 (OptReplay.join certDb 59480 59481 59482 r59480 r59481))) (OptReplay.join certDb 59482 59484 59487 (OptReplay.join certDb 59482 59483 59484 r59482 r59483) (OptReplay.join certDb 59484 59485 59487 r59484 (OptReplay.join certDb 59485 59486 59487 r59485 r59486)))) (OptReplay.join certDb 59487 59492 59497 (OptReplay.join certDb 59487 59489 59492 (OptReplay.join certDb 59487 59488 59489 r59487 r59488) (OptReplay.join certDb 59489 59490 59492 r59489 (OptReplay.join certDb 59490 59491 59492 r59490 r59491))) (OptReplay.join certDb 59492 59494 59497 (OptReplay.join certDb 59492 59493 59494 r59492 r59493) (OptReplay.join certDb 59494 59495 59497 r59494 (OptReplay.join certDb 59495 59496 59497 r59495 r59496))))) (OptReplay.join certDb 59497 59507 59517 (OptReplay.join certDb 59497 59502 59507 (OptReplay.join certDb 59497 59499 59502 (OptReplay.join certDb 59497 59498 59499 r59497 r59498) (OptReplay.join certDb 59499 59500 59502 r59499 (OptReplay.join certDb 59500 59501 59502 r59500 r59501))) (OptReplay.join certDb 59502 59504 59507 (OptReplay.join certDb 59502 59503 59504 r59502 r59503) (OptReplay.join certDb 59504 59505 59507 r59504 (OptReplay.join certDb 59505 59506 59507 r59505 r59506)))) (OptReplay.join certDb 59507 59512 59517 (OptReplay.join certDb 59507 59509 59512 (OptReplay.join certDb 59507 59508 59509 r59507 r59508) (OptReplay.join certDb 59509 59510 59512 r59509 (OptReplay.join certDb 59510 59511 59512 r59510 r59511))) (OptReplay.join certDb 59512 59514 59517 (OptReplay.join certDb 59512 59513 59514 r59512 r59513) (OptReplay.join certDb 59514 59515 59517 r59514 (OptReplay.join certDb 59515 59516 59517 r59515 r59516))))))) (OptReplay.join certDb 59517 59557 59597 (OptReplay.join certDb 59517 59537 59557 (OptReplay.join certDb 59517 59527 59537 (OptReplay.join certDb 59517 59522 59527 (OptReplay.join certDb 59517 59519 59522 (OptReplay.join certDb 59517 59518 59519 r59517 r59518) (OptReplay.join certDb 59519 59520 59522 r59519 (OptReplay.join certDb 59520 59521 59522 r59520 r59521))) (OptReplay.join certDb 59522 59524 59527 (OptReplay.join certDb 59522 59523 59524 r59522 r59523) (OptReplay.join certDb 59524 59525 59527 r59524 (OptReplay.join certDb 59525 59526 59527 r59525 r59526)))) (OptReplay.join certDb 59527 59532 59537 (OptReplay.join certDb 59527 59529 59532 (OptReplay.join certDb 59527 59528 59529 r59527 r59528) (OptReplay.join certDb 59529 59530 59532 r59529 (OptReplay.join certDb 59530 59531 59532 r59530 r59531))) (OptReplay.join certDb 59532 59534 59537 (OptReplay.join certDb 59532 59533 59534 r59532 r59533) (OptReplay.join certDb 59534 59535 59537 r59534 (OptReplay.join certDb 59535 59536 59537 r59535 r59536))))) (OptReplay.join certDb 59537 59547 59557 (OptReplay.join certDb 59537 59542 59547 (OptReplay.join certDb 59537 59539 59542 (OptReplay.join certDb 59537 59538 59539 r59537 r59538) (OptReplay.join certDb 59539 59540 59542 r59539 (OptReplay.join certDb 59540 59541 59542 r59540 r59541))) (OptReplay.join certDb 59542 59544 59547 (OptReplay.join certDb 59542 59543 59544 r59542 r59543) (OptReplay.join certDb 59544 59545 59547 r59544 (OptReplay.join certDb 59545 59546 59547 r59545 r59546)))) (OptReplay.join certDb 59547 59552 59557 (OptReplay.join certDb 59547 59549 59552 (OptReplay.join certDb 59547 59548 59549 r59547 r59548) (OptReplay.join certDb 59549 59550 59552 r59549 (OptReplay.join certDb 59550 59551 59552 r59550 r59551))) (OptReplay.join certDb 59552 59554 59557 (OptReplay.join certDb 59552 59553 59554 r59552 r59553) (OptReplay.join certDb 59554 59555 59557 r59554 (OptReplay.join certDb 59555 59556 59557 r59555 r59556)))))) (OptReplay.join certDb 59557 59577 59597 (OptReplay.join certDb 59557 59567 59577 (OptReplay.join certDb 59557 59562 59567 (OptReplay.join certDb 59557 59559 59562 (OptReplay.join certDb 59557 59558 59559 r59557 r59558) (OptReplay.join certDb 59559 59560 59562 r59559 (OptReplay.join certDb 59560 59561 59562 r59560 r59561))) (OptReplay.join certDb 59562 59564 59567 (OptReplay.join certDb 59562 59563 59564 r59562 r59563) (OptReplay.join certDb 59564 59565 59567 r59564 (OptReplay.join certDb 59565 59566 59567 r59565 r59566)))) (OptReplay.join certDb 59567 59572 59577 (OptReplay.join certDb 59567 59569 59572 (OptReplay.join certDb 59567 59568 59569 r59567 r59568) (OptReplay.join certDb 59569 59570 59572 r59569 (OptReplay.join certDb 59570 59571 59572 r59570 r59571))) (OptReplay.join certDb 59572 59574 59577 (OptReplay.join certDb 59572 59573 59574 r59572 r59573) (OptReplay.join certDb 59574 59575 59577 r59574 (OptReplay.join certDb 59575 59576 59577 r59575 r59576))))) (OptReplay.join certDb 59577 59587 59597 (OptReplay.join certDb 59577 59582 59587 (OptReplay.join certDb 59577 59579 59582 (OptReplay.join certDb 59577 59578 59579 r59577 r59578) (OptReplay.join certDb 59579 59580 59582 r59579 (OptReplay.join certDb 59580 59581 59582 r59580 r59581))) (OptReplay.join certDb 59582 59584 59587 (OptReplay.join certDb 59582 59583 59584 r59582 r59583) (OptReplay.join certDb 59584 59585 59587 r59584 (OptReplay.join certDb 59585 59586 59587 r59585 r59586)))) (OptReplay.join certDb 59587 59592 59597 (OptReplay.join certDb 59587 59589 59592 (OptReplay.join certDb 59587 59588 59589 r59587 r59588) (OptReplay.join certDb 59589 59590 59592 r59589 (OptReplay.join certDb 59590 59591 59592 r59590 r59591))) (OptReplay.join certDb 59592 59594 59597 (OptReplay.join certDb 59592 59593 59594 r59592 r59593) (OptReplay.join certDb 59594 59595 59597 r59594 (OptReplay.join certDb 59595 59596 59597 r59595 r59596))))))))) (OptReplay.join certDb 59597 59757 59917 (OptReplay.join certDb 59597 59677 59757 (OptReplay.join certDb 59597 59637 59677 (OptReplay.join certDb 59597 59617 59637 (OptReplay.join certDb 59597 59607 59617 (OptReplay.join certDb 59597 59602 59607 (OptReplay.join certDb 59597 59599 59602 (OptReplay.join certDb 59597 59598 59599 r59597 r59598) (OptReplay.join certDb 59599 59600 59602 r59599 (OptReplay.join certDb 59600 59601 59602 r59600 r59601))) (OptReplay.join certDb 59602 59604 59607 (OptReplay.join certDb 59602 59603 59604 r59602 r59603) (OptReplay.join certDb 59604 59605 59607 r59604 (OptReplay.join certDb 59605 59606 59607 r59605 r59606)))) (OptReplay.join certDb 59607 59612 59617 (OptReplay.join certDb 59607 59609 59612 (OptReplay.join certDb 59607 59608 59609 r59607 r59608) (OptReplay.join certDb 59609 59610 59612 r59609 (OptReplay.join certDb 59610 59611 59612 r59610 r59611))) (OptReplay.join certDb 59612 59614 59617 (OptReplay.join certDb 59612 59613 59614 r59612 r59613) (OptReplay.join certDb 59614 59615 59617 r59614 (OptReplay.join certDb 59615 59616 59617 r59615 r59616))))) (OptReplay.join certDb 59617 59627 59637 (OptReplay.join certDb 59617 59622 59627 (OptReplay.join certDb 59617 59619 59622 (OptReplay.join certDb 59617 59618 59619 r59617 r59618) (OptReplay.join certDb 59619 59620 59622 r59619 (OptReplay.join certDb 59620 59621 59622 r59620 r59621))) (OptReplay.join certDb 59622 59624 59627 (OptReplay.join certDb 59622 59623 59624 r59622 r59623) (OptReplay.join certDb 59624 59625 59627 r59624 (OptReplay.join certDb 59625 59626 59627 r59625 r59626)))) (OptReplay.join certDb 59627 59632 59637 (OptReplay.join certDb 59627 59629 59632 (OptReplay.join certDb 59627 59628 59629 r59627 r59628) (OptReplay.join certDb 59629 59630 59632 r59629 (OptReplay.join certDb 59630 59631 59632 r59630 r59631))) (OptReplay.join certDb 59632 59634 59637 (OptReplay.join certDb 59632 59633 59634 r59632 r59633) (OptReplay.join certDb 59634 59635 59637 r59634 (OptReplay.join certDb 59635 59636 59637 r59635 r59636)))))) (OptReplay.join certDb 59637 59657 59677 (OptReplay.join certDb 59637 59647 59657 (OptReplay.join certDb 59637 59642 59647 (OptReplay.join certDb 59637 59639 59642 (OptReplay.join certDb 59637 59638 59639 r59637 r59638) (OptReplay.join certDb 59639 59640 59642 r59639 (OptReplay.join certDb 59640 59641 59642 r59640 r59641))) (OptReplay.join certDb 59642 59644 59647 (OptReplay.join certDb 59642 59643 59644 r59642 r59643) (OptReplay.join certDb 59644 59645 59647 r59644 (OptReplay.join certDb 59645 59646 59647 r59645 r59646)))) (OptReplay.join certDb 59647 59652 59657 (OptReplay.join certDb 59647 59649 59652 (OptReplay.join certDb 59647 59648 59649 r59647 r59648) (OptReplay.join certDb 59649 59650 59652 r59649 (OptReplay.join certDb 59650 59651 59652 r59650 r59651))) (OptReplay.join certDb 59652 59654 59657 (OptReplay.join certDb 59652 59653 59654 r59652 r59653) (OptReplay.join certDb 59654 59655 59657 r59654 (OptReplay.join certDb 59655 59656 59657 r59655 r59656))))) (OptReplay.join certDb 59657 59667 59677 (OptReplay.join certDb 59657 59662 59667 (OptReplay.join certDb 59657 59659 59662 (OptReplay.join certDb 59657 59658 59659 r59657 r59658) (OptReplay.join certDb 59659 59660 59662 r59659 (OptReplay.join certDb 59660 59661 59662 r59660 r59661))) (OptReplay.join certDb 59662 59664 59667 (OptReplay.join certDb 59662 59663 59664 r59662 r59663) (OptReplay.join certDb 59664 59665 59667 r59664 (OptReplay.join certDb 59665 59666 59667 r59665 r59666)))) (OptReplay.join certDb 59667 59672 59677 (OptReplay.join certDb 59667 59669 59672 (OptReplay.join certDb 59667 59668 59669 r59667 r59668) (OptReplay.join certDb 59669 59670 59672 r59669 (OptReplay.join certDb 59670 59671 59672 r59670 r59671))) (OptReplay.join certDb 59672 59674 59677 (OptReplay.join certDb 59672 59673 59674 r59672 r59673) (OptReplay.join certDb 59674 59675 59677 r59674 (OptReplay.join certDb 59675 59676 59677 r59675 r59676))))))) (OptReplay.join certDb 59677 59717 59757 (OptReplay.join certDb 59677 59697 59717 (OptReplay.join certDb 59677 59687 59697 (OptReplay.join certDb 59677 59682 59687 (OptReplay.join certDb 59677 59679 59682 (OptReplay.join certDb 59677 59678 59679 r59677 r59678) (OptReplay.join certDb 59679 59680 59682 r59679 (OptReplay.join certDb 59680 59681 59682 r59680 r59681))) (OptReplay.join certDb 59682 59684 59687 (OptReplay.join certDb 59682 59683 59684 r59682 r59683) (OptReplay.join certDb 59684 59685 59687 r59684 (OptReplay.join certDb 59685 59686 59687 r59685 r59686)))) (OptReplay.join certDb 59687 59692 59697 (OptReplay.join certDb 59687 59689 59692 (OptReplay.join certDb 59687 59688 59689 r59687 r59688) (OptReplay.join certDb 59689 59690 59692 r59689 (OptReplay.join certDb 59690 59691 59692 r59690 r59691))) (OptReplay.join certDb 59692 59694 59697 (OptReplay.join certDb 59692 59693 59694 r59692 r59693) (OptReplay.join certDb 59694 59695 59697 r59694 (OptReplay.join certDb 59695 59696 59697 r59695 r59696))))) (OptReplay.join certDb 59697 59707 59717 (OptReplay.join certDb 59697 59702 59707 (OptReplay.join certDb 59697 59699 59702 (OptReplay.join certDb 59697 59698 59699 r59697 r59698) (OptReplay.join certDb 59699 59700 59702 r59699 (OptReplay.join certDb 59700 59701 59702 r59700 r59701))) (OptReplay.join certDb 59702 59704 59707 (OptReplay.join certDb 59702 59703 59704 r59702 r59703) (OptReplay.join certDb 59704 59705 59707 r59704 (OptReplay.join certDb 59705 59706 59707 r59705 r59706)))) (OptReplay.join certDb 59707 59712 59717 (OptReplay.join certDb 59707 59709 59712 (OptReplay.join certDb 59707 59708 59709 r59707 r59708) (OptReplay.join certDb 59709 59710 59712 r59709 (OptReplay.join certDb 59710 59711 59712 r59710 r59711))) (OptReplay.join certDb 59712 59714 59717 (OptReplay.join certDb 59712 59713 59714 r59712 r59713) (OptReplay.join certDb 59714 59715 59717 r59714 (OptReplay.join certDb 59715 59716 59717 r59715 r59716)))))) (OptReplay.join certDb 59717 59737 59757 (OptReplay.join certDb 59717 59727 59737 (OptReplay.join certDb 59717 59722 59727 (OptReplay.join certDb 59717 59719 59722 (OptReplay.join certDb 59717 59718 59719 r59717 r59718) (OptReplay.join certDb 59719 59720 59722 r59719 (OptReplay.join certDb 59720 59721 59722 r59720 r59721))) (OptReplay.join certDb 59722 59724 59727 (OptReplay.join certDb 59722 59723 59724 r59722 r59723) (OptReplay.join certDb 59724 59725 59727 r59724 (OptReplay.join certDb 59725 59726 59727 r59725 r59726)))) (OptReplay.join certDb 59727 59732 59737 (OptReplay.join certDb 59727 59729 59732 (OptReplay.join certDb 59727 59728 59729 r59727 r59728) (OptReplay.join certDb 59729 59730 59732 r59729 (OptReplay.join certDb 59730 59731 59732 r59730 r59731))) (OptReplay.join certDb 59732 59734 59737 (OptReplay.join certDb 59732 59733 59734 r59732 r59733) (OptReplay.join certDb 59734 59735 59737 r59734 (OptReplay.join certDb 59735 59736 59737 r59735 r59736))))) (OptReplay.join certDb 59737 59747 59757 (OptReplay.join certDb 59737 59742 59747 (OptReplay.join certDb 59737 59739 59742 (OptReplay.join certDb 59737 59738 59739 r59737 r59738) (OptReplay.join certDb 59739 59740 59742 r59739 (OptReplay.join certDb 59740 59741 59742 r59740 r59741))) (OptReplay.join certDb 59742 59744 59747 (OptReplay.join certDb 59742 59743 59744 r59742 r59743) (OptReplay.join certDb 59744 59745 59747 r59744 (OptReplay.join certDb 59745 59746 59747 r59745 r59746)))) (OptReplay.join certDb 59747 59752 59757 (OptReplay.join certDb 59747 59749 59752 (OptReplay.join certDb 59747 59748 59749 r59747 r59748) (OptReplay.join certDb 59749 59750 59752 r59749 (OptReplay.join certDb 59750 59751 59752 r59750 r59751))) (OptReplay.join certDb 59752 59754 59757 (OptReplay.join certDb 59752 59753 59754 r59752 r59753) (OptReplay.join certDb 59754 59755 59757 r59754 (OptReplay.join certDb 59755 59756 59757 r59755 r59756)))))))) (OptReplay.join certDb 59757 59837 59917 (OptReplay.join certDb 59757 59797 59837 (OptReplay.join certDb 59757 59777 59797 (OptReplay.join certDb 59757 59767 59777 (OptReplay.join certDb 59757 59762 59767 (OptReplay.join certDb 59757 59759 59762 (OptReplay.join certDb 59757 59758 59759 r59757 r59758) (OptReplay.join certDb 59759 59760 59762 r59759 (OptReplay.join certDb 59760 59761 59762 r59760 r59761))) (OptReplay.join certDb 59762 59764 59767 (OptReplay.join certDb 59762 59763 59764 r59762 r59763) (OptReplay.join certDb 59764 59765 59767 r59764 (OptReplay.join certDb 59765 59766 59767 r59765 r59766)))) (OptReplay.join certDb 59767 59772 59777 (OptReplay.join certDb 59767 59769 59772 (OptReplay.join certDb 59767 59768 59769 r59767 r59768) (OptReplay.join certDb 59769 59770 59772 r59769 (OptReplay.join certDb 59770 59771 59772 r59770 r59771))) (OptReplay.join certDb 59772 59774 59777 (OptReplay.join certDb 59772 59773 59774 r59772 r59773) (OptReplay.join certDb 59774 59775 59777 r59774 (OptReplay.join certDb 59775 59776 59777 r59775 r59776))))) (OptReplay.join certDb 59777 59787 59797 (OptReplay.join certDb 59777 59782 59787 (OptReplay.join certDb 59777 59779 59782 (OptReplay.join certDb 59777 59778 59779 r59777 r59778) (OptReplay.join certDb 59779 59780 59782 r59779 (OptReplay.join certDb 59780 59781 59782 r59780 r59781))) (OptReplay.join certDb 59782 59784 59787 (OptReplay.join certDb 59782 59783 59784 r59782 r59783) (OptReplay.join certDb 59784 59785 59787 r59784 (OptReplay.join certDb 59785 59786 59787 r59785 r59786)))) (OptReplay.join certDb 59787 59792 59797 (OptReplay.join certDb 59787 59789 59792 (OptReplay.join certDb 59787 59788 59789 r59787 r59788) (OptReplay.join certDb 59789 59790 59792 r59789 (OptReplay.join certDb 59790 59791 59792 r59790 r59791))) (OptReplay.join certDb 59792 59794 59797 (OptReplay.join certDb 59792 59793 59794 r59792 r59793) (OptReplay.join certDb 59794 59795 59797 r59794 (OptReplay.join certDb 59795 59796 59797 r59795 r59796)))))) (OptReplay.join certDb 59797 59817 59837 (OptReplay.join certDb 59797 59807 59817 (OptReplay.join certDb 59797 59802 59807 (OptReplay.join certDb 59797 59799 59802 (OptReplay.join certDb 59797 59798 59799 r59797 r59798) (OptReplay.join certDb 59799 59800 59802 r59799 (OptReplay.join certDb 59800 59801 59802 r59800 r59801))) (OptReplay.join certDb 59802 59804 59807 (OptReplay.join certDb 59802 59803 59804 r59802 r59803) (OptReplay.join certDb 59804 59805 59807 r59804 (OptReplay.join certDb 59805 59806 59807 r59805 r59806)))) (OptReplay.join certDb 59807 59812 59817 (OptReplay.join certDb 59807 59809 59812 (OptReplay.join certDb 59807 59808 59809 r59807 r59808) (OptReplay.join certDb 59809 59810 59812 r59809 (OptReplay.join certDb 59810 59811 59812 r59810 r59811))) (OptReplay.join certDb 59812 59814 59817 (OptReplay.join certDb 59812 59813 59814 r59812 r59813) (OptReplay.join certDb 59814 59815 59817 r59814 (OptReplay.join certDb 59815 59816 59817 r59815 r59816))))) (OptReplay.join certDb 59817 59827 59837 (OptReplay.join certDb 59817 59822 59827 (OptReplay.join certDb 59817 59819 59822 (OptReplay.join certDb 59817 59818 59819 r59817 r59818) (OptReplay.join certDb 59819 59820 59822 r59819 (OptReplay.join certDb 59820 59821 59822 r59820 r59821))) (OptReplay.join certDb 59822 59824 59827 (OptReplay.join certDb 59822 59823 59824 r59822 r59823) (OptReplay.join certDb 59824 59825 59827 r59824 (OptReplay.join certDb 59825 59826 59827 r59825 r59826)))) (OptReplay.join certDb 59827 59832 59837 (OptReplay.join certDb 59827 59829 59832 (OptReplay.join certDb 59827 59828 59829 r59827 r59828) (OptReplay.join certDb 59829 59830 59832 r59829 (OptReplay.join certDb 59830 59831 59832 r59830 r59831))) (OptReplay.join certDb 59832 59834 59837 (OptReplay.join certDb 59832 59833 59834 r59832 r59833) (OptReplay.join certDb 59834 59835 59837 r59834 (OptReplay.join certDb 59835 59836 59837 r59835 r59836))))))) (OptReplay.join certDb 59837 59877 59917 (OptReplay.join certDb 59837 59857 59877 (OptReplay.join certDb 59837 59847 59857 (OptReplay.join certDb 59837 59842 59847 (OptReplay.join certDb 59837 59839 59842 (OptReplay.join certDb 59837 59838 59839 r59837 r59838) (OptReplay.join certDb 59839 59840 59842 r59839 (OptReplay.join certDb 59840 59841 59842 r59840 r59841))) (OptReplay.join certDb 59842 59844 59847 (OptReplay.join certDb 59842 59843 59844 r59842 r59843) (OptReplay.join certDb 59844 59845 59847 r59844 (OptReplay.join certDb 59845 59846 59847 r59845 r59846)))) (OptReplay.join certDb 59847 59852 59857 (OptReplay.join certDb 59847 59849 59852 (OptReplay.join certDb 59847 59848 59849 r59847 r59848) (OptReplay.join certDb 59849 59850 59852 r59849 (OptReplay.join certDb 59850 59851 59852 r59850 r59851))) (OptReplay.join certDb 59852 59854 59857 (OptReplay.join certDb 59852 59853 59854 r59852 r59853) (OptReplay.join certDb 59854 59855 59857 r59854 (OptReplay.join certDb 59855 59856 59857 r59855 r59856))))) (OptReplay.join certDb 59857 59867 59877 (OptReplay.join certDb 59857 59862 59867 (OptReplay.join certDb 59857 59859 59862 (OptReplay.join certDb 59857 59858 59859 r59857 r59858) (OptReplay.join certDb 59859 59860 59862 r59859 (OptReplay.join certDb 59860 59861 59862 r59860 r59861))) (OptReplay.join certDb 59862 59864 59867 (OptReplay.join certDb 59862 59863 59864 r59862 r59863) (OptReplay.join certDb 59864 59865 59867 r59864 (OptReplay.join certDb 59865 59866 59867 r59865 r59866)))) (OptReplay.join certDb 59867 59872 59877 (OptReplay.join certDb 59867 59869 59872 (OptReplay.join certDb 59867 59868 59869 r59867 r59868) (OptReplay.join certDb 59869 59870 59872 r59869 (OptReplay.join certDb 59870 59871 59872 r59870 r59871))) (OptReplay.join certDb 59872 59874 59877 (OptReplay.join certDb 59872 59873 59874 r59872 r59873) (OptReplay.join certDb 59874 59875 59877 r59874 (OptReplay.join certDb 59875 59876 59877 r59875 r59876)))))) (OptReplay.join certDb 59877 59897 59917 (OptReplay.join certDb 59877 59887 59897 (OptReplay.join certDb 59877 59882 59887 (OptReplay.join certDb 59877 59879 59882 (OptReplay.join certDb 59877 59878 59879 r59877 r59878) (OptReplay.join certDb 59879 59880 59882 r59879 (OptReplay.join certDb 59880 59881 59882 r59880 r59881))) (OptReplay.join certDb 59882 59884 59887 (OptReplay.join certDb 59882 59883 59884 r59882 r59883) (OptReplay.join certDb 59884 59885 59887 r59884 (OptReplay.join certDb 59885 59886 59887 r59885 r59886)))) (OptReplay.join certDb 59887 59892 59897 (OptReplay.join certDb 59887 59889 59892 (OptReplay.join certDb 59887 59888 59889 r59887 r59888) (OptReplay.join certDb 59889 59890 59892 r59889 (OptReplay.join certDb 59890 59891 59892 r59890 r59891))) (OptReplay.join certDb 59892 59894 59897 (OptReplay.join certDb 59892 59893 59894 r59892 r59893) (OptReplay.join certDb 59894 59895 59897 r59894 (OptReplay.join certDb 59895 59896 59897 r59895 r59896))))) (OptReplay.join certDb 59897 59907 59917 (OptReplay.join certDb 59897 59902 59907 (OptReplay.join certDb 59897 59899 59902 (OptReplay.join certDb 59897 59898 59899 r59897 r59898) (OptReplay.join certDb 59899 59900 59902 r59899 (OptReplay.join certDb 59900 59901 59902 r59900 r59901))) (OptReplay.join certDb 59902 59904 59907 (OptReplay.join certDb 59902 59903 59904 r59902 r59903) (OptReplay.join certDb 59904 59905 59907 r59904 (OptReplay.join certDb 59905 59906 59907 r59905 r59906)))) (OptReplay.join certDb 59907 59912 59917 (OptReplay.join certDb 59907 59909 59912 (OptReplay.join certDb 59907 59908 59909 r59907 r59908) (OptReplay.join certDb 59909 59910 59912 r59909 (OptReplay.join certDb 59910 59911 59912 r59910 r59911))) (OptReplay.join certDb 59912 59914 59917 (OptReplay.join certDb 59912 59913 59914 r59912 r59913) (OptReplay.join certDb 59914 59915 59917 r59914 (OptReplay.join certDb 59915 59916 59917 r59915 r59916)))))))))) (OptReplay.join certDb 59917 60237 60557 (OptReplay.join certDb 59917 60077 60237 (OptReplay.join certDb 59917 59997 60077 (OptReplay.join certDb 59917 59957 59997 (OptReplay.join certDb 59917 59937 59957 (OptReplay.join certDb 59917 59927 59937 (OptReplay.join certDb 59917 59922 59927 (OptReplay.join certDb 59917 59919 59922 (OptReplay.join certDb 59917 59918 59919 r59917 r59918) (OptReplay.join certDb 59919 59920 59922 r59919 (OptReplay.join certDb 59920 59921 59922 r59920 r59921))) (OptReplay.join certDb 59922 59924 59927 (OptReplay.join certDb 59922 59923 59924 r59922 r59923) (OptReplay.join certDb 59924 59925 59927 r59924 (OptReplay.join certDb 59925 59926 59927 r59925 r59926)))) (OptReplay.join certDb 59927 59932 59937 (OptReplay.join certDb 59927 59929 59932 (OptReplay.join certDb 59927 59928 59929 r59927 r59928) (OptReplay.join certDb 59929 59930 59932 r59929 (OptReplay.join certDb 59930 59931 59932 r59930 r59931))) (OptReplay.join certDb 59932 59934 59937 (OptReplay.join certDb 59932 59933 59934 r59932 r59933) (OptReplay.join certDb 59934 59935 59937 r59934 (OptReplay.join certDb 59935 59936 59937 r59935 r59936))))) (OptReplay.join certDb 59937 59947 59957 (OptReplay.join certDb 59937 59942 59947 (OptReplay.join certDb 59937 59939 59942 (OptReplay.join certDb 59937 59938 59939 r59937 r59938) (OptReplay.join certDb 59939 59940 59942 r59939 (OptReplay.join certDb 59940 59941 59942 r59940 r59941))) (OptReplay.join certDb 59942 59944 59947 (OptReplay.join certDb 59942 59943 59944 r59942 r59943) (OptReplay.join certDb 59944 59945 59947 r59944 (OptReplay.join certDb 59945 59946 59947 r59945 r59946)))) (OptReplay.join certDb 59947 59952 59957 (OptReplay.join certDb 59947 59949 59952 (OptReplay.join certDb 59947 59948 59949 r59947 r59948) (OptReplay.join certDb 59949 59950 59952 r59949 (OptReplay.join certDb 59950 59951 59952 r59950 r59951))) (OptReplay.join certDb 59952 59954 59957 (OptReplay.join certDb 59952 59953 59954 r59952 r59953) (OptReplay.join certDb 59954 59955 59957 r59954 (OptReplay.join certDb 59955 59956 59957 r59955 r59956)))))) (OptReplay.join certDb 59957 59977 59997 (OptReplay.join certDb 59957 59967 59977 (OptReplay.join certDb 59957 59962 59967 (OptReplay.join certDb 59957 59959 59962 (OptReplay.join certDb 59957 59958 59959 r59957 r59958) (OptReplay.join certDb 59959 59960 59962 r59959 (OptReplay.join certDb 59960 59961 59962 r59960 r59961))) (OptReplay.join certDb 59962 59964 59967 (OptReplay.join certDb 59962 59963 59964 r59962 r59963) (OptReplay.join certDb 59964 59965 59967 r59964 (OptReplay.join certDb 59965 59966 59967 r59965 r59966)))) (OptReplay.join certDb 59967 59972 59977 (OptReplay.join certDb 59967 59969 59972 (OptReplay.join certDb 59967 59968 59969 r59967 r59968) (OptReplay.join certDb 59969 59970 59972 r59969 (OptReplay.join certDb 59970 59971 59972 r59970 r59971))) (OptReplay.join certDb 59972 59974 59977 (OptReplay.join certDb 59972 59973 59974 r59972 r59973) (OptReplay.join certDb 59974 59975 59977 r59974 (OptReplay.join certDb 59975 59976 59977 r59975 r59976))))) (OptReplay.join certDb 59977 59987 59997 (OptReplay.join certDb 59977 59982 59987 (OptReplay.join certDb 59977 59979 59982 (OptReplay.join certDb 59977 59978 59979 r59977 r59978) (OptReplay.join certDb 59979 59980 59982 r59979 (OptReplay.join certDb 59980 59981 59982 r59980 r59981))) (OptReplay.join certDb 59982 59984 59987 (OptReplay.join certDb 59982 59983 59984 r59982 r59983) (OptReplay.join certDb 59984 59985 59987 r59984 (OptReplay.join certDb 59985 59986 59987 r59985 r59986)))) (OptReplay.join certDb 59987 59992 59997 (OptReplay.join certDb 59987 59989 59992 (OptReplay.join certDb 59987 59988 59989 r59987 r59988) (OptReplay.join certDb 59989 59990 59992 r59989 (OptReplay.join certDb 59990 59991 59992 r59990 r59991))) (OptReplay.join certDb 59992 59994 59997 (OptReplay.join certDb 59992 59993 59994 r59992 r59993) (OptReplay.join certDb 59994 59995 59997 r59994 (OptReplay.join certDb 59995 59996 59997 r59995 r59996))))))) (OptReplay.join certDb 59997 60037 60077 (OptReplay.join certDb 59997 60017 60037 (OptReplay.join certDb 59997 60007 60017 (OptReplay.join certDb 59997 60002 60007 (OptReplay.join certDb 59997 59999 60002 (OptReplay.join certDb 59997 59998 59999 r59997 r59998) (OptReplay.join certDb 59999 60000 60002 r59999 (OptReplay.join certDb 60000 60001 60002 r60000 r60001))) (OptReplay.join certDb 60002 60004 60007 (OptReplay.join certDb 60002 60003 60004 r60002 r60003) (OptReplay.join certDb 60004 60005 60007 r60004 (OptReplay.join certDb 60005 60006 60007 r60005 r60006)))) (OptReplay.join certDb 60007 60012 60017 (OptReplay.join certDb 60007 60009 60012 (OptReplay.join certDb 60007 60008 60009 r60007 r60008) (OptReplay.join certDb 60009 60010 60012 r60009 (OptReplay.join certDb 60010 60011 60012 r60010 r60011))) (OptReplay.join certDb 60012 60014 60017 (OptReplay.join certDb 60012 60013 60014 r60012 r60013) (OptReplay.join certDb 60014 60015 60017 r60014 (OptReplay.join certDb 60015 60016 60017 r60015 r60016))))) (OptReplay.join certDb 60017 60027 60037 (OptReplay.join certDb 60017 60022 60027 (OptReplay.join certDb 60017 60019 60022 (OptReplay.join certDb 60017 60018 60019 r60017 r60018) (OptReplay.join certDb 60019 60020 60022 r60019 (OptReplay.join certDb 60020 60021 60022 r60020 r60021))) (OptReplay.join certDb 60022 60024 60027 (OptReplay.join certDb 60022 60023 60024 r60022 r60023) (OptReplay.join certDb 60024 60025 60027 r60024 (OptReplay.join certDb 60025 60026 60027 r60025 r60026)))) (OptReplay.join certDb 60027 60032 60037 (OptReplay.join certDb 60027 60029 60032 (OptReplay.join certDb 60027 60028 60029 r60027 r60028) (OptReplay.join certDb 60029 60030 60032 r60029 (OptReplay.join certDb 60030 60031 60032 r60030 r60031))) (OptReplay.join certDb 60032 60034 60037 (OptReplay.join certDb 60032 60033 60034 r60032 r60033) (OptReplay.join certDb 60034 60035 60037 r60034 (OptReplay.join certDb 60035 60036 60037 r60035 r60036)))))) (OptReplay.join certDb 60037 60057 60077 (OptReplay.join certDb 60037 60047 60057 (OptReplay.join certDb 60037 60042 60047 (OptReplay.join certDb 60037 60039 60042 (OptReplay.join certDb 60037 60038 60039 r60037 r60038) (OptReplay.join certDb 60039 60040 60042 r60039 (OptReplay.join certDb 60040 60041 60042 r60040 r60041))) (OptReplay.join certDb 60042 60044 60047 (OptReplay.join certDb 60042 60043 60044 r60042 r60043) (OptReplay.join certDb 60044 60045 60047 r60044 (OptReplay.join certDb 60045 60046 60047 r60045 r60046)))) (OptReplay.join certDb 60047 60052 60057 (OptReplay.join certDb 60047 60049 60052 (OptReplay.join certDb 60047 60048 60049 r60047 r60048) (OptReplay.join certDb 60049 60050 60052 r60049 (OptReplay.join certDb 60050 60051 60052 r60050 r60051))) (OptReplay.join certDb 60052 60054 60057 (OptReplay.join certDb 60052 60053 60054 r60052 r60053) (OptReplay.join certDb 60054 60055 60057 r60054 (OptReplay.join certDb 60055 60056 60057 r60055 r60056))))) (OptReplay.join certDb 60057 60067 60077 (OptReplay.join certDb 60057 60062 60067 (OptReplay.join certDb 60057 60059 60062 (OptReplay.join certDb 60057 60058 60059 r60057 r60058) (OptReplay.join certDb 60059 60060 60062 r60059 (OptReplay.join certDb 60060 60061 60062 r60060 r60061))) (OptReplay.join certDb 60062 60064 60067 (OptReplay.join certDb 60062 60063 60064 r60062 r60063) (OptReplay.join certDb 60064 60065 60067 r60064 (OptReplay.join certDb 60065 60066 60067 r60065 r60066)))) (OptReplay.join certDb 60067 60072 60077 (OptReplay.join certDb 60067 60069 60072 (OptReplay.join certDb 60067 60068 60069 r60067 r60068) (OptReplay.join certDb 60069 60070 60072 r60069 (OptReplay.join certDb 60070 60071 60072 r60070 r60071))) (OptReplay.join certDb 60072 60074 60077 (OptReplay.join certDb 60072 60073 60074 r60072 r60073) (OptReplay.join certDb 60074 60075 60077 r60074 (OptReplay.join certDb 60075 60076 60077 r60075 r60076)))))))) (OptReplay.join certDb 60077 60157 60237 (OptReplay.join certDb 60077 60117 60157 (OptReplay.join certDb 60077 60097 60117 (OptReplay.join certDb 60077 60087 60097 (OptReplay.join certDb 60077 60082 60087 (OptReplay.join certDb 60077 60079 60082 (OptReplay.join certDb 60077 60078 60079 r60077 r60078) (OptReplay.join certDb 60079 60080 60082 r60079 (OptReplay.join certDb 60080 60081 60082 r60080 r60081))) (OptReplay.join certDb 60082 60084 60087 (OptReplay.join certDb 60082 60083 60084 r60082 r60083) (OptReplay.join certDb 60084 60085 60087 r60084 (OptReplay.join certDb 60085 60086 60087 r60085 r60086)))) (OptReplay.join certDb 60087 60092 60097 (OptReplay.join certDb 60087 60089 60092 (OptReplay.join certDb 60087 60088 60089 r60087 r60088) (OptReplay.join certDb 60089 60090 60092 r60089 (OptReplay.join certDb 60090 60091 60092 r60090 r60091))) (OptReplay.join certDb 60092 60094 60097 (OptReplay.join certDb 60092 60093 60094 r60092 r60093) (OptReplay.join certDb 60094 60095 60097 r60094 (OptReplay.join certDb 60095 60096 60097 r60095 r60096))))) (OptReplay.join certDb 60097 60107 60117 (OptReplay.join certDb 60097 60102 60107 (OptReplay.join certDb 60097 60099 60102 (OptReplay.join certDb 60097 60098 60099 r60097 r60098) (OptReplay.join certDb 60099 60100 60102 r60099 (OptReplay.join certDb 60100 60101 60102 r60100 r60101))) (OptReplay.join certDb 60102 60104 60107 (OptReplay.join certDb 60102 60103 60104 r60102 r60103) (OptReplay.join certDb 60104 60105 60107 r60104 (OptReplay.join certDb 60105 60106 60107 r60105 r60106)))) (OptReplay.join certDb 60107 60112 60117 (OptReplay.join certDb 60107 60109 60112 (OptReplay.join certDb 60107 60108 60109 r60107 r60108) (OptReplay.join certDb 60109 60110 60112 r60109 (OptReplay.join certDb 60110 60111 60112 r60110 r60111))) (OptReplay.join certDb 60112 60114 60117 (OptReplay.join certDb 60112 60113 60114 r60112 r60113) (OptReplay.join certDb 60114 60115 60117 r60114 (OptReplay.join certDb 60115 60116 60117 r60115 r60116)))))) (OptReplay.join certDb 60117 60137 60157 (OptReplay.join certDb 60117 60127 60137 (OptReplay.join certDb 60117 60122 60127 (OptReplay.join certDb 60117 60119 60122 (OptReplay.join certDb 60117 60118 60119 r60117 r60118) (OptReplay.join certDb 60119 60120 60122 r60119 (OptReplay.join certDb 60120 60121 60122 r60120 r60121))) (OptReplay.join certDb 60122 60124 60127 (OptReplay.join certDb 60122 60123 60124 r60122 r60123) (OptReplay.join certDb 60124 60125 60127 r60124 (OptReplay.join certDb 60125 60126 60127 r60125 r60126)))) (OptReplay.join certDb 60127 60132 60137 (OptReplay.join certDb 60127 60129 60132 (OptReplay.join certDb 60127 60128 60129 r60127 r60128) (OptReplay.join certDb 60129 60130 60132 r60129 (OptReplay.join certDb 60130 60131 60132 r60130 r60131))) (OptReplay.join certDb 60132 60134 60137 (OptReplay.join certDb 60132 60133 60134 r60132 r60133) (OptReplay.join certDb 60134 60135 60137 r60134 (OptReplay.join certDb 60135 60136 60137 r60135 r60136))))) (OptReplay.join certDb 60137 60147 60157 (OptReplay.join certDb 60137 60142 60147 (OptReplay.join certDb 60137 60139 60142 (OptReplay.join certDb 60137 60138 60139 r60137 r60138) (OptReplay.join certDb 60139 60140 60142 r60139 (OptReplay.join certDb 60140 60141 60142 r60140 r60141))) (OptReplay.join certDb 60142 60144 60147 (OptReplay.join certDb 60142 60143 60144 r60142 r60143) (OptReplay.join certDb 60144 60145 60147 r60144 (OptReplay.join certDb 60145 60146 60147 r60145 r60146)))) (OptReplay.join certDb 60147 60152 60157 (OptReplay.join certDb 60147 60149 60152 (OptReplay.join certDb 60147 60148 60149 r60147 r60148) (OptReplay.join certDb 60149 60150 60152 r60149 (OptReplay.join certDb 60150 60151 60152 r60150 r60151))) (OptReplay.join certDb 60152 60154 60157 (OptReplay.join certDb 60152 60153 60154 r60152 r60153) (OptReplay.join certDb 60154 60155 60157 r60154 (OptReplay.join certDb 60155 60156 60157 r60155 r60156))))))) (OptReplay.join certDb 60157 60197 60237 (OptReplay.join certDb 60157 60177 60197 (OptReplay.join certDb 60157 60167 60177 (OptReplay.join certDb 60157 60162 60167 (OptReplay.join certDb 60157 60159 60162 (OptReplay.join certDb 60157 60158 60159 r60157 r60158) (OptReplay.join certDb 60159 60160 60162 r60159 (OptReplay.join certDb 60160 60161 60162 r60160 r60161))) (OptReplay.join certDb 60162 60164 60167 (OptReplay.join certDb 60162 60163 60164 r60162 r60163) (OptReplay.join certDb 60164 60165 60167 r60164 (OptReplay.join certDb 60165 60166 60167 r60165 r60166)))) (OptReplay.join certDb 60167 60172 60177 (OptReplay.join certDb 60167 60169 60172 (OptReplay.join certDb 60167 60168 60169 r60167 r60168) (OptReplay.join certDb 60169 60170 60172 r60169 (OptReplay.join certDb 60170 60171 60172 r60170 r60171))) (OptReplay.join certDb 60172 60174 60177 (OptReplay.join certDb 60172 60173 60174 r60172 r60173) (OptReplay.join certDb 60174 60175 60177 r60174 (OptReplay.join certDb 60175 60176 60177 r60175 r60176))))) (OptReplay.join certDb 60177 60187 60197 (OptReplay.join certDb 60177 60182 60187 (OptReplay.join certDb 60177 60179 60182 (OptReplay.join certDb 60177 60178 60179 r60177 r60178) (OptReplay.join certDb 60179 60180 60182 r60179 (OptReplay.join certDb 60180 60181 60182 r60180 r60181))) (OptReplay.join certDb 60182 60184 60187 (OptReplay.join certDb 60182 60183 60184 r60182 r60183) (OptReplay.join certDb 60184 60185 60187 r60184 (OptReplay.join certDb 60185 60186 60187 r60185 r60186)))) (OptReplay.join certDb 60187 60192 60197 (OptReplay.join certDb 60187 60189 60192 (OptReplay.join certDb 60187 60188 60189 r60187 r60188) (OptReplay.join certDb 60189 60190 60192 r60189 (OptReplay.join certDb 60190 60191 60192 r60190 r60191))) (OptReplay.join certDb 60192 60194 60197 (OptReplay.join certDb 60192 60193 60194 r60192 r60193) (OptReplay.join certDb 60194 60195 60197 r60194 (OptReplay.join certDb 60195 60196 60197 r60195 r60196)))))) (OptReplay.join certDb 60197 60217 60237 (OptReplay.join certDb 60197 60207 60217 (OptReplay.join certDb 60197 60202 60207 (OptReplay.join certDb 60197 60199 60202 (OptReplay.join certDb 60197 60198 60199 r60197 r60198) (OptReplay.join certDb 60199 60200 60202 r60199 (OptReplay.join certDb 60200 60201 60202 r60200 r60201))) (OptReplay.join certDb 60202 60204 60207 (OptReplay.join certDb 60202 60203 60204 r60202 r60203) (OptReplay.join certDb 60204 60205 60207 r60204 (OptReplay.join certDb 60205 60206 60207 r60205 r60206)))) (OptReplay.join certDb 60207 60212 60217 (OptReplay.join certDb 60207 60209 60212 (OptReplay.join certDb 60207 60208 60209 r60207 r60208) (OptReplay.join certDb 60209 60210 60212 r60209 (OptReplay.join certDb 60210 60211 60212 r60210 r60211))) (OptReplay.join certDb 60212 60214 60217 (OptReplay.join certDb 60212 60213 60214 r60212 r60213) (OptReplay.join certDb 60214 60215 60217 r60214 (OptReplay.join certDb 60215 60216 60217 r60215 r60216))))) (OptReplay.join certDb 60217 60227 60237 (OptReplay.join certDb 60217 60222 60227 (OptReplay.join certDb 60217 60219 60222 (OptReplay.join certDb 60217 60218 60219 r60217 r60218) (OptReplay.join certDb 60219 60220 60222 r60219 (OptReplay.join certDb 60220 60221 60222 r60220 r60221))) (OptReplay.join certDb 60222 60224 60227 (OptReplay.join certDb 60222 60223 60224 r60222 r60223) (OptReplay.join certDb 60224 60225 60227 r60224 (OptReplay.join certDb 60225 60226 60227 r60225 r60226)))) (OptReplay.join certDb 60227 60232 60237 (OptReplay.join certDb 60227 60229 60232 (OptReplay.join certDb 60227 60228 60229 r60227 r60228) (OptReplay.join certDb 60229 60230 60232 r60229 (OptReplay.join certDb 60230 60231 60232 r60230 r60231))) (OptReplay.join certDb 60232 60234 60237 (OptReplay.join certDb 60232 60233 60234 r60232 r60233) (OptReplay.join certDb 60234 60235 60237 r60234 (OptReplay.join certDb 60235 60236 60237 r60235 r60236))))))))) (OptReplay.join certDb 60237 60397 60557 (OptReplay.join certDb 60237 60317 60397 (OptReplay.join certDb 60237 60277 60317 (OptReplay.join certDb 60237 60257 60277 (OptReplay.join certDb 60237 60247 60257 (OptReplay.join certDb 60237 60242 60247 (OptReplay.join certDb 60237 60239 60242 (OptReplay.join certDb 60237 60238 60239 r60237 r60238) (OptReplay.join certDb 60239 60240 60242 r60239 (OptReplay.join certDb 60240 60241 60242 r60240 r60241))) (OptReplay.join certDb 60242 60244 60247 (OptReplay.join certDb 60242 60243 60244 r60242 r60243) (OptReplay.join certDb 60244 60245 60247 r60244 (OptReplay.join certDb 60245 60246 60247 r60245 r60246)))) (OptReplay.join certDb 60247 60252 60257 (OptReplay.join certDb 60247 60249 60252 (OptReplay.join certDb 60247 60248 60249 r60247 r60248) (OptReplay.join certDb 60249 60250 60252 r60249 (OptReplay.join certDb 60250 60251 60252 r60250 r60251))) (OptReplay.join certDb 60252 60254 60257 (OptReplay.join certDb 60252 60253 60254 r60252 r60253) (OptReplay.join certDb 60254 60255 60257 r60254 (OptReplay.join certDb 60255 60256 60257 r60255 r60256))))) (OptReplay.join certDb 60257 60267 60277 (OptReplay.join certDb 60257 60262 60267 (OptReplay.join certDb 60257 60259 60262 (OptReplay.join certDb 60257 60258 60259 r60257 r60258) (OptReplay.join certDb 60259 60260 60262 r60259 (OptReplay.join certDb 60260 60261 60262 r60260 r60261))) (OptReplay.join certDb 60262 60264 60267 (OptReplay.join certDb 60262 60263 60264 r60262 r60263) (OptReplay.join certDb 60264 60265 60267 r60264 (OptReplay.join certDb 60265 60266 60267 r60265 r60266)))) (OptReplay.join certDb 60267 60272 60277 (OptReplay.join certDb 60267 60269 60272 (OptReplay.join certDb 60267 60268 60269 r60267 r60268) (OptReplay.join certDb 60269 60270 60272 r60269 (OptReplay.join certDb 60270 60271 60272 r60270 r60271))) (OptReplay.join certDb 60272 60274 60277 (OptReplay.join certDb 60272 60273 60274 r60272 r60273) (OptReplay.join certDb 60274 60275 60277 r60274 (OptReplay.join certDb 60275 60276 60277 r60275 r60276)))))) (OptReplay.join certDb 60277 60297 60317 (OptReplay.join certDb 60277 60287 60297 (OptReplay.join certDb 60277 60282 60287 (OptReplay.join certDb 60277 60279 60282 (OptReplay.join certDb 60277 60278 60279 r60277 r60278) (OptReplay.join certDb 60279 60280 60282 r60279 (OptReplay.join certDb 60280 60281 60282 r60280 r60281))) (OptReplay.join certDb 60282 60284 60287 (OptReplay.join certDb 60282 60283 60284 r60282 r60283) (OptReplay.join certDb 60284 60285 60287 r60284 (OptReplay.join certDb 60285 60286 60287 r60285 r60286)))) (OptReplay.join certDb 60287 60292 60297 (OptReplay.join certDb 60287 60289 60292 (OptReplay.join certDb 60287 60288 60289 r60287 r60288) (OptReplay.join certDb 60289 60290 60292 r60289 (OptReplay.join certDb 60290 60291 60292 r60290 r60291))) (OptReplay.join certDb 60292 60294 60297 (OptReplay.join certDb 60292 60293 60294 r60292 r60293) (OptReplay.join certDb 60294 60295 60297 r60294 (OptReplay.join certDb 60295 60296 60297 r60295 r60296))))) (OptReplay.join certDb 60297 60307 60317 (OptReplay.join certDb 60297 60302 60307 (OptReplay.join certDb 60297 60299 60302 (OptReplay.join certDb 60297 60298 60299 r60297 r60298) (OptReplay.join certDb 60299 60300 60302 r60299 (OptReplay.join certDb 60300 60301 60302 r60300 r60301))) (OptReplay.join certDb 60302 60304 60307 (OptReplay.join certDb 60302 60303 60304 r60302 r60303) (OptReplay.join certDb 60304 60305 60307 r60304 (OptReplay.join certDb 60305 60306 60307 r60305 r60306)))) (OptReplay.join certDb 60307 60312 60317 (OptReplay.join certDb 60307 60309 60312 (OptReplay.join certDb 60307 60308 60309 r60307 r60308) (OptReplay.join certDb 60309 60310 60312 r60309 (OptReplay.join certDb 60310 60311 60312 r60310 r60311))) (OptReplay.join certDb 60312 60314 60317 (OptReplay.join certDb 60312 60313 60314 r60312 r60313) (OptReplay.join certDb 60314 60315 60317 r60314 (OptReplay.join certDb 60315 60316 60317 r60315 r60316))))))) (OptReplay.join certDb 60317 60357 60397 (OptReplay.join certDb 60317 60337 60357 (OptReplay.join certDb 60317 60327 60337 (OptReplay.join certDb 60317 60322 60327 (OptReplay.join certDb 60317 60319 60322 (OptReplay.join certDb 60317 60318 60319 r60317 r60318) (OptReplay.join certDb 60319 60320 60322 r60319 (OptReplay.join certDb 60320 60321 60322 r60320 r60321))) (OptReplay.join certDb 60322 60324 60327 (OptReplay.join certDb 60322 60323 60324 r60322 r60323) (OptReplay.join certDb 60324 60325 60327 r60324 (OptReplay.join certDb 60325 60326 60327 r60325 r60326)))) (OptReplay.join certDb 60327 60332 60337 (OptReplay.join certDb 60327 60329 60332 (OptReplay.join certDb 60327 60328 60329 r60327 r60328) (OptReplay.join certDb 60329 60330 60332 r60329 (OptReplay.join certDb 60330 60331 60332 r60330 r60331))) (OptReplay.join certDb 60332 60334 60337 (OptReplay.join certDb 60332 60333 60334 r60332 r60333) (OptReplay.join certDb 60334 60335 60337 r60334 (OptReplay.join certDb 60335 60336 60337 r60335 r60336))))) (OptReplay.join certDb 60337 60347 60357 (OptReplay.join certDb 60337 60342 60347 (OptReplay.join certDb 60337 60339 60342 (OptReplay.join certDb 60337 60338 60339 r60337 r60338) (OptReplay.join certDb 60339 60340 60342 r60339 (OptReplay.join certDb 60340 60341 60342 r60340 r60341))) (OptReplay.join certDb 60342 60344 60347 (OptReplay.join certDb 60342 60343 60344 r60342 r60343) (OptReplay.join certDb 60344 60345 60347 r60344 (OptReplay.join certDb 60345 60346 60347 r60345 r60346)))) (OptReplay.join certDb 60347 60352 60357 (OptReplay.join certDb 60347 60349 60352 (OptReplay.join certDb 60347 60348 60349 r60347 r60348) (OptReplay.join certDb 60349 60350 60352 r60349 (OptReplay.join certDb 60350 60351 60352 r60350 r60351))) (OptReplay.join certDb 60352 60354 60357 (OptReplay.join certDb 60352 60353 60354 r60352 r60353) (OptReplay.join certDb 60354 60355 60357 r60354 (OptReplay.join certDb 60355 60356 60357 r60355 r60356)))))) (OptReplay.join certDb 60357 60377 60397 (OptReplay.join certDb 60357 60367 60377 (OptReplay.join certDb 60357 60362 60367 (OptReplay.join certDb 60357 60359 60362 (OptReplay.join certDb 60357 60358 60359 r60357 r60358) (OptReplay.join certDb 60359 60360 60362 r60359 (OptReplay.join certDb 60360 60361 60362 r60360 r60361))) (OptReplay.join certDb 60362 60364 60367 (OptReplay.join certDb 60362 60363 60364 r60362 r60363) (OptReplay.join certDb 60364 60365 60367 r60364 (OptReplay.join certDb 60365 60366 60367 r60365 r60366)))) (OptReplay.join certDb 60367 60372 60377 (OptReplay.join certDb 60367 60369 60372 (OptReplay.join certDb 60367 60368 60369 r60367 r60368) (OptReplay.join certDb 60369 60370 60372 r60369 (OptReplay.join certDb 60370 60371 60372 r60370 r60371))) (OptReplay.join certDb 60372 60374 60377 (OptReplay.join certDb 60372 60373 60374 r60372 r60373) (OptReplay.join certDb 60374 60375 60377 r60374 (OptReplay.join certDb 60375 60376 60377 r60375 r60376))))) (OptReplay.join certDb 60377 60387 60397 (OptReplay.join certDb 60377 60382 60387 (OptReplay.join certDb 60377 60379 60382 (OptReplay.join certDb 60377 60378 60379 r60377 r60378) (OptReplay.join certDb 60379 60380 60382 r60379 (OptReplay.join certDb 60380 60381 60382 r60380 r60381))) (OptReplay.join certDb 60382 60384 60387 (OptReplay.join certDb 60382 60383 60384 r60382 r60383) (OptReplay.join certDb 60384 60385 60387 r60384 (OptReplay.join certDb 60385 60386 60387 r60385 r60386)))) (OptReplay.join certDb 60387 60392 60397 (OptReplay.join certDb 60387 60389 60392 (OptReplay.join certDb 60387 60388 60389 r60387 r60388) (OptReplay.join certDb 60389 60390 60392 r60389 (OptReplay.join certDb 60390 60391 60392 r60390 r60391))) (OptReplay.join certDb 60392 60394 60397 (OptReplay.join certDb 60392 60393 60394 r60392 r60393) (OptReplay.join certDb 60394 60395 60397 r60394 (OptReplay.join certDb 60395 60396 60397 r60395 r60396)))))))) (OptReplay.join certDb 60397 60477 60557 (OptReplay.join certDb 60397 60437 60477 (OptReplay.join certDb 60397 60417 60437 (OptReplay.join certDb 60397 60407 60417 (OptReplay.join certDb 60397 60402 60407 (OptReplay.join certDb 60397 60399 60402 (OptReplay.join certDb 60397 60398 60399 r60397 r60398) (OptReplay.join certDb 60399 60400 60402 r60399 (OptReplay.join certDb 60400 60401 60402 r60400 r60401))) (OptReplay.join certDb 60402 60404 60407 (OptReplay.join certDb 60402 60403 60404 r60402 r60403) (OptReplay.join certDb 60404 60405 60407 r60404 (OptReplay.join certDb 60405 60406 60407 r60405 r60406)))) (OptReplay.join certDb 60407 60412 60417 (OptReplay.join certDb 60407 60409 60412 (OptReplay.join certDb 60407 60408 60409 r60407 r60408) (OptReplay.join certDb 60409 60410 60412 r60409 (OptReplay.join certDb 60410 60411 60412 r60410 r60411))) (OptReplay.join certDb 60412 60414 60417 (OptReplay.join certDb 60412 60413 60414 r60412 r60413) (OptReplay.join certDb 60414 60415 60417 r60414 (OptReplay.join certDb 60415 60416 60417 r60415 r60416))))) (OptReplay.join certDb 60417 60427 60437 (OptReplay.join certDb 60417 60422 60427 (OptReplay.join certDb 60417 60419 60422 (OptReplay.join certDb 60417 60418 60419 r60417 r60418) (OptReplay.join certDb 60419 60420 60422 r60419 (OptReplay.join certDb 60420 60421 60422 r60420 r60421))) (OptReplay.join certDb 60422 60424 60427 (OptReplay.join certDb 60422 60423 60424 r60422 r60423) (OptReplay.join certDb 60424 60425 60427 r60424 (OptReplay.join certDb 60425 60426 60427 r60425 r60426)))) (OptReplay.join certDb 60427 60432 60437 (OptReplay.join certDb 60427 60429 60432 (OptReplay.join certDb 60427 60428 60429 r60427 r60428) (OptReplay.join certDb 60429 60430 60432 r60429 (OptReplay.join certDb 60430 60431 60432 r60430 r60431))) (OptReplay.join certDb 60432 60434 60437 (OptReplay.join certDb 60432 60433 60434 r60432 r60433) (OptReplay.join certDb 60434 60435 60437 r60434 (OptReplay.join certDb 60435 60436 60437 r60435 r60436)))))) (OptReplay.join certDb 60437 60457 60477 (OptReplay.join certDb 60437 60447 60457 (OptReplay.join certDb 60437 60442 60447 (OptReplay.join certDb 60437 60439 60442 (OptReplay.join certDb 60437 60438 60439 r60437 r60438) (OptReplay.join certDb 60439 60440 60442 r60439 (OptReplay.join certDb 60440 60441 60442 r60440 r60441))) (OptReplay.join certDb 60442 60444 60447 (OptReplay.join certDb 60442 60443 60444 r60442 r60443) (OptReplay.join certDb 60444 60445 60447 r60444 (OptReplay.join certDb 60445 60446 60447 r60445 r60446)))) (OptReplay.join certDb 60447 60452 60457 (OptReplay.join certDb 60447 60449 60452 (OptReplay.join certDb 60447 60448 60449 r60447 r60448) (OptReplay.join certDb 60449 60450 60452 r60449 (OptReplay.join certDb 60450 60451 60452 r60450 r60451))) (OptReplay.join certDb 60452 60454 60457 (OptReplay.join certDb 60452 60453 60454 r60452 r60453) (OptReplay.join certDb 60454 60455 60457 r60454 (OptReplay.join certDb 60455 60456 60457 r60455 r60456))))) (OptReplay.join certDb 60457 60467 60477 (OptReplay.join certDb 60457 60462 60467 (OptReplay.join certDb 60457 60459 60462 (OptReplay.join certDb 60457 60458 60459 r60457 r60458) (OptReplay.join certDb 60459 60460 60462 r60459 (OptReplay.join certDb 60460 60461 60462 r60460 r60461))) (OptReplay.join certDb 60462 60464 60467 (OptReplay.join certDb 60462 60463 60464 r60462 r60463) (OptReplay.join certDb 60464 60465 60467 r60464 (OptReplay.join certDb 60465 60466 60467 r60465 r60466)))) (OptReplay.join certDb 60467 60472 60477 (OptReplay.join certDb 60467 60469 60472 (OptReplay.join certDb 60467 60468 60469 r60467 r60468) (OptReplay.join certDb 60469 60470 60472 r60469 (OptReplay.join certDb 60470 60471 60472 r60470 r60471))) (OptReplay.join certDb 60472 60474 60477 (OptReplay.join certDb 60472 60473 60474 r60472 r60473) (OptReplay.join certDb 60474 60475 60477 r60474 (OptReplay.join certDb 60475 60476 60477 r60475 r60476))))))) (OptReplay.join certDb 60477 60517 60557 (OptReplay.join certDb 60477 60497 60517 (OptReplay.join certDb 60477 60487 60497 (OptReplay.join certDb 60477 60482 60487 (OptReplay.join certDb 60477 60479 60482 (OptReplay.join certDb 60477 60478 60479 r60477 r60478) (OptReplay.join certDb 60479 60480 60482 r60479 (OptReplay.join certDb 60480 60481 60482 r60480 r60481))) (OptReplay.join certDb 60482 60484 60487 (OptReplay.join certDb 60482 60483 60484 r60482 r60483) (OptReplay.join certDb 60484 60485 60487 r60484 (OptReplay.join certDb 60485 60486 60487 r60485 r60486)))) (OptReplay.join certDb 60487 60492 60497 (OptReplay.join certDb 60487 60489 60492 (OptReplay.join certDb 60487 60488 60489 r60487 r60488) (OptReplay.join certDb 60489 60490 60492 r60489 (OptReplay.join certDb 60490 60491 60492 r60490 r60491))) (OptReplay.join certDb 60492 60494 60497 (OptReplay.join certDb 60492 60493 60494 r60492 r60493) (OptReplay.join certDb 60494 60495 60497 r60494 (OptReplay.join certDb 60495 60496 60497 r60495 r60496))))) (OptReplay.join certDb 60497 60507 60517 (OptReplay.join certDb 60497 60502 60507 (OptReplay.join certDb 60497 60499 60502 (OptReplay.join certDb 60497 60498 60499 r60497 r60498) (OptReplay.join certDb 60499 60500 60502 r60499 (OptReplay.join certDb 60500 60501 60502 r60500 r60501))) (OptReplay.join certDb 60502 60504 60507 (OptReplay.join certDb 60502 60503 60504 r60502 r60503) (OptReplay.join certDb 60504 60505 60507 r60504 (OptReplay.join certDb 60505 60506 60507 r60505 r60506)))) (OptReplay.join certDb 60507 60512 60517 (OptReplay.join certDb 60507 60509 60512 (OptReplay.join certDb 60507 60508 60509 r60507 r60508) (OptReplay.join certDb 60509 60510 60512 r60509 (OptReplay.join certDb 60510 60511 60512 r60510 r60511))) (OptReplay.join certDb 60512 60514 60517 (OptReplay.join certDb 60512 60513 60514 r60512 r60513) (OptReplay.join certDb 60514 60515 60517 r60514 (OptReplay.join certDb 60515 60516 60517 r60515 r60516)))))) (OptReplay.join certDb 60517 60537 60557 (OptReplay.join certDb 60517 60527 60537 (OptReplay.join certDb 60517 60522 60527 (OptReplay.join certDb 60517 60519 60522 (OptReplay.join certDb 60517 60518 60519 r60517 r60518) (OptReplay.join certDb 60519 60520 60522 r60519 (OptReplay.join certDb 60520 60521 60522 r60520 r60521))) (OptReplay.join certDb 60522 60524 60527 (OptReplay.join certDb 60522 60523 60524 r60522 r60523) (OptReplay.join certDb 60524 60525 60527 r60524 (OptReplay.join certDb 60525 60526 60527 r60525 r60526)))) (OptReplay.join certDb 60527 60532 60537 (OptReplay.join certDb 60527 60529 60532 (OptReplay.join certDb 60527 60528 60529 r60527 r60528) (OptReplay.join certDb 60529 60530 60532 r60529 (OptReplay.join certDb 60530 60531 60532 r60530 r60531))) (OptReplay.join certDb 60532 60534 60537 (OptReplay.join certDb 60532 60533 60534 r60532 r60533) (OptReplay.join certDb 60534 60535 60537 r60534 (OptReplay.join certDb 60535 60536 60537 r60535 r60536))))) (OptReplay.join certDb 60537 60547 60557 (OptReplay.join certDb 60537 60542 60547 (OptReplay.join certDb 60537 60539 60542 (OptReplay.join certDb 60537 60538 60539 r60537 r60538) (OptReplay.join certDb 60539 60540 60542 r60539 (OptReplay.join certDb 60540 60541 60542 r60540 r60541))) (OptReplay.join certDb 60542 60544 60547 (OptReplay.join certDb 60542 60543 60544 r60542 r60543) (OptReplay.join certDb 60544 60545 60547 r60544 (OptReplay.join certDb 60545 60546 60547 r60545 r60546)))) (OptReplay.join certDb 60547 60552 60557 (OptReplay.join certDb 60547 60549 60552 (OptReplay.join certDb 60547 60548 60549 r60547 r60548) (OptReplay.join certDb 60549 60550 60552 r60549 (OptReplay.join certDb 60550 60551 60552 r60550 r60551))) (OptReplay.join certDb 60552 60554 60557 (OptReplay.join certDb 60552 60553 60554 r60552 r60553) (OptReplay.join certDb 60554 60555 60557 r60554 (OptReplay.join certDb 60555 60556 60557 r60555 r60556))))))))))))

example : OptReplay.Span certDb 57997 60557 := @solution

#print axioms solution
