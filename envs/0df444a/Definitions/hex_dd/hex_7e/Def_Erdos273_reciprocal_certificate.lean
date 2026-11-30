-- Prove2me | Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
-- name    : Erdos273_reciprocal_certificate
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T20:46:05.690597+00:00
-- url     : https://prove2.me/theorems/dd7e3a05-3ef1-497b-980f-344602c23b27
-- title:
--   Erdős 273 reciprocal certificate functions
-- statement:
--   Computable branch checks for the finite reciprocal-sum bound in Erdős problem 273. The certificate groups half-periods by their small-prime exponents.
-- source:
--   https://prove2.me/theorems/daa3a2af-7381-4049-b045-fad3b2ca27ba

import Mathlib.Data.Nat.Log
import Definitions.hex_c3.hex_6a.Def_LL_Feed1122DecompJ1235Split_candidates

open LL_Feed1122DecompJ1235Split (candidates)

namespace Erdos273

def bound : Nat := 4000000
def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23]

/-- No trial divisor is found before the square root or the fuel limit. -/
def passesTrial (n : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | j, k + 1 =>
    if j * j > n then true
    else if n % j == 0 then false
    else passesTrial n (j + 2) k

def primes23 : List Nat := [
  3, 5, 7, 11, 13, 17, 19, 23]

def trialProduct23 : Nat :=
  111546435

def primes53 : List Nat := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def trialProduct53 : Nat :=
  16294579238595022365

def primes2828 : List Nat := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
  389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
  479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
  587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
  773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
  881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983,
  991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
  1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
  1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297,
  1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429,
  1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
  1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871,
  1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993,
  1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089,
  2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221,
  2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339,
  2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
  2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579,
  2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689,
  2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
  2797, 2801, 2803, 2819]

def trialProduct2828 : Nat :=
  8648970566062680366333169764004070327561202032636637 * (10^72)^16 +
  457782121893029029556868978428106266951571986855026114540268965890157146 * (10^72)^15 +
  115150672819343934366473229110395004565620216104367089734420697972361049 * (10^72)^14 +
  726899491542253437463598893343972386489067237193331453616366492971741057 * (10^72)^13 +
  332116819858760807470589496075394737671428927885586242520149143313296529 * (10^72)^12 +
  176168881165066171626811961747200409566040628963377844701211503736630838 * (10^72)^11 +
  625101132128994866513375293588376905629146948057228224275981450874641205 * (10^72)^10 +
  999240682087631823821766483478878241284947374793574315440782294896184653 * (10^72)^9 +
  960605801009537720986294000531787522764663089922571109294296052356452465 * (10^72)^8 +
  331221340001093467051388947510592370228733121729798307655163151878404435 * (10^72)^7 +
  350592613783257903979843393566288185954216540593549051514108422861771688 * (10^72)^6 +
  364824638081401853343793111068076037426132932231988738387743713116776689 * (10^72)^5 +
  810819146662858458123492937038421099794666357531183685431717878861689811 * (10^72)^4 +
  311623130442054239057600502256943164114367220654423611778205600623260164 * (10^72)^3 +
  810842408720583263548096900982764014622387651422299723747183298250671756 * (10^72)^2 +
  99235957345896261900042520216632952438319063765405973667921679188723798 * (10^72)^1 +
  843662758137297856716943820444226374841904247582751528863111025774459885

/-- A bounded Euclidean test. An unfinished comparison keeps the input. -/
def coprimeTest : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, a, b =>
    if a = 0 then b == 1
    else if a = 1 then true
    else coprimeTest fuel (b % a) a

def plausiblePrime (fuel n : Nat) : Bool :=
  if n ≤ 60 then passesTrial n 3 3
  else if fuel ≤ 12 then coprimeTest 40 n trialProduct23
  else if n ≤ 2828 then coprimeTest 40 n trialProduct53
  else coprimeTest 40 n trialProduct2828

def smallMask : Nat := 33542727543779740430490605455518991165603357328065026694872905989203690834796

def smallMark (d : Nat) : Bool :=
  (smallMask / 2^d) % 2 == 1

def mayContribute (fuel d : Nat) : Bool :=
  d >= 2 && (if d < 256 then smallMark d
    else if fuel ≤ 12 then true else plausiblePrime fuel (2 * d + 1))

def scaled (fuel m : Nat) (ds : List Nat) : Nat :=
  (ds.map (fun d => if mayContribute fuel d then m / d else 0)).sum

def scaledAll (m : Nat) (ds : List Nat) : Nat :=
  (ds.map (fun d => m / d)).sum

inductive CandidateTree
  | empty
  | node (value : Nat) (left right : CandidateTree)

def CandidateTree.toList : CandidateTree → List Nat
  | .empty => []
  | .node value left right => left.toList ++ value :: right.toList

def CandidateTree.has (n : Nat) : CandidateTree → Bool
  | .empty => false
  | .node value left right => if n = value then true else if n < value then left.has n else right.has n

def candidateIndex : CandidateTree :=
  (.node 4047120
  (.node 2096640
    (.node 1134000
      (.node 589680
        (.node 362880
          (.node 226800
            (.node 166320
              (.node 110880 (.node 65520 (.node 55440 .empty .empty) (.node 100800 .empty .empty)) (.node 151200 (.node 131040 .empty .empty) .empty))
              (.node 201600 (.node 196560 (.node 181440 .empty .empty) .empty) (.node 221760 (.node 205920 .empty .empty) .empty)))
            (.node 308880
              (.node 262080 (.node 241920 (.node 231840 .empty .empty) (.node 257040 .empty .empty)) (.node 302400 (.node 277200 .empty .empty) .empty))
              (.node 342720 (.node 332640 (.node 327600 .empty .empty) .empty) (.node 360360 (.node 347760 .empty .empty) .empty))))
          (.node 463680
            (.node 423360
              (.node 403200 (.node 388080 (.node 378000 .empty .empty) (.node 393120 .empty .empty)) (.node 415800 (.node 411840 .empty .empty) .empty))
              (.node 443520 (.node 438480 (.node 428400 .empty .empty) .empty) (.node 458640 (.node 453600 .empty .empty) .empty)))
            (.node 529200
              (.node 514080 (.node 498960 (.node 483840 .empty .empty) (.node 504000 .empty .empty)) (.node 524160 (.node 514800 .empty .empty) .empty))
              (.node 574560 (.node 554400 (.node 544320 .empty .empty) .empty) (.node 584640 (.node 579600 .empty .empty) .empty)))))
        (.node 861840
          (.node 725760
            (.node 665280
              (.node 635040 (.node 609840 (.node 604800 .empty .empty) (.node 617760 .empty .empty)) (.node 655200 (.node 637560 .empty .empty) .empty))
              (.node 695520 (.node 685440 (.node 680400 .empty .empty) .empty) (.node 720720 (.node 705600 .empty .empty) .empty)))
            (.node 811440
              (.node 776160 (.node 756000 (.node 730800 .empty .empty) (.node 771120 .empty .empty)) (.node 806400 (.node 786240 .empty .empty) .empty))
              (.node 846720 (.node 831600 (.node 823680 .empty .empty) .empty) (.node 856800 (.node 851760 .empty .empty) .empty))))
          (.node 1008000
            (.node 942480
              (.node 917280 (.node 887040 (.node 876960 .empty .empty) (.node 907200 .empty .empty)) (.node 927360 (.node 926640 .empty .empty) .empty))
              (.node 967680 (.node 960960 (.node 957600 .empty .empty) .empty) (.node 997920 (.node 982800 .empty .empty) .empty)))
            (.node 1081080
              (.node 1048320 (.node 1029600 (.node 1028160 .empty .empty) (.node 1043280 .empty .empty)) (.node 1058400 (.node 1053360 .empty .empty) .empty))
              (.node 1108800 (.node 1092960 (.node 1088640 .empty .empty) .empty) (.node 1118880 (.node 1113840 .empty .empty) .empty))))))
      (.node 1647360
        (.node 1413720
          (.node 1247400
            (.node 1201200
              (.node 1169280 (.node 1159200 (.node 1149120 .empty .empty) (.node 1164240 .empty .empty)) (.node 1199520 (.node 1179360 .empty .empty) .empty))
              (.node 1235520 (.node 1219680 (.node 1209600 .empty .empty) .empty) (.node 1244880 (.node 1239840 .empty .empty) .empty)))
            (.node 1360800
              (.node 1310400 (.node 1275120 (.node 1270080 .empty .empty) (.node 1285200 .empty .empty)) (.node 1330560 (.node 1315440 .empty .empty) .empty))
              (.node 1386000 (.node 1375920 (.node 1370880 .empty .empty) .empty) (.node 1411200 (.node 1391040 .empty .empty) .empty))))
          (.node 1562400
            (.node 1506960
              (.node 1451520 (.node 1436400 (.node 1425600 .empty .empty) (.node 1441440 .empty .empty)) (.node 1496880 (.node 1461600 .empty .empty) .empty))
              (.node 1542240 (.node 1532160 (.node 1512000 .empty .empty) .empty) (.node 1552320 (.node 1544400 .empty .empty) .empty)))
            (.node 1615680
              (.node 1602720 (.node 1580040 (.node 1572480 .empty .empty) (.node 1587600 .empty .empty)) (.node 1612800 (.node 1607760 .empty .empty) .empty))
              (.node 1632960 (.node 1627920 (.node 1622880 .empty .empty) .empty) (.node 1639440 (.node 1638000 .empty .empty) .empty)))))
        (.node 1884960
          (.node 1769040
            (.node 1723680
              (.node 1703520 (.node 1678320 (.node 1663200 .empty .empty) (.node 1693440 .empty .empty)) (.node 1718640 (.node 1713600 .empty .empty) .empty))
              (.node 1750320 (.node 1746360 (.node 1738800 .empty .empty) .empty) (.node 1764000 (.node 1753920 .empty .empty) .empty)))
            (.node 1834560
              (.node 1814400 (.node 1799280 (.node 1774080 .empty .empty) (.node 1801800 .empty .empty)) (.node 1829520 (.node 1821600 .empty .empty) .empty))
              (.node 1859760 (.node 1854720 (.node 1853280 .empty .empty) .empty) (.node 1874880 (.node 1864800 .empty .empty) .empty))))
          (.node 1995840
            (.node 1921920
              (.node 1905120 (.node 1900080 (.node 1890000 .empty .empty) (.node 1900800 .empty .empty)) (.node 1915200 (.node 1912680 .empty .empty) .empty))
              (.node 1956240 (.node 1940400 (.node 1935360 .empty .empty) .empty) (.node 1970640 (.node 1965600 .empty .empty) .empty)))
            (.node 2051280
              (.node 2031120 (.node 2016000 (.node 2010960 .empty .empty) (.node 2019600 .empty .empty)) (.node 2046240 (.node 2041200 .empty .empty) .empty))
              (.node 2066400 (.node 2059200 (.node 2056320 .empty .empty) .empty) (.node 2086560 (.node 2079000 .empty .empty) .empty)))))))
    (.node 3088800
      (.node 2574000
        (.node 2368080
          (.node 2237760
            (.node 2177280
              (.node 2142000 (.node 2116800 (.node 2106720 .empty .empty) (.node 2138400 .empty .empty)) (.node 2167200 (.node 2162160 .empty .empty) .empty))
              (.node 2202480 (.node 2192400 (.node 2185920 .empty .empty) .empty) (.node 2227680 (.node 2217600 .empty .empty) .empty)))
            (.node 2318400
              (.node 2293200 (.node 2268000 (.node 2265120 .empty .empty) (.node 2273040 .empty .empty)) (.node 2313360 (.node 2298240 .empty .empty) .empty))
              (.node 2343600 (.node 2338560 (.node 2328480 .empty .empty) .empty) (.node 2358720 (.node 2356200 .empty .empty) .empty))))
          (.node 2449440
            (.node 2411640
              (.node 2394000 (.node 2376000 (.node 2368800 .empty .empty) (.node 2383920 .empty .empty)) (.node 2402400 (.node 2399040 .empty .empty) .empty))
              (.node 2424240 (.node 2423520 (.node 2419200 .empty .empty) .empty) (.node 2439360 (.node 2434320 .empty .empty) .empty)))
            (.node 2520000
              (.node 2484720 (.node 2471040 (.node 2469600 .empty .empty) (.node 2479680 .empty .empty)) (.node 2494800 (.node 2489760 .empty .empty) .empty))
              (.node 2550240 (.node 2540160 (.node 2522520 .empty .empty) .empty) (.node 2570400 (.node 2555280 .empty .empty) .empty)))))
        (.node 2817360
          (.node 2692800
            (.node 2646000
              (.node 2620800 (.node 2600640 (.node 2585520 .empty .empty) (.node 2605680 .empty .empty)) (.node 2633400 (.node 2630880 .empty .empty) .empty))
              (.node 2676960 (.node 2671200 (.node 2661120 .empty .empty) .empty) (.node 2686320 (.node 2681280 .empty .empty) .empty)))
            (.node 2756160
              (.node 2732400 (.node 2716560 (.node 2702700 .empty .empty) (.node 2721600 .empty .empty)) (.node 2751840 (.node 2741760 .empty .empty) .empty))
              (.node 2782080 (.node 2779920 (.node 2772000 .empty .empty) .empty) (.node 2812320 (.node 2797200 .empty .empty) .empty))))
          (.node 2938320
            (.node 2898000
              (.node 2851200 (.node 2827440 (.node 2822400 .empty .empty) (.node 2842560 .empty .empty)) (.node 2882880 (.node 2872800 .empty .empty) .empty))
              (.node 2913120 (.node 2910600 (.node 2903040 .empty .empty) .empty) (.node 2923200 (.node 2914560 .empty .empty) .empty)))
            (.node 3024000
              (.node 2993760 (.node 2963520 (.node 2948400 .empty .empty) (.node 2985840 .empty .empty)) (.node 3013920 (.node 2998800 .empty .empty) .empty))
              (.node 3069360 (.node 3064320 (.node 3049200 .empty .empty) .empty) (.node 3084480 (.node 3079440 .empty .empty) .empty))))))
      (.node 3553200
        (.node 3306240
          (.node 3215520
            (.node 3160080
              (.node 3124800 (.node 3099600 (.node 3096720 .empty .empty) (.node 3104640 .empty .empty)) (.node 3144960 (.node 3129840 .empty .empty) .empty))
              (.node 3187800 (.node 3175200 (.node 3170160 .empty .empty) .empty) (.node 3210480 (.node 3205440 .empty .empty) .empty)))
            (.node 3265920
              (.node 3245760 (.node 3231360 (.node 3225600 .empty .empty) (.node 3243240 .empty .empty)) (.node 3255840 (.node 3250800 .empty .empty) .empty))
              (.node 3278880 (.node 3276000 (.node 3270960 .empty .empty) .empty) (.node 3298680 (.node 3294720 .empty .empty) .empty))))
          (.node 3427200
            (.node 3381840
              (.node 3356640 (.node 3341520 (.node 3326400 .empty .empty) (.node 3351600 .empty .empty)) (.node 3363360 (.node 3361680 .empty .empty) .empty))
              (.node 3402000 (.node 3397680 (.node 3386880 .empty .empty) .empty) (.node 3409560 (.node 3407040 .empty .empty) .empty)))
            (.node 3500640
              (.node 3472560 (.node 3445200 (.node 3437280 .empty .empty) (.node 3447360 .empty .empty)) (.node 3492720 (.node 3477600 .empty .empty) .empty))
              (.node 3528000 (.node 3512880 (.node 3507840 .empty .empty) .empty) (.node 3548160 (.node 3538080 .empty .empty) .empty)))))
        (.node 3809520
          (.node 3704400
            (.node 3643200
              (.node 3598560 (.node 3568320 (.node 3564000 .empty .empty) (.node 3593520 .empty .empty)) (.node 3628800 (.node 3603600 .empty .empty) .empty))
              (.node 3669120 (.node 3659040 (.node 3654000 .empty .empty) .empty) (.node 3689280 (.node 3684240 .empty .empty) .empty)))
            (.node 3742200
              (.node 3719520 (.node 3709440 (.node 3706560 .empty .empty) (.node 3714480 .empty .empty)) (.node 3734640 (.node 3729600 .empty .empty) .empty))
              (.node 3780000 (.node 3769920 (.node 3749760 .empty .empty) .empty) (.node 3801600 (.node 3800160 .empty .empty) .empty))))
          (.node 3936240
            (.node 3870720
              (.node 3843840 (.node 3825360 (.node 3810240 .empty .empty) (.node 3830400 .empty .empty)) (.node 3865680 (.node 3855600 .empty .empty) .empty))
              (.node 3912480 (.node 3900960 (.node 3880800 .empty .empty) .empty) (.node 3931200 (.node 3916080 .empty .empty) .empty)))
            (.node 4006800
              (.node 3963960 (.node 3946320 (.node 3941280 .empty .empty) .empty) (.node 3996720 (.node 3991680 .empty .empty) .empty))
              (.node 4021920 (.node 4019400 (.node 4015440 .empty .empty) .empty) (.node 4039200 (.node 4032000 .empty .empty) .empty))))))))
  (.node 5971680
    (.node 4979520
      (.node 4530240
        (.node 4276800
          (.node 4144140
            (.node 4102560
              (.node 4082400 (.node 4057200 (.node 4052160 .empty .empty) (.node 4062240 .empty .empty)) (.node 4092480 (.node 4084080 .empty .empty) .empty))
              (.node 4127760 (.node 4118400 (.node 4112640 .empty .empty) .empty) (.node 4134240 (.node 4132800 .empty .empty) .empty)))
            (.node 4233600
              (.node 4193280 (.node 4173120 (.node 4158000 .empty .empty) (.node 4183200 .empty .empty)) (.node 4221360 (.node 4213440 .empty .empty) .empty))
              (.node 4258800 (.node 4250400 (.node 4241160 .empty .empty) .empty) (.node 4268880 (.node 4263840 .empty .empty) .empty))))
          (.node 4389840
            (.node 4339440
              (.node 4309200 (.node 4289040 (.node 4284000 .empty .empty) (.node 4294080 .empty .empty)) (.node 4334400 (.node 4324320 .empty .empty) .empty))
              (.node 4371840 (.node 4369680 (.node 4354560 .empty .empty) .empty) (.node 4384800 (.node 4379760 .empty .empty) .empty)))
            (.node 4460400
              (.node 4435200 (.node 4415040 (.node 4404960 .empty .empty) (.node 4427280 .empty .empty)) (.node 4455360 (.node 4445280 .empty .empty) .empty))
              (.node 4490640 (.node 4475520 (.node 4462920 .empty .empty) .empty) (.node 4520880 (.node 4514400 .empty .empty) .empty)))))
        (.node 4752000
          (.node 4633200
            (.node 4586400
              (.node 4554000 (.node 4541040 (.node 4536000 .empty .empty) (.node 4546080 .empty .empty)) (.node 4573800 (.node 4564560 .empty .empty) .empty))
              (.node 4601520 (.node 4596480 (.node 4593600 .empty .empty) .empty) (.node 4626720 (.node 4611600 .empty .empty) .empty)))
            (.node 4687200
              (.node 4662000 (.node 4651920 (.node 4636800 .empty .empty) (.node 4656960 .empty .empty)) (.node 4684680 (.node 4677120 .empty .empty) .empty))
              (.node 4736160 (.node 4717440 (.node 4712400 .empty .empty) .empty) (.node 4740120 (.node 4737600 .empty .empty) .empty))))
          (.node 4848480
            (.node 4798080
              (.node 4777920 (.node 4762800 (.node 4752720 .empty .empty) (.node 4767840 .empty .empty)) (.node 4788000 (.node 4782960 .empty .empty) .empty))
              (.node 4823280 (.node 4808160 (.node 4804800 .empty .empty) .empty) (.node 4847040 (.node 4838400 .empty .empty) .empty)))
            (.node 4918320
              (.node 4883760 (.node 4868640 (.node 4851000 .empty .empty) (.node 4878720 .empty .empty)) (.node 4914000 (.node 4898880 .empty .empty) .empty))
              (.node 4942080 (.node 4939200 (.node 4934160 .empty .empty) .empty) (.node 4969440 (.node 4959360 .empty .empty) .empty))))))
      (.node 5456880
        (.node 5250960
          (.node 5140800
            (.node 5065200
              (.node 5034960 (.node 4989600 (.node 4984560 .empty .empty) (.node 5019840 .empty .empty)) (.node 5045040 (.node 5040000 .empty .empty) .empty))
              (.node 5110560 (.node 5100480 (.node 5080320 .empty .empty) .empty) (.node 5128200 (.node 5115600 .empty .empty) .empty)))
            (.node 5201280
              (.node 5171040 (.node 5155920 (.node 5148000 .empty .empty) (.node 5166000 .empty .empty)) (.node 5183640 (.node 5176080 .empty .empty) .empty))
              (.node 5221440 (.node 5216400 (.node 5211360 .empty .empty) .empty) (.node 5241600 (.node 5239080 .empty .empty) .empty))))
          (.node 5362560
            (.node 5312160
              (.node 5285280 (.node 5266800 (.node 5261760 .empty .empty) (.node 5282640 .empty .empty)) (.node 5307120 (.node 5292000 .empty .empty) .empty))
              (.node 5342400 (.node 5332320 (.node 5322240 .empty .empty) .empty) (.node 5353920 (.node 5352480 .empty .empty) .empty)))
            (.node 5405400
              (.node 5382720 (.node 5372640 (.node 5367600 .empty .empty) (.node 5377680 .empty .empty)) (.node 5397840 (.node 5385600 .empty .empty) .empty))
              (.node 5438160 (.node 5433120 (.node 5417280 .empty .empty) .empty) (.node 5448240 (.node 5443200 .empty .empty) .empty)))))
        (.node 5685120
          (.node 5569200
            (.node 5525520
              (.node 5503680 (.node 5483520 (.node 5464800 .empty .empty) (.node 5488560 .empty .empty)) (.node 5518800 (.node 5512320 .empty .empty) .empty))
              (.node 5554080 (.node 5544000 (.node 5533920 .empty .empty) .empty) (.node 5564160 (.node 5559840 .empty .empty) .empty)))
            (.node 5644800
              (.node 5624640 (.node 5594400 (.node 5579280 .empty .empty) (.node 5599440 .empty .empty)) (.node 5634720 (.node 5627160 .empty .empty) .empty))
              (.node 5670000 (.node 5662800 (.node 5654880 .empty .empty) .empty) (.node 5682600 (.node 5680080 .empty .empty) .empty))))
          (.node 5829120
            (.node 5765760
              (.node 5715360 (.node 5702400 (.node 5700240 .empty .empty) (.node 5710320 .empty .empty)) (.node 5745600 (.node 5738040 .empty .empty) .empty))
              (.node 5806080 (.node 5796000 (.node 5785920 .empty .empty) .empty) (.node 5826240 (.node 5821200 .empty .empty) .empty)))
            (.node 5896800
              (.node 5866560 (.node 5846400 (.node 5831280 .empty .empty) .empty) (.node 5876640 (.node 5868720 .empty .empty) .empty))
              (.node 5932080 (.node 5927040 (.node 5911920 .empty .empty) .empty) (.node 5962320 (.node 5947200 .empty .empty) .empty)))))))
    (.node 7001280
      (.node 6471360
        (.node 6199200
          (.node 6098400
            (.node 6032880
              (.node 6006000 (.node 5987520 (.node 5972400 .empty .empty) (.node 5997600 .empty .empty)) (.node 6027840 (.node 6019200 .empty .empty) .empty))
              (.node 6058800 (.node 6048000 (.node 6042960 .empty .empty) .empty) (.node 6093360 (.node 6078240 .empty .empty) .empty)))
            (.node 6148800
              (.node 6128640 (.node 6123600 (.node 6108480 .empty .empty) (.node 6126120 .empty .empty)) (.node 6143760 (.node 6138720 .empty .empty) .empty))
              (.node 6168960 (.node 6158880 (.node 6153840 .empty .empty) .empty) (.node 6193440 (.node 6177600 .empty .empty) .empty))))
          (.node 6340320
            (.node 6259680
              (.node 6237000 (.node 6224400 (.node 6209280 .empty .empty) (.node 6229440 .empty .empty)) (.node 6249600 (.node 6246240 .empty .empty) .empty))
              (.node 6283200 (.node 6274800 (.node 6264720 .empty .empty) .empty) (.node 6320160 (.node 6289920 .empty .empty) .empty)))
            (.node 6420960
              (.node 6383520 (.node 6355440 (.node 6350400 .empty .empty) (.node 6375600 .empty .empty)) (.node 6415200 (.node 6410880 .empty .empty) .empty))
              (.node 6441120 (.node 6431040 (.node 6426000 .empty .empty) .empty) (.node 6462720 (.node 6451200 .empty .empty) .empty)))))
        (.node 6728400
          (.node 6597360
            (.node 6541920
              (.node 6511680 (.node 6491520 (.node 6486480 .empty .empty) (.node 6501600 .empty .empty)) (.node 6531840 (.node 6526800 .empty .empty) .empty))
              (.node 6562080 (.node 6557760 (.node 6552000 .empty .empty) .empty) (.node 6589440 (.node 6577200 .empty .empty) .empty)))
            (.node 6692400
              (.node 6622560 (.node 6612480 (.node 6607440 .empty .empty) (.node 6617520 .empty .empty)) (.node 6683040 (.node 6652800 .empty .empty) .empty))
              (.node 6713280 (.node 6708240 (.node 6703200 .empty .empty) .empty) (.node 6726720 (.node 6723360 .empty .empty) .empty))))
          (.node 6846840
            (.node 6781320
              (.node 6763680 (.node 6748560 (.node 6732000 .empty .empty) (.node 6753600 .empty .empty)) (.node 6773760 (.node 6771600 .empty .empty) .empty))
              (.node 6814080 (.node 6804000 (.node 6795360 .empty .empty) .empty) (.node 6834240 (.node 6819120 .empty .empty) .empty)))
            (.node 6930000
              (.node 6890400 (.node 6874560 (.node 6854400 .empty .empty) (.node 6879600 .empty .empty)) (.node 6922080 (.node 6894720 .empty .empty) .empty))
              (.node 6955200 (.node 6945120 (.node 6940080 .empty .empty) .empty) (.node 6985440 (.node 6966960 .empty .empty) .empty))))))
      (.node 7484400
        (.node 7234920
          (.node 7106400
            (.node 7056000
              (.node 7025760 (.node 7013160 (.node 7010640 .empty .empty) (.node 7015680 .empty .empty)) (.node 7040880 (.node 7030800 .empty .empty) .empty))
              (.node 7076160 (.node 7071120 (.node 7068600 .empty .empty) .empty) (.node 7104240 (.node 7096320 .empty .empty) .empty)))
            (.node 7182000
              (.node 7151760 (.node 7136640 (.node 7128000 .empty .empty) (.node 7141680 .empty .empty)) (.node 7166880 (.node 7156800 .empty .empty) .empty))
              (.node 7207200 (.node 7197120 (.node 7187040 .empty .empty) .empty) (.node 7232400 (.node 7223040 .empty .empty) .empty))))
          (.node 7358400
            (.node 7302960
              (.node 7272720 (.node 7262640 (.node 7257600 .empty .empty) (.node 7270560 .empty .empty)) (.node 7286400 (.node 7282800 .empty .empty) .empty))
              (.node 7333200 (.node 7318080 (.node 7308000 .empty .empty) .empty) (.node 7348320 (.node 7338240 .empty .empty) .empty)))
            (.node 7418880
              (.node 7403760 (.node 7373520 (.node 7368480 .empty .empty) (.node 7378560 .empty .empty)) (.node 7413120 (.node 7408800 .empty .empty) .empty))
              (.node 7454160 (.node 7439040 (.node 7428960 .empty .empty) .empty) (.node 7469280 (.node 7459200 .empty .empty) .empty)))))
        (.node 7761600
          (.node 7635600
            (.node 7585200
              (.node 7539840 (.node 7529760 (.node 7499520 .empty .empty) (.node 7534800 .empty .empty)) (.node 7567560 (.node 7560000 .empty .empty) .empty))
              (.node 7603200 (.node 7600320 (.node 7595280 .empty .empty) .empty) (.node 7620480 (.node 7619040 .empty .empty) .empty)))
            (.node 7711200
              (.node 7674480 (.node 7660800 (.node 7650720 .empty .empty) (.node 7665840 .empty .empty)) (.node 7706160 (.node 7687680 .empty .empty) .empty))
              (.node 7733880 (.node 7731360 (.node 7722000 .empty .empty) .empty) (.node 7756560 (.node 7741440 .empty .empty) .empty))))
          (.node 7872480
            (.node 7817040
              (.node 7801920 (.node 7786800 (.node 7766640 .empty .empty) (.node 7796880 .empty .empty)) (.node 7812000 (.node 7809120 .empty .empty) .empty))
              (.node 7840800 (.node 7832160 (.node 7824960 .empty .empty) .empty) (.node 7862400 (.node 7852320 .empty .empty) .empty)))
            (.node 7938000
              (.node 7900200 (.node 7892640 (.node 7882560 .empty .empty) .empty) (.node 7927920 (.node 7922880 .empty .empty) .empty))
              (.node 7983360 (.node 7968240 (.node 7963200 .empty .empty) .empty) (.node 7998480 (.node 7993440 .empty .empty) .empty)))))))))

def candidateHit (n : Nat) : Bool := candidateIndex.has n

def candidateClosure : Bool :=
  candidates.all (fun c => (List.range' 1 ((2*bound-1) / c)).all (fun k => candidateHit (c*k)))

def admissible (m : Nat) (ds : List Nat) : Bool :=
  candidateHit (2 * m) || scaled 12 m ds < 2 * m || scaled 1414 m ds < 2 * m

def products (xs ys : List Nat) : List Nat :=
  xs.flatMap fun x => ys.map (x * ·)

def powerDivisors (p e : Nat) : List Nat :=
  (List.range (e + 1)).map (p ^ ·)

def sigmaPower (p e : Nat) : Nat :=
  scaledAll (p^e) (powerDivisors p e)

def extend (ds : List Nat) (p e : Nat) : List Nat :=
  if e = 0 then ds
  else products ds (powerDivisors p e)

def divisorsSmall (u : Nat) : List Nat :=
  (List.range' 1 u.sqrt).flatMap fun i =>
    if u % i = 0 then
      let j := u / i
      if i = j then [i] else [i, j]
    else []

def noSmallPrime (u : Nat) : Bool :=
  smallPrimes.all (fun p => u % p != 0)

def roughPrime (u : Nat) : Bool :=
  29 ≤ u && u < 1681 &&
    (List.range' 29 12).all (fun d => u < d*d || u % d != 0)

def maxDepth (u : Nat) : Nat :=
  if 29^4 <= u then 4 else
  if 29^3 <= u then 3 else
  if 29^2 <= u then 2 else
  if 29 <= u then 1 else 0

/-- Check the smooth number m and all its extensions by large prime factors. -/
def checkLeaf (m s : Nat) (ds : List Nat) : Bool :=
  let last := (bound - 1) / m
  let k := maxDepth last
  let a := 29^k
  let b := 30^k
  if s * b < 3 * m * a then true
  else
    let f := scaled 12 m ds
    if f * a + s * (b - a) < 2 * m * a then true
    else if candidateHit (2*m) then true
    else
      let f := scaled 1414 m ds
      (f < 2 * m) &&
        (f * a + s * (b - a) < 2 * m * a ||
          (List.range' 29 (last + 1 - 29)).all fun u =>
            if noSmallPrime u then
              (roughPrime u && f * u + s < 2 * m * u) ||
                admissible (m * u) (products ds (divisorsSmall u))
            else true)

/-- Bound every remaining prime factor below by q before descending a branch. -/
def prefixBound (q m s : Nat) (ds : List Nat) : Bool :=
  let k := Nat.log q ((bound - 1) / m)
  let a := q^k
  let b := (q+1)^k
  s * b < 3 * m * a ||
    (13 ≤ q && scaled 12 m ds * a + s * (b-a) < 2 * m * a)

def scan : List Nat → Nat → Nat → List Nat → Bool
  | [], m, s, ds => checkLeaf m s ds
  | p :: ps, m, s, ds =>
    if prefixBound p m s ds then true
    else ((List.range 22).takeWhile (fun e => m * p^e < bound)).all fun e =>
      scan ps (m * p^e) (s * sigmaPower p e) (extend ds p e)

def scanAtTwo (e : Nat) : Bool :=
  let m := 2^e
  if m < bound then scan (smallPrimes.drop 1) m (sigmaPower 2 e) (extend [1] 2 e) else true

def scanAtTwoThree (e f : Nat) : Bool :=
  let m := 2^e * 3^f
  if m < bound then scan (smallPrimes.drop 2) m (sigmaPower 2 e * sigmaPower 3 f)
    (extend (extend [1] 2 e) 3 f) else true

abbrev certificateBound := bound

abbrev pairCertificate := scanAtTwoThree

abbrev checkedScan := scan
abbrev stopAt := prefixBound
abbrev buildDivisors := extend
abbrev sigmaFor := sigmaPower
abbrev trialBases := smallPrimes

def tripleCertificate (e f g : Nat) : Bool :=
  let m := 2^e * 3^f * 5^g
  if m < certificateBound then checkedScan (trialBases.drop 3) m
    ((sigmaFor 2 e * sigmaFor 3 f) * sigmaFor 5 g)
    (buildDivisors (buildDivisors (buildDivisors [1] 2 e) 3 f) 5 g) else true

def scaleTriple (e f g : Nat) : Nat :=
  (sigmaFor 2 e * sigmaFor 3 f) * sigmaFor 5 g

def divisorsTriple (e f g : Nat) : List Nat :=
  buildDivisors (buildDivisors (buildDivisors [1] 2 e) 3 f) 5 g

def fourthCertificate (e f g h : Nat) : Bool :=
  let m := 2^e * 3^f * 5^g * 7^h
  if m < certificateBound then checkedScan (trialBases.drop 4) m
    (scaleTriple e f g * sigmaFor 7 h) (buildDivisors (divisorsTriple e f g) 7 h) else true

abbrev pairCertificatePublic := scanAtTwoThree
abbrev exponentCertificate := scanAtTwo
abbrev certificateBoundPublic := bound

end Erdos273


