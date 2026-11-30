-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:23:29.773208+00:00
-- url     : https://prove2.me/submissions/2b9624dd-283d-4de7-a48d-7d593eee6917

import Theorems.hex_93.hex_e6.Thm_HlawkaLower_criticalCornerPowers
import Definitions.hex_3c.hex_b1.Def_HlawkaLowerCornerProjections

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 45000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10100110Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1960565197/4194304000:ℚ), (3616728207/8388608000:ℚ), (850749399/8388608000:ℚ)]⟩,
  ⟨![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)]⟩,
  ⟨![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1960565197/4194304000:ℚ), (732625539/1677721600:ℚ), (804349911/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)],![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)],![(396150057/838860800:ℚ), (3576358031/8388608000:ℚ), (850749399/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)],![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)],![(4007279843/8388608000:ℚ), (366366533/838860800:ℚ), (717662827/8388608000:ℚ)]⟩,
  ⟨![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)]⟩,
  ⟨![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(50824691/104857600:ℚ), (3576740271/8388608000:ℚ), (745892449/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(813135299/1677721600:ℚ), (3605260493/8388608000:ℚ), (179417753/2097152000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (26227191/33554432:ℚ) (6767246621036,6767246621057) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (40881673/33554432:ℚ) (13675906768397,13675906768429) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (11270081/33554432:ℚ) (1774224385855,1774224385878) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (39061567/33554432:ℚ) (12723516589361,12723516589385) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (28047297/33554432:ℚ) (7526561206159,7526561206176) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (19150097/33554432:ℚ) (4110896627575,4110896627602) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (31181551/33554432:ℚ) (8902571950438,8902571950448) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (35927313/33554432:ℚ) (11143805362265,11143805362276) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4494077/33554432:ℚ) (413194345723,413194345735) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (29060355/33554432:ℚ) (7961973254400,7961973254416) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (21271293/33554432:ℚ) (4855647602015,4855647602042) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(140359/16777216:ℚ), (956847/4194304:ℚ), (-2983161/4194304:ℚ)]

private def mixed_0000 : ℚ := (150545/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (2074663/16777216:ℚ) (364095147644,364095147655) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (18896857/16777216:ℚ) (12075204827786,12075204827805) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (14657575/16777216:ℚ) (8072901114102,8072901114117) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (7712641/33554432:ℚ) (972584416975,972584416993) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (34230399/33554432:ℚ) (10321172958685,10321172958690) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (24489857/33554432:ℚ) (6070643860543,6070643860567) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16101249/33554432:ℚ) (3122991430334,3122991430362) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (479955/16777216:ℚ) (35775002317,35775002321) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (16297261/16777216:ℚ) (9550390105795,9550390105801) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (13062867/16777216:ℚ) (6725801890855,6725801890876) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (4674259/16777216:ℚ) (1319272538393,1319272538414) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw33.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(2520219/16777216:ℚ), (85807/262144:ℚ), (-1454355/4194304:ℚ)]

private def mixed_000100 : ℚ := (46003/131072:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw14] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def pw37 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw38 := cornerPower qLo qHi (843481/16777216:ℚ) (87437356766,87437356771) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (17620697/16777216:ℚ) (10808483229978,10808483229987) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (15933735/16777216:ℚ) (9214954286611,9214954286619) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw37,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (1242045/8388608:ℚ) (484384553052,484384553065) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (7533501/8388608:ℚ) (8433216827663,8433216827675) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (7146563/8388608:ℚ) (7757079132265,7757079132282) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (855107/8388608:ℚ) (268065625123,268065625133) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw37,![pw41,pw42,pw43,pw44]⟩

private def gap3Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000101 : Fin 3 → ℚ := ![(982691/8388608:ℚ), (456543/2097152:ℚ), (-251149/524288:ℚ)]

private def mixed_000101 : ℚ := (-45901/524288:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 0 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw49 := cornerPower qLo qHi (66017/262144:ℚ) (1124064158929,1124064158949) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (197089/262144:ℚ) (6362953519297,6362953519319) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (196127/262144:ℚ) (6313798308754,6313798308776) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (65055/262144:ℚ) (1098213556000,1098213556019) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00011 : Fin 3 → ℚ := ![(170381/2097152:ℚ), (178077/1048576:ℚ), (-5082509/8388608:ℚ)]

private def mixed_00011 : ℚ := (-32929/262144:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw53,pw36,pw54] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw56 := cornerPower qLo qHi (3321837/33554432:ℚ) (255922647165,255922647174) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (34779117/33554432:ℚ) (10584631486727,10584631486734) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (32329747/33554432:ℚ) (9427720145601,9427720145608) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw55,![pw56,pw57,pw58,pw56]⟩

private def pw59 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw60 := cornerPower qLo qHi (3279619/33554432:ℚ) (250786625896,250786625906) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (32639747/33554432:ℚ) (9571401275835,9571401275841) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (30274813/33554432:ℚ) (8495759810662,8495759810674) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (914685/33554432:ℚ) (33140610661,33140610665) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw59,pw37,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (4880661/33554432:ℚ) (470930120822,470930120835) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (32143637/33554432:ℚ) (9341846351120,9341846351128) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (30770923/33554432:ℚ) (8717472014545,8717472014556) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (686357/33554432:ℚ) (21022367421,21022367425) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw59,pw55,![pw64,pw65,pw66,pw67]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw36.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := 4*(pw68.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw70 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001000000 : Fin 3 → ℚ := ![(1174499/8388608:ℚ), (504495/2097152:ℚ), (-315635/1048576:ℚ)]

private def mixed_001000000 : ℚ := (33833/131072:ℚ)

private def form_001000000 : CornerBilinear := cornerBilinearOf 0 shift_001000000 mixed_001000000

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000) (cross:=mixed_001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000) (ps:=profiles) box_001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw69,pw47,pw70] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw71 := cornerPower qLo qHi (628827/4194304:ℚ) (494068171459,494068171472) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4298843/4194304:ℚ) (10397906585987,10397906585992) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (4089765/4194304:ℚ) (9607853077323,9607853077328) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw71,pw72,pw73,pw71]⟩

private def pw74 := cornerPower qLo qHi (6580385/33554432:ℚ) (756208002434,756208002450) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (31746209/33554432:ℚ) (9159440370008,9159440370016) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31168351/33554432:ℚ) (8896599439928,8896599439938) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (2386081/33554432:ℚ) (151481810701,151481810708) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw59,pw31,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw78.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_001000001 : Fin 3 → ℚ := ![(1310563/8388608:ℚ), (529273/2097152:ℚ), (-587763/1048576:ℚ)]

private def mixed_001000001 : ℚ := (9055/131072:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 0 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw69,pw80,pw45] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw81 := cornerPower qLo qHi (2098351/8388608:ℚ) (1112118131737,1112118131757) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (7341231/8388608:ℚ) (8094636863308,8094636863322) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (7338833/8388608:ℚ) (8090446466452,8090446466467) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1199/8388608:ℚ) (8054230,8054233) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw81,pw82,pw83,pw84]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(838835/8388608:ℚ), (408591/2097152:ℚ), (-518705/524288:ℚ)]

private def mixed_00100001 : ℚ := (-62229/131072:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt14 pt8 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw80,pw85,pw70] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half true false

private def pw86 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw87 := cornerPower qLo qHi (3391677/16777216:ℚ) (793509191543,793509191559) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (17023165/16777216:ℚ) (10233345029397,10233345029401) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16531267/16777216:ℚ) (9768647487052,9768647487056) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw86,![pw87,pw88,pw89,pw87]⟩

private def pw90 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw91 := cornerPower qLo qHi (1428217/8388608:ℚ) (604406526349,604406526363) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8243961/8388608:ℚ) (9728082345747,9728082345752) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (8008967/8388608:ℚ) (9292252907133,9292252907141) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (903929/8388608:ℚ) (292725588284,292725588294) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw90,pw31,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (1861267/8388608:ℚ) (919650437689,919650437707) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (8152723/8388608:ℚ) (9557993507781,9557993507787) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (8100205/8388608:ℚ) (9460590704262,9460590704268) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1336979/8388608:ℚ) (544363358373,544363358387) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw90,pw86,![pw95,pw96,pw97,pw98]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw85.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw70.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001000 : Fin 3 → ℚ := ![(919707/4194304:ℚ), (2541/8192:ℚ), (-187777/524288:ℚ)]

private def mixed_0010001000 : ℚ := (10269/32768:ℚ)

private def form_0010001000 : CornerBilinear := cornerBilinearOf 0 shift_0010001000 mixed_0010001000

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001000) (cross:=mixed_0010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001000) (ps:=profiles) box_0010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw53,pw80,pw79] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0010001001 : RayRectangle := box_001000100.half true true

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_omitted (r:=box_0010001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 true check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def pw99 := cornerPower qLo qHi (288435/1048576:ℚ) (1292844142031,1292844142052) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1009331/1048576:ℚ) (9413324581674,9413324581681) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (1022285/1048576:ℚ) (9605526017245,9605526017251) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (222899/1048576:ℚ) (859262236981,859262236998) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw90,pw13,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (1262237/4194304:ℚ) (1490774462789,1490774462811) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3883677/4194304:ℚ) (8851882137362,8851882137372) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3980643/4194304:ℚ) (9204724030583,9204724030591) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (737949/4194304:ℚ) (636698918085,636698918099) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw103,pw104,pw105,pw106]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw36.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw70.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_001000101 : Fin 3 → ℚ := ![(787765/8388608:ℚ), (90759/524288:ℚ), (-1426785/2097152:ℚ)]

private def mixed_001000101 : ℚ := (-459/131072:ℚ)

private def form_001000101 : CornerBilinear := cornerBilinearOf 0 shift_001000101 mixed_001000101

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101) (cross:=mixed_001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101) (ps:=profiles) box_001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt14 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw80,pw80,pw79] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw108 := cornerPower qLo qHi (2976967/8388608:ℚ) (1935977038279,1935977038304) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (7171271/8388608:ℚ) (7799628813211,7799628813227) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (7508793/8388608:ℚ) (8389420670298,8389420670310) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (879815/8388608:ℚ) (280445541380,280445541390) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00100011 : Fin 3 → ℚ := ![(125235/2097152:ℚ), (140543/1048576:ℚ), (-699515/1048576:ℚ)]

private def mixed_00100011 : ℚ := (3047/262144:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt20 pt15 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw47,pw47,pw113] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1458978784957,1458978784979),
    (4110497302741,4110497302810),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010001 : RayRectangle := box_001001000.half false true

private theorem check_0010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1223172958066,1223172958086),
    (3756064194031,3756064194101),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private def pw114 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw115 := cornerPower qLo qHi (13076791/33554432:ℚ) (2245722772272,2245722772298) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (31951159/33554432:ℚ) (9253339707142,9253339707150) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (33060553/33554432:ℚ) (9767719815672,9767719815677) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (10979639/33554432:ℚ) (1702302323709,1702302323732) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw90,pw114,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (856499/2097152:ℚ) (2418818331836,2418818331862) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (1905075/2097152:ℚ) (8587738314696,8587738314708) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (2027085/2097152:ℚ) (9475654219279,9475654219285) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (594355/2097152:ℚ) (1355501218767,1355501218788) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw59,pw114,![pw119,pw120,pw121,pw122]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_001001010 : Fin 3 → ℚ := ![(-1250523/4194304:ℚ), (-150483/524288:ℚ), (931013/1048576:ℚ)]

private def mixed_001001010 : ℚ := (240783/131072:ℚ)

private def form_001001010 : CornerBilinear := cornerBilinearOf 0 shift_001001010 mixed_001001010

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001010) (cross:=mixed_001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001010) (ps:=profiles) box_001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw47,pw80,pw34] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_001001011 : RayRectangle := box_00100101.half true true

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_omitted (r:=box_001001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw124 := cornerPower qLo qHi (17686003/33554432:ℚ) (3624014416571,3624014416599) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (30268915/33554432:ℚ) (8493136680937,8493136680950) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32645645/33554432:ℚ) (9574142695047,9574142695053) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (13491699/33554432:ℚ) (2359700527461,2359700527487) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw59,pw3,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (19232429/33554432:ℚ) (4138944419559,4138944419587) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (27621037/33554432:ℚ) (7346068244505,7346068244523) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (31099219/33554432:ℚ) (8865343943099,8865343943109) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (10843821/33554432:ℚ) (1669047999967,1669047999990) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw128,pw129,pw130,pw131]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010011 : Fin 3 → ℚ := ![(-247199/16777216:ℚ), (11817/1048576:ℚ), (-1548981/4194304:ℚ)]

private def mixed_0010011 : ℚ := (131773/262144:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw85,pw80,pw133] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw134 := cornerPower qLo qHi (7857769/16777216:ℚ) (3005250243367,3005250243394) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (12052073/16777216:ℚ) (5919802685754,5919802685778) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (13113751/16777216:ℚ) (6767373807564,6767373807585) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (530839/16777216:ℚ) (41970223140,41970223144) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw134,pw135,pw136,pw137]⟩

private def gap17Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(170381/2097152:ℚ), (178077/1048576:ℚ), (-1861203/2097152:ℚ)]

private def mixed_001010 : ℚ := (-162837/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt21 pt9 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw139,pw139,pw33] (by decide +kernel) (gx:=gap4Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw140 := cornerPower qLo qHi (23037219/33554432:ℚ) (5509905835998,5509905836023) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (27294429/33554432:ℚ) (7208868370674,7208868370693) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (6260003/33554432:ℚ) (698689816478,698689816494) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw140,pw140,pw141,pw142]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(762259/16777216:ℚ), (191877/2097152:ℚ), (-3121617/4194304:ℚ)]

private def mixed_001011 : ℚ := (45/16384:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw36,pw85,pw34] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def box_001100000 : RayRectangle := box_00110000.half true false

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_omitted (r:=box_001100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100001 : RayRectangle := box_00110000.half true true

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_omitted (r:=box_001100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(5129342821721,5129342821747),
    (7142184228789,7142184228836),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

private def box_00110001 : RayRectangle := box_0011000.half false true

private def box_001100010 : RayRectangle := box_00110001.half true false

private theorem check_001100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100010 :=
  adaptiveCornerCheck_omitted (r:=box_001100010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100011 : RayRectangle := box_00110001.half true true

private theorem check_001100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100011 :=
  adaptiveCornerCheck_omitted (r:=box_001100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (6666666666663,6666666666715),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_split box_00110001 true check_001100010 check_001100011

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private def box_0011001000 : RayRectangle := box_001100100.half false false

private def box_00110010000 : RayRectangle := box_0011001000.half true false

private theorem check_00110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010000 :=
  adaptiveCornerCheck_omitted (r:=box_00110010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(6548922897766,6548922897788),
    (8243344026051,8243344026083),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110010001 : RayRectangle := box_0011001000.half true true

private theorem check_00110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010001 :=
  adaptiveCornerCheck_omitted (r:=box_00110010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(7416262031325,7416262031343),
    (8655380965571,8655380965596),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001000 :=
  adaptiveCornerCheck_split box_0011001000 true check_00110010000 check_00110010001

private def box_0011001001 : RayRectangle := box_001100100.half false true

private theorem check_0011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001001 :=
  adaptiveCornerCheck_omitted (r:=box_0011001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6548922897766,6548922897788),
    (8031758343689,8031758343724),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_split box_001100100 false check_0011001000 check_0011001001

private def box_001100101 : RayRectangle := box_00110010.half true true

private def box_0011001010 : RayRectangle := box_001100101.half false false

private def box_00110010100 : RayRectangle := box_0011001010.half false false

private def box_001100101000 : RayRectangle := box_00110010100.half true false

private theorem check_001100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101000 :=
  adaptiveCornerCheck_omitted (r:=box_001100101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(8438786884725,8438786884738),
    (9151649036351,9151649036368),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100101001 : RayRectangle := box_00110010100.half true true

private def pw144 := cornerPower qLo qHi (31048903/33554432:ℚ) (8842620946729,8842620946739) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (33146055/33554432:ℚ) (9807788641240,9807788641244) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (33962809/33554432:ℚ) (10193584682510,10193584682514) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw90,![pw144,pw145,pw146,pw144]⟩

private def pw147 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw147,pw147,pw148,pw147]⟩

private def pw149 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (31272465/33554432:ℚ) (8943747327226,8943747327236) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (32845329/33554432:ℚ) (9667127613723,9667127613728) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (33739247/33554432:ℚ) (10087438934011,10087438934014) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (30748177/33554432:ℚ) (8707260735391,8707260735402) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw149,pw90,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (1037543/1048576:ℚ) (9833745980100,9833745980104) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (1021159/1048576:ℚ) (9588762444153,9588762444158) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1059609/1048576:ℚ) (10167280467489,10167280467493) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw149,pw0,![pw154,pw155,pw156,pw155]⟩

private def pw157 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def pw158 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw158.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw85.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100101001 : Fin 3 → ℚ := ![(2957485/16777216:ℚ), (79907/262144:ℚ), (-263475/262144:ℚ)]

private def mixed_001100101001 : ℚ := (-2755/16384:ℚ)

private def form_001100101001 : CornerBilinear := cornerBilinearOf 0 shift_001100101001 mixed_001100101001

private theorem check_001100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101001) (cross:=mixed_001100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101001) (ps:=profiles) box_001100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw80,pw53,pw80] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_00110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010100 :=
  adaptiveCornerCheck_split box_00110010100 true check_001100101000 check_001100101001

private def box_00110010101 : RayRectangle := box_0011001010.half false true

private theorem check_00110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010101 :=
  adaptiveCornerCheck_omitted (r:=box_00110010101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9053944576526,9053944576545),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001010 :=
  adaptiveCornerCheck_split box_0011001010 false check_00110010100 check_00110010101

private def box_0011001011 : RayRectangle := box_001100101.half false true

private theorem check_0011001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001011 :=
  adaptiveCornerCheck_omitted (r:=box_0011001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_split box_001100101 false check_0011001010 check_0011001011

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half true false

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_omitted (r:=box_001100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100111 : RayRectangle := box_00110011.half true true

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_omitted (r:=box_001100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 true check_001100110 check_001100111

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def box_001101000 : RayRectangle := box_00110100.half true false

private theorem check_001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101000 :=
  adaptiveCornerCheck_omitted (r:=box_001101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101001 : RayRectangle := box_00110100.half true true

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_omitted (r:=box_001101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_split box_00110100 true check_001101000 check_001101001

private def box_00110101 : RayRectangle := box_0011010.half false true

private def pw159 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw160 := cornerPower qLo qHi (4587295/8388608:ℚ) (3841746101993,3841746102021) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (7208735/8388608:ℚ) (7864309339197,7864309339212) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (7995617/8388608:ℚ) (9267715258591,9267715258598) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3014431/8388608:ℚ) (1974734217273,1974734217298) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw159,pw3,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (13081049/16777216:ℚ) (6740645617301,6740645617322) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (14129625/16777216:ℚ) (7616909924607,7616909924624) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (16279079/16777216:ℚ) (9533508048190,9533508048196) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (9935321/16777216:ℚ) (4358738495980,4358738496008) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw159,pw22,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (6775163/8388608:ℚ) (7127919522447,7127919522466) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (7904901/8388608:ℚ) (9101612157327,9101612157335) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (4678011/8388608:ℚ) (3962854091113,3962854091141) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw168,pw168,pw169,pw170]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110101 : Fin 3 → ℚ := ![(4009565/16777216:ℚ), (275937/1048576:ℚ), (-4337579/4194304:ℚ)]

private def mixed_00110101 : ℚ := (-55305/262144:ℚ)

private def form_00110101 : CornerBilinear := cornerBilinearOf 0 shift_00110101 mixed_00110101

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110101) (cross:=mixed_00110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110101) (ps:=profiles) box_00110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt25 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw36,pw80,pw132] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw171 := cornerPower qLo qHi (34726057/33554432:ℚ) (10559048599653,10559048599660) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (26337449/33554432:ℚ) (6812392975632,6812392975653) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (32382807/33554432:ℚ) (9452255875834,9452255875841) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw171,pw172,pw173,pw172]⟩

private def pw174 := cornerPower qLo qHi (19280387/16777216:ℚ) (12465943637731,12465943637752) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (10891779/16777216:ℚ) (5042287811640,5042287811667) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (14274045/16777216:ℚ) (7740672422882,7740672422898) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw174,pw175,pw176,pw175]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111 : Fin 3 → ℚ := ![(856913/8388608:ℚ), (419441/4194304:ℚ), (-7194801/8388608:ℚ)]

private def mixed_00111 : ℚ := (-29927/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt35 pt27 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw47,pw15] (by decide +kernel) (gx:=gap4Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw177 := cornerPower qLo qHi (393905/1048576:ℚ) (2118656743424,2118656743449) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (654671/1048576:ℚ) (4739728091371,4739728091397) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1442481/1048576:ℚ) (16578050345894,16578050345953) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw177,pw178,pw177,pw179]⟩

private def pw180 := cornerPower qLo qHi (1973113/4194304:ℚ) (3026301449712,3026301449739) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2221191/4194304:ℚ) (3651178482761,3651178482789) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw180,pw180,pw181,pw181]⟩

private def gap23Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(124039/2097152:ℚ), (131735/1048576:ℚ), (-1451581/2097152:ℚ)]

private def mixed_010 : ℚ := (-789591/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw85,pw32,pw182] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw183 := cornerPower qLo qHi (6029815/16777216:ℚ) (1975228989460,1975228989485) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (10224119/16777216:ℚ) (4561252090664,4561252090691) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (10747401/16777216:ℚ) (4936762010051,4936762010077) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (6553097/16777216:ℚ) (2253731269373,2253731269398) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (420483/524288:ℚ) (7048984482732,7048984482751) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (289411/524288:ℚ) (3899354197860,3899354197888) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (365949/524288:ℚ) (5655996488638,5655996488663) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (27267/524288:ℚ) (92260337669,92260337674) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw187,pw188,pw189,pw190]⟩

private def gap24Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw191 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(277033/4194304:ℚ), (292425/2097152:ℚ), (-6726913/8388608:ℚ)]

private def mixed_01100 : ℚ := (-264239/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt27 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw191,pw17,pw133] (by decide +kernel) (gx:=gap2Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw192 := cornerPower qLo qHi (42487669/33554432:ℚ) (14537150350803,14537150350842) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (17321845/33554432:ℚ) (3506460207195,3506460207223) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (24621195/33554432:ℚ) (6122325713667,6122325713690) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw192,pw193,pw194,pw193]⟩

private def pw195 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(811285/8388608:ℚ), (373813/4194304:ℚ), (-7241351/8388608:ℚ)]

private def mixed_01101 : ℚ := (-26601/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt36 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw143,pw36,pw54] (by decide +kernel) (gx:=gap2Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw196 := cornerPower qLo qHi (23263101/16777216:ℚ) (16787336577378,16787336577439) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (6485885/16777216:ℚ) (2217204209990,2217204210016) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (10291331/16777216:ℚ) (4608868590054,4608868590081) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw196,pw197,pw198,pw197]⟩

private def gap25Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw199 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw200 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(124039/2097152:ℚ), (234515/2097152:ℚ), (-6982041/8388608:ℚ)]

private def mixed_0111 : ℚ := (-313259/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt38 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw199,pw32,pw200] (by decide +kernel) (gx:=gap3Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw201 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw202 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw201,pw201,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw203,pw204,pw204,pw204]⟩

private def gap26Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw206 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-183405/16777216:ℚ), (1672205/33554432:ℚ), (-12788365/16777216:ℚ)]

private def mixed_1 : ℚ := (-6620297/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw199,pw199,pw206] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)], ![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)], ![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)], ![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)], ![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)], ![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)], ![(1960565197/4194304000:ℚ), (3616728207/8388608000:ℚ), (850749399/8388608000:ℚ)], ![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)], ![(1960565197/4194304000:ℚ), (732625539/1677721600:ℚ), (804349911/8388608000:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)], ![(396150057/838860800:ℚ), (3576358031/8388608000:ℚ), (850749399/8388608000:ℚ)], ![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)], ![(4007279843/8388608000:ℚ), (366366533/838860800:ℚ), (717662827/8388608000:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)], ![(50824691/104857600:ℚ), (3576740271/8388608000:ℚ), (745892449/8388608000:ℚ)], ![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)], ![(813135299/1677721600:ℚ), (3605260493/8388608000:ℚ), (179417753/2097152000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10100110Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1010000Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)],![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)],![(1905764399/4194304000:ℚ), (3727673593/8388608000:ℚ), (849405609/8388608000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(3878520561/8388608000:ℚ), (732122677/1677721600:ℚ), (424737027/4194304000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1939542223/4194304000:ℚ), (933166517/2097152000:ℚ), (388428743/4194304000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (13778363/16777216:ℚ) (7318977353746,7318977353764) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (19776069/16777216:ℚ) (12977712149594,12977712149619) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (791987/2097152:ℚ) (2136488537667,2136488537693) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2353741/2097152:ℚ) (12007489355404,12007489355422) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1840563/2097152:ℚ) (8131404377440,8131404377455) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (20134121/33554432:ℚ) (4450696996396,4450696996423) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (30197527/33554432:ℚ) (8461410654180,8461410654193) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (36911337/33554432:ℚ) (11631430088480,11631430088495) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (5535875/33554432:ℚ) (574997575625,574997575639) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28018557/33554432:ℚ) (7514340926593,7514340926610) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (22313091/33554432:ℚ) (5237936738243,5237936738268) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(54101/1048576:ℚ), (1539379/8388608:ℚ), (-2961475/4194304:ℚ)]

private def mixed_0000 : ℚ := (8959/131072:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (1387087/8388608:ℚ) (577052309908,577052309922) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9098673/8388608:ℚ) (11374449980996,11374449981009) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7678543/8388608:ℚ) (8692003233715,8692003233726) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (8926255/33554432:ℚ) (1226080006579,1226080006599) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33016785/33554432:ℚ) (9747232241103,9747232241107) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (25703471/33554432:ℚ) (6554321270458,6554321270480) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (17314863/33554432:ℚ) (3504220339341,3504220339369) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (131037/2097152:ℚ) (123404543505,123404543512) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1966115/2097152:ℚ) (9027921576894,9027921576903) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1703901/2097152:ℚ) (7195471930269,7195471930288) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (655325/2097152:ℚ) (1582411625130,1582411625152) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw33.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(642555/4194304:ℚ), (1036329/4194304:ℚ), (-54813/131072:ℚ)]

private def mixed_000100 : ℚ := (293781/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw18,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw37 := cornerPower qLo qHi (2205215/33554432:ℚ) (133690483443,133690483450) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (35543521/33554432:ℚ) (10955716695265,10955716695274) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (31565343/33554432:ℚ) (9076869257414,9076869257423) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (489927/33554432:ℚ) (12320078761,12320078764) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (29850055/33554432:ℚ) (8307615099221,8307615099235) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (28870201/33554432:ℚ) (7879557253027,7879557253043) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (7898681/33554432:ℚ) (1010029316064,1010029316083) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_0001010 : Fin 3 → ℚ := ![(3942593/8388608:ℚ), (70493/131072:ℚ), (1780475/2097152:ℚ)]

private def mixed_0001010 : ℚ := (378307/262144:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def pw50 := cornerPower qLo qHi (693501/33554432:ℚ) (21370232009,21370232013) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (34958083/33554432:ℚ) (10671088333498,10671088333506) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (32150781/33554432:ℚ) (9345137339675,9345137339682) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw50,pw51,pw52,pw50]⟩

private def pw53 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw54 := cornerPower qLo qHi (737703/33554432:ℚ) (23568983196,23568983200) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (32816729/33554432:ℚ) (9653789382939,9653789382945) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (30097831/33554432:ℚ) (8417177453675,8417177453688) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (4932007/33554432:ℚ) (478806666019,478806666032) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw53,pw31,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (457861/33554432:ℚ) (11066727026,11066727029) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (31915141/33554432:ℚ) (9236812204388,9236812204395) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (30999419/33554432:ℚ) (8820294685400,8820294685410) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3736443/33554432:ℚ) (308367551494,308367551505) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw53,pw44,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw62.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_000101100 : Fin 3 → ℚ := ![(9277307/16777216:ℚ), (315485/524288:ℚ), (1033031/524288:ℚ)]

private def mixed_000101100 : ℚ := (158075/65536:ℚ)

private def form_000101100 : CornerBilinear := cornerBilinearOf 0 shift_000101100 mixed_000101100

private theorem check_000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100) (cross:=mixed_000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100) (ps:=profiles) box_000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw66,pw48,pw67] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def pw68 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw69 := cornerPower qLo qHi (23453/2097152:ℚ) (8073358561,8073358564) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (2120605/2097152:ℚ) (10177829381247,10177829381251) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (2073699/2097152:ℚ) (9823330161234,9823330161238) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw68,![pw69,pw70,pw71,pw69]⟩

private def pw72 := cornerPower qLo qHi (1811297/33554432:ℚ) (97869548631,97869548637) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (31171425/33554432:ℚ) (8897990178799,8897990178809) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (31743135/33554432:ℚ) (9158034686261,9158034686270) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (2383007/33554432:ℚ) (151172614282,151172614289) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw53,pw68,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_000101101 : Fin 3 → ℚ := ![(614197/2097152:ℚ), (661103/2097152:ℚ), (-2297669/1048576:ℚ)]

private def mixed_000101101 : ℚ := (-284687/131072:ℚ)

private def form_000101101 : CornerBilinear := cornerBilinearOf 0 shift_000101101 mixed_000101101

private theorem check_000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101101) (cross:=mixed_000101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101101) (ps:=profiles) box_000101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw66,pw76,pw45] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw77 := cornerPower qLo qHi (1793765/16777216:ℚ) (289117090733,289117090742) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (14376677/16777216:ℚ) (7829070915100,7829070915116) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (14983451/16777216:ℚ) (8359216853153,8359216853166) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2400539/16777216:ℚ) (458817552569,458817552581) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw22,pw68,![pw77,pw78,pw79,pw80]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111 : Fin 3 → ℚ := ![(39567/262144:ℚ), (320919/2097152:ℚ), (-4292069/2097152:ℚ)]

private def mixed_00010111 : ℚ := (-548603/262144:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 0 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt8 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw76,pw48,pw33] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw81 := cornerPower qLo qHi (3577369/16777216:ℚ) (863460866774,863460866792) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (11965977/16777216:ℚ) (5852916229985,5852916230009) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (13199847/16777216:ℚ) (6837928774418,6837928774438) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (4811239/16777216:ℚ) (1381072707219,1381072707240) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw68,![pw81,pw82,pw83,pw84]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(1244031/8388608:ℚ), (78387/524288:ℚ), (-4655661/8388608:ℚ)]

private def mixed_00011 : ℚ := (-44207/524288:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt14 pt3 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw76,pw17,pw86] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half false false

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(0,0),
    (1975308641971,1975308642033),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def pw87 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw88 := cornerPower qLo qHi (528441/16777216:ℚ) (41670118938,41670118942) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16257081/16777216:ℚ) (9513097560440,9513097560446) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16248775/16777216:ℚ) (9505395172442,9505395172449) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (520135/16777216:ℚ) (40636801819,40636801823) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw87,pw68,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (2618427/33554432:ℚ) (175518179610,175518179618) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (31978555/33554432:ℚ) (9265918151301,9265918151309) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (33033157/33554432:ℚ) (9754894030983,9754894030987) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (521275/33554432:ℚ) (13592685788,13592685791) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw87,pw44,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (3438067/33554432:ℚ) (270259984316,270259984325) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (30701043/33554432:ℚ) (8686115103530,8686115103541) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32213517/33554432:ℚ) (9374055968747,9374055968754) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (756237/33554432:ℚ) (24514384466,24514384470) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw53,pw44,![pw96,pw97,pw98,pw99]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw62.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001 : Fin 3 → ℚ := ![(4404109/16777216:ℚ), (294161/1048576:ℚ), (-93209/65536:ℚ)]

private def mixed_0010000001 : ℚ := (-65225/65536:ℚ)

private def form_0010000001 : CornerBilinear := cornerBilinearOf 0 shift_0010000001 mixed_0010000001

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001) (cross:=mixed_0010000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001) (ps:=profiles) box_0010000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt13 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw76,pw76,pw65] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def box_00100000110 : RayRectangle := box_0010000011.half false false

private theorem check_00100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000110 :=
  adaptiveCornerCheck_omitted (r:=box_00100000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000111 : RayRectangle := box_0010000011.half false true

private def pw100 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3025141/33554432:ℚ) (220651771770,220651771778) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (31336693/33554432:ℚ) (8972878738620,8972878738630) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32626443/33554432:ℚ) (9565218575643,9565218575649) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (120587/33554432:ℚ) (1335486076,1335486079) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw100,pw44,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (4707377/33554432:ℚ) (444706106069,444706106081) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (30921777/33554432:ℚ) (8785306060531,8785306060542) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33041359/33554432:ℚ) (9758733248938,9758733248942) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1561649/33554432:ℚ) (77368844292,77368844297) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw100,pw31,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (5136899/33554432:ℚ) (510714411542,510714411555) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (30302723/33554432:ℚ) (8508176809907,8508176809919) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32611837/33554432:ℚ) (9558432501730,9558432501736) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (942595/33554432:ℚ) (34757612160,34757612164) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw53,pw31,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw62.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw64.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000111 : Fin 3 → ℚ := ![(3940741/16777216:ℚ), (63979/262144:ℚ), (-17421/16384:ℚ)]

private def mixed_00100000111 : ℚ := (-4149/8192:ℚ)

private def form_00100000111 : CornerBilinear := cornerBilinearOf 0 shift_00100000111 mixed_00100000111

private theorem check_00100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000111) (cross:=mixed_00100000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000111) (ps:=profiles) box_00100000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw35,pw76,pw64] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_split box_0010000011 false check_00100000110 check_00100000111

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw114 := cornerPower qLo qHi (6891251/33554432:ℚ) (813606930484,813606930501) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (27862771/33554432:ℚ) (7448228184906,7448228184924) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (30857485/33554432:ℚ) (8756372350857,8756372350867) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1497357/33554432:ℚ) (72381528994,72381529000) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw114,pw115,pw116,pw117]⟩

private def gap15Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(39567/262144:ℚ), (320919/2097152:ℚ), (-1075283/2097152:ℚ)]

private def mixed_00100001 : ℚ := (21881/262144:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt21 pt14 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw35,pw76,pw67] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000101 : RayRectangle := box_00100010.half false true

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def box_001000110 : RayRectangle := box_00100011.half false false

private def pw119 := cornerPower qLo qHi (1081599/4194304:ℚ) (1167081465852,1167081465871) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (3703039/4194304:ℚ) (8208257332452,8208257332465) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4161281/4194304:ℚ) (9875498875629,9875498875633) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (557311/4194304:ℚ) (408020178549,408020178561) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw53,pw13,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw124 := cornerPower qLo qHi (6007265/33554432:ℚ) (654511300789,654511300804) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (29075937/33554432:ℚ) (7968740782836,7968740782851) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (31741471/33554432:ℚ) (9157273802838,9157273802846) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (284191/33554432:ℚ) (5196805740,5196805744) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw123,pw31,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (4779895/16777216:ℚ) (1366839461043,1366839461064) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (14217079/16777216:ℚ) (7691766795541,7691766795557) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (16191625/16777216:ℚ) (9452460824660,9452460824666) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1634167/16777216:ℚ) (249420269402,249420269411) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw123,pw13,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw132.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000110 : Fin 3 → ℚ := ![(1741967/8388608:ℚ), (107421/524288:ℚ), (-1931589/2097152:ℚ)]

private def mixed_001000110 : ℚ := (-4579/16384:ℚ)

private def form_001000110 : CornerBilinear := cornerBilinearOf 0 shift_001000110 mixed_001000110

private theorem check_001000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000110) (cross:=mixed_001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000110) (ps:=profiles) box_001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw17,pw76,pw67] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_001000111 : RayRectangle := box_00100011.half false true

private def pw133 := cornerPower qLo qHi (5238157/16777216:ℚ) (1580286618101,1580286618123) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (13626765/16777216:ℚ) (7191755047726,7191755047745) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (15733363/16777216:ℚ) (9031963797920,9031963797929) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1043853/16777216:ℚ) (122576594644,122576594651) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw133,pw134,pw135,pw136]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(813413/4194304:ℚ), (24641/131072:ℚ), (-1878367/2097152:ℚ)]

private def mixed_001000111 : ℚ := (-16269/65536:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 0 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw62,pw48,pw45] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_omitted (r:=box_001001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001001 : RayRectangle := box_00100100.half true true

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_omitted (r:=box_001001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001011 : RayRectangle := box_00100101.half true true

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_omitted (r:=box_001001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def box_00100110 : RayRectangle := box_0010011.half false false

private theorem check_00100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_omitted (r:=box_00100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (1975308641971,1975308642033),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100111 : RayRectangle := box_0010011.half false true

private def box_001001110 : RayRectangle := box_00100111.half true false

private theorem check_001001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001110 :=
  adaptiveCornerCheck_omitted (r:=box_001001110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001111 : RayRectangle := box_00100111.half true true

private theorem check_001001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001111 :=
  adaptiveCornerCheck_omitted (r:=box_001001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_split box_00100111 true check_001001110 check_001001111

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw137 := cornerPower qLo qHi (14229641/33554432:ℚ) (2567513836252,2567513836279) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (22618249/33554432:ℚ) (5351928831992,5351928832018) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (27713399/33554432:ℚ) (7385040150618,7385040150636) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2547575/33554432:ℚ) (168050445305,168050445313) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw137,pw138,pw139,pw140]⟩

private def gap19Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(1244031/8388608:ℚ), (78387/524288:ℚ), (-3252837/4194304:ℚ)]

private def mixed_001010 : ℚ := (-186119/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt26 pt15 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw62,pw48,pw49] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw142 := cornerPower qLo qHi (2230205/4194304:ℚ) (3674690971024,3674690971051) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (3278781/4194304:ℚ) (6768496849724,6768496849745) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4061251/4194304:ℚ) (9501898977869,9501898977875) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1181629/4194304:ℚ) (1342725667892,1342725667913) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (21736041/33554432:ℚ) (5024866150205,5024866150231) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (28595607/33554432:ℚ) (7761103015338,7761103015354) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (4958825/33554432:ℚ) (482939724099,482939724112) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw146,pw146,pw147,pw148]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_001011 : Fin 3 → ℚ := ![(2829469/16777216:ℚ), (582051/4194304:ℚ), (-898561/1048576:ℚ)]

private def mixed_001011 : ℚ := (-70537/524288:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw132,pw48,pw49] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def pw150 := cornerPower qLo qHi (1877455/4194304:ℚ) (2797079800679,2797079800706) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (3974607/4194304:ℚ) (9182611773653,9182611773661) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4414001/4194304:ℚ) (10842829205241,10842829205250) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw150,pw151,pw152,pw150]⟩

private def pw153 := cornerPower qLo qHi (11219747/16777216:ℚ) (5285044807984,5285044808010) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (15414051/16777216:ℚ) (8743160677281,8743160677292) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (18140381/16777216:ℚ) (11318066555398,11318066555411) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw153,pw154,pw155,pw153]⟩

private def pw156 := cornerPower qLo qHi (15930121/33554432:ℚ) (3070547267196,3070547267224) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (30610185/33554432:ℚ) (8645407233424,8645407233435) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (34401527/33554432:ℚ) (10403074351038,10403074351044) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (13832969/33554432:ℚ) (2455001533041,2455001533067) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw87,pw3,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (5844615/8388608:ℚ) (5639823433383,5639823433408) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (7417479/8388608:ℚ) (8228293750012,8228293750026) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (8835449/8388608:ℚ) (10857329861776,10857329861785) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (5320327/8388608:ℚ) (4859271558824,4859271558850) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw87,pw22,![pw160,pw161,pw162,pw163]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw35.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00110000 : Fin 3 → ℚ := ![(735277/4194304:ℚ), (195065/1048576:ℚ), (-1840655/2097152:ℚ)]

private def mixed_00110000 : ℚ := (-28485/262144:ℚ)

private def form_00110000 : CornerBilinear := cornerBilinearOf 0 shift_00110000 mixed_00110000

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110000) (cross:=mixed_00110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110000) (ps:=profiles) box_00110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw164,pw48,pw47,pw86] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_00110001 : RayRectangle := box_0011000.half false true

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_omitted (r:=box_00110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (5634096291049,5634096291111),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half true true

private def pw165 := cornerPower qLo qHi (29974687/33554432:ℚ) (8362659039273,8362659039286) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (37134177/33554432:ℚ) (11742923967296,11742923967312) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw165,pw165,pw166,pw165]⟩

private def pw167 := cornerPower qLo qHi (95011/131072:ℚ) (6005146697254,6005146697277) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (111395/131072:ℚ) (7727367143846,7727367143863) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (134365/131072:ℚ) (10401115540101,10401115540107) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (78627/131072:ℚ) (4448731988062,4448731988089) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw53,pw22,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (31937955/33554432:ℚ) (9247279549832,9247279549839) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (27743651/33554432:ℚ) (7397821442860,7397821442878) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (35170909/33554432:ℚ) (10774240122335,10774240122343) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw53,pw0,![pw171,pw172,pw173,pw172]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011001 : Fin 3 → ℚ := ![(3795429/16777216:ℚ), (113417/524288:ℚ), (-3980457/4194304:ℚ)]

private def mixed_0011001 : ℚ := (-39973/262144:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw35,pw18,pw17] (by decide +kernel) (gx:=gap4Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_omitted (r:=box_0011010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_omitted (r:=box_0011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_omitted (r:=box_0011101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def pw174 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw175 := cornerPower qLo qHi (19775491/33554432:ℚ) (4325703658031,4325703658058) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (23969795/33554432:ℚ) (5867591175669,5867591175693) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (30556157/33554432:ℚ) (8621234093221,8621234093233) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (7192579/33554432:ℚ) (870710254518,870710254535) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw174,pw3,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (17498883/16777216:ℚ) (10690293971514,10690293971522) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (11207427/16777216:ℚ) (5275849722181,5275849722206) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (16055549/16777216:ℚ) (9326862195456,9326862195463) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw174,pw0,![pw179,pw180,pw181,pw180]⟩

private def pw182 := cornerPower qLo qHi (37047567/33554432:ℚ) (11699543620793,11699543620808) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (20270351/33554432:ℚ) (4498520887156,4498520887183) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (30061297/33554432:ℚ) (8400989451250,8400989451262) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw182,pw183,pw184,pw183]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111 : Fin 3 → ℚ := ![(2867505/16777216:ℚ), (225853/2097152:ℚ), (-3639961/4194304:ℚ)]

private def mixed_001111 : ℚ := (-89251/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt29 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw164,pw48,pw86] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw185 := cornerPower qLo qHi (6630363/16777216:ℚ) (2295993814913,2295993814939) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (10146853/16777216:ℚ) (4506738650690,4506738650717) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (23407579/16777216:ℚ) (16952883992317,16952883992381) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw68,pw0,![pw185,pw186,pw185,pw187]⟩

private def pw188 := cornerPower qLo qHi (14797155/33554432:ℚ) (2731695196880,2731695196907) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (18757277/33554432:ℚ) (3978047949719,3978047949746) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw188,pw188,pw189,pw189]⟩

private def gap26Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw190 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw191 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(1980061/16777216:ℚ), (746191/8388608:ℚ), (-11280665/16777216:ℚ)]

private def mixed_010 : ℚ := (-384511/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt15 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw190,pw17,pw132,pw191] (by decide +kernel) (gx:=gap10Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw192 := cornerPower qLo qHi (10903323/33554432:ℚ) (1683586946984,1683586947007) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (19291931/33554432:ℚ) (4159258569543,4159258569571) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (22651109/33554432:ℚ) (5364257676164,5364257676190) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (14262501/33554432:ℚ) (2576917531300,2576917531327) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw13,pw68,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (25739735/33554432:ℚ) (6568983829978,6568983829999) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (17351127/33554432:ℚ) (3515859801713,3515859801741) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (24591913/33554432:ℚ) (6110789164770,6110789164793) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (573911/33554432:ℚ) (15831471715,15831471719) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw196,pw197,pw198,pw199]⟩

private def gap27Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw200 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(531327/4194304:ℚ), (445719/4194304:ℚ), (-6702913/8388608:ℚ)]

private def mixed_01100 : ℚ := (-255109/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt29 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw200,pw164,pw62,pw141] (by decide +kernel) (gx:=gap2Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw201 := cornerPower qLo qHi (5152801/4194304:ℚ) (13857007164622,13857007164655) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2007073/4194304:ℚ) (3109271720866,3109271720893) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (3235807/4194304:ℚ) (6628430601394,6628430601415) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw201,pw202,pw203,pw202]⟩

private def pw204 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(2687607/16777216:ℚ), (361757/4194304:ℚ), (-1816303/2097152:ℚ)]

private def mixed_01101 : ℚ := (-171147/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt39 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw204,pw149,pw17,pw190] (by decide +kernel) (gx:=gap2Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw205 := cornerPower qLo qHi (1422335/1048576:ℚ) (16212581761270,16212581761326) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (373759/1048576:ℚ) (1949502144079,1949502144103) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (674817/1048576:ℚ) (4972973543938,4972973543964) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw68,pw0,![pw205,pw206,pw207,pw206]⟩

private def gap28Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw209 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw210 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(1980061/16777216:ℚ), (37559/524288:ℚ), (-13940349/16777216:ℚ)]

private def mixed_0111 : ℚ := (-24905/262144:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw209,pw200,pw210] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw211 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw212 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw211,pw211,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw213,pw214,pw214,pw214]⟩

private def gap30Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw215 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw216 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(650219/16777216:ℚ), (4957/33554432:ℚ), (-12610507/16777216:ℚ)]

private def mixed_1 : ℚ := (-6976013/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw215,pw190,pw149,pw216] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)], ![(1905764399/4194304000:ℚ), (3727673593/8388608000:ℚ), (849405609/8388608000:ℚ)], ![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3878520561/8388608000:ℚ), (732122677/1677721600:ℚ), (424737027/4194304000:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)], ![(1939542223/4194304000:ℚ), (933166517/2097152000:ℚ), (388428743/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox1010000Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10100111Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)]⟩,
  ⟨![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(30668663/65536000:ℚ), (182905261/419430400:ℚ), (201228479/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1962794947/4194304000:ℚ), (3744876269/8388608000:ℚ), (718141837/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)],![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)],![(4016372323/8388608000:ℚ), (45676109/104857600:ℚ), (718146957/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (6848439/8388608:ℚ) (7250492116712,7250492116730) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (9928777/8388608:ℚ) (13062567181417,13062567181444) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (6097655/16777216:ℚ) (2010567060912,2010567060936) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19068169/16777216:ℚ) (12249169190616,12249169190635) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (14486263/16777216:ℚ) (7923867330406,7923867330422) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (20013455/33554432:ℚ) (4408494640288,4408494640316) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (30318193/33554432:ℚ) (8515062207026,8515062207039) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (36790671/33554432:ℚ) (11571221061143,11571221061157) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (5090881/33554432:ℚ) (503482002296,503482002309) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (28463551/33554432:ℚ) (7704372871223,7704372871240) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (21868097/33554432:ℚ) (5073338220854,5073338220880) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(58483/8388608:ℚ), (1560051/8388608:ℚ), (-3129047/4194304:ℚ)]

private def mixed_0000 : ℚ := (8621/131072:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (2445325/16777216:ℚ) (472458667306,472458667318) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (18526195/16777216:ℚ) (11701957758381,11701957758396) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (15028237/16777216:ℚ) (8398853267544,8398853267556) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (8469065/33554432:ℚ) (1128049239101,1128049239120) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33473975/33554432:ℚ) (9962022344514,9962022344518) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (25246281/33554432:ℚ) (6370506344633,6370506344655) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16857673/33554432:ℚ) (3358705058536,3358705058564) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (91865/2097152:ℚ) (70284637965,70284637971) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (2005287/2097152:ℚ) (9314662788644,9314662788651) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1664729/2097152:ℚ) (6935054430124,6935054430144) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (616153/2097152:ℚ) (1435135544907,1435135544929) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw33.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(950853/8388608:ℚ), (1078929/4194304:ℚ), (-236077/524288:ℚ)]

private def mixed_000100 : ℚ := (305435/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def pw38 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw39 := cornerPower qLo qHi (1261761/33554432:ℚ) (55180871166,55180871171) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (34816193/33554432:ℚ) (10602521243108,10602521243115) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (32292671/33554432:ℚ) (9410589626524,9410589626530) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower qLo qHi (4655699/33554432:ℚ) (436993166042,436993166054) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (29821523/33554432:ℚ) (8295032771550,8295032771564) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (28898733/33554432:ℚ) (7891903322444,7891903322459) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3732909/33554432:ℚ) (307905409244,307905409255) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw38,![pw42,pw43,pw44,pw45]⟩

private def gap3Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101 : Fin 3 → ℚ := ![(1939703/16777216:ℚ), (400183/2097152:ℚ), (-1850619/4194304:ℚ)]

private def mixed_000101 : ℚ := (3359/131072:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 0 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw47,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw49 := cornerPower qLo qHi (2062389/8388608:ℚ) (1082060969752,1082060969771) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (6256693/8388608:ℚ) (6282939299859,6282939299882) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (6326219/8388608:ℚ) (6393956769127,6393956769149) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2131915/8388608:ℚ) (1140444316719,1140444316739) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw54 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00011 : Fin 3 → ℚ := ![(669973/8388608:ℚ), (600447/4194304:ℚ), (-5383175/8388608:ℚ)]

private def mixed_00011 : ℚ := (-215673/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw17,pw55] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def pw56 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw57 := cornerPower qLo qHi (729289/8388608:ℚ) (208299032568,208299032577) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (8593609/8388608:ℚ) (10390092758974,10390092758980) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (8183607/8388608:ℚ) (9615444462209,9615444462215) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw56,![pw57,pw58,pw59,pw57]⟩

private def pw60 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw61 := cornerPower qLo qHi (2915465/33554432:ℚ) (208107687817,208107687825) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32275593/33554432:ℚ) (9402702811016,9402702811022) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (30638967/33554432:ℚ) (8658295035735,8658295035747) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1278839/33554432:ℚ) (56369319021,56369319026) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw60,pw38,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (4549603/33554432:ℚ) (421315040121,421315040133) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (31812579/33554432:ℚ) (9189809564970,9189809564978) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (31101981/33554432:ℚ) (8866591901340,8866591901351) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (355299/33554432:ℚ) (7403753571,7403753574) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw60,pw56,![pw65,pw66,pw67,pw68]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_001000000 : Fin 3 → ℚ := ![(2285823/16777216:ℚ), (55431/262144:ℚ), (-436763/1048576:ℚ)]

private def mixed_001000000 : ℚ := (21257/131072:ℚ)

private def form_001000000 : CornerBilinear := cornerBilinearOf 0 shift_001000000 mixed_001000000

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000) (cross:=mixed_001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000) (ps:=profiles) box_001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw70,pw54,pw71] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw72 := cornerPower qLo qHi (1163919/8388608:ℚ) (436989744389,436989744401) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (8503951/8388608:ℚ) (10218806439502,10218806439507) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (8273265/8388608:ℚ) (9782946446693,9782946446697) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw72,pw73,pw74,pw72]⟩

private def pw75 := cornerPower qLo qHi (6271927/33554432:ℚ) (700800351933,700800351948) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31437751/33554432:ℚ) (9018785598639,9018785598649) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (31476809/33554432:ℚ) (9036551340277,9036551340286) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (2077623/33554432:ℚ) (121639609635,121639609641) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw60,pw31,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw79.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_001000001 : Fin 3 → ℚ := ![(602359/4194304:ℚ), (448509/2097152:ℚ), (-70047/131072:ℚ)]

private def mixed_001000001 : ℚ := (4049/32768:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 0 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw81,pw54,pw46] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw82 := cornerPower qLo qHi (4082697/16777216:ℚ) (1064616549982,1064616550001) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (14568457/16777216:ℚ) (7995244528483,7995244528498) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (14791671/16777216:ℚ) (8190272271847,8190272271861) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (111607/16777216:ℚ) (3543982146,3543982149) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw82,pw83,pw84,pw85]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(1680113/16777216:ℚ), (178459/1048576:ℚ), (-2331941/2097152:ℚ)]

private def mixed_00100001 : ℚ := (-153233/262144:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt14 pt8 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw47,pw47,pw86] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half true false

private def pw87 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw88 := cornerPower qLo qHi (3219781/16777216:ℚ) (730719313362,730719313378) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16851269/16777216:ℚ) (10070048964043,10070048964047) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (16703163/16777216:ℚ) (9930131667231,9930131667235) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw87,![pw88,pw89,pw90,pw88]⟩

private def pw91 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw92 := cornerPower qLo qHi (1343553/8388608:ℚ) (548611868884,548611868898) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (8159297/8388608:ℚ) (9570211930266,9570211930272) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (8093631/8388608:ℚ) (9448424143726,9448424143733) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (819265/8388608:ℚ) (250476547777,250476547786) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw91,pw31,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (7135609/33554432:ℚ) (859804747846,859804747863) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32301433/33554432:ℚ) (9414636965415,9414636965422) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32710279/33554432:ℚ) (9604203874399,9604203874404) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (5038457/33554432:ℚ) (495289279390,495289279403) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw91,pw87,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw100.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw86.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010001000 : Fin 3 → ℚ := ![(54267/262144:ℚ), (142531/524288:ℚ), (-187743/524288:ℚ)]

private def mixed_0010001000 : ℚ := (22489/65536:ℚ)

private def form_0010001000 : CornerBilinear := cornerBilinearOf 0 shift_0010001000 mixed_0010001000

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001000) (cross:=mixed_0010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001000) (ps:=profiles) box_0010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw81,pw54,pw101] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0010001001 : RayRectangle := box_001000100.half true true

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_omitted (r:=box_0010001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 true check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def pw102 := cornerPower qLo qHi (4570431/16777216:ℚ) (1273128489240,1273128489261) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (16104767/16777216:ℚ) (9372218994824,9372218994831) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (16401089/16777216:ℚ) (9647005817298,9647005817304) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3521855/16777216:ℚ) (842320110725,842320110742) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw91,pw13,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (9846031/33554432:ℚ) (1432271630745,1432271630767) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (30817551/33554432:ℚ) (8738418357794,8738418357805) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (32097009/33554432:ℚ) (9320376988715,9320376988722) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (5651727/33554432:ℚ) (594186244237,594186244251) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw60,pw13,![pw106,pw107,pw108,pw109]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw86.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000101 : Fin 3 → ℚ := ![(-1184261/16777216:ℚ), (-41685/1048576:ℚ), (304673/524288:ℚ)]

private def mixed_001000101 : ℚ := (96273/65536:ℚ)

private def form_001000101 : CornerBilinear := cornerBilinearOf 0 shift_001000101 mixed_001000101

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101) (cross:=mixed_001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101) (ps:=profiles) box_001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt14 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw54,pw54,pw101] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw110 := cornerPower qLo qHi (11711585/33554432:ℚ) (1885642719006,1885642719030) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (28488801/33554432:ℚ) (7715208178724,7715208178740) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (30231455/33554432:ℚ) (8476483363195,8476483363207) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (3322977/33554432:ℚ) (256061865948,256061865957) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw110,pw111,pw112,pw113]⟩

private def shift_00100011 : Fin 3 → ℚ := ![(629733/16777216:ℚ), (43943/524288:ℚ), (-1281561/2097152:ℚ)]

private def mixed_00100011 : ℚ := (27913/262144:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt20 pt15 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw100,pw47,pw80] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1458978784957,1458978784979),
    (4110497302741,4110497302810),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010001 : RayRectangle := box_001001000.half false true

private theorem check_0010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1223172958066,1223172958086),
    (3756064194031,3756064194101),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private def pw114 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw115 := cornerPower qLo qHi (6425427/16777216:ℚ) (2184536249340,2184536249366) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (15862611/16777216:ℚ) (9149844984372,9149844984381) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16643245/16777216:ℚ) (9873732010331,9873732010335) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (5376851/16777216:ℚ) (1647116734314,1647116734337) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw91,pw114,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (6873373/16777216:ℚ) (2430792060738,2430792060765) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (15261981/16777216:ℚ) (8606841327707,8606841327718) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (16195299/16777216:ℚ) (9455860531063,9455860531070) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4776221/16777216:ℚ) (1365174670349,1365174670370) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw60,pw114,![pw119,pw120,pw121,pw122]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw124 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001001010 : Fin 3 → ℚ := ![(10200493/16777216:ℚ), (724853/1048576:ℚ), (-4473685/2097152:ℚ)]

private def mixed_001001010 : ℚ := (-190723/131072:ℚ)

private def form_001001010 : CornerBilinear := cornerBilinearOf 0 shift_001001010 mixed_001001010

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001010) (cross:=mixed_001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001010) (ps:=profiles) box_001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw47,pw54,pw124] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_001001011 : RayRectangle := box_00100101.half true true

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_omitted (r:=box_001001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw125 := cornerPower qLo qHi (17540845/33554432:ℚ) (3576984392170,3576984392197) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (30123757/33554432:ℚ) (8428672088583,8428672088596) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (32790803/33554432:ℚ) (9641704104429,9641704104435) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (13346541/33554432:ℚ) (2319588061445,2319588061471) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw60,pw3,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (9585515/16777216:ℚ) (4118021135089,4118021135117) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (13779819/16777216:ℚ) (7320203229823,7320203229842) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (15580309/16777216:ℚ) (8893101231386,8893101231396) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (5391211/16777216:ℚ) (1654094378074,1654094378097) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw129,pw130,pw131,pw132]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010011 : Fin 3 → ℚ := ![(-40231/8388608:ℚ), (-3771/2097152:ℚ), (-1852927/4194304:ℚ)]

private def mixed_0010011 : ℚ := (235369/524288:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw100,pw54,pw134] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw135 := cornerPower qLo qHi (3905861/8388608:ℚ) (2977385431890,2977385431918) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (6003013/8388608:ℚ) (5883994693685,5883994693709) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (6579899/8388608:ℚ) (6805075352122,6805075352142) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (288443/8388608:ℚ) (47885221345,47885221350) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw135,pw136,pw137,pw138]⟩

private def gap17Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(669973/8388608:ℚ), (600447/4194304:ℚ), (-953897/1048576:ℚ)]

private def mixed_001010 : ℚ := (-159001/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt21 pt9 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw36,pw36,pw53] (by decide +kernel) (gx:=gap4Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw140 := cornerPower qLo qHi (23037219/33554432:ℚ) (5509905835998,5509905836023) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (27294429/33554432:ℚ) (7208868370674,7208868370693) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (6260003/33554432:ℚ) (698689816478,698689816494) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw140,pw140,pw141,pw142]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(652489/16777216:ℚ), (236775/4194304:ℚ), (-3128131/4194304:ℚ)]

private def mixed_001011 : ℚ := (22835/524288:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw17,pw100,pw124] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def box_001100000 : RayRectangle := box_00110000.half true false

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_omitted (r:=box_001100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100001 : RayRectangle := box_00110000.half true true

private def box_0011000010 : RayRectangle := box_001100001.half false false

private theorem check_0011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000010 :=
  adaptiveCornerCheck_omitted (r:=box_0011000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(5324253436601,5324253436627),
    (7371682281898,7371682281942),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011000011 : RayRectangle := box_001100001.half false true

private theorem check_0011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000011 :=
  adaptiveCornerCheck_omitted (r:=box_0011000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4937128221282,4937128221309),
    (7142184228789,7142184228836),
    (8243344026051,8243344026083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_split box_001100001 false check_0011000010 check_0011000011

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

private def box_00110001 : RayRectangle := box_0011000.half false true

private def box_001100010 : RayRectangle := box_00110001.half true false

private theorem check_001100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100010 :=
  adaptiveCornerCheck_omitted (r:=box_001100010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100011 : RayRectangle := box_00110001.half true true

private theorem check_001100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100011 :=
  adaptiveCornerCheck_omitted (r:=box_001100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (6666666666663,6666666666715),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_split box_00110001 true check_001100010 check_001100011

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private def box_0011001000 : RayRectangle := box_001100100.half false false

private def pw144 := cornerPower qLo qHi (24466795/33554432:ℚ) (6061585599829,6061585599852) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (32855403/33554432:ℚ) (9671827460822,9671827460827) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (34253461/33554432:ℚ) (10332196436093,10332196436098) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw144,pw145,pw146,pw144]⟩

private def pw147 := cornerPower qLo qHi (28308463/33554432:ℚ) (7637944711615,7637944711632) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (32502767/33554432:ℚ) (9507813860026,9507813860032) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (34606097/33554432:ℚ) (10501294138673,10501294138679) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw60,![pw147,pw148,pw149,pw147]⟩

private def pw150 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (24923177/33554432:ℚ) (6241768491147,6241768491170) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (32263209/33554432:ℚ) (9396985264971,9396985264978) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33797079/33554432:ℚ) (10114857854903,10114857854906) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (23874601/33554432:ℚ) (5830700291645,5830700291669) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw150,pw22,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (3596155/4194304:ℚ) (7835927777488,7835927777504) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (3989371/4194304:ℚ) (9236732846563,9236732846571) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (4268165/4194304:ℚ) (10280543360635,10280543360640) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3465083/4194304:ℚ) (7388108826165,7388108826183) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw150,pw60,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw47.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw32.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011001000 : Fin 3 → ℚ := ![(1600045/16777216:ℚ), (23569/131072:ℚ), (-471289/524288:ℚ)]

private def mixed_0011001000 : ℚ := (-4395/65536:ℚ)

private def form_0011001000 : CornerBilinear := cornerBilinearOf 0 shift_0011001000 mixed_0011001000

private theorem check_0011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001000) (cross:=mixed_0011001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001000) (ps:=profiles) box_0011001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw54,pw70,pw15] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_0011001001 : RayRectangle := box_001100100.half false true

private theorem check_0011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001001 :=
  adaptiveCornerCheck_omitted (r:=box_0011001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6548922897766,6548922897788),
    (8031758343689,8031758343724),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_split box_001100100 false check_0011001000 check_0011001001

private def box_001100101 : RayRectangle := box_00110010.half true true

private def pw160 := cornerPower qLo qHi (32167987/33554432:ℚ) (9353065292171,9353065292179) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (34940877/33554432:ℚ) (10662764996330,10662764996338) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw160,pw160,pw161,pw160]⟩

private def pw162 := cornerPower qLo qHi (29230999/33554432:ℚ) (8036202398995,8036202399010) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (31328151/33554432:ℚ) (8969002392337,8969002392346) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33683561/33554432:ℚ) (10061063428020,10061063428024) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (27133847/33554432:ℚ) (7141762523318,7141762523337) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw91,pw60,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (4137295/4194304:ℚ) (9785429853990,9785429853995) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3875151/4194304:ℚ) (8821101485983,8821101485993) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4251313/4194304:ℚ) (10216282990680,10216282990684) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw91,pw0,![pw166,pw167,pw168,pw167]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw17.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100101 : Fin 3 → ℚ := ![(1602589/16777216:ℚ), (180899/1048576:ℚ), (-471941/524288:ℚ)]

private def mixed_001100101 : ℚ := (-7837/131072:ℚ)

private def form_001100101 : CornerBilinear := cornerBilinearOf 0 shift_001100101 mixed_001100101

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101) (cross:=mixed_001100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101) (ps:=profiles) box_001100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw47,pw70,pw47] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half true false

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_omitted (r:=box_001100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100111 : RayRectangle := box_00110011.half true true

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_omitted (r:=box_001100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 true check_001100110 check_001100111

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def box_001101000 : RayRectangle := box_00110100.half true false

private theorem check_001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101000 :=
  adaptiveCornerCheck_omitted (r:=box_001101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101001 : RayRectangle := box_00110100.half true true

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_omitted (r:=box_001101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_split box_00110100 true check_001101000 check_001101001

private def box_00110101 : RayRectangle := box_0011010.half false true

private def pw169 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw170 := cornerPower qLo qHi (9237989/16777216:ℚ) (3883907930422,3883907930449) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (14480869/16777216:ℚ) (7919191449285,7919191449301) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (15927835/16777216:ℚ) (9209546748875,9209546748883) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (6092261/16777216:ℚ) (2007748851539,2007748851563) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw169,pw3,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (3267409/4194304:ℚ) (6731326669514,6731326669535) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (3529553/4194304:ℚ) (7607160828130,7607160828147) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (4072623/4194304:ℚ) (9544103774982,9544103774988) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (2480977/4194304:ℚ) (4350805234720,4350805234747) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw169,pw22,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (6775163/8388608:ℚ) (7127919522447,7127919522466) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (7904901/8388608:ℚ) (9101612157327,9101612157335) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (4678011/8388608:ℚ) (3962854091113,3962854091141) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw178,pw178,pw179,pw180]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00110101 : Fin 3 → ℚ := ![(5758339/8388608:ℚ), (221545/262144:ℚ), (-3465627/2097152:ℚ)]

private def mixed_00110101 : ℚ := (-33291/32768:ℚ)

private def form_00110101 : CornerBilinear := cornerBilinearOf 0 shift_00110101 mixed_00110101

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110101) (cross:=mixed_00110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110101) (ps:=profiles) box_00110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt25 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw17,pw54,pw133] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw182 := cornerPower qLo qHi (17386241/16777216:ℚ) (10581431170635,10581431170642) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (13191937/16777216:ℚ) (6831435331621,6831435331641) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (16168191/16777216:ℚ) (9430786980258,9430786980264) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw182,pw183,pw184,pw183]⟩

private def pw185 := cornerPower qLo qHi (38649431/33554432:ℚ) (12511400901803,12511400901825) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (21872215/33554432:ℚ) (5074852521392,5074852521418) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (28459433/33554432:ℚ) (7702606283658,7702606283674) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw185,pw186,pw187,pw186]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111 : Fin 3 → ℚ := ![(1641351/16777216:ℚ), (338875/4194304:ℚ), (-1811281/2097152:ℚ)]

private def mixed_00111 : ℚ := (-1345/262144:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt38 pt27 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw15,pw47,pw181] (by decide +kernel) (gx:=gap4Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw188 := cornerPower qLo qHi (6590149/16777216:ℚ) (2273961611671,2273961611696) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (10187067/16777216:ℚ) (4535080626349,4535080626376) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (23367365/16777216:ℚ) (16906745327089,16906745327152) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw188,pw189,pw188,pw190]⟩

private def pw191 := cornerPower qLo qHi (1973113/4194304:ℚ) (3026301449712,3026301449739) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2221191/4194304:ℚ) (3651178482761,3651178482789) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw191,pw191,pw192,pw192]⟩

private def gap24Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw193 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw194 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw195 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(124039/2097152:ℚ), (213315/2097152:ℚ), (-6093993/8388608:ℚ)]

private def mixed_010 : ℚ := (-702191/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw193,pw36,pw194,pw195] (by decide +kernel) (gx:=gap5Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw196 := cornerPower qLo qHi (5982299/16777216:ℚ) (1950615730971,1950615730996) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (10176603/16777216:ℚ) (4527699509880,4527699509907) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (10794917/16777216:ℚ) (4971400463018,4971400463045) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (6600613/16777216:ℚ) (2279687016718,2279687016744) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (6738865/8388608:ℚ) (7067488052174,7067488052193) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4641713/8388608:ℚ) (3914228964974,3914228965002) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (5844047/8388608:ℚ) (5638954743864,5638954743889) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (447409/8388608:ℚ) (96020998771,96020998777) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw200,pw201,pw202,pw203]⟩

private def gap25Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(137197/2097152:ℚ), (239631/2097152:ℚ), (-6805453/8388608:ℚ)]

private def mixed_01100 : ℚ := (-203199/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt27 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw32,pw15,pw134] (by decide +kernel) (gx:=gap2Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw204 := cornerPower qLo qHi (42613455/33554432:ℚ) (14605422474796,14605422474836) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (17447631/33554432:ℚ) (3546903505519,3546903505547) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (24495409/33554432:ℚ) (6072825312989,6072825313013) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw204,pw205,pw206,pw205]⟩

private def pw207 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(1607293/16777216:ℚ), (160923/2097152:ℚ), (-3657585/4194304:ℚ)]

private def mixed_01101 : ℚ := (-45783/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt39 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw207,pw143,pw17,pw55] (by decide +kernel) (gx:=gap2Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw208 := cornerPower qLo qHi (11670635/8388608:ℚ) (16876830626125,16876830626188) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (3282027/8388608:ℚ) (2259706827464,2259706827490) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (5106581/8388608:ℚ) (4553506890193,4553506890220) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw208,pw209,pw210,pw209]⟩

private def gap26Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0111 : Fin 3 → ℚ := ![(124039/2097152:ℚ), (186999/2097152:ℚ), (-3530105/4194304:ℚ)]

private def mixed_0111 : ℚ := (-248779/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw193,pw32,pw37] (by decide +kernel) (gx:=gap3Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw211 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw212 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw211,pw211,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (65921627/33554432:ℚ) (29163166237074,29163166237286) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1187237/33554432:ℚ) (50105183436,50105183441) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw213,pw214,pw214,pw214]⟩

private def gap27Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw215 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw216 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(26095/16777216:ℚ), (554521/16777216:ℚ), (-13154203/16777216:ℚ)]

private def mixed_1 : ℚ := (-377049/2097152:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw215,pw193,pw193,pw216] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)], ![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)], ![(30668663/65536000:ℚ), (182905261/419430400:ℚ), (201228479/2097152000:ℚ)], ![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(1962794947/4194304000:ℚ), (3744876269/8388608000:ℚ), (718141837/8388608000:ℚ)], ![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)], ![(4016372323/8388608000:ℚ), (45676109/104857600:ℚ), (718146957/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10100111Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox100100Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (11325925/16777216:ℚ) (5364535814926,5364535814951) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (22228507/16777216:ℚ) (15619502560726,15619502560776) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (134233/524288:ℚ) (1153880553366,1153880553385) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (652199/524288:ℚ) (14134180366719,14134180366755) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (396377/524288:ℚ) (6419306655475,6419306655497) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (16508137/33554432:ℚ) (3248997712803,3248997712831) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (33823511/33554432:ℚ) (10127398762104,10127398762108) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (33285353/33554432:ℚ) (9873197460187,9873197460191) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1426271/16777216:ℚ) (201033929126,201033929134) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (15350945/16777216:ℚ) (8686494923991,8686494924002) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (9814879/16777216:ℚ) (4275287663808,4275287663835) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(40071/1048576:ℚ), (3055581/8388608:ℚ), (-1215411/2097152:ℚ)]

private def mixed_0000 : ℚ := (405343/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (1352413/16777216:ℚ) (184785663334,184785663342) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (18129629/16777216:ℚ) (11307435930708,11307435930720) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (15424803/16777216:ℚ) (8752828941312,8752828941323) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (4385483/16777216:ℚ) (1192445242800,1192445242820) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (12774091/16777216:ℚ) (6491670430775,6491670430797) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12391733/16777216:ℚ) (6186402808321,6186402808344) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4003125/16777216:ℚ) (1031917449946,1031917449965) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(970055/8388608:ℚ), (580617/2097152:ℚ), (-1781335/4194304:ℚ)]

private def mixed_0001 : ℚ := (-163885/2097152:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw32 := cornerPower qLo qHi (364853/2097152:ℚ) (625463515008,625463515023) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2199861/2097152:ℚ) (10787287950718,10787287950726) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (1994443/2097152:ℚ) (9234953095572,9234953095580) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (5627585/33554432:ℚ) (590168424934,590168424949) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (30793409/33554432:ℚ) (8727570913795,8727570913806) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (27926847/33554432:ℚ) (7475394765352,7475394765370) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (2761023/33554432:ℚ) (190907541677,190907541685) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (8812825/33554432:ℚ) (1201477665374,1201477665395) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (29784345/33554432:ℚ) (8278648207601,8278648207615) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (28935911/33554432:ℚ) (7908001300195,7908001300210) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (424217/33554432:ℚ) (9805837452,9805837455) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0010000 : Fin 3 → ℚ := ![(1190677/8388608:ℚ), (1271545/4194304:ℚ), (-622671/1048576:ℚ)]

private def mixed_0010000 : ℚ := (-26209/262144:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw46,pw47,pw48] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw49 := cornerPower qLo qHi (142963/524288:ℚ) (1275065024930,1275065024950) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (536179/524288:ℚ) (10361851142592,10361851142597) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (512397/524288:ℚ) (9642918159975,9642918159980) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (12150341/33554432:ℚ) (1998829197179,1998829197203) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (28927557/33554432:ℚ) (7904382985307,7904382985323) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (29792699/33554432:ℚ) (8282328823195,8282328823208) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (3761733/33554432:ℚ) (311682190462,311682190472) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0010001 : Fin 3 → ℚ := ![(613243/4194304:ℚ), (1244659/4194304:ℚ), (-41155/65536:ℚ)]

private def mixed_0010001 : ℚ := (-6383/131072:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 0 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw58,pw18,pw27] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw59 := cornerPower qLo qHi (1956393/4194304:ℚ) (2985756524370,2985756524397) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (3004969/4194304:ℚ) (5894756576081,5894756576105) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3286487/4194304:ℚ) (6793727367064,6793727367085) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (140759/4194304:ℚ) (46075925341,46075925345) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw59,pw60,pw61,pw62]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(26867/262144:ℚ), (1050923/4194304:ℚ), (-1700359/2097152:ℚ)]

private def mixed_001001 : ℚ := (-178711/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw29,pw64,pw65] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def box_001010000 : RayRectangle := box_00101000.half false false

private theorem check_001010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_omitted (r:=box_001010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010001 : RayRectangle := box_00101000.half false true

private def pw66 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw67 := cornerPower qLo qHi (9922017/33554432:ℚ) (1449830433898,1449830433919) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (32990689/33554432:ℚ) (9735024394947,9735024394952) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (32021023/33554432:ℚ) (9285429129738,9285429129746) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (7824865/33554432:ℚ) (995109665237,995109665256) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw66,pw13,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw72 := cornerPower qLo qHi (13363643/33554432:ℚ) (2324300771695,2324300771721) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (32238011/33554432:ℚ) (9385355610308,9385355610315) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (32773701/33554432:ℚ) (9633735149285,9633735149290) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (11266491/33554432:ℚ) (1773328702546,1773328702570) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw66,pw71,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw77 := cornerPower qLo qHi (10703861/33554432:ℚ) (1635033516064,1635033516087) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (31675381/33554432:ℚ) (9127072251055,9127072251063) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (31239179/33554432:ℚ) (8928663805125,8928663805135) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (6509557/33554432:ℚ) (743347956611,743347956627) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw76,pw13,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (14170465/33554432:ℚ) (2550611194883,2550611194910) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (30947681/33554432:ℚ) (8796973744580,8796973744590) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (31966879/33554432:ℚ) (9260556527746,9260556527754) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (9976161/33554432:ℚ) (1462390116326,1462390116348) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw76,pw71,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw86 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw86.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw65.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001010001 : Fin 3 → ℚ := ![(2760131/16777216:ℚ), (19793/65536:ℚ), (-214893/262144:ℚ)]

private def mixed_001010001 : ℚ := (-12489/65536:ℚ)

private def form_001010001 : CornerBilinear := cornerBilinearOf 0 shift_001010001 mixed_001010001

private theorem check_001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010001) (cross:=mixed_001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010001) (ps:=profiles) box_001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw18,pw18,pw88] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 false check_001010000 check_001010001

private def box_00101001 : RayRectangle := box_0010100.half true true

private def box_001010010 : RayRectangle := box_00101001.half false false

private theorem check_001010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010010 :=
  adaptiveCornerCheck_omitted (r:=box_001010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010011 : RayRectangle := box_00101001.half false true

private theorem check_001010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010011 :=
  adaptiveCornerCheck_omitted (r:=box_001010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_split box_00101001 false check_001010010 check_001010011

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw89 := cornerPower qLo qHi (2212119/4194304:ℚ) (3627570994203,3627570994231) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (3784983/4194304:ℚ) (8498006475600,8498006475612) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (4079337/4194304:ℚ) (9569053776690,9569053776695) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1687831/4194304:ℚ) (2362736422506,2362736422532) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw76,pw3,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (9686297/16777216:ℚ) (4186855708269,4186855708297) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (13880601/16777216:ℚ) (7405240375567,7405240375585) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (15479527/16777216:ℚ) (8802098178411,8802098178422) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (5491993/16777216:ℚ) (1703370658932,1703370658955) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw93,pw94,pw95,pw96]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw65.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(1136305/4194304:ℚ), (439917/1048576:ℚ), (-4402921/4194304:ℚ)]

private def mixed_0010101 : ℚ := (-114581/262144:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 0 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt10 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw47,pw18,pw97] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw98 := cornerPower qLo qHi (22628681/33554432:ℚ) (5355841711700,5355841711725) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (27702967/33554432:ℚ) (7380634583555,7380634583573) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (5851465/33554432:ℚ) (627811510570,627811510585) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw98,pw98,pw99,pw100]⟩

private def shift_001011 : Fin 3 → ℚ := ![(612571/16777216:ℚ), (448785/4194304:ℚ), (-2293801/4194304:ℚ)]

private def mixed_001011 : ℚ := (61179/262144:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt17 pt11 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw86,pw29,pw88] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def box_0011000 : RayRectangle := box_001100.half false false

private def box_00110000 : RayRectangle := box_0011000.half true false

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_omitted (r:=box_00110000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110001 : RayRectangle := box_0011000.half true true

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_omitted (r:=box_00110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 true check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half false true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_omitted (r:=box_001100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100101 : RayRectangle := box_00110010.half true true

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_omitted (r:=box_001100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def pw101 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw102 := cornerPower qLo qHi (18531137/33554432:ℚ) (3902301912696,3902301912724) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (29016897/33554432:ℚ) (7943109918857,7943109918872) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (31800511/33554432:ℚ) (9184284800911,9184284800919) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (12239681/33554432:ℚ) (2022173676620,2022173676645) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw101,pw3,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (12871489/16777216:ℚ) (6570295655467,6570295655488) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (13920065/16777216:ℚ) (7438637712006,7438637712023) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (16488639/16777216:ℚ) (9728752855323,9728752855328) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (9725761/16777216:ℚ) (4213924397497,4213924397524) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw101,pw35,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (6653755/8388608:ℚ) (6926537154193,6926537154214) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (8026309/8388608:ℚ) (9324163697956,9324163697964) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (4556603/8388608:ℚ) (3801086354131,3801086354158) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw110,pw110,pw111,pw112]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00110011 : Fin 3 → ℚ := ![(1263015/8388608:ℚ), (268289/1048576:ℚ), (-1707571/2097152:ℚ)]

private def mixed_00110011 : ℚ := (-30585/262144:ℚ)

private def form_00110011 : CornerBilinear := cornerBilinearOf 0 shift_00110011 mixed_00110011

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110011) (cross:=mixed_00110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110011) (ps:=profiles) box_00110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw86,pw18,pw30] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half false false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def box_001101000 : RayRectangle := box_00110100.half true false

private theorem check_001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101000 :=
  adaptiveCornerCheck_omitted (r:=box_001101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6762016379352,6762016379372),
    (8031758343689,8031758343724),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101001 : RayRectangle := box_00110100.half true true

private def pw114 := cornerPower qLo qHi (14023303/16777216:ℚ) (7526267306221,7526267306239) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (16120455/16777216:ℚ) (9386693317686,9386693317693) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (17433977/16777216:ℚ) (10627515388059,10627515388067) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw76,![pw114,pw115,pw116,pw114]⟩

private def pw117 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw117,pw117,pw118,pw117]⟩

private def pw119 := cornerPower qLo qHi (7219279/8388608:ℚ) (7882548784708,7882548784723) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (7743567/8388608:ℚ) (8808955007799,8808955007810) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8509361/8388608:ℚ) (10229112115269,10229112115274) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (6694991/8388608:ℚ) (6994697331717,6994697331737) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw66,pw76,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (32560177/33554432:ℚ) (9534445083806,9534445083812) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (30463025/33554432:ℚ) (8579623765457,8579623765469) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (34548687/33554432:ℚ) (10473695610892,10473695610899) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw66,pw0,![pw123,pw124,pw125,pw124]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw29.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw86.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001101001 : Fin 3 → ℚ := ![(2467131/8388608:ℚ), (465425/1048576:ℚ), (-528991/524288:ℚ)]

private def mixed_001101001 : ℚ := (-35337/131072:ℚ)

private def form_001101001 : CornerBilinear := cornerBilinearOf 0 shift_001101001 mixed_001101001

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101001) (cross:=mixed_001101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101001) (ps:=profiles) box_001101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw47,pw58,pw47] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_split box_00110100 true check_001101000 check_001101001

private def box_00110101 : RayRectangle := box_0011010.half false true

private def box_001101010 : RayRectangle := box_00110101.half true false

private theorem check_001101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101010 :=
  adaptiveCornerCheck_omitted (r:=box_001101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(5924903518724,5924903518747),
    (7596218781107,7596218781148),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001101011 : RayRectangle := box_00110101.half true true

private theorem check_001101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101011 :=
  adaptiveCornerCheck_omitted (r:=box_001101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_split box_00110101 true check_001101010 check_001101011

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half false true

private def box_00110110 : RayRectangle := box_0011011.half false false

private theorem check_00110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_omitted (r:=box_00110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (7142184228789,7142184228836),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110111 : RayRectangle := box_0011011.half false true

private theorem check_00110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_omitted (r:=box_00110111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (6666666666663,6666666666715),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 false check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw126 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw127 := cornerPower qLo qHi (5269403/8388608:ℚ) (4785760071796,4785760071823) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (6317979/8388608:ℚ) (6380761867224,6380761867246) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (7313509/8388608:ℚ) (8046242826544,8046242826559) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2123675/8388608:ℚ) (1133465867708,1133465867727) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw126,pw3,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (14189797/16777216:ℚ) (7668385582300,7668385582317) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (12092645/16777216:ℚ) (5951419498440,5951419498464) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (15170331/16777216:ℚ) (8525066383987,8525066384000) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (7898341/16777216:ℚ) (3029881223150,3029881223177) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw126,pw35,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw135.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw137 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0011100 : Fin 3 → ℚ := ![(1187019/8388608:ℚ), (255623/1048576:ℚ), (-1702729/2097152:ℚ)]

private def mixed_0011100 : ℚ := (-14889/131072:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt21 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw136,pw47,pw137] (by decide +kernel) (gx:=gap15Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw138 := cornerPower qLo qHi (16983823/16777216:ℚ) (10195885787855,10195885787860) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (12789519/16777216:ℚ) (6504101498707,6504101498729) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (16570609/16777216:ℚ) (9805520261325,9805520261329) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw138,pw139,pw140,pw139]⟩

private def pw141 := cornerPower qLo qHi (17890779/16777216:ℚ) (11072234654329,11072234654340) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (11599323/16777216:ℚ) (5571225194428,5571225194453) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (15663653/16777216:ℚ) (8968618966255,8968618966265) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw126,pw0,![pw141,pw142,pw143,pw142]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011101 : Fin 3 → ℚ := ![(1260357/8388608:ℚ), (30037/131072:ℚ), (-1727175/2097152:ℚ)]

private def mixed_0011101 : ℚ := (-24669/262144:ℚ)

private def form_0011101 : CornerBilinear := cornerBilinearOf 0 shift_0011101 mixed_0011101

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011101) (cross:=mixed_0011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011101) (ps:=profiles) box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw113,pw18,pw17] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def pw144 := cornerPower qLo qHi (2351473/2097152:ℚ) (11989156371793,11989156371810) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1302897/2097152:ℚ) (4702803464404,4702803464431) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1842831/2097152:ℚ) (8147291065953,8147291065967) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw144,pw145,pw146,pw145]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_001111 : Fin 3 → ℚ := ![(2051455/8388608:ℚ), (26157/65536:ℚ), (-7770043/8388608:ℚ)]

private def mixed_001111 : ℚ := (-290941/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt29 pt18 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw17,pw29,pw148] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw149 := cornerPower qLo qHi (2711443/8388608:ℚ) (1669523976564,1669523976587) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (5677165/8388608:ℚ) (5385875627200,5385875627226) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (11100051/8388608:ℚ) (15587879178828,15587879178878) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw149,pw150,pw149,pw151]⟩

private def pw152 := cornerPower qLo qHi (15509679/33554432:ℚ) (2943096095302,2943096095329) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (18044753/33554432:ℚ) (3741215859641,3741215859669) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw152,pw152,pw153,pw153]⟩

private def gap19Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(1267537/16777216:ℚ), (1649895/8388608:ℚ), (-9578235/16777216:ℚ)]

private def mixed_010 : ℚ := (-269087/2097152:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw154,pw44,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw155 := cornerPower qLo qHi (12064387/33554432:ℚ) (1976464042787,1976464042812) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (20452995/33554432:ℚ) (4562934028248,4562934028275) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (21490045/33554432:ℚ) (4935030469079,4935030469106) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (13101437/33554432:ℚ) (2252434891611,2252434891637) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (13156781/16777216:ℚ) (6802602780422,6802602780443) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (8962477/16777216:ℚ) (3701925219297,3701925219325) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (12009043/16777216:ℚ) (5886338378531,5886338378555) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (573869/16777216:ℚ) (47488906349,47488906354) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw159,pw160,pw161,pw162]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw65.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(88713/1048576:ℚ), (900883/4194304:ℚ), (-6252027/8388608:ℚ)]

private def mixed_01100 : ℚ := (-97865/524288:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt18 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw17,pw136,pw97] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw163 := cornerPower qLo qHi (41402029/33554432:ℚ) (13952829110450,13952829110484) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (16236205/33554432:ℚ) (3164581012236,3164581012264) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (25706835/33554432:ℚ) (6555680921792,6555680921814) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw163,pw164,pw165,pw164]⟩

private def shift_01101 : Fin 3 → ℚ := ![(490205/4194304:ℚ), (603003/4194304:ℚ), (-6793439/8388608:ℚ)]

private def mixed_01101 : ℚ := (-23395/524288:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt30 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw15,pw64,pw135] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw166 := cornerPower qLo qHi (45332013/33554432:ℚ) (16109551690562,16109551690617) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (11777581/33554432:ℚ) (1902511938213,1902511938237) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (21776851/33554432:ℚ) (5039827404379,5039827404406) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw166,pw167,pw168,pw167]⟩

private def gap22Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(1267537/16777216:ℚ), (187253/1048576:ℚ), (-6522559/8388608:ℚ)]

private def mixed_0111 : ℚ := (-121173/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw135,pw17,pw137] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw170 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw171 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw170,pw170,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw172,pw173,pw173,pw173]⟩

private def gap24Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw175 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw176 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-931809/33554432:ℚ), (3223701/33554432:ℚ), (-22623353/33554432:ℚ)]

private def mixed_1 : ℚ := (-8587177/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw15,pw175,pw176] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)], ![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox100100Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (17/40:ℚ), (191/396:ℚ), (0:ℚ)], ![(367/4000:ℚ), (1683/4000:ℚ), (191/400:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)], ![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)], ![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)], ![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (377/880:ℚ), (49/99:ℚ), (0:ℚ)], ![(607/8000:ℚ), (3393/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)], ![(1960565197/4194304000:ℚ), (3616728207/8388608000:ℚ), (850749399/8388608000:ℚ)], ![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)], ![(1960565197/4194304000:ℚ), (732625539/1677721600:ℚ), (804349911/8388608000:ℚ)], ![(191/396:ℚ), (17/40:ℚ), (367/3960:ℚ)], ![(396150057/838860800:ℚ), (3576358031/8388608000:ℚ), (850749399/8388608000:ℚ)], ![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)], ![(4007279843/8388608000:ℚ), (366366533/838860800:ℚ), (717662827/8388608000:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)], ![(50824691/104857600:ℚ), (3576740271/8388608000:ℚ), (745892449/8388608000:ℚ)], ![(49/99:ℚ), (377/880:ℚ), (607/7920:ℚ)], ![(813135299/1677721600:ℚ), (3605260493/8388608000:ℚ), (179417753/2097152000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (1181/2640:ℚ), (3643/7920:ℚ), (0:ℚ)], ![(367/4000:ℚ), (3543/8000:ℚ), (3643/8000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3643/7920:ℚ), (1181/2640:ℚ), (367/3960:ℚ)], ![(1905764399/4194304000:ℚ), (3727673593/8388608000:ℚ), (849405609/8388608000:ℚ)], ![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3878520561/8388608000:ℚ), (732122677/1677721600:ℚ), (424737027/4194304000:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)], ![(1939542223/4194304000:ℚ), (933166517/2097152000:ℚ), (388428743/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(2759/31680:ℚ), (2759/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2759/32000:ℚ), (2759/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (2759/6336:ℚ), (15457/31680:ℚ), (0:ℚ)], ![(607/8000:ℚ), (2759/6400:ℚ), (15457/32000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (2759/6336:ℚ), (2759/31680:ℚ)], ![(30668663/65536000:ℚ), (182905261/419430400:ℚ), (201228479/2097152000:ℚ)], ![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(1962794947/4194304000:ℚ), (3744876269/8388608000:ℚ), (718141837/8388608000:ℚ)], ![(15457/31680:ℚ), (2759/6336:ℚ), (607/7920:ℚ)], ![(4016372323/8388608000:ℚ), (45676109/104857600:ℚ), (718146957/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (689/1760:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (6201/16000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(3889314563/8388608000:ℚ), (423253603/1048576000:ℚ), (1113264613/8388608000:ℚ)], ![(7663/15840:ℚ), (689/1760:ℚ), (247/1980:ℚ)], ![(3963626419/8388608000:ℚ), (3311335473/8388608000:ℚ), (278411527/2097152000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(497218793/1048576000:ℚ), (211823579/524288000:ℚ), (127710049/1048576000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100110Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1010000Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100111Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox100100Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

