-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:54:59.848767+00:00
-- url     : https://prove2.me/submissions/2db175e2-696c-485e-ad68-29406bbcd103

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

namespace HlawkaExplicitHighZeroBox10101011Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)]⟩,
  ⟨![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(959314121/2097152000:ℚ), (1863544699/4194304000:ℚ), (412131059/4194304000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(959179381/2097152000:ℚ), (3833441279/8388608000:ℚ), (718449197/8388608000:ℚ)]⟩,
  ⟨![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)]⟩,
  ⟨![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(195780809/419430400:ℚ), (3728410983/8388608000:ℚ), (744580837/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(78339883/167772160:ℚ), (3753153393/8388608000:ℚ), (718460457/8388608000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (1812231/2097152:ℚ) (7933913428621,7933913428636) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2382073/2097152:ℚ) (12237375886890,12237375886910) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (13757465/33554432:ℚ) (2433796892681,2433796892708) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (36574183/33554432:ℚ) (11463488842629,11463488842643) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (30534681/33554432:ℚ) (8611632267978,8611632267990) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (10600075/16777216:ℚ) (4829933036147,4829933036174) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (14565749/16777216:ℚ) (7992889141701,7992889141716) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (18988683/16777216:ℚ) (12168338340196,12168338340215) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (6220255/33554432:ℚ) (691671448276,691671448291) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (27334177/33554432:ℚ) (7225514461423,7225514461442) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (22997471/33554432:ℚ) (5494845691883,5494845691909) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(369351/8388608:ℚ), (554867/4194304:ℚ), (-6332951/8388608:ℚ)]

private def mixed_0000 : ℚ := (8073/131072:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw18 := cornerPower qLo qHi (798603/4194304:ℚ) (721615077224,721615077239) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (4444277/4194304:ℚ) (10960942080863,10960942080872) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (3944331/4194304:ℚ) (9071995293546,9071995293555) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw22 := cornerPower qLo qHi (4902785/16777216:ℚ) (1422954178004,1422954178026) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (16068735/16777216:ℚ) (9339005776036,9339005776043) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (13291393/16777216:ℚ) (6913245817146,6913245817167) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9097089/16777216:ℚ) (3790437203043,3790437203071) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1342349/16777216:ℚ) (182610953568,182610953576) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (15434867/16777216:ℚ) (8761882124246,8761882124257) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (13925261/16777216:ℚ) (7443039080067,7443039080084) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5536653/16777216:ℚ) (1725376980024,1725376980047) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw21,pw13,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw32 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(1971971/16777216:ℚ), (737947/4194304:ℚ), (-2183261/4194304:ℚ)]

private def mixed_000100 : ℚ := (247769/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw37 := cornerPower qLo qHi (2868795/33554432:ℚ) (202852425382,202852425391) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (34879941/33554432:ℚ) (10633306719746,10633306719754) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (32228923/33554432:ℚ) (9381162522160,9381162522167) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (101999/16777216:ℚ) (3072745500,3072745504) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (14782063/16777216:ℚ) (8181841825611,8181841825625) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (14578065/16777216:ℚ) (8003603521014,8003603521029) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (4092305/16777216:ℚ) (1068590265557,1068590265576) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010 : Fin 3 → ℚ := ![(3180071/8388608:ℚ), (438211/1048576:ℚ), (1102455/2097152:ℚ)]

private def mixed_0001010 : ℚ := (631333/524288:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw35,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def pw49 := cornerPower qLo qHi (152131/4194304:ℚ) (52113849322,52113849327) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4304317/4194304:ℚ) (10418899841895,10418899841901) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (4084291/4194304:ℚ) (9587478823913,9587478823919) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw53 := cornerPower qLo qHi (67749/2097152:ℚ) (43376406972,43376406977) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (2029403/2097152:ℚ) (9492833891473,9492833891479) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (1902757/2097152:ℚ) (8571182729419,8571182729431) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (329893/2097152:ℚ) (533172915777,533172915790) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw52,pw30,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (9913/2097152:ℚ) (2062001083,2062001086) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (1975993/2097152:ℚ) (9099916876435,9099916876444) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (1956167/2097152:ℚ) (8955629616719,8955629616728) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (252231/2097152:ℚ) (348418854944,348418854955) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw52,pw44,![pw57,pw58,pw59,pw60]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw62 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw62.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_000101100 : Fin 3 → ℚ := ![(8610509/16777216:ℚ), (1130651/2097152:ℚ), (2670069/1048576:ℚ)]

private def mixed_000101100 : ℚ := (409155/131072:ℚ)

private def form_000101100 : CornerBilinear := cornerBilinearOf 0 shift_000101100 mixed_000101100

private theorem check_000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101100) (cross:=mixed_000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101100) (ps:=profiles) box_000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw47,pw64,pw65] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private def pw66 := cornerPower qLo qHi (231779/16777216:ℚ) (11285768165,11285768169) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (17069725/16777216:ℚ) (10277742315307,10277742315312) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (16484707/16777216:ℚ) (9725076016701,9725076016705) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw66,pw67,pw68,pw66]⟩

private def pw69 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw70 := cornerPower qLo qHi (471125/33554432:ℚ) (11579150319,11579150322) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (33083307/33554432:ℚ) (9778377116669,9778377116673) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (31928405/33554432:ℚ) (9242897359262,9242897359270) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (2568277/33554432:ℚ) (170220016045,170220016053) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw69,pw44,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (77049/33554432:ℚ) (656615433,656615436) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (32582905/33554432:ℚ) (9544995692721,9544995692727) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (32428807/33554432:ℚ) (9473545998588,9473545998595) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (2020103/33554432:ℚ) (116345396526,116345396532) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw69,pw61,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw79.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_00010110100 : Fin 3 → ℚ := ![(2780657/4194304:ℚ), (713285/1048576:ℚ), (1527927/262144:ℚ)]

private def mixed_00010110100 : ℚ := (51329/8192:ℚ)

private def form_00010110100 : CornerBilinear := cornerBilinearOf 0 shift_00010110100 mixed_00010110100

private theorem check_00010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110100) (cross:=mixed_00010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110100) (ps:=profiles) box_00010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw80,pw64,pw63] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private def box_000101101010 : RayRectangle := box_00010110101.half false false

private theorem check_000101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101010 :=
  adaptiveCornerCheck_omitted (r:=box_000101101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101011 : RayRectangle := box_00010110101.half false true

private def pw81 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (69847/16777216:ℚ) (1686096512,1686096515) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16707369/16777216:ℚ) (9934095145951,9934095145955) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16322775/16777216:ℚ) (9574098536287,9574098536293) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (594135/16777216:ℚ) (50174298870,50174298875) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw81,pw61,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw87 := cornerPower qLo qHi (375635/33554432:ℚ) (8086559255,8086559258) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (32881491/33554432:ℚ) (9684002275403,9684002275408) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (33178797/33554432:ℚ) (9823148558863,9823148558867) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (672941/33554432:ℚ) (20374812223,20374812227) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw81,pw86,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (183909/8388608:ℚ) (23464399841,23464399845) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8048229/8388608:ℚ) (9364556147240,9364556147248) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (8204699/8388608:ℚ) (9654753145381,9654753145386) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (340379/8388608:ℚ) (62253628302,62253628307) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw69,pw86,![pw91,pw92,pw93,pw94]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101101011 : Fin 3 → ℚ := ![(2620775/8388608:ℚ), (164287/524288:ℚ), (-4432039/524288:ℚ)]

private def mixed_000101101011 : ℚ := (-71629/8192:ℚ)

private def form_000101101011 : CornerBilinear := cornerBilinearOf 0 shift_000101101011 mixed_000101101011

private theorem check_000101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101101011) (cross:=mixed_000101101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101101011) (ps:=profiles) box_000101101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw64,pw64,pw62] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_split box_00010110101 false check_000101101010 check_000101101011

private theorem check_0001011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def pw95 := cornerPower qLo qHi (406855/8388608:ℚ) (82596690973,82596690978) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (7746887/8388608:ℚ) (8814941809319,8814941809329) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (7981753/8388608:ℚ) (9242258220036,9242258220044) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (641721/8388608:ℚ) (170073707407,170073707415) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw52,pw86,![pw95,pw96,pw97,pw98]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011011 : Fin 3 → ℚ := ![(666205/4194304:ℚ), (19599/131072:ℚ), (-2044475/524288:ℚ)]

private def mixed_0001011011 : ℚ := (-262051/65536:ℚ)

private def form_0001011011 : CornerBilinear := cornerBilinearOf 0 shift_0001011011 mixed_0001011011

private theorem check_0001011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011) (cross:=mixed_0001011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011) (ps:=profiles) box_0001011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt17 pt11 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw64,pw64,pw45] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def pw99 := cornerPower qLo qHi (845963/8388608:ℚ) (263536509432,263536509441) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (7137419/8388608:ℚ) (7741354024892,7741354024909) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (7542645/8388608:ℚ) (8449446350444,8449446350456) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1251189/8388608:ℚ) (490048789311,490048789324) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw21,pw86,![pw99,pw100,pw101,pw102]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111 : Fin 3 → ℚ := ![(713693/4194304:ℚ), (21295/131072:ℚ), (-1946701/1048576:ℚ)]

private def mixed_00010111 : ℚ := (-234225/131072:ℚ)

private def form_00010111 : CornerBilinear := cornerBilinearOf 0 shift_00010111 mixed_00010111

private theorem check_00010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111) (cross:=mixed_00010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111) (ps:=profiles) box_00010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt18 pt8 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw35,pw35,pw32] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw103 := cornerPower qLo qHi (887681/4194304:ℚ) (853289822830,853289822847) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2984833/4194304:ℚ) (5832273086304,5832273086329) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3306623/4194304:ℚ) (6859818819247,6859818819267) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1209471/4194304:ℚ) (1393214887713,1393214887734) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw86,![pw103,pw104,pw105,pw106]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw109 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(35009/262144:ℚ), (119177/1048576:ℚ), (-5197657/8388608:ℚ)]

private def mixed_00011 : ℚ := (-132281/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt19 pt3 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw35,pw108,pw109] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def box_00100000000 : RayRectangle := box_0010000000.half true false

private def box_001000000000 : RayRectangle := box_00100000000.half false false

private theorem check_001000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000000 :=
  adaptiveCornerCheck_omitted (r:=box_001000000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000001 : RayRectangle := box_00100000000.half false true

private def box_0010000000010 : RayRectangle := box_001000000001.half true false

private def pw110 := cornerPower qLo qHi (735431/33554432:ℚ) (23454036878,23454036882) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32716999/33554432:ℚ) (9607331332360,9607331332366) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33343289/33554432:ℚ) (9900449131339,9900449131342) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (313145/33554432:ℚ) (6060649016,6060649019) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw81,pw78,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (279951/8388608:ℚ) (45670092002,45670092007) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (8013199/8388608:ℚ) (9300036431291,9300036431298) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (8239729/8388608:ℚ) (9720168442364,9720168442368) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (244337/8388608:ℚ) (36810527142,36810527146) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw69,pw78,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := 4*(pw118.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw118 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000000010 : Fin 3 → ℚ := ![(2620775/8388608:ℚ), (164287/524288:ℚ), (-13331/4096:ℚ)]

private def mixed_0010000000010 : ℚ := (-6093/2048:ℚ)

private def form_0010000000010 : CornerBilinear := cornerBilinearOf 0 shift_0010000000010 mixed_0010000000010

private theorem check_0010000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000010) (cross:=mixed_0010000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000010) (ps:=profiles) box_0010000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw64,pw64,pw62] (by decide +kernel) (gx:=gap8Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0010000000011 : RayRectangle := box_001000000001.half true true

private theorem check_0010000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000011 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(26083779124,26083779128),
    (1669361864012,1669361864069),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000001 :=
  adaptiveCornerCheck_split box_001000000001 true check_0010000000010 check_0010000000011

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_split box_00100000000 false check_001000000000 check_001000000001

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private def box_001000000010 : RayRectangle := box_00100000001.half false false

private theorem check_001000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000010 :=
  adaptiveCornerCheck_omitted (r:=box_001000000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000011 : RayRectangle := box_00100000001.half false true

private theorem check_001000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000011 :=
  adaptiveCornerCheck_omitted (r:=box_001000000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_split box_00100000001 false check_001000000010 check_001000000011

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def box_00100000010 : RayRectangle := box_0010000001.half true false

private def pw119 := cornerPower qLo qHi (1518651/33554432:ℚ) (74019769917,74019769923) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (31927355/33554432:ℚ) (9242415594512,9242415594520) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (33084357/33554432:ℚ) (9778869009156,9778869009160) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (578501/33554432:ℚ) (16032622630,16032622634) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw69,pw61,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (38099/524288:ℚ) (156773407699,156773407706) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (480467/524288:ℚ) (8708028694765,8708028694777) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (502573/524288:ℚ) (9351537657469,9351537657477) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (27437/524288:ℚ) (93173685361,93173685367) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw52,pw61,![pw123,pw124,pw125,pw126]⟩

private def gap17Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000010 : Fin 3 → ℚ := ![(666205/4194304:ℚ), (19599/131072:ℚ), (-338621/262144:ℚ)]

private def mixed_00100000010 : ℚ := (-27901/32768:ℚ)

private def form_00100000010 : CornerBilinear := cornerBilinearOf 0 shift_00100000010 mixed_00100000010

private theorem check_00100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000010) (cross:=mixed_00100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000010) (ps:=profiles) box_00100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt23 pt18 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw35,pw64,pw63] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00100000011 : RayRectangle := box_0010000001.half true true

private def pw127 := cornerPower qLo qHi (2344907/33554432:ℚ) (147359747769,147359747776) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (31705035/33554432:ℚ) (9140618866459,9140618866467) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (33306677/33554432:ℚ) (9883224521776,9883224521780) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (247755/33554432:ℚ) (4181113028,4181113032) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw69,pw44,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (3204805/33554432:ℚ) (241779914809,241779914818) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (30467781/33554432:ℚ) (8581746892023,8581746892035) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (32446779/33554432:ℚ) (9481868758803,9481868758810) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (989499/33554432:ℚ) (37538520623,37538520628) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw52,pw44,![pw131,pw132,pw133,pw134]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw79.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000011 : Fin 3 → ℚ := ![(1392741/16777216:ℚ), (4319/65536:ℚ), (594837/524288:ℚ)]

private def mixed_00100000011 : ℚ := (59787/32768:ℚ)

private def form_00100000011 : CornerBilinear := cornerBilinearOf 0 shift_00100000011 mixed_00100000011

private theorem check_00100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000011) (cross:=mixed_00100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000011) (ps:=profiles) box_00100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw35,pw64,pw62] (by decide +kernel) (gx:=gap10Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 true check_00100000010 check_00100000011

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

private def box_001000001100 : RayRectangle := box_00100000110.half true false

private theorem check_001000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001100 :=
  adaptiveCornerCheck_omitted (r:=box_001000001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(0,0),
    (1316872427980,1316872428031),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001101 : RayRectangle := box_00100000110.half true true

private theorem check_001000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001101 :=
  adaptiveCornerCheck_omitted (r:=box_001000001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000110 :=
  adaptiveCornerCheck_split box_00100000110 true check_001000001100 check_001000001101

private def box_00100000111 : RayRectangle := box_0010000011.half false true

private def pw135 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1385843/16777216:ℚ) (192077422126,192077422134) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (15541619/16777216:ℚ) (8858124498856,8858124498866) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16439949/16777216:ℚ) (9683258688051,9683258688056) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (187021/16777216:ℚ) (8032272591,8032272594) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw135,pw44,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (281947/2097152:ℚ) (415685356809,415685356821) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1920347/2097152:ℚ) (8697108158874,8697108158885) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (2077349/2097152:ℚ) (9850748954997,9850748955001) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (85339/2097152:ℚ) (62537080459,62537080464) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw135,pw30,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (4960433/33554432:ℚ) (483187957587,483187957600) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (30126257/33554432:ℚ) (8429780802667,8429780802680) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32788303/33554432:ℚ) (9640539036996,9640539037001) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (766129/33554432:ℚ) (25024562258,25024562262) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw52,pw30,![pw144,pw145,pw146,pw147]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw62.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00100000111 : Fin 3 → ℚ := ![(3653243/16777216:ℚ), (107331/524288:ℚ), (-289897/262144:ℚ)]

private def mixed_00100000111 : ℚ := (-8081/16384:ℚ)

private def form_00100000111 : CornerBilinear := cornerBilinearOf 0 shift_00100000111 mixed_00100000111

private theorem check_00100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000111) (cross:=mixed_00100000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000111) (ps:=profiles) box_00100000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt26 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw17,pw64,pw62] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_split box_0010000011 false check_00100000110 check_00100000111

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def pw149 := cornerPower qLo qHi (2558085/16777216:ℚ) (507451830847,507451830860) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (14092421/16777216:ℚ) (7585146881611,7585146881628) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (15267707/16777216:ℚ) (8611959923963,8611959923974) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1636219/16777216:ℚ) (249916851546,249916851556) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw21,pw44,![pw149,pw150,pw151,pw152]⟩

private def gap21Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010 : Fin 3 → ℚ := ![(713693/4194304:ℚ), (21295/131072:ℚ), (-403335/262144:ℚ)]

private def mixed_001000010 : ℚ := (-154933/131072:ℚ)

private def form_001000010 : CornerBilinear := cornerBilinearOf 0 shift_001000010 mixed_001000010

private theorem check_001000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010) (cross:=mixed_001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010) (ps:=profiles) box_001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt26 pt19 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw17,pw35,pw148] (by decide +kernel) (gx:=gap12Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_001000011 : RayRectangle := box_00100001.half true true

private def pw153 := cornerPower qLo qHi (6875347/33554432:ℚ) (810632878289,810632878306) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (27846867/33554432:ℚ) (7441490952792,7441490952810) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (30873389/33554432:ℚ) (8763526442700,8763526442711) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1513261/33554432:ℚ) (73603815040,73603815046) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw21,pw30,![pw153,pw154,pw155,pw156]⟩

private def shift_001000011 : Fin 3 → ℚ := ![(1973327/16777216:ℚ), (23667/262144:ℚ), (-731895/1048576:ℚ)]

private def mixed_001000011 : ℚ := (-3549/131072:ℚ)

private def form_001000011 : CornerBilinear := cornerBilinearOf 0 shift_001000011 mixed_001000011

private theorem check_001000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000011) (cross:=mixed_001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000011) (ps:=profiles) box_001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw17,pw64,pw45] (by decide +kernel) (gx:=gap12Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half true false

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_omitted (r:=box_0010001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_0010001010 : RayRectangle := box_001000101.half true false

private theorem check_0010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001010 :=
  adaptiveCornerCheck_omitted (r:=box_0010001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010001011 : RayRectangle := box_001000101.half true true

private theorem check_0010001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001011 :=
  adaptiveCornerCheck_omitted (r:=box_0010001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_split box_001000101 true check_0010001010 check_0010001011

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def box_001000110 : RayRectangle := box_00100011.half false false

private def box_0010001100 : RayRectangle := box_001000110.half true false

private def pw157 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw158 := cornerPower qLo qHi (6757439/33554432:ℚ) (788709737033,788709737049) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (29826111/33554432:ℚ) (8297055558900,8297055558914) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33088449/33554432:ℚ) (9780786071589,9780786071594) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2563135/33554432:ℚ) (169680175663,169680175671) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw52,pw157,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw163 := cornerPower qLo qHi (5869595/33554432:ℚ) (630897359603,630897359617) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (28938267/33554432:ℚ) (7909021849971,7909021849987) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31879141/33554432:ℚ) (9220303860317,9220303860325) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (421861/33554432:ℚ) (9719661850,9719661853) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw162,pw30,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (1921359/8388608:ℚ) (967152621487,967152621505) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (7164239/8388608:ℚ) (7787510251939,7787510251955) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (8040113/8388608:ℚ) (9349593109431,9349593109438) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (348495/8388608:ℚ) (64622662480,64622662485) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw162,pw157,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw171.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001100 : Fin 3 → ℚ := ![(3209907/16777216:ℚ), (44271/262144:ℚ), (-126515/131072:ℚ)]

private def mixed_0010001100 : ℚ := (-18835/65536:ℚ)

private def form_0010001100 : CornerBilinear := cornerBilinearOf 0 shift_0010001100 mixed_0010001100

private theorem check_0010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001100) (cross:=mixed_0010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001100) (ps:=profiles) box_0010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw108,pw64,pw63] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0010001101 : RayRectangle := box_001000110.half true true

private theorem check_0010001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001101 :=
  adaptiveCornerCheck_omitted (r:=box_0010001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110 :=
  adaptiveCornerCheck_split box_001000110 true check_0010001100 check_0010001101

private def box_001000111 : RayRectangle := box_00100011.half false true

private def pw172 := cornerPower qLo qHi (9524761/33554432:ℚ) (1358909885093,1358909885114) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (28399129/33554432:ℚ) (7676753503652,7676753503668) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (32418279/33554432:ℚ) (9468671777524,9468671777531) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (3233305/33554432:ℚ) (245196633444,245196633453) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw162,pw13,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (10475603/33554432:ℚ) (1580116634381,1580116634404) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (27252819/33554432:ℚ) (7191457677555,7191457677574) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (31467437/33554432:ℚ) (9032287259044,9032287259053) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (2086995/33554432:ℚ) (122510436466,122510436472) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw21,pw13,![pw176,pw177,pw178,pw179]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw31.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(774181/16777216:ℚ), (-6043/524288:ℚ), (-105523/262144:ℚ)]

private def mixed_001000111 : ℚ := (27455/65536:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 0 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt31 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw15,pw35,pw45] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw180 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw181 := cornerPower qLo qHi (11512211/33554432:ℚ) (1835018504126,1835018504149) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (32483731/33554432:ℚ) (9498989552853,9498989552859) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (34625133/33554432:ℚ) (10510451171085,10510451171092) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw180,![pw181,pw182,pw183,pw181]⟩

private def pw184 := cornerPower qLo qHi (7616471/16777216:ℚ) (2860300009587,2860300009614) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (16005079/16777216:ℚ) (9280436005237,9280436005244) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (17549353/16777216:ℚ) (10739203972795,10739203972803) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw184,pw185,pw186,pw184]⟩

private def pw187 := cornerPower qLo qHi (12425953/33554432:ℚ) (2071167318937,2071167318962) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (31300321/33554432:ℚ) (8956377470257,8956377470266) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (33711391/33554432:ℚ) (10074241837882,10074241837886) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (10328801/33554432:ℚ) (1545164486085,1545164486107) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw69,pw180,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (16163697/33554432:ℚ) (3142210876202,3142210876230) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (30843761/33554432:ℚ) (8750200621200,8750200621211) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (34167951/33554432:ℚ) (10291345052674,10291345052679) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (14066545/33554432:ℚ) (2521028018143,2521028018169) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw69,pw3,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw195.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw195 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw196 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001001001 : Fin 3 → ℚ := ![(1311975/8388608:ℚ), (185873/1048576:ℚ), (-1895787/2097152:ℚ)]

private def mixed_001001001 : ℚ := (-17013/131072:ℚ)

private def form_001001001 : CornerBilinear := cornerBilinearOf 0 shift_001001001 mixed_001001001

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001001) (cross:=mixed_001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001001) (ps:=profiles) box_001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw35,pw47,pw196] (by decide +kernel) (gx:=gap6Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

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

private def box_001001100 : RayRectangle := box_00100110.half true false

private theorem check_001001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001100 :=
  adaptiveCornerCheck_omitted (r:=box_001001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001101 : RayRectangle := box_00100110.half true true

private theorem check_001001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001101 :=
  adaptiveCornerCheck_omitted (r:=box_001001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_split box_00100110 true check_001001100 check_001001101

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

private def pw197 := cornerPower qLo qHi (14354997/33554432:ℚ) (2603455583034,2603455583061) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (22743605/33554432:ℚ) (5399017710972,5399017710997) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (27588043/33554432:ℚ) (7332164968099,7332164968117) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (2422219/33554432:ℚ) (155134174049,155134174057) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw197,pw198,pw199,pw200]⟩

private def gap27Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001010 : Fin 3 → ℚ := ![(35009/262144:ℚ), (119177/1048576:ℚ), (-3382841/4194304:ℚ)]

private def mixed_001010 : ℚ := (-80899/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt36 pt20 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw15,pw35,pw107] (by decide +kernel) (gx:=gap14Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw201 := cornerPower qLo qHi (18015143/33554432:ℚ) (3731490387550,3731490387578) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (26403751/33554432:ℚ) (6839594368613,6839594368633) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (32316505/33554432:ℚ) (9421600519084,9421600519091) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (9626535/33554432:ℚ) (1381995718829,1381995718850) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (22015319/33554432:ℚ) (5127579265971,5127579265997) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (28316329/33554432:ℚ) (7641308808126,7641308808143) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (5238103/33554432:ℚ) (526753599117,526753599130) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw205,pw205,pw206,pw207]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_001011 : Fin 3 → ℚ := ![(2565317/16777216:ℚ), (108923/1048576:ℚ), (-1853791/2097152:ℚ)]

private def mixed_001011 : ℚ := (-60391/524288:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw171,pw35,pw107] (by decide +kernel) (gx:=gap14Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def pw209 := cornerPower qLo qHi (11394539/16777216:ℚ) (5416136848020,5416136848045) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (15588843/16777216:ℚ) (8900823028106,8900823028116) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (17965589/16777216:ℚ) (11145705525604,11145705525615) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw21,![pw209,pw210,pw211,pw209]⟩

private def pw212 := cornerPower qLo qHi (23744795/33554432:ℚ) (5780534616547,5780534616571) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (30036251/33554432:ℚ) (8389898361065,8389898361078) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (34975461/33554432:ℚ) (10679497307807,10679497307815) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (21647643/33554432:ℚ) (4992515106456,4992515106483) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw69,pw21,![pw212,pw213,pw214,pw215]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw216 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00110000 : Fin 3 → ℚ := ![(1281625/8388608:ℚ), (167745/1048576:ℚ), (-470153/524288:ℚ)]

private def mixed_00110000 : ℚ := (-12481/131072:ℚ)

private def form_00110000 : CornerBilinear := cornerBilinearOf 0 shift_00110000 mixed_00110000

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110000) (cross:=mixed_00110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110000) (ps:=profiles) box_00110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt44 pt40 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw35,pw34,pw109] (by decide +kernel) (gx:=gap6Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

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

private def pw217 := cornerPower qLo qHi (30445971/33554432:ℚ) (8572012281354,8572012281365) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (36662893/33554432:ℚ) (11507589151304,11507589151318) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw217,pw217,pw218,pw217]⟩

private def pw219 := cornerPower qLo qHi (24705209/33554432:ℚ) (6155470175559,6155470175583) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (28899513/33554432:ℚ) (7892240936078,7892240936093) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (34015047/33554432:ℚ) (10218446000751,10218446000755) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (20510905/33554432:ℚ) (4583427672528,4583427672555) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw52,pw21,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (8103115/8388608:ℚ) (9465978112086,9465978112092) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (7054539/8388608:ℚ) (7599361796114,7599361796131) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (8674101/8388608:ℚ) (10544761355997,10544761356004) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw52,pw0,![pw223,pw224,pw225,pw224]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw31.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011001 : Fin 3 → ℚ := ![(2838361/16777216:ℚ), (332095/2097152:ℚ), (-3865453/4194304:ℚ)]

private def mixed_0011001 : ℚ := (-25179/262144:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw17,pw34,pw17] (by decide +kernel) (gx:=gap4Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def pw226 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw227 := cornerPower qLo qHi (10001961/16777216:ℚ) (4405166847168,4405166847195) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (12099113/16777216:ℚ) (5956465602395,5956465602418) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (15163863/16777216:ℚ) (8519306184136,8519306184148) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3710505/16777216:ℚ) (914944764250,914944764268) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw226,pw3,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (8835983/8388608:ℚ) (10858369931211,10858369931220) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (5690255/8388608:ℚ) (5405571540789,5405571540814) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (7941233/8388608:ℚ) (9168003773335,9168003773343) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw226,pw0,![pw231,pw232,pw233,pw232]⟩

private def pw234 := cornerPower qLo qHi (37383029/33554432:ℚ) (11867895814528,11867895814544) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (20605813/33554432:ℚ) (4617087691808,4617087691835) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (29725835/33554432:ℚ) (8252886728567,8252886728580) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw234,pw235,pw236,pw235]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_001111 : Fin 3 → ℚ := ![(2194819/16777216:ℚ), (113455/2097152:ℚ), (-3544951/4194304:ℚ)]

private def mixed_001111 : ℚ := (-6925/262144:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt43 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw31,pw35,pw109] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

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

private def pw238 := cornerPower qLo qHi (13971447/33554432:ℚ) (2494067998675,2494067998701) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (19582985/33554432:ℚ) (4259152932289,4259152932317) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (47525879/33554432:ℚ) (17362611712567,17362611712634) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw86,pw0,![pw238,pw239,pw238,pw240]⟩

private def pw241 := cornerPower qLo qHi (1872753/4194304:ℚ) (2785985023446,2785985023472) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (2321551/4194304:ℚ) (3916085602768,3916085602796) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw241,pw241,pw242,pw242]⟩

private def gap33Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw243 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(224399/2097152:ℚ), (3969/65536:ℚ), (-12176255/16777216:ℚ)]

private def mixed_010 : ℚ := (-651873/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt20 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw15,pw171,pw243] (by decide +kernel) (gx:=gap15Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw244 := cornerPower qLo qHi (171567/524288:ℚ) (1702461808703,1702461808727) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (302639/524288:ℚ) (4185589042987,4185589043015) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (352721/524288:ℚ) (5335397405220,5335397405245) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (221649/524288:ℚ) (2554912064487,2554912064514) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw86,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (26001865/33554432:ℚ) (6675329470716,6675329470738) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (17613257/33554432:ℚ) (3600416957093,3600416957121) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (24329783/33554432:ℚ) (6007873231457,6007873231480) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (836041/33554432:ℚ) (28739371131,28739371135) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw248,pw249,pw250,pw251]⟩

private def gap34Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw252 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(239761/2097152:ℚ), (39433/524288:ℚ), (-6740675/8388608:ℚ)]

private def mixed_01100 : ℚ := (-53853/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt43 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw252,pw216,pw15,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw253 := cornerPower qLo qHi (41533153/33554432:ℚ) (14022933265929,14022933265963) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (16367329/33554432:ℚ) (3205183847727,3205183847754) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (25575711/33554432:ℚ) (6502760716083,6502760716105) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw253,pw254,pw255,pw254]⟩

private def pw256 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw257 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(2483671/16777216:ℚ), (46417/524288:ℚ), (-3653129/4194304:ℚ)]

private def mixed_01101 : ℚ := (-81789/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt51 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw208,pw108,pw257] (by decide +kernel) (gx:=gap2Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw258 := cornerPower qLo qHi (45795565/33554432:ℚ) (16371424879608,16371424879665) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (12241133/33554432:ℚ) (2022553908941,2022553908965) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (21313299/33554432:ℚ) (4870854277952,4870854277979) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw86,pw0,![pw258,pw259,pw260,pw259]⟩

private def gap35Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw261 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw262 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(224399/2097152:ℚ), (24071/524288:ℚ), (-14036325/16777216:ℚ)]

private def mixed_0111 : ℚ := (-65169/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt53 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw262,pw252,pw36] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw263 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw264 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw263,pw263,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (65863155/33554432:ℚ) (29122177833904,29122177834116) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (1245709/33554432:ℚ) (54072365953,54072365958) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw265,pw266,pw266,pw266]⟩

private def gap37Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw267 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw268 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(865157/16777216:ℚ), (-255305/16777216:ℚ), (-6553145/8388608:ℚ)]

private def mixed_1 : ℚ := (-3035069/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw267,pw262,pw208,pw268] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)], ![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)], ![(959314121/2097152000:ℚ), (1863544699/4194304000:ℚ), (412131059/4194304000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(959179381/2097152000:ℚ), (3833441279/8388608000:ℚ), (718449197/8388608000:ℚ)], ![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)], ![(195780809/419430400:ℚ), (3728410983/8388608000:ℚ), (744580837/8388608000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(78339883/167772160:ℚ), (3753153393/8388608000:ℚ), (718460457/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10101011Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10101101Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)]⟩,
  ⟨![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(783564807/1677721600:ℚ), (3805216919/8388608000:ℚ), (332783523/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(783090579/1677721600:ℚ), (48590197/104857600:ℚ), (117187869/1677721600:ℚ)]⟩,
  ⟨![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(997841699/2097152000:ℚ), (476412733/1048576000:ℚ), (29296967/419430400:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (14863411/16777216:ℚ) (8253321050922,8253321050935) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (18691021/16777216:ℚ) (11867399185583,11867399185599) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (3539867/8388608:ℚ) (2547474626371,2547474626398) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (9043045/8388608:ℚ) (11264426132893,11264426132905) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (7734171/8388608:ℚ) (8792019775865,8792019775875) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (2717775/4194304:ℚ) (5027123034208,5027123034235) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3573681/4194304:ℚ) (7758453746912,7758453746928) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4814927/4194304:ℚ) (12444758969944,12444758969966) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1603125/8388608:ℚ) (725858167082,725858167098) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (6785483/8388608:ℚ) (7145135636349,7145135636369) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (5797429/8388608:ℚ) (5567826519522,5567826519547) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(175351/8388608:ℚ), (439647/4194304:ℚ), (-3351719/4194304:ℚ)]

private def mixed_0000 : ℚ := (118827/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (1644289/8388608:ℚ) (755619951881,755619951897) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (8841471/8388608:ℚ) (10869061015059,10869061015068) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7935745/8388608:ℚ) (9157963809717,9157963809725) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (10101117/33554432:ℚ) (1491528219655,1491528219677) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (31841923/33554432:ℚ) (9203248444932,9203248444940) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (26878333/33554432:ℚ) (7035463724425,7035463724444) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (18489725/33554432:ℚ) (3888489168956,3888489168984) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (2742333/33554432:ℚ) (188863358336,188863358344) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (30812099/33554432:ℚ) (8735968239374,8735968239385) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (27908157/33554432:ℚ) (7467466914098,7467466914115) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (11130941/33554432:ℚ) (1739632141680,1739632141703) (by decide +kernel)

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

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(41465/524288:ℚ), (583009/4194304:ℚ), (-311737/524288:ℚ)]

private def mixed_000100 : ℚ := (27941/131072:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half false false

private def box_00010100 : RayRectangle := box_0001010.half true false

private def pw38 := cornerPower qLo qHi (1460793/16777216:ℚ) (208800615940,208800615948) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (17413575/16777216:ℚ) (10607810303124,10607810303131) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (16140857/16777216:ℚ) (9405529278142,9405529278149) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw42 := cornerPower qLo qHi (4539397/33554432:ℚ) (419818036373,419818036385) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (33209339/33554432:ℚ) (9837484408549,9837484408553) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (29705221/33554432:ℚ) (8243817612068,8243817612082) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (8733701/33554432:ℚ) (1184425308665,1184425308685) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (132057/4194304:ℚ) (41643500925,41643500930) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (4062247/4194304:ℚ) (9505592664581,9505592664587) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (3802073/4194304:ℚ) (8558902224921,8558902224933) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (656345/4194304:ℚ) (528772383648,528772383661) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw41,pw31,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw51.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw52.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00010100 : Fin 3 → ℚ := ![(312903/2097152:ℚ), (404651/2097152:ℚ), (-88693/1048576:ℚ)]

private def mixed_00010100 : ℚ := (172629/262144:ℚ)

private def form_00010100 : CornerBilinear := cornerBilinearOf 0 shift_00010100 mixed_00010100

private theorem check_00010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100) (cross:=mixed_00010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100) (ps:=profiles) box_00010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw36,pw55] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00010101 : RayRectangle := box_0001010.half true true

private def box_000101010 : RayRectangle := box_00010101.half true false

private def pw56 := cornerPower qLo qHi (593799/16777216:ℚ) (50129333042,50129333047) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (17231993/16777216:ℚ) (10433026535569,10433026535575) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16322439/16777216:ℚ) (9573786173310,9573786173316) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw50,![pw56,pw57,pw58,pw56]⟩

private def pw59 := cornerPower qLo qHi (9451/1048576:ℚ) (5735325657,5735325660) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (992491/1048576:ℚ) (9165615986942,9165615986950) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (973589/1048576:ℚ) (8890491363904,8890491363914) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (121621/1048576:ℚ) (328944632954,328944632964) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw41,pw50,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw66 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_000101010 : Fin 3 → ℚ := ![(3655693/8388608:ℚ), (491111/1048576:ℚ), (578847/262144:ℚ)]

private def mixed_000101010 : ℚ := (93775/32768:ℚ)

private def form_000101010 : CornerBilinear := cornerBilinearOf 0 shift_000101010 mixed_000101010

private theorem check_000101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101010) (cross:=mixed_000101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101010) (ps:=profiles) box_000101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw54,pw66,pw67] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_000101011 : RayRectangle := box_00010101.half true true

private def box_0001010110 : RayRectangle := box_000101011.half false false

private def box_00010101100 : RayRectangle := box_0001010110.half true false

private def pw68 := cornerPower qLo qHi (389905/33554432:ℚ) (8578842212,8578842216) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (34213103/33554432:ℚ) (10312908439904,10312908439909) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (32895761/33554432:ℚ) (9690664226865,9690664226870) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw63,![pw68,pw69,pw70,pw68]⟩

private def pw71 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw72 := cornerPower qLo qHi (309363/33554432:ℚ) (5945044513,5945044516) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (33245069/33554432:ℚ) (9854265200607,9854265200611) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (31766643/33554432:ℚ) (9168786486604,9168786486613) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (2406515/33554432:ℚ) (153543071043,153543071050) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw71,pw50,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (133967/16777216:ℚ) (4733574227,4733574231) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (16386895/16777216:ℚ) (9633776613988,9633776613993) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (16118961/16777216:ℚ) (9385314543481,9385314543488) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (914609/16777216:ℚ) (99408739194,99408739200) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw71,pw63,![pw76,pw77,pw78,pw79]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw81.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_00010101100 : Fin 3 → ℚ := ![(2342585/4194304:ℚ), (611133/1048576:ℚ), (3252931/524288:ℚ)]

private def mixed_00010101100 : ℚ := (55099/8192:ℚ)

private def form_00010101100 : CornerBilinear := cornerBilinearOf 0 shift_00010101100 mixed_00010101100

private theorem check_00010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101100) (cross:=mixed_00010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101100) (ps:=profiles) box_00010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw82,pw66,pw65] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00010101101 : RayRectangle := box_0001010110.half true true

private def pw83 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw84 := cornerPower qLo qHi (25049/4194304:ℚ) (2987103131,2987103134) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (4219353/4194304:ℚ) (10094821493949,10094821493953) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (4169255/4194304:ℚ) (9905509186674,9905509186677) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw83,![pw84,pw85,pw86,pw84]⟩

private def pw87 := cornerPower qLo qHi (513879/16777216:ℚ) (39864857224,39864857228) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16242519/16777216:ℚ) (9499595327641,9499595327647) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16263337/16777216:ℚ) (9518900445760,9518900445766) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (534697/16777216:ℚ) (42454708811,42454708815) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw71,pw83,![pw87,pw88,pw89,pw90]⟩

private def gap8Cap : ℚ := 4*(pw80.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00010101101 : Fin 3 → ℚ := ![(417371/2097152:ℚ), (110605/524288:ℚ), (-2778441/524288:ℚ)]

private def mixed_00010101101 : ℚ := (-169527/32768:ℚ)

private def form_00010101101 : CornerBilinear := cornerBilinearOf 0 shift_00010101101 mixed_00010101101

private theorem check_00010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101101) (cross:=mixed_00010101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101101) (ps:=profiles) box_00010101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw82,pw66,pw64] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010110 :=
  adaptiveCornerCheck_split box_0001010110 true check_00010101100 check_00010101101

private def box_0001010111 : RayRectangle := box_000101011.half false true

private def pw91 := cornerPower qLo qHi (1909539/33554432:ℚ) (106415484357,106415484363) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (31269667/33554432:ℚ) (8942479054239,8942479054249) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (31644893/33554432:ℚ) (9113152378039,9113152378047) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (2284765/33554432:ℚ) (141414524176,141414524183) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw41,pw83,![pw91,pw92,pw93,pw94]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw51.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010111 : Fin 3 → ℚ := ![(2522743/16777216:ℚ), (166795/1048576:ℚ), (-4338335/1048576:ℚ)]

private def mixed_0001010111 : ℚ := (-134993/32768:ℚ)

private def form_0001010111 : CornerBilinear := cornerBilinearOf 0 shift_0001010111 mixed_0001010111

private theorem check_0001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010111) (cross:=mixed_0001010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010111) (ps:=profiles) box_0001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt16 pt11 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw66,pw66,pw52] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_split box_000101011 false check_0001010110 check_0001010111

private theorem check_00010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 true check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 true check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half false true

private def pw95 := cornerPower qLo qHi (3744357/33554432:ℚ) (309403395193,309403395203) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (28910181/33554432:ℚ) (7896858986747,7896858986763) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (29810075/33554432:ℚ) (8289986296485,8289986296499) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4644251/33554432:ℚ) (435291298307,435291298320) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw22,pw83,![pw95,pw96,pw97,pw98]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001011 : Fin 3 → ℚ := ![(2023951/16777216:ℚ), (131167/1048576:ℚ), (-1259455/2097152:ℚ)]

private def mixed_0001011 : ℚ := (-18877/262144:ℚ)

private def form_0001011 : CornerBilinear := cornerBilinearOf 0 shift_0001011 mixed_0001011

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011) (cross:=mixed_0001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011) (ps:=profiles) box_0001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt6 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw66,pw36,pw100] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 false check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw101 := cornerPower qLo qHi (7561183/33554432:ℚ) (942487160183,942487160201) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (24338399/33554432:ℚ) (6011245733219,6011245733243) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (25993249/33554432:ℚ) (6671823964076,6671823964098) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (9216033/33554432:ℚ) (1289762483841,1289762483862) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw83,![pw101,pw102,pw103,pw104]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(1582381/16777216:ℚ), (188739/2097152:ℚ), (-5841493/8388608:ℚ)]

private def mixed_00011 : ℚ := (-128209/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt18 pt3 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw36,pw15,pw106] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half false false

private def box_00100000 : RayRectangle := box_0010000.half true false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def box_00100000000 : RayRectangle := box_0010000000.half true false

private def box_001000000000 : RayRectangle := box_00100000000.half false false

private def box_0010000000000 : RayRectangle := box_001000000000.half true false

private def box_00100000000000 : RayRectangle := box_0010000000000.half false false

private theorem check_00100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(0,0),
    (877914951986,877914952028),
    (877914951986,877914952028)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000000001 : RayRectangle := box_0010000000000.half false true

private theorem check_00100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000000 :=
  adaptiveCornerCheck_split box_0010000000000 false check_00100000000000 check_00100000000001

private def box_0010000000001 : RayRectangle := box_001000000000.half true true

private theorem check_0010000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000000 :=
  adaptiveCornerCheck_split box_001000000000 true check_0010000000000 check_0010000000001

private def box_001000000001 : RayRectangle := box_00100000000.half false true

private def pw107 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (141537/8388608:ℚ) (15493406496,15493406500) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (8268001/8388608:ℚ) (9773082589459,9773082589464) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8247071/8388608:ℚ) (9733899607475,9733899607480) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (120607/8388608:ℚ) (12022534435,12022534439) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw107,pw83,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (691525/16777216:ℚ) (63821410235,63821410241) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16420165/16777216:ℚ) (9664795731401,9664795731406) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (16609979/16777216:ℚ) (9842470578200,9842470578204) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (167237/16777216:ℚ) (6727842550,6727842553) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw107,pw63,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (1808927/33554432:ℚ) (97666659403,97666659409) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (32217631/33554432:ℚ) (9375953499835,9375953499842) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (32794081/33554432:ℚ) (9643231819580,9643231819585) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (288225/33554432:ℚ) (5314208109,5314208112) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw71,pw63,![pw116,pw117,pw118,pw119]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw17.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw80.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000001 : Fin 3 → ℚ := ![(950579/8388608:ℚ), (31339/262144:ℚ), (815109/524288:ℚ)]

private def mixed_001000000001 : ℚ := (35733/16384:ℚ)

private def form_001000000001 : CornerBilinear := cornerBilinearOf 0 shift_001000000001 mixed_001000000001

private theorem check_001000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000001) (cross:=mixed_001000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000001) (ps:=profiles) box_001000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt16 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw66,pw66,pw64] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_split box_00100000000 false check_001000000000 check_001000000001

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private def box_001000000010 : RayRectangle := box_00100000001.half false false

private theorem check_001000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000010 :=
  adaptiveCornerCheck_omitted (r:=box_001000000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000011 : RayRectangle := box_00100000001.half false true

private def pw120 := cornerPower qLo qHi (280639/4194304:ℚ) (137544336558,137544336565) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4081727/4194304:ℚ) (9577941094504,9577941094510) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4175809/4194304:ℚ) (9930200453016,9930200453019) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (149567/4194304:ℚ) (50728621287,50728621292) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw107,pw50,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (167841/2097152:ℚ) (182692678665,182692678673) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2002849/2097152:ℚ) (9296720046938,9296720046945) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (2060383/2097152:ℚ) (9723539788735,9723539788740) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (36769/2097152:ℚ) (16465356226,16465356229) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw71,pw50,![pw124,pw125,pw126,pw127]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw81.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000000011 : Fin 3 → ℚ := ![(1751259/8388608:ℚ), (56439/262144:ℚ), (-786251/524288:ℚ)]

private def mixed_001000000011 : ℚ := (-14467/16384:ℚ)

private def form_001000000011 : CornerBilinear := cornerBilinearOf 0 shift_001000000011 mixed_001000000011

private theorem check_001000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000011) (cross:=mixed_001000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000011) (ps:=profiles) box_001000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw66,pw66,pw64] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_split box_00100000001 false check_001000000010 check_001000000011

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def pw128 := cornerPower qLo qHi (3629779/33554432:ℚ) (294532166808,294532166818) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (30892755/33554432:ℚ) (8772240756188,8772240756199) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (32021805/33554432:ℚ) (9285788544263,9285788544271) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (564525/33554432:ℚ) (15423068497,15423068501) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw41,pw50,![pw128,pw129,pw130,pw131]⟩

private def gap18Cap : ℚ := 4*(pw63.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001 : Fin 3 → ℚ := ![(2522743/16777216:ℚ), (166795/1048576:ℚ), (-386813/262144:ℚ)]

private def mixed_0010000001 : ℚ := (-31271/32768:ℚ)

private def form_0010000001 : CornerBilinear := cornerBilinearOf 0 shift_0010000001 mixed_0010000001

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001) (cross:=mixed_0010000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001) (ps:=profiles) box_0010000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt24 pt17 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw36,pw66,pw65] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private def box_00100000100 : RayRectangle := box_0010000010.half false false

private theorem check_00100000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000100 :=
  adaptiveCornerCheck_omitted (r:=box_00100000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000101 : RayRectangle := box_0010000010.half false true

private def box_001000001010 : RayRectangle := box_00100000101.half true false

private theorem check_001000001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001010 :=
  adaptiveCornerCheck_omitted (r:=box_001000001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001011 : RayRectangle := box_00100000101.half true true

private theorem check_001000001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001011 :=
  adaptiveCornerCheck_omitted (r:=box_001000001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (1316872427980,1316872428031),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_split box_00100000101 true check_001000001010 check_001000001011

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def pw132 := cornerPower qLo qHi (4490159/33554432:ℚ) (412623542369,412623542381) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (31753135/33554432:ℚ) (9162607794407,9162607794416) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (33258577/33554432:ℚ) (9860612056772,9860612056776) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2393007/33554432:ℚ) (152179312264,152179312271) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw71,pw31,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (5413501/33554432:ℚ) (554982274217,554982274230) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (30579325/33554432:ℚ) (8631596831514,8631596831525) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (32335235/33554432:ℚ) (9430256786742,9430256786748) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1219197/33554432:ℚ) (52259772753,52259772758) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw41,pw31,![pw136,pw137,pw138,pw139]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw64.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000011 : Fin 3 → ℚ := ![(1416903/16777216:ℚ), (10409/131072:ℚ), (-110353/262144:ℚ)]

private def mixed_0010000011 : ℚ := (20981/65536:ℚ)

private def form_0010000011 : CornerBilinear := cornerBilinearOf 0 shift_0010000011 mixed_0010000011

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011) (cross:=mixed_0010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011) (ps:=profiles) box_0010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw36,pw66,pw65] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half true true

private def box_001000010 : RayRectangle := box_00100001.half false false

private def box_0010000100 : RayRectangle := box_001000010.half true false

private theorem check_0010000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000101 : RayRectangle := box_001000010.half true true

private theorem check_0010000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_omitted (r:=box_0010000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 true check_0010000100 check_0010000101

private def box_001000011 : RayRectangle := box_00100001.half false true

private def box_0010000110 : RayRectangle := box_001000011.half false false

private def box_00100001100 : RayRectangle := box_0010000110.half true false

private theorem check_00100001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001100 :=
  adaptiveCornerCheck_omitted (r:=box_00100001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001101 : RayRectangle := box_0010000110.half true true

private theorem check_00100001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001101 :=
  adaptiveCornerCheck_omitted (r:=box_00100001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(446386514298,446386514310),
    (2504042796019,2504042796085),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000110 :=
  adaptiveCornerCheck_split box_0010000110 true check_00100001100 check_00100001101

private def box_0010000111 : RayRectangle := box_001000011.half false true

private def pw140 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (2475155/16777216:ℚ) (481626013910,481626013923) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (15582355/16777216:ℚ) (8894952282751,8894952282761) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16399213/16777216:ℚ) (9645256948816,9645256948822) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (902291/16777216:ℚ) (97295099578,97295099584) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw140,pw31,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (4341875/16777216:ℚ) (1173706540819,1173706540839) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (15351923/16777216:ℚ) (8687372077072,8687372077083) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (16629645/16777216:ℚ) (9860947108185,9860947108189) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (2769011/16777216:ℚ) (575351067985,575351067999) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw140,pw13,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (4580653/16777216:ℚ) (1277644488486,1277644488506) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (15066413/16777216:ℚ) (8432694316297,8432694316310) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16390867/16777216:ℚ) (9637477953462,9637477953468) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2483501/16777216:ℚ) (484202529693,484202529706) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw41,pw13,![pw149,pw150,pw151,pw152]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw51.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw52.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000111 : Fin 3 → ℚ := ![(318049/2097152:ℚ), (37731/262144:ℚ), (-2052873/2097152:ℚ)]

private def mixed_0010000111 : ℚ := (-14365/65536:ℚ)

private def form_0010000111 : CornerBilinear := cornerBilinearOf 0 shift_0010000111 mixed_0010000111

private theorem check_0010000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000111) (cross:=mixed_0010000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000111) (ps:=profiles) box_0010000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw17,pw66,pw67] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_001000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_split box_001000011 false check_0010000110 check_0010000111

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 false check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 true check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half false true

private def box_00100010 : RayRectangle := box_0010001.half true false

private def pw153 := cornerPower qLo qHi (7360435/33554432:ℚ) (903135984714,903135984731) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (28331955/33554432:ℚ) (7647993289200,7647993289217) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (30388301/33554432:ℚ) (8546291677259,8546291677271) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1028173/33554432:ℚ) (39890373525,39890373530) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw153,pw154,pw155,pw156]⟩

private def gap22Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100010 : Fin 3 → ℚ := ![(2023951/16777216:ℚ), (131167/1048576:ℚ), (-1095811/1048576:ℚ)]

private def mixed_00100010 : ℚ := (-28029/65536:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 0 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt27 pt18 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw17,pw36,pw99] (by decide +kernel) (gx:=gap11Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_00100011 : RayRectangle := box_0010001.half true true

private def pw157 := cornerPower qLo qHi (11088491/33554432:ℚ) (1729128563432,1729128563456) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (27865707/33554432:ℚ) (7449472175496,7449472175513) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (30854549/33554432:ℚ) (8755051886597,8755051886607) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2699883/33554432:ℚ) (184250721835,184250721843) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw157,pw158,pw159,pw160]⟩

private def shift_00100011 : Fin 3 → ℚ := ![(1344739/16777216:ℚ), (130469/2097152:ℚ), (-756205/1048576:ℚ)]

private def mixed_00100011 : ℚ := (19749/262144:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw17,pw66,pw99] (by decide +kernel) (gx:=gap11Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 true check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 false check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private theorem check_00100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(1223172958066,1223172958086),
    (4110497302741,4110497302810),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private theorem check_00100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1709780940572,1709780940595),
    (4761456152524,4761456152591),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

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

private def box_0010010010 : RayRectangle := box_001001001.half false false

private def box_00100100100 : RayRectangle := box_0010010010.half true false

private theorem check_00100100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100100 :=
  adaptiveCornerCheck_omitted (r:=box_00100100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(2254005459782,2254005459808),
    (5354505562457,5354505562521),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100101 : RayRectangle := box_0010010010.half true true

private theorem check_00100100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(2851796025968,2851796025995),
    (5904169184603,5904169184663),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010010 :=
  adaptiveCornerCheck_split box_0010010010 true check_00100100100 check_00100100101

private def box_0010010011 : RayRectangle := box_001001001.half false true

private theorem check_0010010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2254005459782,2254005459808),
    (5064145854069,5064145854135),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_split box_001001001 false check_0010010010 check_0010010011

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

private def box_001001100 : RayRectangle := box_00100110.half true false

private theorem check_001001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001100 :=
  adaptiveCornerCheck_omitted (r:=box_001001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001101 : RayRectangle := box_00100110.half true true

private theorem check_001001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001101 :=
  adaptiveCornerCheck_omitted (r:=box_001001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_split box_00100110 true check_001001100 check_001001101

private def box_00100111 : RayRectangle := box_0010011.half false true

private def pw161 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw162 := cornerPower qLo qHi (10121623/33554432:ℚ) (1496330192886,1496330192908) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (28995991/33554432:ℚ) (7934041365638,7934041365653) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (31821417/33554432:ℚ) (9193856403800,9193856403809) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (3830167/33554432:ℚ) (320716893536,320716893547) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw161,pw13,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (4454919/8388608:ℚ) (3667523597305,3667523597333) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (7076359/8388608:ℚ) (7636650283164,7636650283181) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (8127993/8388608:ℚ) (9512082004301,9512082004307) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (2882055/8388608:ℚ) (1839064649410,1839064649434) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw161,pw3,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (2351725/4194304:ℚ) (3997064286471,3997064286499) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (3400301/4194304:ℚ) (7170385242880,7170385242899) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (3939731/4194304:ℚ) (9055232048282,9055232048291) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1303149/4194304:ℚ) (1568081739112,1568081739134) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw170,pw171,pw172,pw173]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100111 : Fin 3 → ℚ := ![(1069345/8388608:ℚ), (27241/262144:ℚ), (-3858077/4194304:ℚ)]

private def mixed_00100111 : ℚ := (-3407/32768:ℚ)

private def form_00100111 : CornerBilinear := cornerBilinearOf 0 shift_00100111 mixed_00100111

private theorem check_00100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100111) (cross:=mixed_00100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100111) (ps:=profiles) box_00100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw51,pw66,pw100] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw174 := cornerPower qLo qHi (7551399/16777216:ℚ) (2821664818816,2821664818843) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (11745703/16777216:ℚ) (5683070064893,5683070064918) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (13420121/16777216:ℚ) (7019667558799,7019667558819) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (837209/16777216:ℚ) (86409103190,86409103196) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw174,pw175,pw176,pw177]⟩

private def gap25Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(1582381/16777216:ℚ), (188739/2097152:ℚ), (-3742273/4194304:ℚ)]

private def mixed_001010 : ℚ := (-197481/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt32 pt19 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw51,pw17,pw55] (by decide +kernel) (gx:=gap13Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw179 := cornerPower qLo qHi (11417239/16777216:ℚ) (5433248448356,5433248448381) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (13748585/16777216:ℚ) (7293922457699,7293922457717) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (3028631/16777216:ℚ) (663166119640,663166119655) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw179,pw179,pw180,pw181]⟩

private def pw182 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(695113/8388608:ℚ), (91/2048:ℚ), (-1775059/2097152:ℚ)]

private def mixed_001011 : ℚ := (-6371/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw183,pw36,pw105] (by decide +kernel) (gx:=gap13Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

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

private def box_0011000000 : RayRectangle := box_001100000.half false false

private def pw184 := cornerPower qLo qHi (7970075/16777216:ℚ) (3073611722490,3073611722518) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (16358683/16777216:ℚ) (9607502143342,9607502143348) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (17195749/16777216:ℚ) (10398267910530,10398267910536) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw184,pw185,pw186,pw184]⟩

private def pw187 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw188 := cornerPower qLo qHi (619057/1048576:ℚ) (4337612804983,4337612805010) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1012273/1048576:ℚ) (9456849806369,9456849806376) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1084879/1048576:ℚ) (10554263868996,10554263869003) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw187,![pw188,pw189,pw190,pw188]⟩

private def pw191 := cornerPower qLo qHi (8207269/16777216:ℚ) (3219848946872,3219848946900) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (16071589/16777216:ℚ) (9341634920654,9341634920661) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16958555/16777216:ℚ) (10171853766254,10171853766258) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (7682981/16777216:ℚ) (2899989013725,2899989013752) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw107,pw3,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (20289425/33554432:ℚ) (4505231910296,4505231910323) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (31823761/33554432:ℚ) (9194929810142,9194929810151) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (34236527/33554432:ℚ) (10324101676853,10324101676858) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (19240849/33554432:ℚ) (4141816801209,4141816801237) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw107,pw187,![pw195,pw196,pw197,pw198]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw36.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw199 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw200 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0011000000 : Fin 3 → ℚ := ![(901305/8388608:ℚ), (2211/16384:ℚ), (-969669/1048576:ℚ)]

private def mixed_0011000000 : ℚ := (-5213/65536:ℚ)

private def form_0011000000 : CornerBilinear := cornerBilinearOf 0 shift_0011000000 mixed_0011000000

private theorem check_0011000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000000) (cross:=mixed_0011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000000) (ps:=profiles) box_0011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw199,pw66,pw54,pw200] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_0011000001 : RayRectangle := box_001100000.half false true

private theorem check_0011000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000001 :=
  adaptiveCornerCheck_omitted (r:=box_0011000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3499936163738,3499936163766),
    (6165745954114,6165745954171),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_split box_001100000 false check_0011000000 check_0011000001

private def box_001100001 : RayRectangle := box_00110000.half true true

private def pw201 := cornerPower qLo qHi (2962903/4194304:ℚ) (5764502659164,5764502659189) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (4011479/4194304:ℚ) (9317994419189,9317994419196) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (4377129/4194304:ℚ) (10699622857528,10699622857536) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw201,pw202,pw203,pw201]⟩

private def pw204 := cornerPower qLo qHi (20769991/33554432:ℚ) (4675529291748,4675529291775) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (31255751/33554432:ℚ) (8936172218058,8936172218068) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (33755961/33554432:ℚ) (10095360441535,10095360441539) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (18672839/33554432:ℚ) (3949702417942,3949702417969) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw71,pw187,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (24672015/33554432:ℚ) (6142366879717,6142366879740) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (30963471/33554432:ℚ) (8804088682341,8804088682352) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (34048241/33554432:ℚ) (10234255433321,10234255433326) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (22574863/33554432:ℚ) (5335666749284,5335666749310) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw71,pw22,![pw208,pw209,pw210,pw211]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw199.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw199 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100001 : Fin 3 → ℚ := ![(220205/2097152:ℚ), (131529/1048576:ℚ), (-241779/262144:ℚ)]

private def mixed_001100001 : ℚ := (-539/8192:ℚ)

private def form_001100001 : CornerBilinear := cornerBilinearOf 0 shift_001100001 mixed_001100001

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100001) (cross:=mixed_001100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100001) (ps:=profiles) box_001100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw36,pw54,pw106] (by decide +kernel) (gx:=gap6Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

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

private def box_00110010 : RayRectangle := box_0011001.half false false

private def pw212 := cornerPower qLo qHi (3942821/4194304:ℚ) (9066491314537,9066491314546) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (4445787/4194304:ℚ) (10966845258548,10966845258558) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw212,pw212,pw213,pw212]⟩

private def pw214 := cornerPower qLo qHi (16262727/16777216:ℚ) (9518334569876,9518334569882) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (15214151/16777216:ℚ) (8564128942602,8564128942614) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (17291705/16777216:ℚ) (10490384685665,10490384685672) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw71,pw0,![pw214,pw215,pw216,pw215]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110010 : Fin 3 → ℚ := ![(220991/2097152:ℚ), (61035/524288:ℚ), (-120955/131072:ℚ)]

private def mixed_00110010 : ℚ := (-14095/262144:ℚ)

private def form_00110010 : CornerBilinear := cornerBilinearOf 0 shift_00110010 mixed_00110010

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110010) (cross:=mixed_00110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110010) (ps:=profiles) box_00110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw36,pw54,pw36] (by decide +kernel) (gx:=gap6Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_00110011 : RayRectangle := box_0011001.half false true

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_omitted (r:=box_00110011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (7596218781107,7596218781148),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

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

private def pw217 := cornerPower qLo qHi (34449279/33554432:ℚ) (10425970939998,10425970940004) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (26060671/33554432:ℚ) (6699273428006,6699273428027) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (32659585/33554432:ℚ) (9580623226773,9580623226779) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw217,pw218,pw219,pw218]⟩

private def pw220 := cornerPower qLo qHi (19258623/16777216:ℚ) (12443647805426,12443647805448) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (10870015/16777216:ℚ) (5026327823764,5026327823790) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (14295809/16777216:ℚ) (7759387125367,7759387125383) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw220,pw221,pw222,pw221]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw223 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw224 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00111 : Fin 3 → ℚ := ![(209841/2097152:ℚ), (220915/4194304:ℚ), (-3694369/4194304:ℚ)]

private def mixed_00111 : ℚ := (-47289/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt47 pt37 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw223,pw66,pw224] (by decide +kernel) (gx:=gap13Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw225 := cornerPower qLo qHi (14332949/33554432:ℚ) (2597120678464,2597120678491) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (19221483/33554432:ℚ) (4135211423031,4135211423059) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (47887381/33554432:ℚ) (17572398772612,17572398772681) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw83,pw0,![pw225,pw226,pw225,pw227]⟩

private def pw228 := cornerPower qLo qHi (15523967/33554432:ℚ) (2947394517329,2947394517356) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (18030465/33554432:ℚ) (3736521766990,3736521767017) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw228,pw228,pw229,pw229]⟩

private def gap31Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def pw231 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(1253249/16777216:ℚ), (13307/262144:ℚ), (-3269925/4194304:ℚ)]

private def mixed_010 : ℚ := (-553533/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt19 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw51,pw224,pw231] (by decide +kernel) (gx:=gap14Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw232 := cornerPower qLo qHi (11496869/33554432:ℚ) (1831144024934,1831144024958) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (19885477/33554432:ℚ) (4363897314734,4363897314761) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (22057563/33554432:ℚ) (5143182514644,5143182514670) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (13668955/33554432:ℚ) (2409026178237,2409026178263) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw83,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (666525/524288:ℚ) (14629410772987,14629410773028) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (273309/524288:ℚ) (3561137755008,3561137755036) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (382051/524288:ℚ) (6055488168407,6055488168430) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw236,pw237,pw238,pw237]⟩

private def gap32Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw239 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_0110 : Fin 3 → ℚ := ![(1344661/16777216:ℚ), (129309/2097152:ℚ), (-14588183/16777216:ℚ)]

private def mixed_0110 : ℚ := (-51167/1048576:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt48 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw239,pw32,pw51,pw230] (by decide +kernel) (gx:=gap2Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw240 := cornerPower qLo qHi (46884089/33554432:ℚ) (16992464158974,16992464159037) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (13329657/33554432:ℚ) (2314938888231,2314938888257) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (20224775/33554432:ℚ) (4482500319956,4482500319983) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw83,pw0,![pw240,pw241,pw242,pw241]⟩

private def pw243 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(1253249/16777216:ℚ), (83603/2097152:ℚ), (-7291453/8388608:ℚ)]

private def mixed_0111 : ℚ := (-199391/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw200,pw32,pw37] (by decide +kernel) (gx:=gap12Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw244 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw245 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw244,pw244,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (66308239/33554432:ℚ) (29434713100976,29434713101193) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (800625/33554432:ℚ) (26833817131,26833817135) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw246,pw247,pw247,pw247]⟩

private def gap33Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw248 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(250823/8388608:ℚ), (-3573/524288:ℚ), (-13831303/16777216:ℚ)]

private def mixed_1 : ℚ := (-1266299/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw248,pw200,pw199,pw248] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)], ![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)], ![(783564807/1677721600:ℚ), (3805216919/8388608000:ℚ), (332783523/4194304000:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)], ![(783090579/1677721600:ℚ), (48590197/104857600:ℚ), (117187869/1677721600:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(997841699/2097152000:ℚ), (476412733/1048576000:ℚ), (29296967/419430400:ℚ)]]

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


end HlawkaExplicitHighZeroBox10101101Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10101110Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)]⟩,
  ⟨![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(3980134131/8388608000:ℚ), (3742997933/8388608000:ℚ), (20796123/262144000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(3980245521/8388608000:ℚ), (3822521829/8388608000:ℚ), (11716813/167772160:ℚ)]⟩,
  ⟨![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)]⟩,
  ⟨![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(1002064191/2097152000:ℚ), (3754690473/8388608000:ℚ), (625660763/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(4020089069/8388608000:ℚ), (1891339023/4194304000:ℚ), (117168177/1677721600:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (14319163/16777216:ℚ) (7779487602278,7779487602294) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (19235269/16777216:ℚ) (12419739507522,12419739507543) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (3273113/8388608:ℚ) (2249987050319,2249987050344) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (9309799/8388608:ℚ) (11795604269817,11795604269833) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (7467417/8388608:ℚ) (8316268318240,8316268318253) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (20935301/33554432:ℚ) (4734647504331,4734647504357) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (29396347/33554432:ℚ) (8108370040084,8108370040098) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (37712517/33554432:ℚ) (12034112490646,12034112490664) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (2818227/16777216:ℚ) (591643274247,591643274261) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (13958989/16777216:ℚ) (7471632360471,7471632360488) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (11206835/16777216:ℚ) (5275408029211,5275408029237) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(-23537/4194304:ℚ), (1179637/8388608:ℚ), (-1665803/2097152:ℚ)]

private def mixed_0000 : ℚ := (247027/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (1385929/8388608:ℚ) (576288943642,576288943656) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9099831/8388608:ℚ) (11376744523278,11376744523291) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7677385/8388608:ℚ) (8689925693437,8689925693448) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (4593067/16777216:ℚ) (1283136827595,1283136827616) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16378453/16777216:ℚ) (9625911612802,9625911612808) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12981675/16777216:ℚ) (6659664525893,6659664525914) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (8787371/16777216:ℚ) (3587946450817,3587946450844) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (472731/8388608:ℚ) (104775964799,104775964805) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (7915877/8388608:ℚ) (9121650476153,9121650476162) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6764187/8388608:ℚ) (7109625877205,7109625877224) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (2569883/8388608:ℚ) (1533498785773,1533498785796) (by decide +kernel)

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

private def shift_000100 : Fin 3 → ℚ := ![(293783/4194304:ℚ), (397519/2097152:ℚ), (-292541/524288:ℚ)]

private def mixed_000100 : ℚ := (126763/524288:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw18,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def pw37 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw38 := cornerPower qLo qHi (532623/16777216:ℚ) (42194001856,42194001861) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (17309839/16777216:ℚ) (10507826809679,10507826809685) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (16244593/16777216:ℚ) (9501517957507,9501517957513) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw37,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (4621407/33554432:ℚ) (431902624452,431902624464) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29787231/33554432:ℚ) (8279919656765,8279919656778) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (28933025/33554432:ℚ) (7906751236273,7906751236289) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (3767201/33554432:ℚ) (312400573517,312400573528) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw37,![pw41,pw42,pw43,pw44]⟩

private def gap3Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101 : Fin 3 → ℚ := ![(743663/8388608:ℚ), (638143/4194304:ℚ), (-1014067/2097152:ℚ)]

private def mixed_000101 : ℚ := (96631/1048576:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 0 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw49 := cornerPower qLo qHi (2086351/8388608:ℚ) (1102054715834,1102054715853) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (6280655/8388608:ℚ) (6321120187362,6321120187384) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (6302257/8388608:ℚ) (6355613787566,6355613787588) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2107953/8388608:ℚ) (1120194832203,1120194832222) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw54 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(491909/8388608:ℚ), (470307/4194304:ℚ), (-1485471/2097152:ℚ)]

private def mixed_00011 : ℚ := (-174317/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw15,pw55] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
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

private def pw57 := cornerPower qLo qHi (1395245/16777216:ℚ) (194146904012,194146904020) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (17123885/16777216:ℚ) (10329475773616,10329475773622) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (16430547/16777216:ℚ) (9674482869193,9674482869198) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw56,![pw57,pw58,pw59,pw57]⟩

private def pw60 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw61 := cornerPower qLo qHi (1403175/16777216:ℚ) (195898738028,195898738036) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16083239/16777216:ℚ) (9352369895906,9352369895913) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (15374041/16777216:ℚ) (8707218096649,8707218096660) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (693977/16777216:ℚ) (64180454432,64180454437) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw60,pw37,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (4502881/33554432:ℚ) (414478039951,414478039962) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (31765857/33554432:ℚ) (9168426920345,9168426920353) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (31148703/33554432:ℚ) (8887712188542,8887712188552) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (308577/33554432:ℚ) (5921122081,5921122085) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw60,pw56,![pw65,pw66,pw67,pw68]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw71 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_001000000 : Fin 3 → ℚ := ![(891569/8388608:ℚ), (22253/131072:ℚ), (-111741/262144:ℚ)]

private def mixed_001000000 : ℚ := (28713/131072:ℚ)

private def form_001000000 : CornerBilinear := cornerBilinearOf 0 shift_001000000 mixed_001000000

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000) (cross:=mixed_001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000) (ps:=profiles) box_001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw71,pw54,pw72] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw73 := cornerPower qLo qHi (4595033/33554432:ℚ) (428002481474,428002481486) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (33955161/33554432:ℚ) (10189946691702,10189946691707) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (33153703/33554432:ℚ) (9811375674711,9811375674716) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw73,pw74,pw75,pw73]⟩

private def pw76 := cornerPower qLo qHi (785155/4194304:ℚ) (702450376627,702450376642) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (3930883/4194304:ℚ) (9023020495258,9023020495268) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3933437/4194304:ℚ) (9032314100595,9032314100604) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (260867/4194304:ℚ) (122504947139,122504947145) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw60,pw31,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw80.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_001000001 : Fin 3 → ℚ := ![(1882669/16777216:ℚ), (358577/2097152:ℚ), (-546495/1048576:ℚ)]

private def mixed_001000001 : ℚ := (3273/16384:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 0 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw81,pw54,pw70] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw82 := cornerPower qLo qHi (4118305/16777216:ℚ) (1079370820811,1079370820830) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (14604065/16777216:ℚ) (8026239769599,8026239769614) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (14756063/16777216:ℚ) (8159044450841,8159044450855) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (75999/16777216:ℚ) (1927468752,1927468755) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw82,pw83,pw84,pw85]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100001 : Fin 3 → ℚ := ![(1265467/16777216:ℚ), (282095/2097152:ℚ), (-2359929/2097152:ℚ)]

private def mixed_00100001 : ℚ := (-140313/262144:ℚ)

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

private def box_0010001000 : RayRectangle := box_001000100.half false false

private def box_00100010000 : RayRectangle := box_0010001000.half true false

private theorem check_00100010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010000 :=
  adaptiveCornerCheck_omitted (r:=box_00100010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(446386514298,446386514310),
    (2504042796019,2504042796085),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100010001 : RayRectangle := box_0010001000.half true true

private theorem check_00100010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010001 :=
  adaptiveCornerCheck_omitted (r:=box_00100010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(799522910413,799522910430),
    (3376097236044,3376097236114),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_split box_0010001000 true check_00100010000 check_00100010001

private def box_0010001001 : RayRectangle := box_001000100.half false true

private def pw87 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (5038855/33554432:ℚ) (495351291066,495351291079) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (33350407/33554432:ℚ) (9903799175638,9903799175642) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (32709881/33554432:ℚ) (9604018658766,9604018658771) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (3990279/33554432:ℚ) (342224636083,342224636093) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw87,pw31,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (4384477/16777216:ℚ) (1192011723092,1192011723112) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (16443101/16777216:ℚ) (9686201419436,9686201419441) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (16587043/16777216:ℚ) (9820937989554,9820937989558) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (3860189/16777216:ℚ) (974131249040,974131249058) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw87,pw13,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw97 := cornerPower qLo qHi (5348659/33554432:ℚ) (544483233688,544483233701) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32611635/33554432:ℚ) (9558338663245,9558338663251) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (32400077/33554432:ℚ) (9460246855753,9460246855760) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (3251507/33554432:ℚ) (247388024415,247388024424) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw96,pw31,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (9229381/33554432:ℚ) (1292724482148,1292724482169) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (32298053/33554432:ℚ) (9413075601320,9413075601327) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32713659/33554432:ℚ) (9605776864317,9605776864322) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (7132229/33554432:ℚ) (859159325036,859159325053) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw96,pw13,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw35.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw86.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001001 : Fin 3 → ℚ := ![(10533849/16777216:ℚ), (365107/524288:ℚ), (-1575565/524288:ℚ)]

private def mixed_0010001001 : ℚ := (-150623/65536:ℚ)

private def form_0010001001 : CornerBilinear := cornerBilinearOf 0 shift_0010001001 mixed_0010001001

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001001) (cross:=mixed_0010001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001001) (ps:=profiles) box_0010001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw54,pw33] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 false check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def pw106 := cornerPower qLo qHi (2490215/8388608:ℚ) (1458836719639,1458836719661) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (7733095/8388608:ℚ) (8790081174667,8790081174678) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (7995545/8388608:ℚ) (9267582985639,9267582985647) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1441639/8388608:ℚ) (613433906280,613433906295) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw60,pw13,![pw106,pw107,pw108,pw109]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001000101 : Fin 3 → ℚ := ![(-847983/8388608:ℚ), (-85107/1048576:ℚ), (19265/32768:ℚ)]

private def mixed_001000101 : ℚ := (100551/65536:ℚ)

private def form_001000101 : CornerBilinear := cornerBilinearOf 0 shift_001000101 mixed_001000101

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101) (cross:=mixed_001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101) (ps:=profiles) box_001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt14 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw54,pw54,pw110] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw111 := cornerPower qLo qHi (2970641/8388608:ℚ) (1929460690183,1929460690208) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (7164945/8388608:ℚ) (7788726619349,7788726619365) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (7515119/8388608:ℚ) (8400625803081,8400625803094) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (873489/8388608:ℚ) (277256279600,277256279610) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100011 : Fin 3 → ℚ := ![(31543/2097152:ℚ), (27029/524288:ℚ), (-673403/1048576:ℚ)]

private def mixed_00100011 : ℚ := (16833/131072:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt20 pt15 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw35,pw47,pw45] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private theorem check_00100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(1223172958066,1223172958086),
    (4110497302741,4110497302810),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private theorem check_00100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1709780940572,1709780940595),
    (4761456152524,4761456152591),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

private def box_0010010001 : RayRectangle := box_001001000.half false true

private def box_00100100010 : RayRectangle := box_0010010001.half true false

private theorem check_00100100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100010 :=
  adaptiveCornerCheck_omitted (r:=box_00100100010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(1003074095170,1003074095188),
    (3756064194031,3756064194101),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100011 : RayRectangle := box_0010010001.half true true

private theorem check_00100100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100011 :=
  adaptiveCornerCheck_omitted (r:=box_00100100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1458978784957,1458978784979),
    (4444444444440,4444444444509),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_split box_0010010001 true check_00100100010 check_00100100011

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private def box_0010010010 : RayRectangle := box_001001001.half false false

private def box_00100100100 : RayRectangle := box_0010010010.half true false

private theorem check_00100100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100100 :=
  adaptiveCornerCheck_omitted (r:=box_00100100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(2254005459782,2254005459808),
    (5354505562457,5354505562521),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100100101 : RayRectangle := box_0010010010.half true true

private theorem check_00100100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(2851796025968,2851796025995),
    (5904169184603,5904169184663),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010010 :=
  adaptiveCornerCheck_split box_0010010010 true check_00100100100 check_00100100101

private def box_0010010011 : RayRectangle := box_001001001.half false true

private theorem check_0010010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2254005459782,2254005459808),
    (5064145854069,5064145854135),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_split box_001001001 false check_0010010010 check_0010010011

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private def pw116 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw117 := cornerPower qLo qHi (6519557/16777216:ℚ) (2235476073096,2235476073121) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (15956741/16777216:ℚ) (9236051205326,9236051205334) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16549115/16777216:ℚ) (9785368937443,9785368937448) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (5470981/16777216:ℚ) (1693053050084,1693053050107) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw96,pw116,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (6990545/16777216:ℚ) (2496796886689,2496796886715) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (15379153/16777216:ℚ) (8711807365037,8711807365048) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (16078127/16777216:ℚ) (9347658846934,9347658846941) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (4893393/16777216:ℚ) (1418636187549,1418636187570) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw60,pw116,![pw121,pw122,pw123,pw124]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001001010 : Fin 3 → ℚ := ![(5255013/8388608:ℚ), (738091/1048576:ℚ), (-1217509/524288:ℚ)]

private def mixed_001001010 : ℚ := (-210497/131072:ℚ)

private def form_001001010 : CornerBilinear := cornerBilinearOf 0 shift_001001010 mixed_001001010

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001010) (cross:=mixed_001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001010) (ps:=profiles) box_001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw47,pw54,pw126] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_001001011 : RayRectangle := box_00100101.half true true

private def box_0010010110 : RayRectangle := box_001001011.half false false

private theorem check_0010010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010110 :=
  adaptiveCornerCheck_omitted (r:=box_0010010110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1974967839573,1974967839597),
    (4761456152524,4761456152591),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010111 : RayRectangle := box_001001011.half false true

private theorem check_0010010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010111 :=
  adaptiveCornerCheck_omitted (r:=box_0010010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1709780940572,1709780940595),
    (4444444444440,4444444444509),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_split box_001001011 false check_0010010110 check_0010010111

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def pw127 := cornerPower qLo qHi (17844177/33554432:ℚ) (3675519186936,3675519186964) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (30427089/33554432:ℚ) (8563587839270,8563587839282) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (32487471/33554432:ℚ) (9500723024420,9500723024426) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (13649873/33554432:ℚ) (2403698086512,2403698086538) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw60,pw3,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (2470643/4194304:ℚ) (4322116946427,4322116946454) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (3519219/4194304:ℚ) (7571889799564,7571889799581) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (3820813/4194304:ℚ) (8625861600965,8625861600977) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1422067/4194304:ℚ) (1800860028790,1800860028814) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw131,pw132,pw133,pw134]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010011 : Fin 3 → ℚ := ![(621293/8388608:ℚ), (174711/2097152:ℚ), (-1841927/2097152:ℚ)]

private def mixed_0010011 : ℚ := (737/524288:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw35,pw47,pw125] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def pw136 := cornerPower qLo qHi (11828463/16777216:ℚ) (5746667072410,5746667072434) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (13337361/16777216:ℚ) (6951179497023,6951179497043) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (3439855/16777216:ℚ) (811448360308,811448360324) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw136,pw136,pw137,pw138]⟩

private def gap16Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00101 : Fin 3 → ℚ := ![(491909/8388608:ℚ), (470307/4194304:ℚ), (-1814621/2097152:ℚ)]

private def mixed_00101 : ℚ := (-167785/2097152:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt25 pt9 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw17,pw35,pw126] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def box_001100000 : RayRectangle := box_00110000.half true false

private def box_0011000000 : RayRectangle := box_001100000.half false false

private def box_00110000000 : RayRectangle := box_0011000000.half true false

private theorem check_00110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000000 :=
  adaptiveCornerCheck_omitted (r:=box_00110000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(3499936163738,3499936163766),
    (6419674209098,6419674209153),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110000001 : RayRectangle := box_0011000000.half true true

private theorem check_00110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000001 :=
  adaptiveCornerCheck_omitted (r:=box_00110000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(4195786660534,4195786660562),
    (6907329645557,6907329645606),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000000 :=
  adaptiveCornerCheck_split box_0011000000 true check_00110000000 check_00110000001

private def box_0011000001 : RayRectangle := box_001100000.half false true

private theorem check_0011000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000001 :=
  adaptiveCornerCheck_omitted (r:=box_0011000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3499936163738,3499936163766),
    (6165745954114,6165745954171),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_split box_001100000 false check_0011000000 check_0011000001

private def box_001100001 : RayRectangle := box_00110000.half true true

private def box_0011000010 : RayRectangle := box_001100001.half false false

private def pw140 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw141 := cornerPower qLo qHi (10209153/16777216:ℚ) (4550674252963,4550674252990) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (16500609/16777216:ℚ) (9739949237055,9739949237060) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (17053823/16777216:ℚ) (10262570988065,10262570988070) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw140,![pw141,pw142,pw143,pw141]⟩

private def pw144 := cornerPower qLo qHi (6072871/8388608:ℚ) (5992890572064,5992890572087) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (8170023/8388608:ℚ) (9590159615943,9590159615949) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (8607193/8388608:ℚ) (10416135770044,10416135770050) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw144,pw145,pw146,pw144]⟩

private def pw147 := cornerPower qLo qHi (10442125/16777216:ℚ) (4716361377631,4716361377658) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (16209293/16777216:ℚ) (9468813898335,9468813898342) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (16820851/16777216:ℚ) (10041253822837,10041253822840) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (9917837/16777216:ℚ) (4346587411078,4346587411105) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw87,pw140,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (24761893/33554432:ℚ) (6177869939077,6177869939100) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (32101925/33554432:ℚ) (9322639648379,9322639648386) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33958363/33554432:ℚ) (10191469756622,10191469756626) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (23713317/33554432:ℚ) (5768393538554,5768393538578) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw87,pw22,![pw151,pw152,pw153,pw154]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw47.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw155.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011000010 : Fin 3 → ℚ := ![(47781/524288:ℚ), (80669/524288:ℚ), (-959453/1048576:ℚ)]

private def mixed_0011000010 : ℚ := (-4465/65536:ℚ)

private def form_0011000010 : CornerBilinear := cornerBilinearOf 0 shift_0011000010 mixed_0011000010

private theorem check_0011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000010) (cross:=mixed_0011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000010) (ps:=profiles) box_0011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw54,pw81,pw32] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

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

private def box_001100100 : RayRectangle := box_00110010.half false false

private def pw156 := cornerPower qLo qHi (32092029/33554432:ℚ) (9318085078817,9318085078825) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (35016835/33554432:ℚ) (10699527451978,10699527451986) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw156,pw156,pw157,pw156]⟩

private def pw158 := cornerPower qLo qHi (8143721/8388608:ℚ) (9541271757045,9541271757051) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (7881577/8388608:ℚ) (9059084759652,9059084759661) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (8633495/8388608:ℚ) (10466629874898,10466629874904) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw87,pw0,![pw158,pw159,pw160,pw159]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100100 : Fin 3 → ℚ := ![(2029095/16777216:ℚ), (91217/524288:ℚ), (-4004513/4194304:ℚ)]

private def mixed_001100100 : ℚ := (-6223/65536:ℚ)

private def form_001100100 : CornerBilinear := cornerBilinearOf 0 shift_001100100 mixed_001100100

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100100) (cross:=mixed_001100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100100) (ps:=profiles) box_001100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw54,pw71,pw47] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_001100101 : RayRectangle := box_00110010.half false true

private def box_0011001010 : RayRectangle := box_001100101.half true false

private theorem check_0011001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001010 :=
  adaptiveCornerCheck_omitted (r:=box_0011001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6548922897766,6548922897788),
    (8031758343689,8031758343724),
    (9053944576526,9053944576545)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011001011 : RayRectangle := box_001100101.half true true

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
  adaptiveCornerCheck_split box_001100101 true check_0011001010 check_0011001011

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 false check_001100100 check_001100101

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

private def pw161 := cornerPower qLo qHi (25644355/33554432:ℚ) (6530444936308,6530444936330) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (29838659/33554432:ℚ) (8302588732585,8302588732599) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (33075901/33554432:ℚ) (9774907894367,9774907894372) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (21450051/33554432:ℚ) (4920481580225,4920481580252) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw60,pw22,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (27599747/33554432:ℚ) (7337095780960,7337095780978) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (31120509/33554432:ℚ) (8874965108935,8874965108946) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (19211139/33554432:ℚ) (4131684873705,4131684873732) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw165,pw165,pw166,pw167]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0011010 : Fin 3 → ℚ := ![(24509/262144:ℚ), (245035/2097152:ℚ), (-3846849/4194304:ℚ)]

private def mixed_0011010 : ℚ := (-34425/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt33 pt25 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw168,pw35,pw54,pw169] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def pw170 := cornerPower qLo qHi (35414673/33554432:ℚ) (10892836182415,10892836182424) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (27026065/33554432:ℚ) (7096851378427,7096851378446) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (31694191/33554432:ℚ) (9135664222921,9135664222930) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw170,pw171,pw172,pw171]⟩

private def pw173 := cornerPower qLo qHi (39348869/33554432:ℚ) (12872160614709,12872160614734) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (22571653/33554432:ℚ) (5334464292340,5334464292365) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (27759995/33554432:ℚ) (7404730080191,7404730080209) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw173,pw174,pw175,pw174]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw176 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw177 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00111 : Fin 3 → ℚ := ![(1113497/16777216:ℚ), (43117/524288:ℚ), (-7388163/8388608:ℚ)]

private def mixed_00111 : ℚ := (-21207/1048576:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt35 pt26 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw176,pw168,pw47,pw177] (by decide +kernel) (gx:=gap4Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw178 := cornerPower qLo qHi (13794843/33554432:ℚ) (2444285692873,2444285692899) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (19759589/33554432:ℚ) (4320191799488,4320191799515) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (47349275/33554432:ℚ) (17260463232012,17260463232079) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw178,pw179,pw178,pw180]⟩

private def pw181 := cornerPower qLo qHi (4016911/8388608:ℚ) (3112666934591,3112666934618) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (4371697/8388608:ℚ) (3559528354708,3559528354736) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw181,pw181,pw182,pw182]⟩

private def gap22Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw184 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(177393/4194304:ℚ), (2603/32768:ℚ), (-13085271/16777216:ℚ)]

private def mixed_010 : ℚ := (-290891/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw17,pw183,pw184] (by decide +kernel) (gx:=gap5Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw185 := cornerPower qLo qHi (6082835/16777216:ℚ) (2002827541856,2002827541881) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (10277139/16777216:ℚ) (4598799038349,4598799038376) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (10694381/16777216:ℚ) (4898216843131,4898216843157) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (6500077/16777216:ℚ) (2224898646408,2224898646434) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (21676565/16777216:ℚ) (15009273632329,15009273632373) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (9093653/16777216:ℚ) (3788168325655,3788168325683) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (11877867/16777216:ℚ) (5784755999056,5784755999080) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw189,pw190,pw191,pw190]⟩

private def gap23Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_0110 : Fin 3 → ℚ := ![(49455/1048576:ℚ), (187019/2097152:ℚ), (-14594239/16777216:ℚ)]

private def mixed_0110 : ℚ := (-183995/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt36 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw32,pw168,pw55] (by decide +kernel) (gx:=gap2Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw193 := cornerPower qLo qHi (47441303/33554432:ℚ) (17313664849224,17313664849290) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (13886871/33554432:ℚ) (2470180934570,2470180934596) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (19667561/33554432:ℚ) (4288344565701,4288344565728) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw193,pw194,pw195,pw194]⟩

private def pw196 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(177393/4194304:ℚ), (146165/2097152:ℚ), (-14596443/16777216:ℚ)]

private def mixed_0111 : ℚ := (-186199/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw184,pw155,pw139,pw196] (by decide +kernel) (gx:=gap3Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw197 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw198 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw197,pw197,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (66308239/33554432:ℚ) (29434713100976,29434713101193) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (800625/33554432:ℚ) (26833817131,26833817135) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw199,pw200,pw200,pw200]⟩

private def gap24Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw201 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-23007/8388608:ℚ), (108331/4194304:ℚ), (-13840857/16777216:ℚ)]

private def mixed_1 : ℚ := (-630761/4194304:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw135,pw135,pw201] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)], ![(3980134131/8388608000:ℚ), (3742997933/8388608000:ℚ), (20796123/262144000:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(3980245521/8388608000:ℚ), (3822521829/8388608000:ℚ), (11716813/167772160:ℚ)], ![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(1002064191/2097152000:ℚ), (3754690473/8388608000:ℚ), (625660763/8388608000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(4020089069/8388608000:ℚ), (1891339023/4194304000:ℚ), (117168177/1677721600:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10101110Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(59/660:ℚ), (1181/2640:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(177/2000:ℚ), (3543/8000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)], ![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (223/495:ℚ), (749/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (223/500:ℚ), (749/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1223/2640:ℚ), (1181/2640:ℚ), (59/660:ℚ)], ![(959314121/2097152000:ℚ), (1863544699/4194304000:ℚ), (412131059/4194304000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(959179381/2097152000:ℚ), (3833441279/8388608000:ℚ), (718449197/8388608000:ℚ)], ![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)], ![(195780809/419430400:ℚ), (3728410983/8388608000:ℚ), (744580837/8388608000:ℚ)], ![(749/1584:ℚ), (223/495:ℚ), (607/7920:ℚ)], ![(78339883/167772160:ℚ), (3753153393/8388608000:ℚ), (718460457/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)], ![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)], ![(783564807/1677721600:ℚ), (3805216919/8388608000:ℚ), (332783523/4194304000:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)], ![(783090579/1677721600:ℚ), (48590197/104857600:ℚ), (117187869/1677721600:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(997841699/2097152000:ℚ), (476412733/1048576000:ℚ), (29296967/419430400:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)], ![(3980134131/8388608000:ℚ), (3742997933/8388608000:ℚ), (20796123/262144000:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(3980245521/8388608000:ℚ), (3822521829/8388608000:ℚ), (11716813/167772160:ℚ)], ![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(1002064191/2097152000:ℚ), (3754690473/8388608000:ℚ), (625660763/8388608000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(4020089069/8388608000:ℚ), (1891339023/4194304000:ℚ), (117168177/1677721600:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101011Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101101Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101110Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

