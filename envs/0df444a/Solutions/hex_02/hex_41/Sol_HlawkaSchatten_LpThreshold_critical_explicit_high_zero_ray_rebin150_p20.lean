-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:24:28.072988+00:00
-- url     : https://prove2.me/submissions/d803c3f4-e1e3-4c2e-bc7e-8476031c9b56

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

namespace HlawkaExplicitHighZeroBox10100010Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)]⟩,
  ⟨![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def box_00000 : RayRectangle := box_0000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (30972173/33554432:ℚ) (8808010690888,8808010690898) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (36136691/33554432:ℚ) (11246914667790,11246914667802) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (7994405/16777216:ℚ) (3088496252253,3088496252281) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16383013/16777216:ℚ) (9630159648790,9630159648795) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17171419/16777216:ℚ) (10374959041012,10374959041017) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw8 := cornerPower qLo qHi (26925107/33554432:ℚ) (7054878610135,7054878610155) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (31795149/33554432:ℚ) (9181830455820,9181830455829) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (35313715/33554432:ℚ) (10843659971512,10843659971520) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (12155459/33554432:ℚ) (2000163824434,2000163824459) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (28932675/33554432:ℚ) (7906599639579,7906599639594) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (29787581/33554432:ℚ) (8280073856816,8280073856829) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (20544067/33554432:ℚ) (4595178556607,4595178556634) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw22 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_00000 : Fin 3 → ℚ := ![(143667/1048576:ℚ), (3304119/16777216:ℚ), (-5739895/8388608:ℚ)]

private def mixed_00000 : ℚ := (213715/2097152:ℚ)

private def form_00000 : CornerBilinear := cornerBilinearOf 1 shift_00000 mixed_00000

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000) (cross:=mixed_00000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000) (ps:=profiles) box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00001 : RayRectangle := box_0000.half false true

private def pw23 := cornerPower qLo qHi (11333075/16777216:ℚ) (5369904447419,5369904447444) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (13832749/16777216:ℚ) (7364818948138,7364818948156) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (19721683/16777216:ℚ) (12921190519338,12921190519363) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (7934711/33554432:ℚ) (1017341402656,1017341402674) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (24711927/33554432:ℚ) (6158123352588,6158123352611) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (25619721/33554432:ℚ) (6520505016780,6520505016802) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw26,pw27,pw28,pw27]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(11765/4194304:ℚ), (807705/8388608:ℚ), (-6266413/8388608:ℚ)]

private def mixed_00001 : ℚ := (38209/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw31,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half false false

private def box_000100000 : RayRectangle := box_00010000.half true false

private def pw33 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw34 := cornerPower qLo qHi (12330147/33554432:ℚ) (2045914163296,2045914163321) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (33301667/33554432:ℚ) (9880868360761,9880868360765) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (33807197/33554432:ℚ) (10119657756212,10119657756216) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw33,![pw34,pw35,pw36,pw34]⟩

private def pw37 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw38 := cornerPower qLo qHi (15029199/33554432:ℚ) (2799901804606,2799901804633) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (31806415/33554432:ℚ) (9186987515374,9186987515382) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (33205297/33554432:ℚ) (9835586725556,9835586725560) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (17126351/33554432:ℚ) (3443944523399,3443944523427) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw37,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (11378075/33554432:ℚ) (1801246168715,1801246168739) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (32349595/33554432:ℚ) (9436895399437,9436895399443) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (32662117/33554432:ℚ) (9581800495587,9581800495592) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (13475227/33554432:ℚ) (2355135951539,2355135951564) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw37,pw33,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw19.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw47 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw48.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100000 : Fin 3 → ℚ := ![(119121/1048576:ℚ), (1630047/8388608:ℚ), (-1440887/2097152:ℚ)]

private def mixed_000100000 : ℚ := (7539/131072:ℚ)

private def form_000100000 : CornerBilinear := cornerBilinearOf 1 shift_000100000 mixed_000100000

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000) (cross:=mixed_000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000) (ps:=profiles) box_000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw49,pw50] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_000100001 : RayRectangle := box_00010000.half true true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(1709780940572,1709780940595),
    (5904169184603,5904169184663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def box_00010000110 : RayRectangle := box_0001000011.half true false

private theorem check_00010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110 :=
  adaptiveCornerCheck_omitted (r:=box_00010000110) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(2254005459782,2254005459808),
    (6165745954114,6165745954171),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000111 : RayRectangle := box_0001000011.half true true

private theorem check_00010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111 :=
  adaptiveCornerCheck_omitted (r:=box_00010000111) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1709780940572,1709780940595),
    (5634096291049,5634096291111),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_split box_0001000011 true check_00010000110 check_00010000111

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def pw51 := cornerPower qLo qHi (1948397/8388608:ℚ) (988812720721,988812720739) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (8239853/8388608:ℚ) (9720400290415,9720400290420) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (8013075/8388608:ℚ) (9299808335415,9299808335423) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (2472685/8388608:ℚ) (1442593400868,1442593400890) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw37,pw17,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw56 := cornerPower qLo qHi (3517589/8388608:ℚ) (2522110654441,2522110654468) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (7711893/8388608:ℚ) (8751914279844,8751914279854) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (8016747/8388608:ℚ) (9306563791192,9306563791199) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (4566165/8388608:ℚ) (3813736649710,3813736649738) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (3429515/16777216:ℚ) (807585774588,807585774605) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (16012427/16777216:ℚ) (9287189942257,9287189942264) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (15444853/16777216:ℚ) (8770868555031,8770868555042) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (5526667/16777216:ℚ) (1720447307975,1720447307998) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw55,pw17,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw64.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00010001 : Fin 3 → ℚ := ![(138303/1048576:ℚ), (1840549/8388608:ℚ), (-334629/524288:ℚ)]

private def mixed_00010001 : ℚ := (24285/262144:ℚ)

private def form_00010001 : CornerBilinear := cornerBilinearOf 1 shift_00010001 mixed_00010001

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001) (cross:=mixed_00010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001) (ps:=profiles) box_00010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw20,pw20,pw66] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw67 := cornerPower qLo qHi (2502873/16777216:ℚ) (490202440428,490202440441) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (15085785/16777216:ℚ) (8449885793845,8449885793858) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (14274343/16777216:ℚ) (7740928558240,7740928558256) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (6697177/16777216:ℚ) (2332772502194,2332772502219) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw67,pw68,pw69,pw70]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw72 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001001 : Fin 3 → ℚ := ![(305481/2097152:ℚ), (3883223/16777216:ℚ), (-2585731/4194304:ℚ)]

private def mixed_0001001 : ℚ := (61613/524288:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt3 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw31,pw31,pw72] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_omitted (r:=box_000101000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half true false

private def pw73 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw74 := cornerPower qLo qHi (6037721/33554432:ℚ) (659778445810,659778445825) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (33300697/33554432:ℚ) (9880412201848,9880412201852) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31711015/33554432:ℚ) (9143351563560,9143351563569) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (8134873/33554432:ℚ) (1058316289294,1058316289312) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw37,pw73,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (1279167/8388608:ℚ) (507530121615,507530121628) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (8094911/8388608:ℚ) (9450792598134,9450792598141) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7633729/8388608:ℚ) (8611737314075,8611737314087) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (2327743/8388608:ℚ) (1310884436820,1310884436841) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw55,pw73,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw82.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001010010 : Fin 3 → ℚ := ![(84019/524288:ℚ), (2169633/8388608:ℚ), (-126179/262144:ℚ)]

private def mixed_0001010010 : ℚ := (13505/65536:ℚ)

private def form_0001010010 : CornerBilinear := cornerBilinearOf 1 shift_0001010010 mixed_0001010010

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010010) (cross:=mixed_0001010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010010) (ps:=profiles) box_0001010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw20,pw31,pw83] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0001010011 : RayRectangle := box_000101001.half true true

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_omitted (r:=box_0001010011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 true check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw84 := cornerPower qLo qHi (427267/4194304:ℚ) (267780976462,267780976472) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (4097283/4194304:ℚ) (9635861115506,9635861115512) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (3767037/4194304:ℚ) (8434233496920,8434233496932) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (951555/4194304:ℚ) (952633684408,952633684426) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1672437/33554432:ℚ) (86247127907,86247127912) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (31032565/33554432:ℚ) (8835247241342,8835247241352) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (27687691/33554432:ℚ) (7374185084162,7374185084180) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (10061045/33554432:ℚ) (1482160851216,1482160851238) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw92.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00010101 : Fin 3 → ℚ := ![(229519/1048576:ℚ), (1321915/4194304:ℚ), (-590647/2097152:ℚ)]

private def mixed_00010101 : ℚ := (107585/262144:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw20,pw19,pw94] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_omitted (r:=box_000101100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101 : RayRectangle := box_00010110.half true true

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_omitted (r:=box_000101101) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def pw95 := cornerPower qLo qHi (1791897/33554432:ℚ) (96213344031,96213344037) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (33249177/33554432:ℚ) (9856195222027,9856195222031) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (29665383/33554432:ℚ) (8226301339732,8226301339746) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (5986201/33554432:ℚ) (650877556557,650877556572) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw55,pw47,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (57793/8388608:ℚ) (3746319633,3746319636) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (7922113/8388608:ℚ) (9133042464494,9133042464503) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (6757951/8388608:ℚ) (7099240097523,7099240097543) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (2154945/8388608:ℚ) (1160032091194,1160032091214) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw103.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_000101110 : Fin 3 → ℚ := ![(721401/2097152:ℚ), (7312617/16777216:ℚ), (717155/1048576:ℚ)]

private def mixed_000101110 : ℚ := (92487/65536:ℚ)

private def form_000101110 : CornerBilinear := cornerBilinearOf 1 shift_000101110 mixed_000101110

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110) (cross:=mixed_000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110) (ps:=profiles) box_000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw20,pw104,pw105] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_omitted (r:=box_0001011110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011111 : RayRectangle := box_000101111.half false true

private def box_00010111110 : RayRectangle := box_0001011111.half true false

private theorem check_00010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110 :=
  adaptiveCornerCheck_omitted (r:=box_00010111110) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(1223172958066,1223172958086),
    (5064145854069,5064145854135),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111111 : RayRectangle := box_0001011111.half true true

private theorem check_00010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111 :=
  adaptiveCornerCheck_omitted (r:=box_00010111111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_split box_0001011111 true check_00010111110 check_00010111111

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 false check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 true check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw106 := cornerPower qLo qHi (285825/8388608:ℚ) (47198193659,47198193663) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (6577281/8388608:ℚ) (6800784418469,6800784418490) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (6005631/8388608:ℚ) (5888062375857,5888062375881) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (4480129/8388608:ℚ) (3700472624683,3700472624711) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw106,pw107,pw108,pw109]⟩

private def shift_000110 : Fin 3 → ℚ := ![(43135/262144:ℚ), (4120817/16777216:ℚ), (-1880503/4194304:ℚ)]

private def mixed_000110 : ℚ := (179151/524288:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt12 pt5 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw104,pw104,pw16] (by decide +kernel) (gx:=gap2Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw110 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw111 := cornerPower qLo qHi (225289/8388608:ℚ) (32367063319,32367063323) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (8163319/8388608:ℚ) (9577690051067,9577690051073) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (6516745/8388608:ℚ) (6701844133808,6701844133829) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1871863/8388608:ℚ) (927962274453,927962274470) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw110,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (4534439/33554432:ℚ) (419091512883,419091512894) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (29019993/33554432:ℚ) (7944453219122,7944453219137) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (21311655/33554432:ℚ) (4870258800302,4870258800329) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (12242777/33554432:ℚ) (2022984451762,2022984451787) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw110,![pw115,pw116,pw117,pw118]⟩

private def gap11Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_000111 : Fin 3 → ℚ := ![(561021/4194304:ℚ), (4976211/16777216:ℚ), (-1025109/4194304:ℚ)]

private def mixed_000111 : ℚ := (229163/1048576:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 1 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw20,pw30,pw66] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_omitted (r:=box_001000000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001 : RayRectangle := box_00100000.half true true

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_omitted (r:=box_001000001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def pw120 := cornerPower qLo qHi (346447/8388608:ℚ) (64021780040,64021780045) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (9090737/8388608:ℚ) (11358729632120,11358729632132) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (7686479/8388608:ℚ) (8706245954243,8706245954255) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw120,pw121,pw122,pw120]⟩

private def pw123 := cornerPower qLo qHi (1162147/8388608:ℚ) (435935751388,435935751400) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (9323613/8388608:ℚ) (11823357065053,11823357065069) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7453603/8388608:ℚ) (8291897987228,8291897987242) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw123,pw124,pw125,pw123]⟩

private def pw126 := cornerPower qLo qHi (3096791/33554432:ℚ) (228992143774,228992143783) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (34651945/33554432:ℚ) (10523353747790,10523353747797) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (28262615/33554432:ℚ) (7618347522320,7618347522337) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1097513/33554432:ℚ) (44237589360,44237589365) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (6522387/33554432:ℚ) (745671423998,745671424014) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (35420653/33554432:ℚ) (10895751590537,10895751590546) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (27493907/33554432:ℚ) (7292550647161,7292550647179) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2328083/33554432:ℚ) (145687547536,145687547543) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw55,pw17,![pw130,pw131,pw132,pw133]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw92.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_00100010 : Fin 3 → ℚ := ![(548945/2097152:ℚ), (1567143/4194304:ℚ), (-154251/131072:ℚ)]

private def mixed_00100010 : ℚ := (-40699/65536:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw134,pw19,pw119] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_00100011 : RayRectangle := box_0010001.half false true

private theorem check_00100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_omitted (r:=box_00100011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def pw135 := cornerPower qLo qHi (5861433/16777216:ℚ) (1888522322182,1888522322206) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (19304391/16777216:ℚ) (12490551285900,12490551285921) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (14250041/16777216:ℚ) (7720050909894,7720050909911) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw135,pw136,pw137,pw135]⟩

private def pw138 := cornerPower qLo qHi (13727323/33554432:ℚ) (2425350748376,2425350748402) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (36604325/33554432:ℚ) (11478466293214,11478466293228) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (26310235/33554432:ℚ) (6801239606710,6801239606731) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (9533019/33554432:ℚ) (1360777728841,1360777728862) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw138,pw139,pw140,pw141]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw64.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010010 : Fin 3 → ℚ := ![(354011/2097152:ℚ), (2628889/8388608:ℚ), (-1962619/2097152:ℚ)]

private def mixed_0010010 : ℚ := (-65329/262144:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 1 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw142,pw104,pw48] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0010011 : RayRectangle := box_001001.half false true

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def box_001010000 : RayRectangle := box_00101000.half true false

private def box_0010100000 : RayRectangle := box_001010000.half false false

private theorem check_0010100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000 :=
  adaptiveCornerCheck_omitted (r:=box_0010100000) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010100001 : RayRectangle := box_001010000.half false true

private def pw143 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw144 := cornerPower qLo qHi (1745085/33554432:ℚ) (92260086284,92260086290) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (31809347/33554432:ℚ) (9188329826134,9188329826142) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (24813757/33554432:ℚ) (6198391283563,6198391283586) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (8740675/33554432:ℚ) (1185924688620,1185924688640) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw143,pw110,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (211681/2097152:ℚ) (263912353158,263912353168) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2016543/2097152:ℚ) (9397668034251,9397668034258) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1522401/2097152:ℚ) (6019083546280,6019083546304) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (443679/2097152:ℚ) (852797766378,852797766395) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw143,pw47,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw153 := cornerPower qLo qHi (1321295/16777216:ℚ) (178092251014,178092251022) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (15455921/16777216:ℚ) (8780832652639,8780832652650) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (11807055/16777216:ℚ) (5730191034009,5730191034033) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (4970161/16777216:ℚ) (1454072136249,1454072136271) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw152,pw110,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (4335183/33554432:ℚ) (390280213083,390280213095) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (31316401/33554432:ℚ) (8963671270745,8963671270754) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (23209551/33554432:ℚ) (5575376573951,5575376573976) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (8247729/33554432:ℚ) (1081681173598,1081681173617) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw152,pw47,![pw157,pw158,pw159,pw160]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw72.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw46.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw46 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010100001 : Fin 3 → ℚ := ![(151071/1048576:ℚ), (644947/2097152:ℚ), (-1151837/1048576:ℚ)]

private def mixed_0010100001 : ℚ := (-25391/32768:ℚ)

private def form_0010100001 : CornerBilinear := cornerBilinearOf 1 shift_0010100001 mixed_0010100001

private theorem check_0010100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100001) (cross:=mixed_0010100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100001) (ps:=profiles) box_0010100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw31,pw16,pw105] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_split box_001010000 false check_0010100000 check_0010100001

private def box_001010001 : RayRectangle := box_00101000.half true true

private theorem check_001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_omitted (r:=box_001010001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 true check_001010000 check_001010001

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def box_00101010 : RayRectangle := box_0010101.half true false

private def pw161 := cornerPower qLo qHi (1520169/8388608:ℚ) (667233652199,667233652214) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (7917015/8388608:ℚ) (9123728994697,9123728994705) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (5714473/8388608:ℚ) (5442081144510,5442081144536) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1625559/8388608:ℚ) (742023349099,742023349115) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw152,pw15,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (8086955/33554432:ℚ) (1048452747269,1048452747288) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (29661781/33554432:ℚ) (8224718263127,8224718263141) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (20669867/33554432:ℚ) (4639856385948,4639856385975) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (8690261/33554432:ℚ) (1175101669028,1175101669048) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw165,pw166,pw167,pw168]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_00101010 : Fin 3 → ℚ := ![(205303/2097152:ℚ), (4675381/16777216:ℚ), (-478271/524288:ℚ)]

private def mixed_00101010 : ℚ := (-57215/131072:ℚ)

private def form_00101010 : CornerBilinear := cornerBilinearOf 1 shift_00101010 mixed_00101010

private theorem check_00101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101010) (cross:=mixed_00101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101010) (ps:=profiles) box_00101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt21 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw31,pw169,pw48] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_00101011 : RayRectangle := box_0010101.half true true

private theorem check_00101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101011 :=
  adaptiveCornerCheck_omitted (r:=box_00101011) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_split box_0010101 true check_00101010 check_00101011

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw170 := cornerPower qLo qHi (13289221/16777216:ℚ) (6911455336816,6911455336837) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (20265211/16777216:ℚ) (13490139161682,13490139161712) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw170,pw171,pw170,pw170]⟩

private def pw172 := cornerPower qLo qHi (15764973/33554432:ℚ) (3020247234195,3020247234222) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (34566675/33554432:ℚ) (10482340041596,10482340041602) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (24153581/33554432:ℚ) (5939057058307,5939057058330) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (7376365/33554432:ℚ) (906235966739,906235966757) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (966555/1048576:ℚ) (8788901155470,8788901155481) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1130597/1048576:ℚ) (11267843839296,11267843839308) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (704411/1048576:ℚ) (5323043695380,5323043695405) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw176,pw177,pw178,pw178]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00110 : Fin 3 → ℚ := ![(14419/131072:ℚ), (2489171/8388608:ℚ), (-1925953/2097152:ℚ)]

private def mixed_00110 : ℚ := (-309211/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw179,pw30,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_omitted (r:=box_001110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_omitted (r:=box_001111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw180 := cornerPower qLo qHi (18801515/33554432:ℚ) (3992928331480,3992928331507) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (23141525/33554432:ℚ) (5549498688592,5549498688617) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (43967339/33554432:ℚ) (15347702015905,15347702015952) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw180,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (8854251/33554432:ℚ) (1210441396921,1210441396942) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (24700181/33554432:ℚ) (6153484715722,6153484715745) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (17242859/33554432:ℚ) (3481151852472,3481151852499) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (16311573/33554432:ℚ) (3187895535199,3187895535226) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw17,pw110,![pw183,pw184,pw185,pw186]⟩

private def gap20Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw187 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw188 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw189 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_0100 : Fin 3 → ℚ := ![(-31377/1048576:ℚ), (3603153/16777216:ℚ), (-11333727/16777216:ℚ)]

private def mixed_0100 : ℚ := (-455177/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 1 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt21 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw187,pw30,pw188,pw189] (by decide +kernel) (gx:=gap6Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def pw190 := cornerPower qLo qHi (3737331/8388608:ℚ) (2776353441622,2776353441649) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (4651277/8388608:ℚ) (3927019481164,3927019481192) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (12125939/8388608:ℚ) (17932233414369,17932233414442) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw110,pw0,![pw190,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (1639993/4194304:ℚ) (2257479967340,2257479967366) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2554311/4194304:ℚ) (4556391775369,4556391775396) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw110,pw110,![pw193,pw194,pw193,pw194]⟩

private def pw195 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-71389/4194304:ℚ), (457159/2097152:ℚ), (-2823013/4194304:ℚ)]

private def mixed_0101 : ℚ := (-206751/2097152:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw16,pw169,pw195] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw196 := cornerPower qLo qHi (11738509/33554432:ℚ) (1892518058250,1892518058274) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (30204531/33554432:ℚ) (8464521410437,8464521410450) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (20127117/33554432:ℚ) (4448243325613,4448243325640) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (5038707/33554432:ℚ) (495328231113,495328231126) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (2000641/4194304:ℚ) (3093493679242,3093493679270) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (3242239/4194304:ℚ) (6649325750710,6649325750731) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1145087/4194304:ℚ) (1277509656477,1277509656497) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw200,pw201,pw200,pw202]⟩

private def gap21Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_011000 : Fin 3 → ℚ := ![(-31377/1048576:ℚ), (3603153/16777216:ℚ), (-725845/1048576:ℚ)]

private def mixed_011000 : ℚ := (53193/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 1 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt41 pt38 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw104,pw203,pw18] (by decide +kernel) (gx:=gap6Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw204 := cornerPower qLo qHi (9603077/16777216:ℚ) (4129985748951,4129985748978) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (15562747/16777216:ℚ) (8877218437193,8877218437203) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1214469/16777216:ℚ) (155816779537,155816779545) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw204,pw205,pw204,pw206]⟩

private def pw207 := cornerPower qLo qHi (5903767/8388608:ℚ) (5730559491315,5730559491339) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (6679145/8388608:ℚ) (6968475880367,6968475880387) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (3806615/8388608:ℚ) (2858371144913,2858371144941) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (387689/8388608:ℚ) (76515230570,76515230576) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_011001 : Fin 3 → ℚ := ![(17495/1048576:ℚ), (532213/2097152:ℚ), (-3557931/4194304:ℚ)]

private def mixed_011001 : ℚ := (-142295/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 1 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt42 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw19,pw72,pw211] (by decide +kernel) (gx:=gap6Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw212 := cornerPower qLo qHi (39093361/33554432:ℚ) (12739934769870,12739934769893) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (28015503/33554432:ℚ) (7513042793238,7513042793256) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (13927537/33554432:ℚ) (2481655770212,2481655770238) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw212,pw213,pw214,pw214]⟩

private def pw215 := cornerPower qLo qHi (43821233/33554432:ℚ) (15266945473800,15266945473846) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (23287631/33554432:ℚ) (5605133850209,5605133850234) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (10266801/33554432:ℚ) (1530489702322,1530489702344) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw110,pw0,![pw215,pw216,pw217,pw217]⟩

private def gap22Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0111 : Fin 3 → ℚ := ![(-71389/4194304:ℚ), (457159/2097152:ℚ), (-13924073/16777216:ℚ)]

private def mixed_0111 : ℚ := (-462179/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt45 pt40 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw188,pw50,pw72] (by decide +kernel) (gx:=gap11Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw218 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw219 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw218,pw218,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw220,pw221,pw221,pw221]⟩

private def gap23Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw222 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw223 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-422141/4194304:ℚ), (4682523/33554432:ℚ), (-25216125/33554432:ℚ)]

private def mixed_1 : ℚ := (-3490451/16777216:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw169,pw66,pw223] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)], ![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)], ![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10100010Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10100011Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)]⟩,
  ⟨![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1936897853/4194304000:ℚ), (732679081/1677721600:ℚ), (851416889/8388608000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)],![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)],![(1936897853/4194304000:ℚ), (1868004649/4194304000:ℚ), (194700749/2097152000:ℚ)]⟩,
  ⟨![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)]⟩,
  ⟨![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(1972790847/4194304000:ℚ), (732844381/1677721600:ℚ), (778804401/8388608000:ℚ)]⟩,
  ⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩,
  ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3945829549/8388608000:ℚ), (3736376623/8388608000:ℚ), (176600457/2097152000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (6249529/16777216:ℚ) (2090513605263,2090513605288) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (18916295/16777216:ℚ) (12094897566619,12094897566637) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (14638137/16777216:ℚ) (8055939406856,8055939406871) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (20134121/33554432:ℚ) (4450696996396,4450696996423) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (30197527/33554432:ℚ) (8461410654180,8461410654193) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (36911337/33554432:ℚ) (11631430088480,11631430088495) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1339131/8388608:ℚ) (545752766772,545752766786) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (7049477/8388608:ℚ) (7590720906630,7590720906647) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (5533435/8388608:ℚ) (5171363457227,5171363457253) (by decide +kernel)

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

private def shift_0000 : Fin 3 → ℚ := ![(30855/1048576:ℚ), (1526145/8388608:ℚ), (-3054459/4194304:ℚ)]

private def mixed_0000 : ℚ := (280071/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (329625/2097152:ℚ) (532486565916,532486565930) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (2291815/2097152:ℚ) (11510647317740,11510647317753) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (1902489/2097152:ℚ) (8569269384271,8569269384282) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (8751589/33554432:ℚ) (1188272556363,1188272556383) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33191451/33554432:ℚ) (9829087176151,9829087176155) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (25528805/33554432:ℚ) (6483868436423,6483868436445) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (17140197/33554432:ℚ) (3448358573873,3448358573900) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1822699/33554432:ℚ) (98847812737,98847812743) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (31731733/33554432:ℚ) (9152821456506,9152821456515) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (26988523/33554432:ℚ) (7081232754336,7081232754355) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (10211307/33554432:ℚ) (1517398707617,1517398707639) (by decide +kernel)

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

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100 : Fin 3 → ℚ := ![(1102813/8388608:ℚ), (1039171/4194304:ℚ), (-923041/2097152:ℚ)]

private def mixed_000100 : ℚ := (37021/131072:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw38 := cornerPower qLo qHi (1883199/33554432:ℚ) (104098345849,104098345856) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (35865537/33554432:ℚ) (11113450446159,11113450446170) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (31243327/33554432:ℚ) (8930542955193,8930542955203) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower qLo qHi (843941/33554432:ℚ) (29170982455,29170982459) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (30204069/33554432:ℚ) (8464316204777,8464316204790) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (28516187/33554432:ℚ) (7726966441059,7726966441075) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (7544667/33554432:ℚ) (939226301875,939226301893) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw46.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_0001010 : Fin 3 → ℚ := ![(3628849/8388608:ℚ), (2191325/4194304:ℚ), (1602995/2097152:ℚ)]

private def mixed_0001010 : ℚ := (724161/524288:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw48,pw36,pw49] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def pw50 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw51 := cornerPower qLo qHi (47703/2097152:ℚ) (24875575160,24875575164) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2144855/2097152:ℚ) (10362915554149,10362915554154) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2049449/2097152:ℚ) (9641881665269,9641881665274) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw50,![pw51,pw52,pw53,pw51]⟩

private def pw54 := cornerPower qLo qHi (4092677/33554432:ℚ) (356248076224,356248076235) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (29258501/33554432:ℚ) (8048189383809,8048189383824) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (29461755/33554432:ℚ) (8136983640538,8136983640552) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (4295931/33554432:ℚ) (384694266188,384694266199) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw22,pw50,![pw54,pw55,pw56,pw57]⟩

private def gap4Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0001011 : Fin 3 → ℚ := ![(674063/4194304:ℚ), (864875/4194304:ℚ), (-2958451/2097152:ℚ)]

private def mixed_0001011 : ℚ := (-602289/524288:ℚ)

private def form_0001011 : CornerBilinear := cornerBilinearOf 0 shift_0001011 mixed_0001011

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011) (cross:=mixed_0001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011) (ps:=profiles) box_0001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw48,pw58,pw33] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw59 := cornerPower qLo qHi (7684369/33554432:ℚ) (966939811366,966939811384) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (24461585/33554432:ℚ) (6059539914531,6059539914554) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (25870063/33554432:ℚ) (6621778864033,6621778864054) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (9092847/33554432:ℚ) (1262545392048,1262545392068) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw50,![pw59,pw60,pw61,pw62]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(1909463/16777216:ℚ), (150653/1048576:ℚ), (-5045539/8388608:ℚ)]

private def mixed_00011 : ℚ := (-196627/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt10 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw58,pw64,pw65] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw66 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw67 := cornerPower qLo qHi (1525015/33554432:ℚ) (74512002748,74512002753) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (34030871/33554432:ℚ) (10225981432292,10225981432297) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (33077993/33554432:ℚ) (9775887812279,9775887812283) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw67,pw68,pw69,pw67]⟩

private def pw70 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw71 := cornerPower qLo qHi (48269/1048576:ℚ) (76034996335,76034996340) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (1031309/1048576:ℚ) (9740262654451,9740262654456) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1000307/1048576:ℚ) (9280282527744,9280282527752) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (17267/1048576:ℚ) (14907498766,14907498769) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw70,pw50,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (36085/524288:ℚ) (143842790167,143842790174) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (511221/524288:ℚ) (9607864247713,9607864247718) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (504587/524288:ℚ) (9411003938827,9411003938834) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (3317/524288:ℚ) (3272997752,3272997756) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw66,![pw75,pw76,pw77,pw78]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw36.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := 4*(pw79.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw82 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def shift_00100000000 : Fin 3 → ℚ := ![(219513/1048576:ℚ), (16701/65536:ℚ), (-286519/524288:ℚ)]

private def mixed_00100000000 : ℚ := (-3065/32768:ℚ)

private def form_00100000000 : CornerBilinear := cornerBilinearOf 0 shift_00100000000 mixed_00100000000

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000000) (cross:=mixed_00100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000000) (ps:=profiles) box_00100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw81,pw58,pw82] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private def pw83 := cornerPower qLo qHi (2330913/33554432:ℚ) (145968338905,145968338912) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (33788193/33554432:ℚ) (10110643098123,10110643098127) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33320671/33554432:ℚ) (9889806881011,9889806881014) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw83,pw84,pw85,pw83]⟩

private def pw86 := cornerPower qLo qHi (1571857/16777216:ℚ) (234515841074,234515841083) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16251921/16777216:ℚ) (9508312276046,9508312276052) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16253935/16777216:ℚ) (9510179915037,9510179915044) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (523281/16777216:ℚ) (41027056501,41027056506) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw70,pw45,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw90.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000001 : Fin 3 → ℚ := ![(3961315/16777216:ℚ), (292527/1048576:ℚ), (-367813/262144:ℚ)]

private def mixed_00100000001 : ℚ := (-3547/4096:ℚ)

private def form_00100000001 : CornerBilinear := cornerBilinearOf 0 shift_00100000001 mixed_00100000001

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000001) (cross:=mixed_00100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000001) (ps:=profiles) box_00100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw81,pw58,pw80] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def pw91 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw92 := cornerPower qLo qHi (1188093/16777216:ℚ) (150487361250,150487361257) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (15868157/16777216:ℚ) (9154915852603,9154915852611) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (15589123/16777216:ℚ) (8901076421674,8901076421684) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (909059/16777216:ℚ) (98454342474,98454342480) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw91,pw50,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (4003409/33554432:ℚ) (344011161927,344011161938) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (31266385/33554432:ℚ) (8940991479102,8940991479112) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (31648175/33554432:ℚ) (9114650460579,9114650460587) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (190895/33554432:ℚ) (2765858594,2765858597) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw91,pw45,![pw96,pw97,pw98,pw99]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw17.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001 : Fin 3 → ℚ := ![(1379469/8388608:ℚ), (108499/524288:ℚ), (-972285/1048576:ℚ)]

private def mixed_0010000001 : ℚ := (-28117/65536:ℚ)

private def form_0010000001 : CornerBilinear := cornerBilinearOf 0 shift_0010000001 mixed_0010000001

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001) (cross:=mixed_0010000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001) (ps:=profiles) box_0010000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw58,pw58,pw82] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def pw100 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (683539/8388608:ℚ) (187971570729,187971570737) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (8285715/8388608:ℚ) (9806290278857,9806290278861) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (8229357/8388608:ℚ) (9700782701140,9700782701145) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (421395/8388608:ℚ) (87323851850,87323851856) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw100,pw45,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (554621/4194304:ℚ) (404903145937,404903145949) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4093565/4194304:ℚ) (9622006079696,9622006079702) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (4163971/4194304:ℚ) (9885618988796,9885618988800) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (423549/4194304:ℚ) (264097137234,264097137244) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw100,pw31,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (2431673/16777216:ℚ) (468284861700,468284861712) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (16063161/16777216:ℚ) (9333871717161,9333871717169) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (16442695/16777216:ℚ) (9685822356205,9685822356210) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (1383097/16777216:ℚ) (191474543375,191474543383) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw70,pw31,![pw109,pw110,pw111,pw112]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw36.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw82.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00100000101 : Fin 3 → ℚ := ![(1785497/8388608:ℚ), (65775/262144:ℚ), (-146957/131072:ℚ)]

private def mixed_00100000101 : ℚ := (-4205/8192:ℚ)

private def form_00100000101 : CornerBilinear := cornerBilinearOf 0 shift_00100000101 mixed_00100000101

private theorem check_00100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000101) (cross:=mixed_00100000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000101) (ps:=profiles) box_00100000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt16 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw58,pw58,pw46] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def pw114 := cornerPower qLo qHi (2863441/16777216:ℚ) (606758147934,606758147948) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (15446353/16777216:ℚ) (8772218703132,8772218703143) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (16010927/16777216:ℚ) (9285811065293,9285811065300) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (766289/16777216:ℚ) (75098538204,75098538210) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw91,pw31,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010000011 : Fin 3 → ℚ := ![(628831/4194304:ℚ), (96361/524288:ℚ), (-728671/1048576:ℚ)]

private def mixed_0010000011 : ℚ := (-3841/65536:ℚ)

private def form_0010000011 : CornerBilinear := cornerBilinearOf 0 shift_0010000011 mixed_0010000011

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011) (cross:=mixed_0010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011) (ps:=profiles) box_0010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw118,pw58,pw80] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw119 := cornerPower qLo qHi (7550577/33554432:ℚ) (940392671287,940392671305) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (28522097/33554432:ℚ) (7729504784419,7729504784436) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (30198159/33554432:ℚ) (8461691333311,8461691333323) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (838031/33554432:ℚ) (28847869671,28847869676) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw119,pw120,pw121,pw122]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001 : Fin 3 → ℚ := ![(2385593/16777216:ℚ), (380661/2097152:ℚ), (-500993/524288:ℚ)]

private def mixed_00100001 : ℚ := (-26801/65536:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt22 pt10 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw118,pw118,pw113] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def pw123 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw124 := cornerPower qLo qHi (3313907/16777216:ℚ) (764864985888,764864985905) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (15896819/16777216:ℚ) (9181138870408,9181138870417) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (16609037/16777216:ℚ) (9841585874727,9841585874731) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2265331/16777216:ℚ) (418538359658,418538359670) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw70,pw123,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (7511249/33554432:ℚ) (932641142719,932641142737) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (30579921/33554432:ℚ) (8631863475000,8631863475012) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (32334639/33554432:ℚ) (9429981293844,9429981293850) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (3316945/33554432:ℚ) (255325544928,255325544937) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw91,pw123,![pw128,pw129,pw130,pw131]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001010 : Fin 3 → ℚ := ![(192921/1048576:ℚ), (112419/524288:ℚ), (-1014377/1048576:ℚ)]

private def mixed_0010001010 : ℚ := (-19899/65536:ℚ)

private def form_0010001010 : CornerBilinear := cornerBilinearOf 0 shift_0010001010 mixed_0010001010

private theorem check_0010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001010) (cross:=mixed_0010001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001010) (ps:=profiles) box_0010001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw118,pw58,pw113] (by decide +kernel) (gx:=gap10Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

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

private def pw132 := cornerPower qLo qHi (9321411/33554432:ℚ) (1313214617743,1313214617764) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (30292931/33554432:ℚ) (8503819642995,8503819643007) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (32621629/33554432:ℚ) (9562981753237,9562981753243) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (5127107/33554432:ℚ) (509172266511,509172266524) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw91,pw13,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (2786093/8388608:ℚ) (1742960316273,1742960316297) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (6980397/8388608:ℚ) (7473163709373,7473163709391) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (7699667/8388608:ℚ) (8729933455429,8729933455440) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (688941/8388608:ℚ) (190331527534,190331527542) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw136,pw137,pw138,pw139]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100011 : Fin 3 → ℚ := ![(468465/4194304:ℚ), (272723/2097152:ℚ), (-1492239/2097152:ℚ)]

private def mixed_00100011 : ℚ := (367/131072:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw36,pw58,pw113] (by decide +kernel) (gx:=gap14Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def box_0010010 : RayRectangle := box_001001.half false false

private def box_00100100 : RayRectangle := box_0010010.half true false

private def box_001001000 : RayRectangle := box_00100100.half false false

private def box_0010010000 : RayRectangle := box_001001000.half true false

private theorem check_0010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(1111111111109,1111111111128),
    (3756064194031,3756064194101),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010001 : RayRectangle := box_001001000.half true true

private theorem check_0010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 true check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half false true

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 false check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half true true

private def box_001001010 : RayRectangle := box_00100101.half false false

private def box_0010010100 : RayRectangle := box_001001010.half false false

private theorem check_0010010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010100 :=
  adaptiveCornerCheck_omitted (r:=box_0010010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2546421912146,2546421912172),
    (5354505562457,5354505562521),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010101 : RayRectangle := box_001001010.half false true

private theorem check_0010010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010101 :=
  adaptiveCornerCheck_omitted (r:=box_0010010101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2254005459782,2254005459808),
    (5064145854069,5064145854135),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_split box_001001010 false check_0010010100 check_0010010101

private def box_001001011 : RayRectangle := box_00100101.half false true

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
  adaptiveCornerCheck_split box_00100101 false check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 true check_00100100 check_00100101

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

private def pw141 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw142 := cornerPower qLo qHi (5114399/16777216:ℚ) (1521520342151,1521520342173) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (14551583/16777216:ℚ) (7980571895409,7980571895424) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15857121/16777216:ℚ) (9144826339890,9144826339899) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1968671/16777216:ℚ) (335056689203,335056689214) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw141,pw13,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (8834527/16777216:ℚ) (3618511391004,3618511391032) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (14077407/16777216:ℚ) (7572342505619,7572342505636) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (16331297/16777216:ℚ) (9582022285617,9582022285622) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (5688799/16777216:ℚ) (1801126484652,1801126484676) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw141,pw3,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (9309867/16777216:ℚ) (3931913608391,3931913608419) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (13504171/16777216:ℚ) (7089476483987,7089476484006) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (15855957/16777216:ℚ) (9143762408139,9143762408147) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (5115563/16777216:ℚ) (1522069230530,1522069230552) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw150,pw151,pw152,pw153]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw154 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00100111 : Fin 3 → ℚ := ![(1271295/8388608:ℚ), (42027/262144:ℚ), (-1851165/2097152:ℚ)]

private def mixed_00100111 : ℚ := (-17553/131072:ℚ)

private def form_00100111 : CornerBilinear := cornerBilinearOf 0 shift_00100111 mixed_00100111

private theorem check_00100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100111) (cross:=mixed_00100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100111) (ps:=profiles) box_00100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw17,pw58,pw140] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw155 := cornerPower qLo qHi (7486673/16777216:ℚ) (2783427772552,2783427772579) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (11680977/16777216:ℚ) (5633513558618,5633513558643) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (13484847/16777216:ℚ) (7073404095605,7073404095625) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (901935/16777216:ℚ) (97234263220,97234263226) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw155,pw156,pw157,pw158]⟩

private def gap20Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(1909463/16777216:ℚ), (150653/1048576:ℚ), (-3569237/4194304:ℚ)]

private def mixed_001010 : ℚ := (-118641/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt27 pt11 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw17,pw36,pw63] (by decide +kernel) (gx:=gap5Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw160 := cornerPower qLo qHi (22481015/33554432:ℚ) (5300552862681,5300552862706) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (27850633/33554432:ℚ) (7443086097556,7443086097574) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (5703799/33554432:ℚ) (602886498261,602886498276) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw160,pw160,pw161,pw162]⟩

private def shift_001011 : Fin 3 → ℚ := ![(1718205/16777216:ℚ), (397637/4194304:ℚ), (-3377979/4194304:ℚ)]

private def mixed_001011 : ℚ := (-32307/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw15,pw118,pw49] (by decide +kernel) (gx:=gap5Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

private theorem check_0011000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000000 :=
  adaptiveCornerCheck_omitted (r:=box_0011000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3842044763828,3842044763856),
    (6419674209098,6419674209153),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw163 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw164 := cornerPower qLo qHi (19570335/33554432:ℚ) (4254793079834,4254793079862) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (32153247/33554432:ℚ) (9346273438125,9346273438132) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (34955617/33554432:ℚ) (10669895268214,10669895268221) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw163,![pw164,pw165,pw166,pw164]⟩

private def pw167 := cornerPower qLo qHi (11673807/16777216:ℚ) (5628033813738,5628033813762) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (15868111/16777216:ℚ) (9154873789207,9154873789216) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (17686321/16777216:ℚ) (10872353084284,10872353084293) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw167,pw168,pw169,pw167]⟩

private def pw170 := cornerPower qLo qHi (20490015/33554432:ℚ) (4576031047841,4576031047868) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (30975775/33554432:ℚ) (8809634308033,8809634308043) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (34035937/33554432:ℚ) (10228394308386,10228394308390) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (18392863/33554432:ℚ) (3856252034057,3856252034085) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw70,pw163,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (24278727/33554432:ℚ) (5987903069525,5987903069549) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (30570183/33554432:ℚ) (8627507187721,8627507187733) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (34441529/33554432:ℚ) (10422253632486,10422253632492) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (22181575/33554432:ℚ) (5189088585177,5189088585202) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw70,pw22,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw178.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw180 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_001100001 : Fin 3 → ℚ := ![(573259/4194304:ℚ), (186061/1048576:ℚ), (-1863055/2097152:ℚ)]

private def mixed_001100001 : ℚ := (-11433/131072:ℚ)

private def form_001100001 : CornerBilinear := cornerBilinearOf 0 shift_001100001 mixed_001100001

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100001) (cross:=mixed_001100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100001) (ps:=profiles) box_001100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw118,pw179,pw180] (by decide +kernel) (gx:=gap7Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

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

private def pw181 := cornerPower qLo qHi (30972173/33554432:ℚ) (8808010690888,8808010690898) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (36136691/33554432:ℚ) (11246914667790,11246914667802) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw181,pw181,pw182,pw181]⟩

private def pw183 := cornerPower qLo qHi (15970457/16777216:ℚ) (9248637496166,9248637496173) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (14921881/16777216:ℚ) (8304839343946,8304839343959) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (17583975/16777216:ℚ) (10772803454637,10772803454646) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw183,pw184,pw185,pw184]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110010 : Fin 3 → ℚ := ![(3211615/16777216:ℚ), (230347/1048576:ℚ), (-4032303/4194304:ℚ)]

private def mixed_00110010 : ℚ := (-9407/65536:ℚ)

private def form_00110010 : CornerBilinear := cornerBilinearOf 0 shift_00110010 mixed_00110010

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110010) (cross:=mixed_00110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110010) (ps:=profiles) box_00110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw118,pw48,pw36] (by decide +kernel) (gx:=gap7Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw186 := cornerPower qLo qHi (10269321/16777216:ℚ) (4593255459751,4593255459778) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (12366473/16777216:ℚ) (6166427228064,6166427228087) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (14896503/16777216:ℚ) (8282464093134,8282464093148) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (3977865/16777216:ℚ) (1021616075452,1021616075470) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw163,pw3,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (8953299/8388608:ℚ) (11087755534040,11087755534051) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (5807571/8388608:ℚ) (5583272481353,5583272481378) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (7823917/8388608:ℚ) (8954267303593,8954267303602) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw163,pw0,![pw190,pw191,pw192,pw191]⟩

private def pw193 := cornerPower qLo qHi (37802101/33554432:ℚ) (12079452282480,12079452282499) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (21024885/33554432:ℚ) (4766798969238,4766798969265) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (29306763/33554432:ℚ) (8069240728801,8069240728816) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw193,pw194,pw195,pw194]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111 : Fin 3 → ℚ := ![(2033923/16777216:ℚ), (201311/2097152:ℚ), (-3559303/4194304:ℚ)]

private def mixed_001111 : ℚ := (-11633/262144:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt32 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw32,pw36,pw180] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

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

private def pw196 := cornerPower qLo qHi (6630363/16777216:ℚ) (2295993814913,2295993814939) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (10146853/16777216:ℚ) (4506738650690,4506738650717) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (23407579/16777216:ℚ) (16952883992317,16952883992381) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw196,pw197,pw196,pw198]⟩

private def pw199 := cornerPower qLo qHi (238909/524288:ℚ) (2877352100430,2877352100457) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (285379/524288:ℚ) (3813602948094,3813602948122) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw50,pw50,![pw199,pw199,pw200,pw200]⟩

private def gap25Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw201 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw202 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(23235/262144:ℚ), (782801/8388608:ℚ), (-5886843/8388608:ℚ)]

private def mixed_010 : ℚ := (-183103/2097152:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt11 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw178,pw64,pw201,pw202] (by decide +kernel) (gx:=gap6Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw203 := cornerPower qLo qHi (5712685/16777216:ℚ) (1813127520903,1813127520927) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (9906989/16777216:ℚ) (4339054529498,4339054529526) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (11064531/16777216:ℚ) (5169631238940,5169631238966) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (6870227/16777216:ℚ) (2429028877456,2429028877482) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw50,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (6591601/8388608:ℚ) (6824267279244,6824267279265) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (4494449/8388608:ℚ) (3719237009269,3719237009297) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (5991311/8388608:ℚ) (5865825555685,5865825555709) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (300145/8388608:ℚ) (51000632197,51000632201) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw207,pw208,pw209,pw210]⟩

private def gap26Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw211 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw212 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(1610845/16777216:ℚ), (453303/4194304:ℚ), (-3348407/4194304:ℚ)]

private def mixed_01100 : ℚ := (-36097/524288:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt32 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw211,pw32,pw15,pw212] (by decide +kernel) (gx:=gap2Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw213 := cornerPower qLo qHi (5231617/4194304:ℚ) (14194445143819,14194445143855) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (2085889/4194304:ℚ) (3305003848620,3305003848647) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3156991/4194304:ℚ) (6374365003122,6374365003145) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw213,pw214,pw215,pw214]⟩

private def pw216 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw217 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_01101 : Fin 3 → ℚ := ![(2177401/16777216:ℚ), (474361/4194304:ℚ), (-3631685/4194304:ℚ)]

private def mixed_01101 : ℚ := (-82723/1048576:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt41 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw216,pw65,pw17,pw217] (by decide +kernel) (gx:=gap2Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw218 := cornerPower qLo qHi (46018333/33554432:ℚ) (16497826282090,16497826282149) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (12463901/33554432:ℚ) (2081201477146,2081201477171) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (21090531/33554432:ℚ) (4790410096371,4790410096398) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw218,pw219,pw220,pw219]⟩

private def gap27Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw221 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw222 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(23235/262144:ℚ), (164749/2097152:ℚ), (-13950941/16777216:ℚ)]

private def mixed_0111 : ℚ := (-300591/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt43 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw221,pw222,pw201,pw154] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw223 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw224 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw223,pw223,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (8222183/4194304:ℚ) (29062147577618,29062147577829) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (166425/4194304:ℚ) (60085271892,60085271897) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw225,pw226,pw226,pw226]⟩

private def gap29Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw228 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(796825/33554432:ℚ), (254285/16777216:ℚ), (-25724627/33554432:ℚ)]

private def mixed_1 : ℚ := (-404525/2097152:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw178,pw217,pw228] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(1936897853/4194304000:ℚ), (732679081/1677721600:ℚ), (851416889/8388608000:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)], ![(1936897853/4194304000:ℚ), (1868004649/4194304000:ℚ), (194700749/2097152000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(1972790847/4194304000:ℚ), (732844381/1677721600:ℚ), (778804401/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3945829549/8388608000:ℚ), (3736376623/8388608000:ℚ), (176600457/2097152000:ℚ)]]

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


end HlawkaExplicitHighZeroBox10100011Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11100Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)]⟩,
  ⟨![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)]⟩,
  ⟨![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)]⟩,
  ⟨![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)]⟩,
  ⟨![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]⟩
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

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (729859/1048576:ℚ) (5631042462083,5631042462108) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1367293/1048576:ℚ) (15229492662122,15229492662168) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (4793223/16777216:ℚ) (1372885027935,1372885027956) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20372601/16777216:ℚ) (13603619401470,13603619401501) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13181831/16777216:ℚ) (6823142471345,6823142471366) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (8513803/16777216:ℚ) (3412525561319,3412525561347) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16652021/16777216:ℚ) (9881985277511,9881985277515) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16902411/16777216:ℚ) (10118530999010,10118530999014) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1823607/16777216:ℚ) (296777613722,296777613732) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (14953609/16777216:ℚ) (8332844582343,8332844582356) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (10212215/16777216:ℚ) (4552837710167,4552837710194) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(93341/1048576:ℚ), (1419013/4194304:ℚ), (-2301567/4194304:ℚ)]

private def mixed_0000 : ℚ := (194325/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw19 := cornerPower qLo qHi (1637783/16777216:ℚ) (250295582877,250295582886) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (19333737/16777216:ℚ) (12520659598718,12520659598740) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (14220695/16777216:ℚ) (7694867750442,7694867750458) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (1221731/33554432:ℚ) (52432032214,52432032219) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (26387555/33554432:ℚ) (6832946023614,6832946023634) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (23944093/33554432:ℚ) (5857622322628,5857622322653) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (15555485/33554432:ℚ) (2956884620777,2956884620804) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_00010 : Fin 3 → ℚ := ![(3815589/8388608:ℚ), (2666623/4194304:ℚ), (383647/2097152:ℚ)]

private def mixed_00010 : ℚ := (1441935/2097152:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def pw32 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw33 := cornerPower qLo qHi (40979/1048576:ℚ) (58655897921,58655897926) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (1089555/1048576:ℚ) (10626455517326,10626455517333) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1007597/1048576:ℚ) (9387705758388,9387705758395) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw33,pw34,pw35,pw33]⟩

private def pw36 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw37 := cornerPower qLo qHi (322217/16777216:ℚ) (19023859424,19023859428) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (16454999/16777216:ℚ) (9697312457121,9697312457126) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (12905129/16777216:ℚ) (6597532878874,6597532878895) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (4516521/16777216:ℚ) (1249409287785,1249409287806) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw36,pw13,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (518615/4194304:ℚ) (364038683866,364038683877) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (3664343/4194304:ℚ) (8072723907141,8072723907155) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3675689/4194304:ℚ) (8112377149994,8112377150008) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (529961/4194304:ℚ) (376742261075,376742261087) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw36,pw32,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000110 : Fin 3 → ℚ := ![(64305/262144:ℚ), (169589/524288:ℚ), (-609215/2097152:ℚ)]

private def mixed_000110 : ℚ := (-51615/262144:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 0 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half false true

private def pw50 := cornerPower qLo qHi (7298779/33554432:ℚ) (891174711065,891174711082) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (24075995/33554432:ℚ) (5908848505017,5908848505041) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (26255653/33554432:ℚ) (6778890091203,6778890091223) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (9478437/33554432:ℚ) (1348449613088,1348449613109) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw50,pw51,pw52,pw53]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_000111 : Fin 3 → ℚ := ![(3178719/16777216:ℚ), (1044445/4194304:ℚ), (-1112533/1048576:ℚ)]

private def mixed_000111 : ℚ := (-641847/524288:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 0 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw55,pw56,pw57] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def pw58 := cornerPower qLo qHi (2797873/8388608:ℚ) (1754655110868,1754655110892) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (5590735/8388608:ℚ) (5256495951079,5256495951105) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (11186481/8388608:ℚ) (15780690457565,15780690457617) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw58,pw59,pw58,pw60]⟩

private def pw61 := cornerPower qLo qHi (889845/2097152:ℚ) (2569767448858,2569767448885) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1207307/2097152:ℚ) (4167798089380,4167798089408) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw32,pw32,![pw61,pw61,pw62,pw62]⟩

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (1449867/8388608:ℚ), (-2162949/4194304:ℚ)]

private def mixed_001 : ℚ := (-1102627/8388608:ℚ)

private def form_001 : CornerBilinear := cornerBilinearOf 0 shift_001 mixed_001

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001) (cross:=mixed_001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001) (ps:=profiles) box_001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw55,pw17,pw64] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half false false

private def box_0100000 : RayRectangle := box_010000.half true false

private def box_01000000 : RayRectangle := box_0100000.half false false

private def box_010000000 : RayRectangle := box_01000000.half true false

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw66 := cornerPower qLo qHi (2677819/33554432:ℚ) (181869899360,181869899368) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (34135099/33554432:ℚ) (10275666287865,10275666287869) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (32973765/33554432:ℚ) (9727110277425,9727110277430) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw65,![pw66,pw67,pw68,pw66]⟩

private def pw69 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw70 := cornerPower qLo qHi (2673623/33554432:ℚ) (181418423066,181418423074) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (32033751/33554432:ℚ) (9291279676027,9291279676035) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (30880809/33554432:ℚ) (8766864916862,8766864916873) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1520681/33554432:ℚ) (74176652420,74176652425) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw69,pw32,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (1019833/8388608:ℚ) (354408710634,354408710645) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (7835577/8388608:ℚ) (8975427153587,8975427153597) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (7893063/8388608:ℚ) (9080018365393,9080018365401) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (28743/8388608:ℚ) (1238275612,1238275615) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw69,pw65,![pw74,pw75,pw76,pw77]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_010000000 : Fin 3 → ℚ := ![(570941/2097152:ℚ), (734857/2097152:ℚ), (-631659/1048576:ℚ)]

private def mixed_010000000 : ℚ := (-19609/65536:ℚ)

private def form_010000000 : CornerBilinear := cornerBilinearOf 0 shift_010000000 mixed_010000000

private theorem check_010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010000000) (cross:=mixed_010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010000000) (ps:=profiles) box_010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw79,pw55,pw80] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_010000001 : RayRectangle := box_01000000.half true true

private def box_0100000010 : RayRectangle := box_010000001.half false false

private def box_01000000100 : RayRectangle := box_0100000010.half true false

private def pw81 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw82 := cornerPower qLo qHi (1701905/16777216:ℚ) (266004328797,266004328807) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16906257/16777216:ℚ) (10122180436938,10122180436942) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16648175/16777216:ℚ) (9878368047008,9878368047012) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw81,![pw82,pw83,pw84,pw82]⟩

private def pw85 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw86 := cornerPower qLo qHi (3366589/33554432:ℚ) (261408783286,261408783295) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (32726717/33554432:ℚ) (9611854710771,9611854710777) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (32284995/33554432:ℚ) (9407044460084,9407044460091) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (1269437/33554432:ℚ) (55713882972,55713882976) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw85,pw65,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (1028581/8388608:ℚ) (359239187754,359239187765) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (8106469/8388608:ℚ) (9472188920229,9472188920235) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8146459/8388608:ℚ) (9546356611387,9546356611393) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (504293/8388608:ℚ) (116077956673,116077956680) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw85,pw81,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw94.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw96 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw96.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01000000100 : Fin 3 → ℚ := ![(5226867/16777216:ℚ), (201647/524288:ℚ), (-549607/524288:ℚ)]

private def mixed_01000000100 : ℚ := (-1359/2048:ℚ)

private def form_01000000100 : CornerBilinear := cornerBilinearOf 0 shift_01000000100 mixed_01000000100

private theorem check_01000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000000100) (cross:=mixed_01000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000000100) (ps:=profiles) box_01000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw55,pw46] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_01000000101 : RayRectangle := box_0100000010.half true true

private theorem check_01000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000101 :=
  adaptiveCornerCheck_omitted (r:=box_01000000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000010 :=
  adaptiveCornerCheck_split box_0100000010 true check_01000000100 check_01000000101

private def box_0100000011 : RayRectangle := box_010000001.half false true

private def pw97 := cornerPower qLo qHi (2439099/16777216:ℚ) (470553506252,470553506265) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16070587/16777216:ℚ) (9340711833161,9340711833168) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16435269/16777216:ℚ) (9678890012924,9678890012929) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1390523/16777216:ℚ) (193106517619,193106517627) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw85,pw26,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (5624883/33554432:ℚ) (589719372302,589719372316) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (30790707/33554432:ℚ) (8726357165016,8726357165027) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32123853/33554432:ℚ) (9332734793935,9332734793942) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1430579/33554432:ℚ) (67332397711,67332397716) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw69,pw26,![pw101,pw102,pw103,pw104]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw30.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw96.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_0100000011 : Fin 3 → ℚ := ![(4740221/16777216:ℚ), (369775/1048576:ℚ), (-972163/1048576:ℚ)]

private def mixed_0100000011 : ℚ := (-16971/32768:ℚ)

private def form_0100000011 : CornerBilinear := cornerBilinearOf 0 shift_0100000011 mixed_0100000011

private theorem check_0100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100000011) (cross:=mixed_0100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100000011) (ps:=profiles) box_0100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt14 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw55,pw55,pw80] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000001 :=
  adaptiveCornerCheck_split box_010000001 false check_0100000010 check_0100000011

private theorem check_01000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000 :=
  adaptiveCornerCheck_split box_01000000 true check_010000000 check_010000001

private def box_01000001 : RayRectangle := box_0100000.half false true

private def pw106 := cornerPower qLo qHi (7235111/33554432:ℚ) (878884989490,878884989507) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (28206631/33554432:ℚ) (7594443025935,7594443025952) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (30513625/33554432:ℚ) (8602222057371,8602222057383) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1153497/33554432:ℚ) (47867132830,47867132835) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw36,pw26,![pw106,pw107,pw108,pw109]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_01000001 : Fin 3 → ℚ := ![(1888257/8388608:ℚ), (621855/2097152:ℚ), (-1798625/2097152:ℚ)]

private def mixed_01000001 : ℚ := (-134931/262144:ℚ)

private def form_01000001 : CornerBilinear := cornerBilinearOf 0 shift_01000001 mixed_01000001

private theorem check_01000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000001) (cross:=mixed_01000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000001) (ps:=profiles) box_01000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt19 pt8 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw48,pw48,pw110] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_split box_0100000 false check_01000000 check_01000001

private def box_0100001 : RayRectangle := box_010000.half true true

private def box_01000010 : RayRectangle := box_0100001.half false false

private def box_010000100 : RayRectangle := box_01000010.half false false

private def box_0100001000 : RayRectangle := box_010000100.half true false

private theorem check_0100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001000 :=
  adaptiveCornerCheck_omitted (r:=box_0100001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(370370370368,370370370380),
    (1975308641971,1975308642033),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100001001 : RayRectangle := box_010000100.half true true

private theorem check_0100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001001 :=
  adaptiveCornerCheck_omitted (r:=box_0100001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000100 :=
  adaptiveCornerCheck_split box_010000100 true check_0100001000 check_0100001001

private def box_010000101 : RayRectangle := box_01000010.half false true

private def box_0100001010 : RayRectangle := box_010000101.half true false

private def pw111 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw112 := cornerPower qLo qHi (402763/2097152:ℚ) (731555078169,731555078185) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1975627/2097152:ℚ) (9097245540099,9097245540108) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (2087605/2097152:ℚ) (9927942863489,9927942863492) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (271691/2097152:ℚ) (391975706749,391975706761) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw85,pw111,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (902089/4194304:ℚ) (875345205145,875345205162) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (3785673/4194304:ℚ) (8500462000609,8500462000622) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (4078647/4194304:ℚ) (9566488548483,9566488548489) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (377801/4194304:ℚ) (220335903767,220335903775) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw69,pw111,![pw116,pw117,pw118,pw119]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100001010 : Fin 3 → ℚ := ![(4605333/16777216:ℚ), (353529/1048576:ℚ), (-904719/1048576:ℚ)]

private def mixed_0100001010 : ℚ := (-25819/65536:ℚ)

private def form_0100001010 : CornerBilinear := cornerBilinearOf 0 shift_0100001010 mixed_0100001010

private theorem check_0100001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100001010) (cross:=mixed_0100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100001010) (ps:=profiles) box_0100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt21 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw48,pw55,pw110] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0100001011 : RayRectangle := box_010000101.half true true

private def box_01000010110 : RayRectangle := box_0100001011.half false false

private theorem check_01000010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010110 :=
  adaptiveCornerCheck_omitted (r:=box_01000010110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(446386514298,446386514310),
    (2504042796019,2504042796085),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01000010111 : RayRectangle := box_0100001011.half false true

private theorem check_01000010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010111 :=
  adaptiveCornerCheck_omitted (r:=box_01000010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(299723761657,299723761667),
    (1975308641971,1975308642033),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001011 :=
  adaptiveCornerCheck_split box_0100001011 false check_01000010110 check_01000010111

private theorem check_010000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000101 :=
  adaptiveCornerCheck_split box_010000101 true check_0100001010 check_0100001011

private theorem check_01000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010 :=
  adaptiveCornerCheck_split box_01000010 false check_010000100 check_010000101

private def box_01000011 : RayRectangle := box_0100001.half false true

private def pw120 := cornerPower qLo qHi (1105435/4194304:ℚ) (1208108409581,1208108409601) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3726875/4194304:ℚ) (8292157182172,8292157182185) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4137445/4194304:ℚ) (9785992167186,9785992167191) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (581147/4194304:ℚ) (436023151867,436023151879) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw69,pw13,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (5233301/16777216:ℚ) (1577965286230,1577965286253) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (13621909/16777216:ℚ) (7187693472327,7187693472346) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (15738219/16777216:ℚ) (9036382528234,9036382528243) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1038997/16777216:ℚ) (121674038591,121674038597) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw36,pw13,![pw124,pw125,pw126,pw127]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01000011 : Fin 3 → ℚ := ![(398699/2097152:ℚ), (249909/1048576:ℚ), (-1211703/2097152:ℚ)]

private def mixed_01000011 : ℚ := (-6447/131072:ℚ)

private def form_01000011 : CornerBilinear := cornerBilinearOf 0 shift_01000011 mixed_01000011

private theorem check_01000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000011) (cross:=mixed_01000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000011) (ps:=profiles) box_01000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw94,pw55,pw110] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_split box_0100001 false check_01000010 check_01000011

private theorem check_010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 true check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half false true

private def pw128 := cornerPower qLo qHi (13965135/33554432:ℚ) (2492282352160,2492282352186) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (22353743/33554432:ℚ) (5253070006226,5253070006251) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (27977905/33554432:ℚ) (7497068169495,7497068169513) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (2812081/33554432:ℚ) (196533189566,196533189574) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw128,pw129,pw130,pw131]⟩

private def gap17Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_010001 : Fin 3 → ℚ := ![(3178719/16777216:ℚ), (1044445/4194304:ℚ), (-396175/524288:ℚ)]

private def mixed_010001 : ℚ := (-174337/524288:ℚ)

private def form_010001 : CornerBilinear := cornerBilinearOf 0 shift_010001 mixed_010001

private theorem check_010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001) (cross:=mixed_010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001) (ps:=profiles) box_010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt24 pt9 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw30,pw48,pw28] (by decide +kernel) (gx:=gap4Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_01000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 false check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half false false

private def box_0100100 : RayRectangle := box_010010.half false false

private def box_01001000 : RayRectangle := box_0100100.half true false

private def box_010010000 : RayRectangle := box_01001000.half false false

private theorem check_010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010000 :=
  adaptiveCornerCheck_omitted (r:=box_010010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1339159542896,1339159542917),
    (3756064194031,3756064194101),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010001 : RayRectangle := box_01001000.half false true

private theorem check_010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001 :=
  adaptiveCornerCheck_omitted (r:=box_010010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000 :=
  adaptiveCornerCheck_split box_01001000 false check_010010000 check_010010001

private def box_01001001 : RayRectangle := box_0100100.half true true

private def box_010010010 : RayRectangle := box_01001001.half false false

private theorem check_010010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010010 :=
  adaptiveCornerCheck_omitted (r:=box_010010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010011 : RayRectangle := box_01001001.half false true

private theorem check_010010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010011 :=
  adaptiveCornerCheck_omitted (r:=box_010010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001001 :=
  adaptiveCornerCheck_split box_01001001 false check_010010010 check_010010011

private theorem check_0100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100 :=
  adaptiveCornerCheck_split box_0100100 true check_01001000 check_01001001

private def box_0100101 : RayRectangle := box_010010.half false true

private def box_01001010 : RayRectangle := box_0100101.half true false

private def box_010010100 : RayRectangle := box_01001010.half false false

private def box_0100101000 : RayRectangle := box_010010100.half true false

private def box_01001010000 : RayRectangle := box_0100101000.half false false

private theorem check_01001010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010000 :=
  adaptiveCornerCheck_omitted (r:=box_01001010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(446386514298,446386514310),
    (2504042796019,2504042796085),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001010001 : RayRectangle := box_0100101000.half false true

private def pw133 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (9244807/33554432:ℚ) (1296150723270,1296150723291) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (29167751/33554432:ℚ) (8008660239822,8008660239837) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (32698233/33554432:ℚ) (9598598660508,9598598660513) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (4001927/33554432:ℚ) (343809342606,343809342617) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw133,pw13,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw139 := cornerPower qLo qHi (10907661/33554432:ℚ) (1684648729924,1684648729947) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (28733453/33554432:ℚ) (7820484187746,7820484187762) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (33132531/33554432:ℚ) (9801446855396,9801446855401) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (5664781/33554432:ℚ) (596362937407,596362937422) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw133,pw138,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw144 := cornerPower qLo qHi (603071/2097152:ℚ) (1387141856181,1387141856202) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1782719/2097152:ℚ) (7730109135875,7730109135892) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2018369/2097152:ℚ) (9411159134466,9411159134473) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (209855/2097152:ℚ) (260313209501,260313209510) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw143,pw13,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (1415013/4194304:ℚ) (1786722178682,1786722178706) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (3512165/4194304:ℚ) (7547848514126,7547848514143) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (4090011/4194304:ℚ) (9608769065226,9608769065231) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (628581/4194304:ℚ) (493761862219,493761862232) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw143,pw138,![pw148,pw149,pw150,pw151]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw17.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw27.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw152 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_01001010001 : Fin 3 → ℚ := ![(2071627/8388608:ℚ), (152415/524288:ℚ), (-208339/262144:ℚ)]

private def mixed_01001010001 : ℚ := (-4057/16384:ℚ)

private def form_01001010001 : CornerBilinear := cornerBilinearOf 0 shift_01001010001 mixed_01001010001

private theorem check_01001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001010001) (cross:=mixed_01001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001010001) (ps:=profiles) box_01001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw30,pw55,pw105] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_0100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101000 :=
  adaptiveCornerCheck_split box_0100101000 false check_01001010000 check_01001010001

private def box_0100101001 : RayRectangle := box_010010100.half true true

private theorem check_0100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101001 :=
  adaptiveCornerCheck_omitted (r:=box_0100101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010100 :=
  adaptiveCornerCheck_split box_010010100 true check_0100101000 check_0100101001

private def box_010010101 : RayRectangle := box_01001010.half false true

private def pw153 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw154 := cornerPower qLo qHi (13011809/33554432:ℚ) (2228060973981,2228060974007) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (27691873/33554432:ℚ) (7375950510084,7375950510102) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33125535/33554432:ℚ) (9798166827435,9798166827439) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (6720353/33554432:ℚ) (781860127129,781860127146) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw143,pw153,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (3464639/8388608:ℚ) (2462202810710,2462202810737) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (6610367/8388608:ℚ) (6855086180893,6855086180913) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (8069697/8388608:ℚ) (9404178112934,9404178112941) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1367487/8388608:ℚ) (564182136222,564182136236) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw36,pw153,![pw158,pw159,pw160,pw161]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw45.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010010101 : Fin 3 → ℚ := ![(1993837/8388608:ℚ), (36209/131072:ℚ), (-823087/1048576:ℚ)]

private def mixed_010010101 : ℚ := (-29281/131072:ℚ)

private def form_010010101 : CornerBilinear := cornerBilinearOf 0 shift_010010101 mixed_010010101

private theorem check_010010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010101) (cross:=mixed_010010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010101) (ps:=profiles) box_010010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt24 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw30,pw55,pw54] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_01001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010 :=
  adaptiveCornerCheck_split box_01001010 false check_010010100 check_010010101

private def box_01001011 : RayRectangle := box_0100101.half true true

private theorem check_01001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011 :=
  adaptiveCornerCheck_omitted (r:=box_01001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101 :=
  adaptiveCornerCheck_split box_0100101 true check_01001010 check_01001011

private theorem check_010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_split box_010010 false check_0100100 check_0100101

private def box_010011 : RayRectangle := box_01001.half false true

private def pw162 := cornerPower qLo qHi (541133/1048576:ℚ) (3504667179989,3504667180017) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (803277/1048576:ℚ) (6554884276354,6554884276375) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1031731/1048576:ℚ) (9746580445718,9746580445723) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (278989/1048576:ℚ) (1226383283562,1226383283582) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw36,pw3,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (10445555/16777216:ℚ) (4718817064672,4718817064699) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (14720269/16777216:ℚ) (8127697905179,8127697905194) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (2056947/16777216:ℚ) (359179681942,359179681953) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw166,pw166,pw167,pw168]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010011 : Fin 3 → ℚ := ![(45213/262144:ℚ), (193023/1048576:ℚ), (-2884313/4194304:ℚ)]

private def mixed_010011 : ℚ := (-76321/1048576:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 0 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt32 pt25 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw17,pw55,pw49] (by decide +kernel) (gx:=gap4Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 false check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half false false

private def box_01010000 : RayRectangle := box_0101000.half true false

private def box_010100000 : RayRectangle := box_01010000.half false false

private theorem check_010100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100000 :=
  adaptiveCornerCheck_omitted (r:=box_010100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010100001 : RayRectangle := box_01010000.half false true

private theorem check_010100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100001 :=
  adaptiveCornerCheck_omitted (r:=box_010100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010000 :=
  adaptiveCornerCheck_split box_01010000 false check_010100000 check_010100001

private def box_01010001 : RayRectangle := box_0101000.half true true

private def pw169 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw170 := cornerPower qLo qHi (9539395/16777216:ℚ) (4086661614847,4086661614875) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (15830851/16777216:ℚ) (9120825875089,9120825875098) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (17723581/16777216:ℚ) (10908678896000,10908678896009) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw169,![pw170,pw171,pw172,pw170]⟩

private def pw173 := cornerPower qLo qHi (22573863/33554432:ℚ) (5335292141379,5335292141404) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (30962471/33554432:ℚ) (8803638021671,8803638021681) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (36146393/33554432:ℚ) (11251700961884,11251700961896) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw36,![pw173,pw174,pw175,pw173]⟩

private def pw176 := cornerPower qLo qHi (2590495/4194304:ℚ) (4659116510328,4659116510355) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (3639071/4194304:ℚ) (7984658607553,7984658607568) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (4225249/4194304:ℚ) (10117188439313,10117188439316) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (2066207/4194304:ℚ) (3255712897100,3255712897128) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw69,pw169,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (1515793/2097152:ℚ) (5977727566945,5977727566969) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1777937/2097152:ℚ) (7697270106948,7697270106964) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (2154223/2097152:ℚ) (10434745245481,10434745245487) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1253649/2097152:ℚ) (4424191000947,4424191000974) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw69,pw36,![pw180,pw181,pw182,pw183]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw31.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw184 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw185 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_01010001 : Fin 3 → ℚ := ![(3358631/16777216:ℚ), (620257/2097152:ℚ), (-1667161/2097152:ℚ)]

private def mixed_01010001 : ℚ := (-33655/262144:ℚ)

private def form_01010001 : CornerBilinear := cornerBilinearOf 0 shift_01010001 mixed_01010001

private theorem check_01010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010001) (cross:=mixed_01010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010001) (ps:=profiles) box_01010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw48,pw184,pw185] (by decide +kernel) (gx:=gap7Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_split box_0101000 true check_01010000 check_01010001

private def box_0101001 : RayRectangle := box_010100.half false true

private def box_01010010 : RayRectangle := box_0101001.half true false

private theorem check_01010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010010 :=
  adaptiveCornerCheck_omitted (r:=box_01010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01010011 : RayRectangle := box_0101001.half true true

private theorem check_01010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010011 :=
  adaptiveCornerCheck_omitted (r:=box_01010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_split box_0101001 true check_01010010 check_01010011

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 false check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def pw186 := cornerPower qLo qHi (29669385/33554432:ℚ) (8228060347938,8228060347952) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (37439479/33554432:ℚ) (11896312531587,11896312531604) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw186,pw186,pw187,pw186]⟩

private def pw188 := cornerPower qLo qHi (31475133/33554432:ℚ) (9035788737708,9035788737717) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (27280829/33554432:ℚ) (7203176071972,7203176071991) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (35633731/33554432:ℚ) (10999820511890,10999820511900) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw69,pw0,![pw188,pw189,pw190,pw189]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw45.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw191 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0101010 : Fin 3 → ℚ := ![(5105471/16777216:ℚ), (99887/262144:ℚ), (-1958301/2097152:ℚ)]

private def mixed_0101010 : ℚ := (-126923/524288:ℚ)

private def form_0101010 : CornerBilinear := cornerBilinearOf 0 shift_0101010 mixed_0101010

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010) (cross:=mixed_0101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010) (ps:=profiles) box_0101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw94,pw191,pw56] (by decide +kernel) (gx:=gap7Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_0101011 : RayRectangle := box_010101.half false true

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_omitted (r:=box_0101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private def box_01011000 : RayRectangle := box_0101100.half true false

private theorem check_01011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011000 :=
  adaptiveCornerCheck_omitted (r:=box_01011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01011001 : RayRectangle := box_0101100.half true true

private theorem check_01011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011001 :=
  adaptiveCornerCheck_omitted (r:=box_01011001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_split box_0101100 true check_01011000 check_01011001

private def box_0101101 : RayRectangle := box_010110.half false true

private def pw192 := cornerPower qLo qHi (19084913/33554432:ℚ) (4088740554409,4088740554437) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (23279217/33554432:ℚ) (5601924358359,5601924358384) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (31246735/33554432:ℚ) (8932086975551,8932086975561) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (6502001/33554432:ℚ) (741980844385,741980844401) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw169,pw3,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (26144995/33554432:ℚ) (6733662695802,6733662695823) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (21950691/33554432:ℚ) (5103742139086,5103742139112) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (32575261/33554432:ℚ) (9541446776046,9541446776052) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (13562083/33554432:ℚ) (2379241440808,2379241440834) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw169,pw36,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (6988711/8388608:ℚ) (7487276231117,7487276231135) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4891559/8388608:ℚ) (4253380703319,4253380703346) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (7691353/8388608:ℚ) (8714997575897,8714997575908) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (2794407/8388608:ℚ) (1751211184108,1751211184132) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw36,![pw200,pw201,pw202,pw203]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw204 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0101101 : Fin 3 → ℚ := ![(1409001/8388608:ℚ), (298259/2097152:ℚ), (-1442019/2097152:ℚ)]

private def mixed_0101101 : ℚ := (-913/131072:ℚ)

private def form_0101101 : CornerBilinear := cornerBilinearOf 0 shift_0101101 mixed_0101101

private theorem check_0101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101101) (cross:=mixed_0101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101101) (ps:=profiles) box_0101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt33 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw204,pw15,pw55,pw205] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private theorem check_010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_omitted (r:=box_010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def pw206 := cornerPower qLo qHi (10668189/33554432:ℚ) (1626405540089,1626405540112) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (19056797/33554432:ℚ) (4079197559635,4079197559662) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (22886243/33554432:ℚ) (5452783360294,5452783360319) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (14497635/33554432:ℚ) (2644576226744,2644576226771) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw32,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (24485987/33554432:ℚ) (6069123458694,6069123458718) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (16097379/33554432:ℚ) (3121801803779,3121801803806) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (25845661/33554432:ℚ) (6611881905415,6611881905437) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (679837/33554432:ℚ) (20706730192,20706730196) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw210,pw211,pw212,pw213]⟩

private def gap27Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(2739617/16777216:ℚ), (412447/2097152:ℚ), (-5654657/8388608:ℚ)]

private def mixed_01100 : ℚ := (-225467/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt33 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw15,pw56,pw132] (by decide +kernel) (gx:=gap1Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half false true

private def pw214 := cornerPower qLo qHi (14212049/16777216:ℚ) (7687454010989,7687454011006) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (5823441/16777216:ℚ) (1869157896595,1869157896619) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (10953775/16777216:ℚ) (5087853015556,5087853015583) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (2565167/16777216:ℚ) (509680297554,509680297567) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw32,pw3,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw219 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_01101 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (624973/4194304:ℚ), (-2898985/4194304:ℚ)]

private def mixed_01101 : ℚ := (-92195/524288:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt11 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw218,pw219,pw218] (by decide +kernel) (gx:=gap3Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw220 := cornerPower qLo qHi (17569623/16777216:ℚ) (10758870622780,10758870622788) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (9181015/16777216:ℚ) (3846011141461,3846011141489) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (15984809/16777216:ℚ) (9261814174740,9261814174747) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw220,pw221,pw222,pw221]⟩

private def pw223 := cornerPower qLo qHi (19507781/16777216:ℚ) (12699773792699,12699773792722) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (6924869/16777216:ℚ) (2459720168757,2459720168783) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (14046651/16777216:ℚ) (7546137833109,7546137833126) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw223,pw224,pw225,pw224]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw226 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw227 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_01110 : Fin 3 → ℚ := ![(1753683/8388608:ℚ), (440433/2097152:ℚ), (-3211203/4194304:ℚ)]

private def mixed_01110 : ℚ := (-281439/2097152:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 0 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt46 pt44 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw31,pw48,pw227] (by decide +kernel) (gx:=gap1Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half false true

private def pw228 := cornerPower qLo qHi (43098141/33554432:ℚ) (14869594575775,14869594575817) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (9543709/33554432:ℚ) (1363197062818,1363197062839) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (24010723/33554432:ℚ) (5883478538922,5883478538946) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw228,pw229,pw230,pw229]⟩

private def shift_01111 : Fin 3 → ℚ := ![(3027161/16777216:ℚ), (400661/4194304:ℚ), (-6285435/8388608:ℚ)]

private def mixed_01111 : ℚ := (-36117/524288:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 0 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw14,pw204,pw132] (by decide +kernel) (gx:=gap3Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw231 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw232 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw231,pw231,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (63526931/33554432:ℚ) (27501998785476,27501998785666) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (3581933/33554432:ℚ) (288402505129,288402505139) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw233,pw234,pw234,pw234]⟩

private def gap29Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw235 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.1)

private def pw236 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(1647783/33554432:ℚ), (1908145/33554432:ℚ), (-20735201/33554432:ℚ)]

private def mixed_1 : ℚ := (-9211293/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw235,pw185,pw15,pw236] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)], ![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)], ![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)], ![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11100Ray0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11001000Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)],![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)],![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)]⟩,
  ⟨![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)]⟩,
  ⟨![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)]⟩,
  ⟨![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]⟩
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (9993719/16777216:ℚ) (4399414777855,4399414777883) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (23560713/16777216:ℚ) (17129003377616,17129003377681) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw4 := cornerPower qLo qHi (4106803/33554432:ℚ) (358198914393,358198914404) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (37661235/33554432:ℚ) (12008186240962,12008186240979) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (29447629/33554432:ℚ) (8130800884493,8130800884508) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw8 := cornerPower qLo qHi (3635787/8388608:ℚ) (2657747015831,2657747015858) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8947125/8388608:ℚ) (11075639553674,11075639553684) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (7830091/8388608:ℚ) (8965469202542,8965469202552) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (9718349/33554432:ℚ) (1402945178303,1402945178325) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26495565/33554432:ℚ) (6877328458464,6877328458484) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (23836083/33554432:ℚ) (5815797683216,5815797683240) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (7058867/33554432:ℚ) (845194735153,845194735170) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_000 : Fin 3 → ℚ := ![(1447321/16777216:ℚ), (1388531/4194304:ℚ), (-7651537/16777216:ℚ)]

private def mixed_000 : ℚ := (-20907/1048576:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 0 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw21 := cornerPower qLo qHi (2619283/8388608:ℚ) (1580482191403,1580482191425) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (8910739/8388608:ℚ) (11004334314358,11004334314368) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (7866477/8388608:ℚ) (9031591663687,9031591663696) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (16436105/33554432:ℚ) (3226556782269,3226556782296) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (24824713/33554432:ℚ) (6202729523378,6202729523401) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (25506935/33554432:ℚ) (6475066815944,6475066815966) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (341111/33554432:ℚ) (6940661686,6940661689) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw24,pw25,pw26,pw27]⟩

private def pw28 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def gap2Cap : ℚ := 4*(pw28.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw28 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_00100 : Fin 3 → ℚ := ![(1447321/16777216:ℚ), (1388531/4194304:ℚ), (-2870879/4194304:ℚ)]

private def mixed_00100 : ℚ := (-347427/2097152:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw29,pw30,pw31] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001 : RayRectangle := box_0010100.half true true

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_omitted (r:=box_00101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def pw32 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw33 := cornerPower qLo qHi (5844287/16777216:ℚ) (1879773929915,1879773929939) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (16330047/16777216:ℚ) (9580859885134,9580859885140) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (15127233/16777216:ℚ) (8486711765754,8486711765766) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (3747135/16777216:ℚ) (929301913796,929301913814) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw32,pw15,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (4689423/8388608:ℚ) (3978187448406,3978187448434) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (7835151/8388608:ℚ) (8974653750630,8974653750640) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (7893489/8388608:ℚ) (9080795107061,9080795107070) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (3640847/8388608:ℚ) (2663611926825,2663611926852) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw32,pw7,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw42 := cornerPower qLo qHi (13204745/33554432:ℚ) (2280650253539,2280650253565) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (29981961/33554432:ℚ) (8365875756199,8365875756212) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (28738295/33554432:ℚ) (7822573055777,7822573055793) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (4816137/33554432:ℚ) (461100597458,461100597470) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (5004077/8388608:ℚ) (4409490749871,4409490749898) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (7101229/8388608:ℚ) (7679233042584,7679233042601) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (7578835/8388608:ℚ) (8513792237437,8513792237449) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (2906925/8388608:ℚ) (1864281041046,1864281041070) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw41,pw7,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw51 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw51.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw52.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0010101 : Fin 3 → ℚ := ![(-129161/8388608:ℚ), (161713/1048576:ℚ), (-1071929/4194304:ℚ)]

private def mixed_0010101 : ℚ := (257555/524288:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 0 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw53,pw30,pw54] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw55 := cornerPower qLo qHi (1455773/2097152:ℚ) (5606941061328,5606941061352) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (1689955/2097152:ℚ) (7102352245551,7102352245571) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (407197/2097152:ℚ) (744360862160,744360862176) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw55,pw55,pw56,pw57]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(412027/8388608:ℚ), (251911/1048576:ℚ), (-2751359/4194304:ℚ)]

private def mixed_001011 : ℚ := (-11175/262144:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw19,pw19,pw59] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw60 := cornerPower qLo qHi (1612111/2097152:ℚ) (6590856561260,6590856561282) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (1874255/2097152:ℚ) (8368582061217,8368582061230) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (2057905/2097152:ℚ) (9705011133097,9705011133102) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (1349967/2097152:ℚ) (4974918432409,4974918432435) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw32,pw41,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (27403809/33554432:ℚ) (7254709831281,7254709831300) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (31316447/33554432:ℚ) (8963692139238,8963692139247) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (19015201/33554432:ℚ) (4065094349978,4065094350005) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw64,pw64,pw65,pw66]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_0011001 : Fin 3 → ℚ := ![(4100609/8388608:ℚ), (770685/1048576:ℚ), (-5301699/4194304:ℚ)]

private def mixed_0011001 : ℚ := (-351417/524288:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw20,pw53,pw68] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half false false

private def box_00110100 : RayRectangle := box_0011010.half true false

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_omitted (r:=box_00110100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110101 : RayRectangle := box_0011010.half true true

private def box_001101010 : RayRectangle := box_00110101.half false false

private def box_0011010100 : RayRectangle := box_001101010.half false false

private def pw69 := cornerPower qLo qHi (7142917/8388608:ℚ) (7750807626329,7750807626345) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (8191493/8388608:ℚ) (9630134493909,9630134493915) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (8585723/8388608:ℚ) (10374984897120,10374984897126) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw69,pw70,pw71,pw69]⟩

private def pw72 := cornerPower qLo qHi (32146283/33554432:ℚ) (9343065220011,9343065220018) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (34962581/33554432:ℚ) (10673264619114,10673264619122) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw72,pw72,pw73,pw72]⟩

private def pw74 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (28960735/33554432:ℚ) (7918756767195,7918756767210) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (32106463/33554432:ℚ) (9324728508027,9324728508034) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33953825/33554432:ℚ) (10189311234115,10189311234119) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (27912159/33554432:ℚ) (7469164205611,7469164205628) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw74,pw32,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (32549191/33554432:ℚ) (9529346795531,9529346795537) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (31500615/33554432:ℚ) (9047385955424,9047385955433) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (34559673/33554432:ℚ) (10478974801897,10478974801903) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw74,pw0,![pw79,pw80,pw81,pw80]⟩

private def pw82 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw30.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw83.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0011010100 : Fin 3 → ℚ := ![(3878093/16777216:ℚ), (58027/131072:ℚ), (-1920375/2097152:ℚ)]

private def mixed_0011010100 : ℚ := (-13841/65536:ℚ)

private def form_0011010100 : CornerBilinear := cornerBilinearOf 0 shift_0011010100 mixed_0011010100

private theorem check_0011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010100) (cross:=mixed_0011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010100) (ps:=profiles) box_0011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw53,pw84,pw30] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0011010101 : RayRectangle := box_001101010.half false true

private theorem check_0011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010101 :=
  adaptiveCornerCheck_omitted (r:=box_0011010101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (8856253776909,8856253776931),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101010 :=
  adaptiveCornerCheck_split box_001101010 false check_0011010100 check_0011010101

private def box_001101011 : RayRectangle := box_00110101.half false true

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
  adaptiveCornerCheck_split box_00110101 false check_001101010 check_001101011

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 true check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half false true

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
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def pw85 := cornerPower qLo qHi (2163613/2097152:ℚ) (10506927221751,10506927221758) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1639325/2097152:ℚ) (6768068237026,6768068237047) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2030691/2097152:ℚ) (9502384763833,9502384763839) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw85,pw86,pw87,pw86]⟩

private def pw88 := cornerPower qLo qHi (19014601/16777216:ℚ) (12194673151940,12194673151959) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (10625993/16777216:ℚ) (4848664124555,4848664124581) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (14539831/16777216:ℚ) (7970358928157,7970358928172) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw88,pw89,pw90,pw89]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw92 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00111 : Fin 3 → ℚ := ![(970115/8388608:ℚ), (526789/2097152:ℚ), (-3309447/4194304:ℚ)]

private def mixed_00111 : ℚ := (-67667/1048576:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt17 pt10 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw83,pw30,pw92] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw93 := cornerPower qLo qHi (9538879/33554432:ℚ) (1362103752918,1362103752940) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (24015553/33554432:ℚ) (5885354486115,5885354486139) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (43093311/33554432:ℚ) (14866953429367,14866953429410) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw93,pw94,pw93,pw95]⟩

private def pw96 := cornerPower qLo qHi (7978329/16777216:ℚ) (3078658353606,3078658353633) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (8798887/16777216:ℚ) (3595401903901,3595401903928) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw96,pw96,pw97,pw97]⟩

private def gap10Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw99 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(410279/8388608:ℚ), (2150299/8388608:ℚ), (-8718321/16777216:ℚ)]

private def mixed_010 : ℚ := (-154255/1048576:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw98,pw58,pw99] (by decide +kernel) (gx:=gap10Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half true false

private def pw100 := cornerPower qLo qHi (15197061/16777216:ℚ) (8548886526989,8548886527001) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (6808453/16777216:ℚ) (2394503277108,2394503277134) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (9968763/16777216:ℚ) (4382014975291,4382014975318) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1580155/16777216:ℚ) (236481106143,236481106152) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw100,pw101,pw102,pw103]⟩

private def gap11Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0110 : Fin 3 → ℚ := ![(410279/8388608:ℚ), (2150299/8388608:ℚ), (-756107/1048576:ℚ)]

private def mixed_0110 : ℚ := (-863445/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt10 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw92,pw92,pw104] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half true true

private def pw105 := cornerPower qLo qHi (45285065/33554432:ℚ) (16083116469433,16083116469487) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (11730633/33554432:ℚ) (1890505879533,1890505879557) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (21823799/33554432:ℚ) (5057059192595,5057059192621) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw105,pw106,pw107,pw106]⟩

private def pw108 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(1274037/16777216:ℚ), (1440963/8388608:ℚ), (-6502335/8388608:ℚ)]

private def mixed_0111 : ℚ := (-154109/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt18 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw58,pw83,pw68] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw109 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw110 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw109,pw109,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (32065851/16777216:ℚ) (27918122357308,27918122357504) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (1488581/16777216:ℚ) (215130892732,215130892740) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw111,pw112,pw112,pw112]⟩

private def gap12Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(-1095877/16777216:ℚ), (5142911/33554432:ℚ), (-2658689/4194304:ℚ)]

private def mixed_1 : ℚ := (-9281753/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw58,pw68,pw114] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)], ![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)], ![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)], ![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11001000Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(367/3960:ℚ), (619/1440:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(367/4000:ℚ), (6809/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(3869095301/8388608000:ℚ), (29361945/67108864:ℚ), (424634787/4194304000:ℚ)], ![(2521/5280:ℚ), (619/1440:ℚ), (367/3960:ℚ)], ![(1970854597/4194304000:ℚ), (3597629237/8388608000:ℚ), (849269569/8388608000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(3941709189/8388608000:ℚ), (29361945/67108864:ℚ), (388327843/4194304000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(367/3960:ℚ), (2779/6336:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(367/4000:ℚ), (2779/6400:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (1181/2640:ℚ), (14849/31680:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (3543/8000:ℚ), (14849/32000:ℚ), (1/100:ℚ)], ![(2659/31680:ℚ), (2779/6336:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(2659/32000:ℚ), (2779/6400:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(14849/31680:ℚ), (2779/6336:ℚ), (367/3960:ℚ)], ![(1936897853/4194304000:ℚ), (732679081/1677721600:ℚ), (851416889/8388608000:ℚ)], ![(14849/31680:ℚ), (1181/2640:ℚ), (2659/31680:ℚ)], ![(1936897853/4194304000:ℚ), (1868004649/4194304000:ℚ), (194700749/2097152000:ℚ)], ![(2521/5280:ℚ), (2779/6336:ℚ), (2659/31680:ℚ)], ![(1972790847/4194304000:ℚ), (732844381/1677721600:ℚ), (778804401/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3945829549/8388608000:ℚ), (3736376623/8388608000:ℚ), (176600457/2097152000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)], ![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)], ![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)], ![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)], ![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)], ![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)], ![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100010Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10100011Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11100Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11001000Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

