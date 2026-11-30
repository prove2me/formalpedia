-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:43:48.190522+00:00
-- url     : https://prove2.me/submissions/5272138b-6313-41fa-9269-85962b099355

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

namespace HlawkaExplicitHighZeroBox1100111Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)]⟩,
  ⟨![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(1940317701/4194304000:ℚ), (1592384681/4194304000:ℚ), (330800809/2097152000:ℚ)]⟩,
  ⟨![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(3884035197/8388608000:ℚ), (821607689/2097152000:ℚ), (1218142047/8388608000:ℚ)]⟩,
  ⟨![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)],![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)]⟩,
  ⟨![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)],![(124621213/262144000:ℚ), (397820329/1048576000:ℚ), (152270819/1048576000:ℚ)]⟩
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

private def box_000000 : RayRectangle := box_00000.half false false

private def box_0000000 : RayRectangle := box_000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (31867833/33554432:ℚ) (9215120655710,9215120655718) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (35241031/33554432:ℚ) (10808306774160,10808306774169) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (24708583/33554432:ℚ) (6156802635361,6156802635384) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (33097191/33554432:ℚ) (9784882078685,9784882078690) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (34011673/33554432:ℚ) (10216839558016,10216839558021) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (14938047/16777216:ℚ) (8319104180518,8319104180531) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16519233/16777216:ℚ) (9757379020753,9757379020757) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (17035199/16777216:ℚ) (10244813251205,10244813251209) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (11360357/16777216:ℚ) (5390407548985,5390407549011) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15554661/16777216:ℚ) (8869909110554,8869909110564) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (15902619/16777216:ℚ) (9186448688611,9186448688619) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (13457509/16777216:ℚ) (7050689212147,7050689212167) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000000 : Fin 3 → ℚ := ![(120893/2097152:ℚ), (4197977/16777216:ℚ), (-1466993/2097152:ℚ)]

private def mixed_0000000 : ℚ := (1935/262144:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def box_0000001000 : RayRectangle := box_000000100.half false false

private theorem check_0000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(5722058739749,5722058739773),
    (8655380965571,8655380965596),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000001001 : RayRectangle := box_000000100.half false true

private def pw23 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6052891/8388608:ℚ) (5961670171963,5961670171987) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8150043/8388608:ℚ) (9553014118611,9553014118617) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (8365029/8388608:ℚ) (9955485946134,9955485946138) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (6315035/8388608:ℚ) (6376050011771,6376050011793) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw23,pw3,![pw24,pw25,pw26,pw27]⟩

private def pw28 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower qLo qHi (5169795/8388608:ℚ) (4643170234639,4643170234666) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (8315523/8388608:ℚ) (9862263858646,9862263858649) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (8199549/8388608:ℚ) (9645149745866,9645149745872) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (5431939/8388608:ℚ) (5021830811669,5021830811696) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw23,pw28,![pw29,pw30,pw31,pw32]⟩

private def pw33 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw34 := cornerPower qLo qHi (23714579/33554432:ℚ) (5768880111190,5768880111214) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (32103187/33554432:ℚ) (9323220534716,9323220534723) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (32908525/33554432:ℚ) (9696624534507,9696624534512) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (25811731/33554432:ℚ) (6598129664294,6598129664316) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw33,pw3,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (20183659/33554432:ℚ) (4468065608792,4468065608819) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (32766571/33554432:ℚ) (9630413528107,9630413528112) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (32245141/33554432:ℚ) (9388645786129,9388645786136) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (22280811/33554432:ℚ) (5225931543982,5225931544008) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw33,pw28,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw43 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw43.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0000001001 : Fin 3 → ℚ := ![(36087/524288:ℚ), (4660245/16777216:ℚ), (-173731/262144:ℚ)]

private def mixed_0000001001 : ℚ := (183/8192:ℚ)

private def form_0000001001 : CornerBilinear := cornerBilinearOf 1 shift_0000001001 mixed_0000001001

private theorem check_0000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001001) (cross:=mixed_0000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001001) (ps:=profiles) box_0000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw20,pw45] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_split box_000000100 false check_0000001000 check_0000001001

private def box_000000101 : RayRectangle := box_00000010.half true true

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_omitted (r:=box_000000101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4376936354876,4376936354903),
    (8031758343689,8031758343724),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def box_000000110 : RayRectangle := box_00000011.half true false

private def pw46 := cornerPower qLo qHi (19192907/33554432:ℚ) (4125471795817,4125471795844) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (31775819/33554432:ℚ) (9172984556082,9172984556091) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (31138741/33554432:ℚ) (8883207394757,8883207394767) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (23387211/33554432:ℚ) (5643169802360,5643169802385) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw28,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000000110 : Fin 3 → ℚ := ![(73389/1048576:ℚ), (2339235/8388608:ℚ), (-1387073/2097152:ℚ)]

private def mixed_000000110 : ℚ := (3113/131072:ℚ)

private def form_000000110 : CornerBilinear := cornerBilinearOf 1 shift_000000110 mixed_000000110

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110) (cross:=mixed_000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110) (ps:=profiles) box_000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw20,pw20,pw52] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000000111 : RayRectangle := box_00000011.half true true

private def pw53 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw54 := cornerPower qLo qHi (4173395/8388608:ℚ) (3307034470310,3307034470337) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (8367699/8388608:ℚ) (9960522874864,9960522874868) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (7885229/8388608:ℚ) (9065738713897,9065738713906) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (4697683/8388608:ℚ) (3989299352901,3989299352929) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw33,pw53,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (15708227/33554432:ℚ) (3003034660167,3003034660194) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (32485443/33554432:ℚ) (9499783041926,9499783041933) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (30429117/33554432:ℚ) (8564492510460,8564492510472) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (19902531/33554432:ℚ) (4369830565031,4369830565058) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw53,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw62.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111 : Fin 3 → ℚ := ![(84819/1048576:ℚ), (5054125/16777216:ℚ), (-655971/1048576:ℚ)]

private def mixed_000000111 : ℚ := (5399/131072:ℚ)

private def form_000000111 : CornerBilinear := cornerBilinearOf 1 shift_000000111 mixed_000000111

private theorem check_000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111) (cross:=mixed_000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111) (ps:=profiles) box_000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw20,pw19,pw51] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_split box_00000011 true check_000000110 check_000000111

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw63 := cornerPower qLo qHi (13942177/16777216:ℚ) (7457374746063,7457374746081) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (15417951/16777216:ℚ) (8746667125285,8746667125295) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (18136481/16777216:ℚ) (11314210154926,11314210154938) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw63,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (3435143/8388608:ℚ) (2429061939804,2429061939830) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (7629447/8388608:ℚ) (8604082257097,8604082257109) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (7050617/8388608:ℚ) (7592666582573,7592666582590) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (5532295/8388608:ℚ) (5169674930569,5169674930595) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw53,![pw66,pw67,pw68,pw69]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw62.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(76791/1048576:ℚ), (2356293/8388608:ℚ), (-701333/1048576:ℚ)]

private def mixed_000001 : ℚ := (24085/1048576:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw19,pw20,pw72] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw73 := cornerPower qLo qHi (23331181/33554432:ℚ) (5621756691032,5621756691057) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (27000467/33554432:ℚ) (7086200447305,7086200447324) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (40108397/33554432:ℚ) (13268183664948,13268183664977) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw53,pw0,![pw73,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (2455697/8388608:ℚ) (1426916435532,1426916435554) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (6650001/8388608:ℚ) (6920344298710,6920344298730) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (5932911/8388608:ℚ) (5775461124445,5775461124469) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw53,pw53,![pw76,pw77,pw78,pw77]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw62.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(911909/4194304:ℚ), (6526821/16777216:ℚ), (-3849007/8388608:ℚ)]

private def mixed_00001 : ℚ := (635389/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw43,pw43,pw80] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_omitted (r:=box_000100000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001 : RayRectangle := box_00010000.half false true

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_omitted (r:=box_000100001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half true true

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_omitted (r:=box_00010001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half true false

private def pw81 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw82 := cornerPower qLo qHi (12278485/33554432:ℚ) (2032344267501,2032344267526) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33250005/33554432:ℚ) (9856584250053,9856584250057) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (29664555/33554432:ℚ) (8225937424329,8225937424343) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16472789/33554432:ℚ) (3237978183971,3237978183998) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw81,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (10332151/33554432:ℚ) (1545958868827,1545958868849) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31303671/33554432:ℚ) (8957896831313,8957896831322) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (27416585/33554432:ℚ) (7260071280799,7260071280818) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (18720759/33554432:ℚ) (3965779808600,3965779808628) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw81,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw90.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw92 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00010010 : Fin 3 → ℚ := ![(214781/2097152:ℚ), (2794939/8388608:ℚ), (-1183343/2097152:ℚ)]

private def mixed_00010010 : ℚ := (21321/262144:ℚ)

private def form_00010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010 mixed_00010010

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010) (cross:=mixed_00010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010) (ps:=profiles) box_00010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw20,pw43,pw92] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00010011 : RayRectangle := box_0001001.half true true

private def box_000100110 : RayRectangle := box_00010011.half false false

private theorem check_000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100110 :=
  adaptiveCornerCheck_omitted (r:=box_000100110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100111 : RayRectangle := box_00010011.half false true

private def pw93 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw94 := cornerPower qLo qHi (5652065/16777216:ℚ) (1782727701297,1782727701320) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (16137825/16777216:ℚ) (9402729130207,9402729130214) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (14270879/16777216:ℚ) (7737951392732,7737951392749) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (8797793/16777216:ℚ) (3594693403299,3594693403327) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw93,pw81,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (3982789/16777216:ℚ) (1023621156323,1023621156342) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16565701/16777216:ℚ) (9800917503856,9800917503860) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (13843003/16777216:ℚ) (7373473807661,7373473807679) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (7128517/16777216:ℚ) (2575352135361,2575352135388) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw93,pw70,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (876707/4194304:ℚ) (836630869647,836630869664) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (4022435/4194304:ℚ) (9358362266376,9358362266383) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3317597/4194304:ℚ) (6895937599532,6895937599552) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1925283/4194304:ℚ) (2910855422323,2910855422350) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw70,![pw102,pw103,pw104,pw105]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw106.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw108 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100111 : Fin 3 → ℚ := ![(2137/16384:ℚ), (3106093/8388608:ℚ), (-980659/2097152:ℚ)]

private def mixed_000100111 : ℚ := (20057/131072:ℚ)

private def form_000100111 : CornerBilinear := cornerBilinearOf 1 shift_000100111 mixed_000100111

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100111) (cross:=mixed_000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100111) (ps:=profiles) box_000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw20,pw16,pw108] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_split box_00010011 false check_000100110 check_000100111

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half false true

private def pw109 := cornerPower qLo qHi (822597/8388608:ℚ) (252093073668,252093073677) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (7114053/8388608:ℚ) (7701224605806,7701224605823) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (5468859/8388608:ℚ) (5076037086896,5076037086922) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (5016901/8388608:ℚ) (4427414638593,4427414638620) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw53,pw70,![pw109,pw110,pw111,pw112]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw106.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000101 : Fin 3 → ℚ := ![(41597/262144:ℚ), (1619425/4194304:ℚ), (-243633/524288:ℚ)]

private def mixed_000101 : ℚ := (48629/262144:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 1 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt19 pt14 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw19,pw79,pw52] (by decide +kernel) (gx:=gap8Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private theorem check_0001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001100) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001101 : RayRectangle := box_000110.half true true

private def box_00011010 : RayRectangle := box_0001101.half false false

private theorem check_00011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010 :=
  adaptiveCornerCheck_omitted (r:=box_00011010) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011011 : RayRectangle := box_0001101.half false true

private theorem check_00011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011011 :=
  adaptiveCornerCheck_omitted (r:=box_00011011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_split box_0001101 false check_00011010 check_00011011

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def box_0001110 : RayRectangle := box_000111.half true false

private def box_00011100 : RayRectangle := box_0001110.half false false

private def pw114 := cornerPower qLo qHi (1919393/16777216:ℚ) (321861524935,321861524945) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (16599457/16777216:ℚ) (9832590239092,9832590239096) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (12760671/16777216:ℚ) (6480864442812,6480864442834) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (6113697/16777216:ℚ) (2018957161088,2018957161112) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (5130551/33554432:ℚ) (509714466871,509714466884) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (30296375/33554432:ℚ) (8505352033033,8505352033045) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (24229577/33554432:ℚ) (5968701617611,5968701617634) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (17713463/33554432:ℚ) (3632936717782,3632936717810) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw28,pw70,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (2073505/33554432:ℚ) (121257699049,121257699056) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (31433633/33554432:ℚ) (9016913256174,9016913256183) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (23092319/33554432:ℚ) (5530807858985,5530807859010) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (14656417/33554432:ℚ) (2690630089345,2690630089372) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw28,pw17,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw126.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00011100 : Fin 3 → ℚ := ![(449695/2097152:ℚ), (3778195/8388608:ℚ), (-185387/1048576:ℚ)]

private def mixed_00011100 : ℚ := (1841/4096:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw20,pw52,pw128] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw129 := cornerPower qLo qHi (482425/33554432:ℚ) (12022415940,12022415943) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (29842553/33554432:ℚ) (8304306109969,8304306109982) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (20489095/33554432:ℚ) (4575705400302,4575705400329) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (17259641/33554432:ℚ) (3486523407057,3486523407085) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw53,pw17,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00011101 : Fin 3 → ℚ := ![(755155/2097152:ℚ), (4541845/8388608:ℚ), (285521/2097152:ℚ)]

private def mixed_00011101 : ℚ := (249083/262144:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw43,pw18,pw44] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 false check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_omitted (r:=box_00011110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011111 : RayRectangle := box_0001111.half false true

private def box_000111110 : RayRectangle := box_00011111.half true false

private def pw134 := cornerPower qLo qHi (361019/16777216:ℚ) (22780677017,22780677021) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (16089659/16777216:ℚ) (9358287594992,9358287595000) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (11173317/16777216:ℚ) (5250422420439,5250422420465) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (6652475/16777216:ℚ) (2308141782945,2308141782970) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw28,pw15,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (188907/16777216:ℚ) (8161034094,8161034097) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (15539733/16777216:ℚ) (8856420808022,8856420808032) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (9626091/16777216:ℚ) (4145684078736,4145684078764) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (8199701/16777216:ℚ) (3215144378494,3215144378522) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw53,pw15,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw142.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111110 : Fin 3 → ℚ := ![(93033/131072:ℚ), (13104667/16777216:ℚ), (2153249/1048576:ℚ)]

private def mixed_000111110 : ℚ := (122807/32768:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw19,pw51,pw128] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_000111111 : RayRectangle := box_00011111.half true true

private theorem check_000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111111 :=
  adaptiveCornerCheck_omitted (r:=box_000111111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_split box_00011111 true check_000111110 check_000111111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 false check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw143 := cornerPower qLo qHi (123737/8388608:ℚ) (12520798153,12520798156) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (9560921/8388608:ℚ) (12303861940610,12303861940630) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (7216295/8388608:ℚ) (7877385356513,7877385356528) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw143,pw144,pw145,pw143]⟩

private def pw146 := cornerPower qLo qHi (741373/16777216:ℚ) (71265286891,71265286896) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (20230147/16777216:ℚ) (13453162656770,13453162656800) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (13324285/16777216:ℚ) (6940381133798,6940381133818) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw70,![pw146,pw147,pw148,pw146]⟩

private def pw149 := cornerPower qLo qHi (993943/16777216:ℚ) (113418248159,113418248165) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (17880425/16777216:ℚ) (11062080128286,11062080128297) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (11479703/16777216:ℚ) (5480437486139,5480437486165) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3200361/16777216:ℚ) (723746227437,723746227453) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (1255323/8388608:ℚ) (492617558976,492617558989) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (9230437/8388608:ℚ) (11636630295111,11636630295126) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (5449627/8388608:ℚ) (5047773689800,5047773689826) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (841829/8388608:ℚ) (261498260181,261498260190) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw70,![pw153,pw154,pw155,pw156]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw126.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001 : Fin 3 → ℚ := ![(1383591/2097152:ℚ), (6770685/8388608:ℚ), (-2051695/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-32991/16384:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw80,pw16,pw127] (by decide +kernel) (gx:=gap1Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010011 : RayRectangle := box_001001.half true true

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def pw157 := cornerPower qLo qHi (3789195/16777216:ℚ) (945888881432,945888881450) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (21376629/16777216:ℚ) (14681440957664,14681440957705) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (12177803/16777216:ℚ) (6017983041367,6017983041390) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw53,![pw157,pw158,pw159,pw157]⟩

private def pw160 := cornerPower qLo qHi (11660921/33554432:ℚ) (1872730168758,1872730168782) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (38670727/33554432:ℚ) (12522329132253,12522329132275) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (20049529/33554432:ℚ) (4421095796069,4421095796096) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3272313/33554432:ℚ) (249901721221,249901721230) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw53,![pw160,pw161,pw162,pw163]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw106.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw106 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(1199743/4194304:ℚ), (4705935/8388608:ℚ), (-127415/131072:ℚ)]

private def mixed_001010 : ℚ := (-543985/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw164,pw52,pw106] (by decide +kernel) (gx:=gap1Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half false true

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
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw165 := cornerPower qLo qHi (21311823/33554432:ℚ) (4870319650800,4870319650827) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (45797041/33554432:ℚ) (16372261199643,16372261199700) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw165,pw166,pw165,pw165]⟩

private def pw167 := cornerPower qLo qHi (3228407/4194304:ℚ) (6604420823902,6604420823923) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (5160201/4194304:ℚ) (13888561506534,13888561506567) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (2179831/4194304:ℚ) (3544009576405,3544009576433) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw167,pw168,pw169,pw169]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw62.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw170 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00110 : Fin 3 → ℚ := ![(544675/4194304:ℚ), (8333743/16777216:ℚ), (-7076433/8388608:ℚ)]

private def mixed_00110 : ℚ := (-216451/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw170,pw18,pw171] (by decide +kernel) (gx:=gap1Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_omitted (r:=box_00111) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw172 := cornerPower qLo qHi (19356021/33554432:ℚ) (4181180110019,4181180110047) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (22587019/33554432:ℚ) (5340221259125,5340221259150) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (44521845/33554432:ℚ) (15655619736275,15655619736325) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw172,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (346123/2097152:ℚ) (575342176184,575342176198) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1394699/2097152:ℚ) (5238715492882,5238715492907) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1226741/2097152:ℚ) (4274631114131,4274631114158) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1918987/2097152:ℚ) (8687347860751,8687347860762) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw70,pw53,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(-25011/262144:ℚ), (3902651/16777216:ℚ), (-5739105/8388608:ℚ)]

private def mixed_01000 : ℚ := (-77415/524288:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw52,pw179] (by decide +kernel) (gx:=gap12Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw180 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw181 := cornerPower qLo qHi (840287/16777216:ℚ) (86913160281,86913160287) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (15936929/16777216:ℚ) (9217882177980,9217882177988) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (9228895/16777216:ℚ) (3877849775869,3877849775896) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (7548321/16777216:ℚ) (2819842124535,2819842124562) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw53,pw180,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (5590999/33554432:ℚ) (584098818998,584098819012) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (27963433/33554432:ℚ) (7490922657089,7490922657106) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (13979607/33554432:ℚ) (2496377138480,2496377138507) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (19574825/33554432:ℚ) (4256340380305,4256340380333) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw70,pw180,![pw185,pw186,pw187,pw188]⟩

private def gap18Cap : ℚ := 4*(pw70.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw70 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_01001 : Fin 3 → ℚ := ![(283879/4194304:ℚ), (454737/1048576:ℚ), (-591491/2097152:ℚ)]

private def mixed_01001 : ℚ := (374395/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw19,pw51,pw43] (by decide +kernel) (gx:=gap12Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw190 := cornerPower qLo qHi (3848277/8388608:ℚ) (2908113309466,2908113309493) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (4540331/8388608:ℚ) (3779594573434,3779594573461) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (12236885/8388608:ℚ) (18192974112359,18192974112436) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw180,pw0,![pw190,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (5156823/16777216:ℚ) (1541572676652,1541572676674) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (11620393/16777216:ℚ) (5587273611950,5587273611975) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw180,pw180,![pw193,pw194,pw193,pw194]⟩

private def gap19Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw53.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw53 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw195 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw196 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-528343/4194304:ℚ), (3231785/8388608:ℚ), (-4464769/8388608:ℚ)]

private def mixed_0101 : ℚ := (-379867/2097152:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw79,pw92,pw196] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def box_01100000 : RayRectangle := box_0110000.half false false

private def box_011000000 : RayRectangle := box_01100000.half true false

private def pw197 := cornerPower qLo qHi (792193/8388608:ℚ) (237485487473,237485487482) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (8120703/8388608:ℚ) (9498563618750,9498563618756) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (4462209/8388608:ℚ) (3677040319403,3677040319431) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (3402111/8388608:ℚ) (2392145243131,2392145243157) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw53,pw15,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (111059/1048576:ℚ) (284831756753,284831756763) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (937517/1048576:ℚ) (8374095625454,8374095625467) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (504275/1048576:ℚ) (3133927526623,3133927526650) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (544301/1048576:ℚ) (3537242548092,3537242548119) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw81,pw180,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (5160789/33554432:ℚ) (514484071606,514484071619) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (30490795/33554432:ℚ) (8592023313386,8592023313398) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (15646549/33554432:ℚ) (2984367290016,2984367290043) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (15810731/33554432:ℚ) (3034153280491,3034153280518) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw81,pw15,![pw205,pw206,pw207,pw208]⟩

private def gap21Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011000000 : Fin 3 → ℚ := ![(111919/1048576:ℚ), (3801693/8388608:ℚ), (-457217/524288:ℚ)]

private def mixed_011000000 : ℚ := (-118703/131072:ℚ)

private def form_011000000 : CornerBilinear := cornerBilinearOf 1 shift_011000000 mixed_011000000

private theorem check_011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000000) (cross:=mixed_011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000000) (ps:=profiles) box_011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw19,pw108,pw128] (by decide +kernel) (gx:=gap9Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_011000001 : RayRectangle := box_01100000.half true true

private theorem check_011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001 :=
  adaptiveCornerCheck_omitted (r:=box_011000001) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_split box_01100000 true check_011000000 check_011000001

private def box_01100001 : RayRectangle := box_0110000.half false true

private def pw209 := cornerPower qLo qHi (6817937/33554432:ℚ) (799930681223,799930681239) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (30930799/33554432:ℚ) (8789369102652,8789369102663) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (15206545/33554432:ℚ) (2852447994279,2852447994306) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (14153583/33554432:ℚ) (2545796689608,2545796689634) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw81,pw17,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (8988201/33554432:ℚ) (1239593310771,1239593310791) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (28760535/33554432:ℚ) (7832170170418,7832170170434) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (13182505/33554432:ℚ) (2274565143936,2274565143961) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (16177623/33554432:ℚ) (3146502774481,3146502774509) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw70,pw17,![pw213,pw214,pw215,pw216]⟩

private def gap22Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw217 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_01100001 : Fin 3 → ℚ := ![(60041/2097152:ℚ), (7111995/16777216:ℚ), (-391589/524288:ℚ)]

private def mixed_01100001 : ℚ := (-133153/262144:ℚ)

private def form_01100001 : CornerBilinear := cornerBilinearOf 1 shift_01100001 mixed_01100001

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001) (cross:=mixed_01100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001) (ps:=profiles) box_01100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt38 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw217,pw43,pw62,pw195] (by decide +kernel) (gx:=gap11Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 false check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half true true

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_omitted (r:=box_0110001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted (r:=box_011001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def box_0111000 : RayRectangle := box_011100.half true false

private def pw218 := cornerPower qLo qHi (12492149/33554432:ℚ) (2088682388840,2088682388865) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (29450891/33554432:ℚ) (8132228463035,8132228463049) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (12673675/33554432:ℚ) (2136991749353,2136991749378) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw70,pw70,![pw218,pw219,pw218,pw220]⟩

private def pw221 := cornerPower qLo qHi (968013/4194304:ℚ) (978880361458,978880361477) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (3226291/4194304:ℚ) (6597561238898,6597561238919) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1492301/4194304:ℚ) (1943852567581,1943852567605) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2702003/4194304:ℚ) (4980962225908,4980962225935) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw17,pw180,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (1845461/4194304:ℚ) (2721909262126,2721909262153) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (3397419/4194304:ℚ) (7160755151519,7160755151538) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1321173/4194304:ℚ) (1602595698664,1602595698686) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1824555/4194304:ℚ) (2673199603112,2673199603139) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw17,pw70,![pw225,pw226,pw227,pw228]⟩

private def gap23Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000 : Fin 3 → ℚ := ![(-55953/2097152:ℚ), (6880007/16777216:ℚ), (-1471857/2097152:ℚ)]

private def mixed_0111000 : ℚ := (-59217/262144:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 1 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw71,pw113,pw171] (by decide +kernel) (gx:=gap13Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half true true

private theorem check_0111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=1) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private def pw229 := cornerPower qLo qHi (5494265/8388608:ℚ) (5113463022130,5113463022156) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (7088647/8388608:ℚ) (7657679045086,7657679045103) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (2348537/8388608:ℚ) (1329493231599,1329493231620) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (1845767/8388608:ℚ) (907541543781,907541543799) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw17,pw53,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (12219727/16777216:ℚ) (6050853108266,6050853108289) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (12946097/16777216:ℚ) (6630759474395,6630759474417) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3831119/16777216:ℚ) (962529744917,962529744935) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (4557489/16777216:ℚ) (1267419286203,1267419286224) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw180,pw53,![pw233,pw234,pw235,pw236]⟩

private def gap24Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw70.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw70 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011101 : Fin 3 → ℚ := ![(-236195/1048576:ℚ), (3231785/8388608:ℚ), (-358575/524288:ℚ)]

private def mixed_011101 : ℚ := (26787/262144:ℚ)

private def form_011101 : CornerBilinear := cornerBilinearOf 1 shift_011101 mixed_011101

private theorem check_011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011101) (cross:=mixed_011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011101) (ps:=profiles) box_011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt40 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw90,pw51] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=1) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def pw237 := cornerPower qLo qHi (7519971/33554432:ℚ) (934358200596,934358200613) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (9257245/33554432:ℚ) (1298915741719,1298915741740) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (57851619/33554432:ℚ) (23710878536998,23710878537139) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw53,pw0,![pw237,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (10005127/16777216:ℚ) (4407377127256,4407377127283) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (6772089/16777216:ℚ) (2374264784230,2374264784256) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (1616519/16777216:ℚ) (245164542123,245164542132) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (15160697/16777216:ℚ) (8516487166747,8516487166759) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw53,pw180,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(-40875/262144:ℚ), (3231785/8388608:ℚ), (-4464769/8388608:ℚ)]

private def mixed_100 : ℚ := (-1823471/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 1 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw51,pw108,pw244] (by decide +kernel) (gx:=gap25Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def pw245 := cornerPower qLo qHi (39475705/33554432:ℚ) (12937985451668,12937985451694) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (27633159/33554432:ℚ) (7351178751529,7351178751548) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (5921273/33554432:ℚ) (639723906365,639723906380) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw180,pw0,![pw245,pw246,pw247,pw247]⟩

private def pw248 := cornerPower qLo qHi (25554257/16777216:ℚ) (19482351581818,19482351581908) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (8000175/16777216:ℚ) (3092030096449,3092030096477) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (388433/16777216:ℚ) (25582697763,25582697767) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw53,pw0,![pw248,pw249,pw250,pw250]⟩

private def gap26Cap : ℚ := 4*(pw53.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw53 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(-40875/262144:ℚ), (3231785/8388608:ℚ), (-12384843/16777216:ℚ)]

private def mixed_101 : ℚ := (-1936201/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 1 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt53 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw79,pw189,pw71] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def pw252 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw253 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw252,pw252,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (63803453/33554432:ℚ) (27691978526091,27691978526284) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3305411/33554432:ℚ) (253919779684,253919779694) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw254,pw255,pw255,pw255]⟩

private def gap27Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw256 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.2.1)

private def pw257 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_11 : Fin 3 → ℚ := ![(-3463699/16777216:ℚ), (2551701/8388608:ℚ), (-9962545/16777216:ℚ)]

private def mixed_11 : ℚ := (-5148963/16777216:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw62,pw217,pw257] (by decide +kernel) (gx:=gap17Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)], ![(1940317701/4194304000:ℚ), (1592384681/4194304000:ℚ), (330800809/2097152000:ℚ)], ![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(3884035197/8388608000:ℚ), (821607689/2097152000:ℚ), (1218142047/8388608000:ℚ)], ![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)], ![(124621213/262144000:ℚ), (397820329/1048576000:ℚ), (152270819/1048576000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1100111Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1101Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)]⟩,
  ⟨![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)]⟩,
  ⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)]⟩,
  ⟨![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]⟩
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

private def box_000000 : RayRectangle := box_00000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (31499217/33554432:ℚ) (9046749563573,9046749563582) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (35609647/33554432:ℚ) (10988039406443,10988039406453) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (6128857/8388608:ℚ) (6080693437983,6080693438007) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8226009/8388608:ℚ) (9694528186250,9694528186255) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (8551207/8388608:ℚ) (10308955274678,10308955274684) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (27561815/33554432:ℚ) (7321119739562,7321119739580) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (31158441/33554432:ℚ) (8892116504672,8892116504682) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (35950423/33554432:ℚ) (11155168791434,11155168791445) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (2573395/4194304:ℚ) (4610465053515,4610465053542) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (3621971/4194304:ℚ) (7925272721023,7925272721038) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3718061/4194304:ℚ) (8261096275617,8261096275631) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000000 : Fin 3 → ℚ := ![(146719/2097152:ℚ), (4737813/16777216:ℚ), (-2752949/4194304:ℚ)]

private def mixed_000000 : ℚ := (4567/524288:ℚ)

private def form_000000 : CornerBilinear := cornerBilinearOf 1 shift_000000 mixed_000000

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000) (cross:=mixed_000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000) (ps:=profiles) box_000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_000001 : RayRectangle := box_00000.half true true

private def box_0000010 : RayRectangle := box_000001.half false false

private def box_00000100 : RayRectangle := box_0000010.half true false

private def box_000001000 : RayRectangle := box_00000100.half false false

private def box_0000010000 : RayRectangle := box_000001000.half false false

private theorem check_0000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010000 :=
  adaptiveCornerCheck_omitted (r:=box_0000010000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(5722058739749,5722058739773),
    (8655380965571,8655380965596),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000010001 : RayRectangle := box_000001000.half false true

private def pw19 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (12012127/16777216:ℚ) (5888734466746,5888734466770) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (16206431/16777216:ℚ) (9466164192268,9466164192274) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (16823713/16777216:ℚ) (10043961832526,10043961832529) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (12536415/16777216:ℚ) (6301275770109,6301275770131) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw25 := cornerPower qLo qHi (20583815/33554432:ℚ) (4609277801900,4609277801927) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (33166727/33554432:ℚ) (9817485251607,9817485251611) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (32893561/33554432:ℚ) (9689637046320,9689637046325) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (21632391/33554432:ℚ) (4986941131082,4986941131108) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw24,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw30 := cornerPower qLo qHi (5883279/8388608:ℚ) (5699071487739,5699071487764) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (7980431/8388608:ℚ) (9239832117112,9239832117120) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (8272497/8388608:ℚ) (9781507114098,9781507114102) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (6407567/8388608:ℚ) (6524760090229,6524760090251) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw29,pw3,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (20094261/33554432:ℚ) (4436739740923,4436739740950) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (32677173/33554432:ℚ) (9588801976942,9588801976948) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (32334539/33554432:ℚ) (9429935070494,9429935070501) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (22191413/33554432:ℚ) (5192736803707,5192736803733) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw29,pw24,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw39 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw39.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw41 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw41.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0000010001 : Fin 3 → ℚ := ![(21327/262144:ℚ), (2614091/8388608:ℚ), (-1294183/2097152:ℚ)]

private def mixed_0000010001 : ℚ := (99/4096:ℚ)

private def form_0000010001 : CornerBilinear := cornerBilinearOf 1 shift_0000010001 mixed_0000010001

private theorem check_0000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000010001) (cross:=mixed_0000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000010001) (ps:=profiles) box_0000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw16,pw43,pw44] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001000 :=
  adaptiveCornerCheck_split box_000001000 false check_0000010000 check_0000010001

private def box_000001001 : RayRectangle := box_00000100.half false true

private def pw45 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw46 := cornerPower qLo qHi (22550955/33554432:ℚ) (5326713282074,5326713282100) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (30939563/33554432:ℚ) (8793316618775,8793316618785) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (31974997/33554432:ℚ) (9264284195043,9264284195051) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (26745259/33554432:ℚ) (6980335649778,6980335649798) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw45,pw3,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (19115465/33554432:ℚ) (4099119691728,4099119691756) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (31698377/33554432:ℚ) (9137576696524,9137576696533) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (31216183/33554432:ℚ) (8918248676787,8918248676796) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (23309769/33554432:ℚ) (5613581555826,5613581555851) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw45,pw24,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw55 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw55.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_000001001 : Fin 3 → ℚ := ![(86605/1048576:ℚ), (5247637/16777216:ℚ), (-322807/524288:ℚ)]

private def mixed_000001001 : ℚ := (3365/131072:ℚ)

private def form_000001001 : CornerBilinear := cornerBilinearOf 1 shift_000001001 mixed_000001001

private theorem check_000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001001) (cross:=mixed_000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001001) (ps:=profiles) box_000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw16,pw16,pw56] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000100 :=
  adaptiveCornerCheck_split box_00000100 false check_000001000 check_000001001

private def box_00000101 : RayRectangle := box_0000010.half true true

private def box_000001010 : RayRectangle := box_00000101.half false false

private theorem check_000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001010 :=
  adaptiveCornerCheck_omitted (r:=box_000001010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4376936354876,4376936354903),
    (8031758343689,8031758343724),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000001011 : RayRectangle := box_00000101.half false true

private def pw57 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw58 := cornerPower qLo qHi (16699367/33554432:ℚ) (3308851682922,3308851682950) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33476583/33554432:ℚ) (9963252547280,9963252547283) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (31535129/33554432:ℚ) (9063102515672,9063102515681) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (18796519/33554432:ℚ) (3991246794838,3991246794865) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw29,pw57,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (15726347/33554432:ℚ) (3008526992886,3008526992913) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (32503563/33554432:ℚ) (9508182918775,9508182918782) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (30410997/33554432:ℚ) (8556410604069,8556410604080) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (19920651/33554432:ℚ) (4376137946391,4376137946419) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw45,pw57,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw66.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000001011 : Fin 3 → ℚ := ![(24665/262144:ℚ), (5648267/16777216:ℚ), (-605551/1048576:ℚ)]

private def mixed_000001011 : ℚ := (361/8192:ℚ)

private def form_000001011 : CornerBilinear := cornerBilinearOf 1 shift_000001011 mixed_000001011

private theorem check_000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001011) (cross:=mixed_000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001011) (ps:=profiles) box_000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw16,pw15,pw42] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000101 :=
  adaptiveCornerCheck_split box_00000101 false check_000001010 check_000001011

private theorem check_0000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000010 :=
  adaptiveCornerCheck_split box_0000010 true check_00000100 check_00000101

private def box_0000011 : RayRectangle := box_000001.half false true

private def pw67 := cornerPower qLo qHi (13783545/33554432:ℚ) (2441113557526,2441113557552) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (30560761/33554432:ℚ) (8623293035396,8623293035407) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (28159495/33554432:ℚ) (7574338026778,7574338026796) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (22172153/33554432:ℚ) (5185595518830,5185595518856) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw57,![pw67,pw68,pw69,pw70]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw66.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_0000011 : Fin 3 → ℚ := ![(12271/131072:ℚ), (5548635/16777216:ℚ), (-2483353/4194304:ℚ)]

private def mixed_0000011 : ℚ := (20993/524288:ℚ)

private def form_0000011 : CornerBilinear := cornerBilinearOf 1 shift_0000011 mixed_0000011

private theorem check_0000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000011) (cross:=mixed_0000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000011) (ps:=profiles) box_0000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt3 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw15,pw15,pw55] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_split box_000001 false check_0000010 check_0000011

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 true check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw72 := cornerPower qLo qHi (5764357/8388608:ℚ) (5517568668670,5517568668695) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (6818555/8388608:ℚ) (7200410465161,7200410465179) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (9958661/8388608:ℚ) (13124936714267,13124936714294) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw57,pw0,![pw72,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (619777/2097152:ℚ) (1448537167771,1448537167792) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1668353/2097152:ℚ) (6958998052724,6958998052744) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1477375/2097152:ℚ) (5739381999387,5739381999411) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw57,pw57,![pw75,pw76,pw77,pw76]⟩

private def pw78 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw66.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def shift_00001 : Fin 3 → ℚ := ![(964465/4194304:ℚ), (3546487/8388608:ℚ), (-217365/524288:ℚ)]

private def mixed_00001 : ℚ := (318637/1048576:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw39,pw39,pw80] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_omitted (r:=box_00010000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(3333333333331,3333333333358),
    (7596218781107,7596218781148),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001 : RayRectangle := box_0001000.half true true

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_omitted (r:=box_00010001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half true false

private def pw81 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw82 := cornerPower qLo qHi (12395541/33554432:ℚ) (2063138746109,2063138746134) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33367061/33554432:ℚ) (9911638915653,9911638915656) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (29547499/33554432:ℚ) (8174549811954,8174549811968) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16589845/33554432:ℚ) (3274522535675,3274522535702) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw45,pw81,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (10475125/33554432:ℚ) (1580002359388,1580002359410) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31446645/33554432:ℚ) (9022829947800,9022829947809) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (27273611/33554432:ℚ) (7200155642314,7200155642333) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (18863733/33554432:ℚ) (4013891342233,4013891342260) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw81,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw90.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00010010 : Fin 3 → ℚ := ![(121947/1048576:ℚ), (6207533/16777216:ℚ), (-134619/262144:ℚ)]

private def mixed_00010010 : ℚ := (11193/131072:ℚ)

private def form_00010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010 mixed_00010010

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010) (cross:=mixed_00010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010) (ps:=profiles) box_00010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw16,pw39,pw71] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00010011 : RayRectangle := box_0001001.half true true

private def box_000100110 : RayRectangle := box_00010011.half false false

private theorem check_000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100110 :=
  adaptiveCornerCheck_omitted (r:=box_000100110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100111 : RayRectangle := box_00010011.half false true

private def pw92 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw93 := cornerPower qLo qHi (11434097/33554432:ℚ) (1815323049240,1815323049264) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (32405617/33554432:ℚ) (9462810790106,9462810790112) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (28411791/33554432:ℚ) (7682179137768,7682179137784) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (17725553/33554432:ℚ) (3636867566512,3636867566539) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw92,pw81,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (4099041/16777216:ℚ) (1071379424562,1071379424581) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16681953/16777216:ℚ) (9910153548345,9910153548348) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (13726751/16777216:ℚ) (7275571716043,7275571716062) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (7244769/16777216:ℚ) (2642235605705,2642235605731) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw92,pw78,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (907449/4194304:ℚ) (883603059499,883603059516) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (4053177/4194304:ℚ) (9471975942763,9471975942769) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (3286855/4194304:ℚ) (6794933116948,6794933116969) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1956025/4194304:ℚ) (2984866419442,2984866419469) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw101,pw102,pw103,pw104]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw105.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_000100111 : Fin 3 → ℚ := ![(75525/524288:ℚ), (3417715/8388608:ℚ), (-872597/2097152:ℚ)]

private def mixed_000100111 : ℚ := (10241/65536:ℚ)

private def form_000100111 : CornerBilinear := cornerBilinearOf 1 shift_000100111 mixed_000100111

private theorem check_000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100111) (cross:=mixed_000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100111) (ps:=profiles) box_000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw16,pw55,pw107] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_split box_00010011 false check_000100110 check_000100111

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half false true

private def pw108 := cornerPower qLo qHi (448567/4194304:ℚ) (289245598924,289245598934) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3594295/4194304:ℚ) (7829505068426,7829505068442) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (2697161/4194304:ℚ) (4966822419741,4966822419767) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (2545719/4194304:ℚ) (4532123837998,4532123838025) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw57,pw78,![pw108,pw109,pw110,pw111]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw105.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_000101 : Fin 3 → ℚ := ![(719305/4194304:ℚ), (3543929/8388608:ℚ), (-870739/2097152:ℚ)]

private def mixed_000101 : ℚ := (196057/1048576:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 1 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt19 pt14 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw15,pw79,pw56] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private theorem check_0001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001100) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001101 : RayRectangle := box_000110.half true true

private theorem check_0001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_omitted (r:=box_0001101) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def box_0001110 : RayRectangle := box_000111.half true false

private def box_00011100 : RayRectangle := box_0001110.half false false

private def box_000111000 : RayRectangle := box_00011100.half false false

private theorem check_000111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111000 :=
  adaptiveCornerCheck_omitted (r:=box_000111000) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000111001 : RayRectangle := box_00011100.half false true

private def pw113 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw114 := cornerPower qLo qHi (6327455/33554432:ℚ) (710659652442,710659652457) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (31493279/33554432:ℚ) (9044046675587,9044046675596) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (25129825/33554432:ℚ) (6323993735796,6323993735818) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16813215/33554432:ℚ) (3344676665914,3344676665941) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw113,pw78,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (3302831/33554432:ℚ) (253605721154,253605721164) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32662959/33554432:ℚ) (9582192000441,9582192000447) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (23960145/33554432:ℚ) (5863847564901,5863847564925) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (13788591/33554432:ℚ) (2442530133230,2442530133256) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw113,pw13,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (5403249/33554432:ℚ) (553317375586,553317375600) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (30569073/33554432:ℚ) (8627010681552,8627010681563) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (23956879/33554432:ℚ) (5862580756056,5862580756080) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (17986161/33554432:ℚ) (3721980234326,3721980234354) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw24,pw78,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (2440875/33554432:ℚ) (157032224680,157032224688) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (31801003/33554432:ℚ) (9184510015906,9184510015915) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (22724949/33554432:ℚ) (5392000108636,5392000108661) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (15023787/33554432:ℚ) (2798303947276,2798303947303) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw126,pw127,pw128,pw129]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw41.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw130 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw130.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw130 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw131 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111001 : Fin 3 → ℚ := ![(124435/524288:ℚ), (8258657/16777216:ℚ), (-121361/1048576:ℚ)]

private def mixed_000111001 : ℚ := (31125/65536:ℚ)

private def form_000111001 : CornerBilinear := cornerBilinearOf 1 shift_000111001 mixed_000111001

private theorem check_000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111001) (cross:=mixed_000111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111001) (ps:=profiles) box_000111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw16,pw14,pw107] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_split box_00011100 false check_000111000 check_000111001

private def box_00011101 : RayRectangle := box_0001110.half false true

private def pw132 := cornerPower qLo qHi (52217/2097152:ℚ) (28708375929,28708375933) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1887225/2097152:ℚ) (8460554870510,8460554870523) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1258503/2097152:ℚ) (4451372158748,4451372158775) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1100793/2097152:ℚ) (3600232608307,3600232608335) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw57,pw13,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_00011101 : Fin 3 → ℚ := ![(701059/2097152:ℚ), (2318813/4194304:ℚ), (11333/131072:ℚ)]

private def mixed_00011101 : ℚ := (104655/131072:ℚ)

private def form_00011101 : CornerBilinear := cornerBilinearOf 1 shift_00011101 mixed_00011101

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011101) (cross:=mixed_00011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011101) (ps:=profiles) box_00011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt20 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw136,pw15,pw42,pw41] (by decide +kernel) (gx:=gap4Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 false check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_omitted (r:=box_00011110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011111 : RayRectangle := box_0001111.half false true

private def box_000111110 : RayRectangle := box_00011111.half true false

private def pw137 := cornerPower qLo qHi (138613/4194304:ℚ) (44967512459,44967512464) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (4070773/4194304:ℚ) (9537233186212,9537233186218) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (2744971/4194304:ℚ) (5107087587787,5107087587813) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1711477/4194304:ℚ) (2415415176391,2415415176417) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw24,pw40,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (35039/33554432:ℚ) (188327031,188327034) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (31422241/33554432:ℚ) (9011734371482,9011734371491) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (18909407/33554432:ℚ) (4029305981083,4029305981111) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (16742177/33554432:ℚ) (3322306162561,3322306162588) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw57,pw40,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw145.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw147 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000111110 : Fin 3 → ℚ := ![(1414669/2097152:ℚ), (6570867/8388608:ℚ), (2023905/1048576:ℚ)]

private def mixed_000111110 : ℚ := (115365/32768:ℚ)

private def form_000111110 : CornerBilinear := cornerBilinearOf 1 shift_000111110 mixed_000111110

private theorem check_000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111110) (cross:=mixed_000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111110) (ps:=profiles) box_000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw16,pw71,pw147] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_000111111 : RayRectangle := box_00011111.half true true

private theorem check_000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111111 :=
  adaptiveCornerCheck_omitted (r:=box_000111111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_split box_00011111 true check_000111110 check_000111111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 false check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010001) (main:=1) ![⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_omitted (r:=box_0010010) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010011 : RayRectangle := box_001001.half true true

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def pw148 := cornerPower qLo qHi (2321831/33554432:ℚ) (145067934486,145067934493) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (39621209/33554432:ℚ) (13013651036462,13013651036488) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (27487655/33554432:ℚ) (7289922485539,7289922485557) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw78,![pw148,pw149,pw150,pw148]⟩

private def pw151 := cornerPower qLo qHi (518045/2097152:ℚ) (1090214194374,1090214194394) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2627683/2097152:ℚ) (14296709120434,14296709120471) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (1566621/2097152:ℚ) (6298529896947,6298529896970) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw57,![pw151,pw152,pw153,pw151]⟩

private def pw154 := cornerPower qLo qHi (2843971/16777216:ℚ) (600232149719,600232149733) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (18127549/16777216:ℚ) (11305379836681,11305379836693) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (11232579/16777216:ℚ) (5294628308729,5294628308755) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1350333/16777216:ℚ) (184335421529,184335421537) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (12140117/33554432:ℚ) (1996164056487,1996164056511) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (38191531/33554432:ℚ) (12277278773192,12277278773212) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (20528725/33554432:ℚ) (4589740771264,4589740771291) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (3751509/33554432:ℚ) (310340604979,310340604989) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw57,![pw158,pw159,pw160,pw161]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw105.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(1313479/4194304:ℚ), (4449487/8388608:ℚ), (-3713729/4194304:ℚ)]

private def mixed_001010 : ℚ := (-242643/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw162,pw79,pw105] (by decide +kernel) (gx:=gap0Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half false true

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
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw163 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw163,pw164,pw163,pw163]⟩

private def pw165 := cornerPower qLo qHi (25951595/33554432:ℚ) (6654886200376,6654886200398) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (41157269/33554432:ℚ) (13822317879287,13822317879320) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (17562987/33554432:ℚ) (3584143561872,3584143561900) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw165,pw166,pw167,pw167]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw66.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00110 : Fin 3 → ℚ := ![(793869/4194304:ℚ), (1030909/2097152:ℚ), (-1693939/2097152:ℚ)]

private def mixed_00110 : ℚ := (-225481/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw168,pw14,pw169] (by decide +kernel) (gx:=gap0Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_omitted (r:=box_00111) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw170 := cornerPower qLo qHi (19127757/33554432:ℚ) (4103298273848,4103298273875) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (22815283/33554432:ℚ) (5426011278233,5426011278258) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (44293581/33554432:ℚ) (15528591190858,15528591190907) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw78,pw0,![pw170,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (2843635/16777216:ℚ) (600119757214,600119757228) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (11232243/16777216:ℚ) (5294377287493,5294377287518) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (9739277/16777216:ℚ) (4223209929191,4223209929219) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (15426547/16777216:ℚ) (8754397528446,8754397528457) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw78,pw57,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(-334349/4194304:ℚ), (2247673/8388608:ℚ), (-2675685/4194304:ℚ)]

private def mixed_01000 : ℚ := (-299491/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw56,pw79,pw177] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half true false

private def pw178 := cornerPower qLo qHi (112209/33554432:ℚ) (1191442673,1191442676) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (25278033/33554432:ℚ) (6383209930184,6383209930207) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (16665007/33554432:ℚ) (3298067483082,3298067483110) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw78,pw78,![pw178,pw179,pw180,pw179]⟩

private def pw181 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_010010 : Fin 3 → ℚ := ![(367703/1048576:ℚ), (1073859/2097152:ℚ), (-313961/2097152:ℚ)]

private def mixed_010010 : ℚ := (752835/1048576:ℚ)

private def form_010010 : CornerBilinear := cornerBilinearOf 1 shift_010010 mixed_010010

private theorem check_010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010) (cross:=mixed_010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010) (ps:=profiles) box_010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt20 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw55,pw42,pw39] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_010011 : RayRectangle := box_01001.half true true

private def pw182 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw183 := cornerPower qLo qHi (1077557/33554432:ℚ) (42969492071,42969492075) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (32476875/33554432:ℚ) (9495812133810,9495812133816) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (17854773/33554432:ℚ) (3678979046948,3678979046975) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (15699659/33554432:ℚ) (3000438913348,3000438913376) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw57,pw182,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (4818811/33554432:ℚ) (461506430834,461506430846) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (28735621/33554432:ℚ) (7821419450579,7821419450595) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (13207419/33554432:ℚ) (2281382293495,2281382293521) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (20347013/33554432:ℚ) (4525516145674,4525516145701) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw78,pw182,![pw187,pw188,pw189,pw190]⟩

private def gap17Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw191 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_010011 : Fin 3 → ℚ := ![(226525/2097152:ℚ), (8217151/16777216:ℚ), (-1001643/4194304:ℚ)]

private def mixed_010011 : ℚ := (-264927/1048576:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 1 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw191,pw15,pw169,pw44] (by decide +kernel) (gx:=gap11Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 true check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw192 := cornerPower qLo qHi (15210415/33554432:ℚ) (2853598660767,2853598660794) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (18344017/33554432:ℚ) (3840032944181,3840032944209) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (48764847/33554432:ℚ) (18085466523349,18085466523424) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw182,pw0,![pw192,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (4752849/16777216:ℚ) (1354601718987,1354601719008) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (12024367/16777216:ℚ) (5898247781392,5898247781416) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw182,pw182,![pw195,pw196,pw195,pw196]⟩

private def gap18Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw198 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-492583/4194304:ℚ), (3635759/8388608:ℚ), (-7938897/16777216:ℚ)]

private def mixed_0101 : ℚ := (-769545/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw55,pw71,pw198] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def box_01100000 : RayRectangle := box_0110000.half false false

private def box_011000000 : RayRectangle := box_01100000.half true false

private theorem check_011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000000 :=
  adaptiveCornerCheck_omitted (r:=box_011000000) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(3669518874201,3669518874229),
    (7596218781107,7596218781148),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011000001 : RayRectangle := box_01100000.half true true

private theorem check_011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000001 :=
  adaptiveCornerCheck_omitted (r:=box_011000001) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(3009222285514,3009222285541),
    (7142184228789,7142184228836),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_split box_01100000 true check_011000000 check_011000001

private def box_01100001 : RayRectangle := box_0110000.half false true

private def pw199 := cornerPower qLo qHi (2839079/33554432:ℚ) (199532178437,199532178445) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (30715353/33554432:ℚ) (8692532964046,8692532964057) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (15421991/33554432:ℚ) (2916766664309,2916766664336) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (18132441/33554432:ℚ) (3770071943686,3770071943713) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw81,pw182,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (5939853/33554432:ℚ) (642908400250,642908400265) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (31808883/33554432:ℚ) (9188117395600,9188117395608) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (14328461/33554432:ℚ) (2595831869237,2595831869263) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (15031667/33554432:ℚ) (2800630577096,2800630577123) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw81,pw13,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (2021593/8388608:ℚ) (1048332951295,1048332951314) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (7415591/8388608:ℚ) (8224974483612,8224974483626) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (3070169/8388608:ℚ) (2032919093664,2032919093689) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (4269863/8388608:ℚ) (3429008816994,3429008817022) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw78,pw13,![pw207,pw208,pw209,pw210]⟩

private def gap19Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100001 : Fin 3 → ℚ := ![(29355/524288:ℚ), (7998941/16777216:ℚ), (-1503983/2097152:ℚ)]

private def mixed_01100001 : ℚ := (-166787/262144:ℚ)

private def form_01100001 : CornerBilinear := cornerBilinearOf 1 shift_01100001 mixed_01100001

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001) (cross:=mixed_01100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001) (ps:=profiles) box_01100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt38 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw15,pw91,pw41] (by decide +kernel) (gx:=gap10Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 false check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half true true

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_omitted (r:=box_0110001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted (r:=box_011001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def pw211 := cornerPower qLo qHi (11484627/33554432:ℚ) (1828054590438,1828054590462) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (30458413/33554432:ℚ) (8577565107121,8577565107133) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (13681197/33554432:ℚ) (2412446691714,2412446691740) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw78,pw78,![pw211,pw212,pw211,pw213]⟩

private def pw214 := cornerPower qLo qHi (15970647/33554432:ℚ) (3082937297118,3082937297146) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (25972393/33554432:ℚ) (6663341303691,6663341303712) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (7582039/33554432:ℚ) (946610848150,946610848168) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (17583785/33554432:ℚ) (3590872986786,3590872986814) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw182,pw78,![pw214,pw215,pw216,pw217]⟩

private def gap20Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw218 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_011010 : Fin 3 → ℚ := ![(-492583/4194304:ℚ), (3635759/8388608:ℚ), (-2270645/4194304:ℚ)]

private def mixed_011010 : ℚ := (200867/1048576:ℚ)

private def form_011010 : CornerBilinear := cornerBilinearOf 1 shift_011010 mixed_011010

private theorem check_011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010) (cross:=mixed_011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010) (ps:=profiles) box_011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt44 pt40 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw39,pw218,pw42] (by decide +kernel) (gx:=gap17Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private theorem check_0110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_omitted (r:=box_0110110) (main:=1) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(2697513854924,2697513854951),
    (7596218781107,7596218781148),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def pw219 := cornerPower qLo qHi (13678219/33554432:ℚ) (2411614449649,2411614449675) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (28264821/33554432:ℚ) (7619290025559,7619290025576) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (9483915/33554432:ℚ) (1349685026793,1349685026814) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (15681909/33554432:ℚ) (2995064039686,2995064039713) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw78,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (10293605/16777216:ℚ) (4610482801032,4610482801059) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (14872219/16777216:ℚ) (8261074265621,8261074265635) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4002149/16777216:ℚ) (1031518715603,1031518715622) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (4386459/16777216:ℚ) (1192865890085,1192865890105) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw13,pw57,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (5758425/8388608:ℚ) (5508571906181,5508571906206) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (6824487/8388608:ℚ) (7210341523208,7210341523226) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1564121/8388608:ℚ) (698067406259,698067406275) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (2630183/8388608:ℚ) (1590919310664,1590919310687) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw182,pw57,![pw227,pw228,pw229,pw230]⟩

private def gap21Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0110111 : Fin 3 → ℚ := ![(-20607/1048576:ℚ), (3934811/8388608:ℚ), (-2868749/4194304:ℚ)]

private def mixed_0110111 : ℚ := (-77031/262144:ℚ)

private def form_0110111 : CornerBilinear := cornerBilinearOf 1 shift_0110111 mixed_0110111

private theorem check_0110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110111) (cross:=mixed_0110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110111) (ps:=profiles) box_0110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw231,pw181,pw147] (by decide +kernel) (gx:=gap21Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_omitted (r:=box_0111) (main:=1) ![⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def pw232 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw233 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw232,pw232,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (31220139/33554432:ℚ) (8920040070936,8920040070945) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (2334293/33554432:ℚ) (146303962443,146303962450) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (35888725/33554432:ℚ) (11124840767368,11124840767379) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw182,![pw234,pw235,pw235,pw236]⟩

private def gap22Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_10 : Fin 3 → ℚ := ![(-4937225/16777216:ℚ), (3635759/8388608:ℚ), (-7938897/16777216:ℚ)]

private def mixed_10 : ℚ := (-6478021/16777216:ℚ)

private def form_10 : CornerBilinear := cornerBilinearOf 1 shift_10 mixed_10

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10) (cross:=mixed_10)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10) (ps:=profiles) box_10 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw42,pw107,pw237] (by decide +kernel) (gx:=gap22Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def pw238 := cornerPower qLo qHi (9551571/16777216:ℚ) (4094932148814,4094932148842) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (7225645/16777216:ℚ) (2631189500626,2631189500653) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1162963/16777216:ℚ) (145473664968,145473664975) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (15614253/16777216:ℚ) (8923829334144,8923829334154) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw57,pw182,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (34193341/33554432:ℚ) (10303468587561,10303468587566) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (16138307/33554432:ℚ) (3134391417294,3134391417321) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (638909/33554432:ℚ) (18766001923,18766001927) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw57,pw57,![pw242,pw243,pw244,pw243]⟩

private def gap23Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100 : Fin 3 → ℚ := ![(-302209/2097152:ℚ), (3635759/8388608:ℚ), (-2569697/4194304:ℚ)]

private def mixed_1100 : ℚ := (-1562197/4194304:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 1 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt48 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw79,pw181,pw39] (by decide +kernel) (gx:=gap23Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half true true

private def pw245 := cornerPower qLo qHi (37688351/33554432:ℚ) (12021892499255,12021892499273) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (29420513/33554432:ℚ) (8118937445168,8118937445183) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (4133919/33554432:ℚ) (361954711602,361954711613) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw182,pw0,![pw245,pw246,pw247,pw247]⟩

private def pw248 := cornerPower qLo qHi (50333129/33554432:ℚ) (19015961800591,19015961800676) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (16775735/33554432:ℚ) (3332866972909,3332866972937) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (1481/33554432:ℚ) (1250774,1250777) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw57,pw0,![pw248,pw249,pw250,pw250]⟩

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(-160737/1048576:ℚ), (8398167/16777216:ℚ), (-6266043/8388608:ℚ)]

private def mixed_1101 : ℚ := (-1485137/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 1 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt53 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw231,pw136,pw66] (by decide +kernel) (gx:=gap23Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def pw252 := cornerPower qLo qHi (61976451/33554432:ℚ) (26445741826698,26445741826874) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (5132413/33554432:ℚ) (510007696408,510007696421) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw252,pw253,pw253,pw253]⟩

private def pw254 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(-3728389/8388608:ℚ), (9791071/16777216:ℚ), (-7463223/8388608:ℚ)]

private def mixed_111 : ℚ := (473675/8388608:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 1 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt54 pt50 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw254,pw66,pw191,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)], ![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1101Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox11101Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)]⟩,
  ⟨![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(5804421346729/13068000000000:ℚ), (10131432360953/23958000000000:ℚ), (19110771020263/143748000000000:ℚ)]⟩,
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

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (12550209/16777216:ℚ) (6312268462135,6312268462158) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (21004223/16777216:ℚ) (14278128921377,14278128921414) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (5467825/16777216:ℚ) (1691505345534,1691505345557) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19697999/16777216:ℚ) (12896604965015,12896604965040) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13856433/16777216:ℚ) (7384815034379,7384815034397) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (18316823/33554432:ℚ) (3831014238658,3831014238685) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32014825/33554432:ℚ) (9282580652506,9282580652514) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (35094039/33554432:ℚ) (10736940783462,10736940783471) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4496021/33554432:ℚ) (413477670171,413477670183) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (29058411/33554432:ℚ) (7961129090932,7961129090947) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (21273237/33554432:ℚ) (4856350966007,4856350966033) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(339193/4194304:ℚ), (2292945/8388608:ℚ), (-1272057/2097152:ℚ)]

private def mixed_0000 : ℚ := (171983/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw19 := cornerPower qLo qHi (2156609/16777216:ℚ) (387150714334,387150714345) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (18814911/16777216:ℚ) (11992315204509,11992315204527) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (14739521/16777216:ℚ) (8144552282694,8144552282709) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (788355/33554432:ℚ) (26184941261,26184941265) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (25954179/33554432:ℚ) (6655936469811,6655936469832) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (24377469/33554432:ℚ) (6026547398323,6026547398346) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (15988861/33554432:ℚ) (3088511866481,3088511866508) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_00010 : Fin 3 → ℚ := ![(867621/2097152:ℚ), (4625091/8388608:ℚ), (15499/262144:ℚ)]

private def mixed_00010 : ℚ := (167257/262144:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private def pw32 := cornerPower qLo qHi (333897/8388608:ℚ) (60385108284,60385108289) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (9103287/8388608:ℚ) (11383593499220,11383593499233) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (7673929/8388608:ℚ) (8683726455848,8683726455860) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (1314099/33554432:ℚ) (58852471038,58852471043) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (32240333/33554432:ℚ) (9386427062627,9386427062634) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (26479923/33554432:ℚ) (6870894431859,6870894431879) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (9702707/33554432:ℚ) (1399367881772,1399367881794) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (403623/16777216:ℚ) (27186385931,27186385935) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (15083687/16777216:ℚ) (8448023321921,8448023321934) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (14276441/16777216:ℚ) (7742731908451,7742731908468) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3790681/16777216:ℚ) (946476886101,946476886119) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw26,![pw40,pw41,pw42,pw43]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_0001100 : Fin 3 → ℚ := ![(4994489/8388608:ℚ), (2907755/4194304:ℚ), (1272331/1048576:ℚ)]

private def mixed_0001100 : ℚ := (856285/524288:ℚ)

private def form_0001100 : CornerBilinear := cornerBilinearOf 0 shift_0001100 mixed_0001100

private theorem check_0001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001100) (cross:=mixed_0001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001100) (ps:=profiles) box_0001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0001101 : RayRectangle := box_000110.half true true

private def pw50 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw51 := cornerPower qLo qHi (742185/33554432:ℚ) (23796346595,23796346599) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (34296617/33554432:ℚ) (10352836372267,10352836372272) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (32812247/33554432:ℚ) (9651699721044,9651699721049) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw50,![pw51,pw52,pw53,pw51]⟩

private def pw54 := cornerPower qLo qHi (3686609/33554432:ℚ) (301874416343,301874416353) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (28852433/33554432:ℚ) (7871872474501,7871872474517) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (29867823/33554432:ℚ) (8315454166016,8315454166030) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (4701999/33554432:ℚ) (443901119314,443901119326) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw35,pw50,![pw54,pw55,pw56,pw57]⟩

private def gap4Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw59 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def shift_0001101 : Fin 3 → ℚ := ![(4257335/16777216:ℚ), (156235/524288:ℚ), (-3186981/2097152:ℚ)]

private def mixed_0001101 : ℚ := (-400795/262144:ℚ)

private def form_0001101 : CornerBilinear := cornerBilinearOf 0 shift_0001101 mixed_0001101

private theorem check_0001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001101) (cross:=mixed_0001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001101) (ps:=profiles) box_0001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt8 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw58,pw59,pw27] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def pw60 := cornerPower qLo qHi (6991917/33554432:ℚ) (832524538973,832524538990) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (23769133/33554432:ℚ) (5789928250191,5789928250215) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (26562515/33554432:ℚ) (6904892118857,6904892118877) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (9785299/33554432:ℚ) (1418294568876,1418294568897) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw50,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000111 : Fin 3 → ℚ := ![(3174683/16777216:ℚ), (222249/1048576:ℚ), (-2207483/2097152:ℚ)]

private def mixed_000111 : ℚ := (-601427/524288:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 0 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw65,pw30,pw14] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half true false

private def pw66 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw67 := cornerPower qLo qHi (698527/16777216:ℚ) (64848674269,64848674274) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (16951455/16777216:ℚ) (10165104828584,10165104828588) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (16602977/16777216:ℚ) (9835895172007,9835895172011) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw67,pw68,pw69,pw67]⟩

private def pw70 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw71 := cornerPower qLo qHi (1030613/16777216:ℚ) (120121556711,120121556717) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (15710677/16777216:ℚ) (9011331181017,9011331181027) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (15746603/16777216:ℚ) (9044013448943,9044013448953) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1066539/16777216:ℚ) (126825614782,126825614788) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw70,pw50,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (2803129/33554432:ℚ) (195542489005,195542489014) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31114681/33554432:ℚ) (8872330994076,8872330994086) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (31799879/33554432:ℚ) (9183995503339,9183995503347) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (1391175/33554432:ℚ) (64416682782,64416682787) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw66,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw79.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap8Cap : ℚ := 4*(pw80.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw80 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0010000000 : Fin 3 → ℚ := ![(5482703/16777216:ℚ), (778111/2097152:ℚ), (-826853/524288:ℚ)]

private def mixed_0010000000 : ℚ := (-43517/32768:ℚ)

private def form_0010000000 : CornerBilinear := cornerBilinearOf 0 shift_0010000000 mixed_0010000000

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000000) (cross:=mixed_0010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000000) (ps:=profiles) box_0010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw82,pw59,pw81] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0010000001 : RayRectangle := box_001000000.half true true

private def box_00100000010 : RayRectangle := box_0010000001.half false false

private def box_001000000100 : RayRectangle := box_00100000010.half false false

private theorem check_001000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000000101 : RayRectangle := box_00100000010.half false true

private def pw83 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1733917/33554432:ℚ) (91326020905,91326020911) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33191197/33554432:ℚ) (9828967959015,9828967959019) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (32869091/33554432:ℚ) (9678214706823,9678214706828) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (685341/33554432:ℚ) (20973066373,20973066377) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw83,pw66,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (614397/8388608:ℚ) (158739819004,158739819011) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (8216573/8388608:ℚ) (9676908479898,9676908479903) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (8298499/8388608:ℚ) (9830281723767,9830281723772) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (352253/8388608:ℚ) (65730636640,65730636645) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw83,pw44,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw93 := cornerPower qLo qHi (2081517/33554432:ℚ) (122001153635,122001153641) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (32490221/33554432:ℚ) (9501997710343,9501997710349) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (32521491/33554432:ℚ) (9516496486593,9516496486599) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (15635/33554432:ℚ) (52415109,52415112) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw92,pw66,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (2821181/33554432:ℚ) (197542161610,197542161618) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32181309/33554432:ℚ) (9359205330770,9359205330777) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (32830403/33554432:ℚ) (9660165701663,9660165701668) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (724029/33554432:ℚ) (22880320021,22880320025) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw92,pw44,![pw97,pw98,pw99,pw100]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw48.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw101.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def shift_001000000101 : Fin 3 → ℚ := ![(5487153/16777216:ℚ), (192681/524288:ℚ), (-347583/262144:ℚ)]

private def mixed_001000000101 : ℚ := (-15993/16384:ℚ)

private def form_001000000101 : CornerBilinear := cornerBilinearOf 0 shift_001000000101 mixed_001000000101

private theorem check_001000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000000101) (cross:=mixed_001000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000000101) (ps:=profiles) box_001000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw59,pw59,pw102] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000010 :=
  adaptiveCornerCheck_split box_00100000010 false check_001000000100 check_001000000101

private def box_00100000011 : RayRectangle := box_0010000001.half false true

private def pw103 := cornerPower qLo qHi (3568939/33554432:ℚ) (286746040553,286746040563) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (30831915/33554432:ℚ) (8744874726070,8744874726081) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (32082645/33554432:ℚ) (9313766912750,9313766912757) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (625365/33554432:ℚ) (18139403087,18139403091) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw70,pw44,![pw103,pw104,pw105,pw106]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw79.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000011 : Fin 3 → ℚ := ![(5003373/16777216:ℚ), (176555/524288:ℚ), (-303783/262144:ℚ)]

private def mixed_00100000011 : ℚ := (-13073/16384:ℚ)

private def form_00100000011 : CornerBilinear := cornerBilinearOf 0 shift_00100000011 mixed_00100000011

private theorem check_00100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000011) (cross:=mixed_00100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000011) (ps:=profiles) box_00100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt14 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw65,pw59,pw102] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_split box_0010000001 false check_00100000010 check_00100000011

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 true check_0010000000 check_0010000001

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

private theorem check_00100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_omitted (r:=box_00100000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (0,0),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def pw107 := cornerPower qLo qHi (2183203/16777216:ℚ) (394744742601,394744742613) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (15814691/16777216:ℚ) (9106073547435,9106073547443) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (16691165/16777216:ℚ) (9918828689377,9918828689380) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1134627/16777216:ℚ) (139895910685,139895910692) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw92,pw26,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (2576003/16777216:ℚ) (513096991883,513096991896) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (15158915/16777216:ℚ) (8514900619212,8514900619224) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16298365/16777216:ℚ) (9551415529045,9551415529051) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (478851/16777216:ℚ) (35644663179,35644663183) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw70,pw26,![pw111,pw112,pw113,pw114]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw102.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000011 : Fin 3 → ℚ := ![(606565/2097152:ℚ), (84665/262144:ℚ), (-1064279/1048576:ℚ)]

private def mixed_0010000011 : ℚ := (-18921/32768:ℚ)

private def form_0010000011 : CornerBilinear := cornerBilinearOf 0 shift_0010000011 mixed_0010000011

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011) (cross:=mixed_0010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011) (ps:=profiles) box_0010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw65,pw59,pw81] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw115 := cornerPower qLo qHi (6774089/33554432:ℚ) (791792080687,791792080703) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (27745609/33554432:ℚ) (7398648967388,7398648967406) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (30974647/33554432:ℚ) (8809125845255,8809125845266) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1614519/33554432:ℚ) (81561319627,81561319632) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw35,pw26,![pw115,pw116,pw117,pw118]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001 : Fin 3 → ℚ := ![(3338309/16777216:ℚ), (471769/2097152:ℚ), (-30329/65536:ℚ)]

private def mixed_00100001 : ℚ := (825/65536:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt21 pt10 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw48,pw59,pw46] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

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

private def box_0010001010 : RayRectangle := box_001000101.half true false

private def box_00100010100 : RayRectangle := box_0010001010.half false false

private theorem check_00100010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010100 :=
  adaptiveCornerCheck_omitted (r:=box_00100010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100010101 : RayRectangle := box_0010001010.half false true

private def box_001000101010 : RayRectangle := box_00100010101.half true false

private def pw119 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (4756889/33554432:ℚ) (452142384009,452142384021) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (30971289/33554432:ℚ) (8807612240928,8807612240938) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (32991847/33554432:ℚ) (9735565993716,9735565993720) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1611161/33554432:ℚ) (81292614212,81292614217) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw119,pw26,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.1)

private def pw125 := cornerPower qLo qHi (5560945/33554432:ℚ) (579130215536,579130215550) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (30726769/33554432:ℚ) (8697654155273,8697654155284) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33236367/33554432:ℚ) (9850177285892,9850177285896) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (2415217/33554432:ℚ) (154423995294,154423995301) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw119,pw124,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (5963091/33554432:ℚ) (646899453583,646899453598) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (30080339/33554432:ℚ) (8409425415375,8409425415388) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (32834221/33554432:ℚ) (9661946349552,9661946349558) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1768787/33554432:ℚ) (94254062023,94254062029) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw70,pw124,![pw129,pw130,pw131,pw132]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw79.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw45.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def shift_001000101010 : Fin 3 → ℚ := ![(2296761/8388608:ℚ), (157287/524288:ℚ), (-483609/524288:ℚ)]

private def mixed_001000101010 : ℚ := (-7029/16384:ℚ)

private def form_001000101010 : CornerBilinear := cornerBilinearOf 0 shift_001000101010 mixed_001000101010

private theorem check_001000101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101010) (cross:=mixed_001000101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101010) (ps:=profiles) box_001000101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw48,pw59,pw81] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_001000101011 : RayRectangle := box_00100010101.half true true

private theorem check_001000101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101011 :=
  adaptiveCornerCheck_omitted (r:=box_001000101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(123456790122,123456790128),
    (1316872427980,1316872428031),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010101 :=
  adaptiveCornerCheck_split box_00100010101 true check_001000101010 check_001000101011

private theorem check_0010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001010 :=
  adaptiveCornerCheck_split box_0010001010 false check_00100010100 check_00100010101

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

private def pw134 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw135 := cornerPower qLo qHi (1696125/8388608:ℚ) (793721678632,793721678649) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (7463293/8388608:ℚ) (8308990091593,8308990091606) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (8265347/8388608:ℚ) (9768110829175,9768110829179) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (647549/8388608:ℚ) (172528303805,172528303813) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw70,pw134,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw140 := cornerPower qLo qHi (744391/4194304:ℚ) (645530806847,645530806862) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3627975/4194304:ℚ) (7946105124777,7946105124792) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (3974201/4194304:ℚ) (9181125139589,9181125139597) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (42041/4194304:ℚ) (6787045747,6787045750) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw139,pw26,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (7611659/33554432:ℚ) (952478781688,952478781706) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (28583179/33554432:ℚ) (7755757505271,7755757505288) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32234229/33554432:ℚ) (9383610559374,9383610559381) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1320203/33554432:ℚ) (59286340794,59286340799) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw139,pw134,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw148.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001100 : Fin 3 → ℚ := ![(2159763/8388608:ℚ), (36691/131072:ℚ), (-230109/262144:ℚ)]

private def mixed_0010001100 : ℚ := (-24037/65536:ℚ)

private def form_0010001100 : CornerBilinear := cornerBilinearOf 0 shift_0010001100 mixed_0010001100

private theorem check_0010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001100) (cross:=mixed_0010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001100) (ps:=profiles) box_0010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw30,pw59,pw81] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0010001101 : RayRectangle := box_001000110.half true true

private def box_00100011010 : RayRectangle := box_0010001101.half false false

private theorem check_00100011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011010 :=
  adaptiveCornerCheck_omitted (r:=box_00100011010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(175838397709,175838397717),
    (1316872427980,1316872428031),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100011011 : RayRectangle := box_0010001101.half false true

private def pw149 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (3598181/16777216:ℚ) (871436211941,871436211958) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (14608229/16777216:ℚ) (8029867243522,8029867243537) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (16324763/16777216:ℚ) (9575946760861,9575946760867) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (976741/16777216:ℚ) (110322895619,110322895625) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw149,pw134,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (8874693/33554432:ℚ) (1214873678905,1214873678925) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (28797637/33554432:ℚ) (7848190272183,7848190272199) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33068347/33554432:ℚ) (9771369811906,9771369811911) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (3631813/33554432:ℚ) (294793800492,294793800502) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw149,pw13,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (4649723/16777216:ℚ) (1308313391707,1308313391728) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (14086907/16777216:ℚ) (7580443454338,7580443454356) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (16321797/16777216:ℚ) (9573189347367,9573189347373) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1503995/16777216:ℚ) (218672301808,218672301816) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw139,pw13,![pw158,pw159,pw160,pw161]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw148.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw133.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def shift_00100011011 : Fin 3 → ℚ := ![(1042191/4194304:ℚ), (137359/524288:ℚ), (-885067/1048576:ℚ)]

private def mixed_00100011011 : ℚ := (-591/2048:ℚ)

private def form_00100011011 : CornerBilinear := cornerBilinearOf 0 shift_00100011011 mixed_00100011011

private theorem check_00100011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011011) (cross:=mixed_00100011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011011) (ps:=profiles) box_00100011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw79,pw59,pw45] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_0010001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001101 :=
  adaptiveCornerCheck_split box_0010001101 false check_00100011010 check_00100011011

private theorem check_001000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000110 :=
  adaptiveCornerCheck_split box_001000110 true check_0010001100 check_0010001101

private def box_001000111 : RayRectangle := box_00100011.half false true

private def pw163 := cornerPower qLo qHi (10157641/33554432:ℚ) (1504778455864,1504778455886) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (26934857/33554432:ℚ) (7058928112968,7058928112987) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31785399/33554432:ℚ) (9177368214466,9177368214474) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1769033/33554432:ℚ) (94274839667,94274839673) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw163,pw164,pw165,pw166]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw15.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000111 : Fin 3 → ℚ := ![(4029955/16777216:ℚ), (268849/1048576:ℚ), (-219651/262144:ℚ)]

private def mixed_001000111 : ℚ := (-19617/65536:ℚ)

private def form_001000111 : CornerBilinear := cornerBilinearOf 0 shift_001000111 mixed_001000111

private theorem check_001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000111) (cross:=mixed_001000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000111) (ps:=profiles) box_001000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt31 pt22 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw79,pw59,pw81] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_split box_00100011 false check_001000110 check_001000111

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw167 := cornerPower qLo qHi (13819321/33554432:ℚ) (2451163585718,2451163585744) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (22207929/33554432:ℚ) (5198863547754,5198863547780) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (28123719/33554432:ℚ) (7559091561960,7559091561977) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2957895/33554432:ℚ) (212928423545,212928423553) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw167,pw168,pw169,pw170]⟩

private def gap23Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(3174683/16777216:ℚ), (222249/1048576:ℚ), (-836461/1048576:ℚ)]

private def mixed_001001 : ℚ := (-89093/262144:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt32 pt11 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw79,pw65,pw49] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private theorem check_001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_omitted (r:=box_001010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (2962962962958,2962962963027),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_00101010 : RayRectangle := box_0010101.half true false

private def box_001010100 : RayRectangle := box_00101010.half false false

private theorem check_001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010100 :=
  adaptiveCornerCheck_omitted (r:=box_001010100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (1975308641971,1975308642033),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010101 : RayRectangle := box_00101010.half false true

private def pw172 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw173 := cornerPower qLo qHi (3186151/8388608:ℚ) (2155978597203,2155978597228) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (6856167/8388608:ℚ) (7263464067388,7263464067406) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8348185/8388608:ℚ) (9923731589790,9923731589794) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1613287/8388608:ℚ) (733164278594,733164278610) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw139,pw172,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (13631205/33554432:ℚ) (2398489806771,2398489806797) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (26214117/33554432:ℚ) (6761900677489,6761900677509) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (32506139/33554432:ℚ) (9509377295894,9509377295900) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (5242597/33554432:ℚ) (527470063308,527470063322) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw35,pw172,![pw177,pw178,pw179,pw180]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_001010101 : Fin 3 → ℚ := ![(3950107/16777216:ℚ), (247193/1048576:ℚ), (-429321/524288:ℚ)]

private def mixed_001010101 : ℚ := (-14203/65536:ℚ)

private def form_001010101 : CornerBilinear := cornerBilinearOf 0 shift_001010101 mixed_001010101

private theorem check_001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010101) (cross:=mixed_001010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010101) (ps:=profiles) box_001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw17,pw59,pw64] (by decide +kernel) (gx:=gap21Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_00101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101010 :=
  adaptiveCornerCheck_split box_00101010 false check_001010100 check_001010101

private def box_00101011 : RayRectangle := box_0010101.half true true

private theorem check_00101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101011 :=
  adaptiveCornerCheck_omitted (r:=box_00101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (2962962962958,2962962963027),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_split box_0010101 true check_00101010 check_00101011

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def box_0010110 : RayRectangle := box_001011.half false false

private def box_00101100 : RayRectangle := box_0010110.half true false

private def pw182 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw183 := cornerPower qLo qHi (1488419/4194304:ℚ) (1935844075716,1935844075740) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (3061283/4194304:ℚ) (6070803766270,6070803766293) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3754461/4194304:ℚ) (8389649110599,8389649110611) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (84445/4194304:ℚ) (20500636640,20500636643) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw182,pw13,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (15433023/33554432:ℚ) (2920074358370,2920074358397) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (23821631/33554432:ℚ) (5810209838648,5810209838673) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (30704321/33554432:ℚ) (8687585092084,8687585092095) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (2850111/33554432:ℚ) (200762452160,200762452169) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw182,pw172,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw191.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw191 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_00101100 : Fin 3 → ℚ := ![(3693721/16777216:ℚ), (451655/2097152:ℚ), (-844527/1048576:ℚ)]

private def mixed_00101100 : ℚ := (-52107/262144:ℚ)

private def form_00101100 : CornerBilinear := cornerBilinearOf 0 shift_00101100 mixed_00101100

private theorem check_00101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101100) (cross:=mixed_00101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101100) (ps:=profiles) box_00101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw148,pw59,pw46] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_00101101 : RayRectangle := box_0010110.half true true

private def pw193 := cornerPower qLo qHi (17167635/33554432:ℚ) (3457111863507,3457111863535) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (25556243/33554432:ℚ) (6494917147885,6494917147907) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (33164013/33554432:ℚ) (9816211994579,9816211994583) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8779027/33554432:ℚ) (1194182706105,1194182706125) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (19011921/33554432:ℚ) (4063983026132,4063983026160) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (23206225/33554432:ℚ) (5574110291757,5574110291782) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (31319727/33554432:ℚ) (8965180199734,8965180199744) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (6429009/33554432:ℚ) (728822253971,728822253987) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw182,pw3,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw201.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw202 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_00101101 : Fin 3 → ℚ := ![(3708817/16777216:ℚ), (211369/1048576:ℚ), (-847043/1048576:ℚ)]

private def mixed_00101101 : ℚ := (-10617/65536:ℚ)

private def form_00101101 : CornerBilinear := cornerBilinearOf 0 shift_00101101 mixed_00101101

private theorem check_00101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101101) (cross:=mixed_00101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101101) (ps:=profiles) box_00101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw202,pw203,pw59,pw162] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_split box_0010110 true check_00101100 check_00101101

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw204 := cornerPower qLo qHi (10445555/16777216:ℚ) (4718817064672,4718817064699) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (14720269/16777216:ℚ) (8127697905179,8127697905194) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (2056947/16777216:ℚ) (359179681942,359179681953) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw204,pw204,pw205,pw206]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010111 : Fin 3 → ℚ := ![(35167/262144:ℚ), (152403/2097152:ℚ), (-2746365/4194304:ℚ)]

private def mixed_0010111 : ℚ := (8195/131072:ℚ)

private def form_0010111 : CornerBilinear := cornerBilinearOf 0 shift_0010111 mixed_0010111

private theorem check_0010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010111) (cross:=mixed_0010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010111) (ps:=profiles) box_0010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt39 pt33 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw191,pw15,pw48,pw64] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def pw207 := cornerPower qLo qHi (15330083/33554432:ℚ) (2889263968609,2889263968636) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (32107299/33554432:ℚ) (9325113341028,9325113341036) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (35001565/33554432:ℚ) (10692133266546,10692133266554) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw207,pw208,pw209,pw207]⟩

private def pw210 := cornerPower qLo qHi (5607247/8388608:ℚ) (5281123485830,5281123485856) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (7704399/8388608:ℚ) (8738438581763,8738438581774) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (9072817/8388608:ℚ) (11323261596778,11323261596791) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw210,pw211,pw212,pw210]⟩

private def pw213 := cornerPower qLo qHi (8084207/16777216:ℚ) (3143664381303,3143664381331) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (15424239/16777216:ℚ) (8752321691067,8752321691078) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (17081617/16777216:ℚ) (10289093300788,10289093300793) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (7035631/16777216:ℚ) (2522368057924,2522368057951) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw92,pw3,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (728181/1048576:ℚ) (5610537047425,5610537047450) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (924789/1048576:ℚ) (8194619485149,8194619485163) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1106827/1048576:ℚ) (10894684361746,10894684361755) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (662645/1048576:ℚ) (4831554451978,4831554452005) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw92,pw35,![pw217,pw218,pw219,pw220]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw48.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw221 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw222 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00110000 : Fin 3 → ℚ := ![(3334783/16777216:ℚ), (279191/1048576:ℚ), (-3456169/4194304:ℚ)]

private def mixed_00110000 : ℚ := (-34473/262144:ℚ)

private def form_00110000 : CornerBilinear := cornerBilinearOf 0 shift_00110000 mixed_00110000

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110000) (cross:=mixed_00110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110000) (ps:=profiles) box_00110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw221,pw65,pw58,pw222] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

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

private def pw223 := cornerPower qLo qHi (29669385/33554432:ℚ) (8228060347938,8228060347952) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (37439479/33554432:ℚ) (11896312531587,11896312531604) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw223,pw223,pw224,pw223]⟩

private def pw225 := cornerPower qLo qHi (6045321/8388608:ℚ) (5949857149058,5949857149082) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7093897/8388608:ℚ) (7666670007062,7666670007078) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (8634743/8388608:ℚ) (10469028001809,10469028001816) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (4996745/8388608:ℚ) (4399254998988,4399254999015) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw70,pw35,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (31475133/33554432:ℚ) (9035788737708,9035788737717) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (27280829/33554432:ℚ) (7203176071972,7203176071991) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (35633731/33554432:ℚ) (10999820511890,10999820511900) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw70,pw0,![pw229,pw230,pw231,pw230]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw15.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011001 : Fin 3 → ℚ := ![(3333899/16777216:ℚ), (126303/524288:ℚ), (-3473709/4194304:ℚ)]

private def mixed_0011001 : ℚ := (-13363/131072:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw48,pw47,pw30] (by decide +kernel) (gx:=gap7Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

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

private def box_0011110 : RayRectangle := box_001111.half true false

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_omitted (r:=box_0011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_omitted (r:=box_0011111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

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

private def pw232 := cornerPower qLo qHi (12049877/33554432:ℚ) (1972697722608,1972697722632) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (21504555/33554432:ℚ) (4940312788586,4940312788612) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (45604309/33554432:ℚ) (16263190308483,16263190308539) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw232,pw233,pw232,pw234]⟩

private def pw235 := cornerPower qLo qHi (889845/2097152:ℚ) (2569767448858,2569767448885) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (1207307/2097152:ℚ) (4167798089380,4167798089408) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw50,pw50,![pw235,pw235,pw236,pw236]⟩

private def gap32Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw238 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (1143005/8388608:ℚ), (-9510181/16777216:ℚ)]

private def mixed_010 : ℚ := (-978657/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt11 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw237,pw65,pw148,pw238] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw239 := cornerPower qLo qHi (10519769/33554432:ℚ) (1590688510642,1590688510664) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (18908377/33554432:ℚ) (4028958123371,4028958123399) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (23034663/33554432:ℚ) (5508936933952,5508936933977) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (14646055/33554432:ℚ) (2687615702828,2687615702855) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw50,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (24622821/33554432:ℚ) (6122966561949,6122966561972) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (16234213/33554432:ℚ) (3163965659080,3163965659108) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (25708827/33554432:ℚ) (6556486091386,6556486091407) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (543003/33554432:ℚ) (14501573028,14501573032) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw243,pw244,pw245,pw246]⟩

private def gap34Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(2729595/16777216:ℚ), (166613/1048576:ℚ), (-5918303/8388608:ℚ)]

private def mixed_01100 : ℚ := (-203859/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt40 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw221,pw30,pw171] (by decide +kernel) (gx:=gap1Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw247 := cornerPower qLo qHi (17702679/16777216:ℚ) (10888295447236,10888295447245) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (9314071/16777216:ℚ) (3934728097295,3934728097322) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (15851753/16777216:ℚ) (9139920203506,9139920203515) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw247,pw248,pw249,pw248]⟩

private def pw250 := cornerPower qLo qHi (38471/32768:ℚ) (12895726043236,12895726043261) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (13895/32768:ℚ) (2567181819730,2567181819756) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (27065/32768:ℚ) (7385530515769,7385530515787) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw250,pw251,pw252,pw251]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101 : Fin 3 → ℚ := ![(1725701/8388608:ℚ), (179957/1048576:ℚ), (-3320055/4194304:ℚ)]

private def mixed_01101 : ℚ := (-257235/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw191,pw65,pw237] (by decide +kernel) (gx:=gap1Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw253 := cornerPower qLo qHi (10891965/8388608:ℚ) (15127272869138,15127272869183) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (2503357/8388608:ℚ) (1471058082799,1471058082821) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (5885251/8388608:ℚ) (5702099468665,5702099468689) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw253,pw254,pw255,pw254]⟩

private def gap36Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw256 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (476553/4194304:ℚ), (-3138281/4194304:ℚ)]

private def mixed_0111 : ℚ := (-455805/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt53 pt49 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw202,pw17,pw202] (by decide +kernel) (gx:=gap6Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw257 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw258 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw257,pw257,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (64194231/33554432:ℚ) (27961278013987,27961278014183) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2914633/33554432:ℚ) (208013566855,208013566863) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw259,pw260,pw260,pw260]⟩

private def gap37Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw261 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw262 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(2036449/33554432:ℚ), (852179/33554432:ℚ), (-22063305/33554432:ℚ)]

private def mixed_1 : ℚ := (-8550489/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw31,pw221,pw262] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)], ![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)], ![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)], ![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(5804421346729/13068000000000:ℚ), (10131432360953/23958000000000:ℚ), (19110771020263/143748000000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]]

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


end HlawkaExplicitHighZeroBox11101Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(397/2640:ℚ), (2987/7920:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(1191/8000:ℚ), (2987/8000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2059/5280:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (6177/16000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(2179/15840:ℚ), (2987/7920:ℚ), (7687/15840:ℚ), (0:ℚ)], ![(2179/16000:ℚ), (2987/8000:ℚ), (7687/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1871/3960:ℚ), (2987/7920:ℚ), (397/2640:ℚ)], ![(1940317701/4194304000:ℚ), (1592384681/4194304000:ℚ), (330800809/2097152000:ℚ)], ![(1871/3960:ℚ), (2059/5280:ℚ), (2179/15840:ℚ)], ![(3884035197/8388608000:ℚ), (821607689/2097152000:ℚ), (1218142047/8388608000:ℚ)], ![(7687/15840:ℚ), (2987/7920:ℚ), (2179/15840:ℚ)], ![(124621213/262144000:ℚ), (397820329/1048576000:ℚ), (152270819/1048576000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)], ![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (3241/7920:ℚ), (9/20:ℚ), (0:ℚ)], ![(223/1600:ℚ), (3241/8000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (421/990:ℚ), (9/20:ℚ), (0:ℚ)], ![(247/2000:ℚ), (421/1000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (3241/7920:ℚ), (223/1584:ℚ)], ![(92687343880297/209088000000000:ℚ), (3753241301741497/9199872000000000:ℚ), (91225837835029/613324800000000:ℚ)], ![(9/20:ℚ), (421/990:ℚ), (247/1980:ℚ)], ![(5804421346729/13068000000000:ℚ), (10131432360953/23958000000000:ℚ), (19110771020263/143748000000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1100111Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1101Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11101Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

