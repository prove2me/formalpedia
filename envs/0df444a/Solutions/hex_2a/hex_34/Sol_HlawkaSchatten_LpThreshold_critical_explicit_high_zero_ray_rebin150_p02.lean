-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p02
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:23:08.736199+00:00
-- url     : https://prove2.me/submissions/de0b43ab-085a-4368-a75c-5e501d01b727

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

namespace HlawkaExplicitHighZeroBox1111Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)]⟩,
  ⟨![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.1)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw4 := cornerPower qLo qHi (2797873/8388608:ℚ) (1754655110868,1754655110892) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (5590735/8388608:ℚ) (5256495951079,5256495951105) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (11186481/8388608:ℚ) (15780690457565,15780690457617) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw8 := cornerPower qLo qHi (7428633/33554432:ℚ) (916434836110,916434836127) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (9348583/33554432:ℚ) (1319287077073,1319287077094) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (57760281/33554432:ℚ) (23651572080035,23651572080175) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (20575733/33554432:ℚ) (4606409697394,4606409697421) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (12978699/33554432:ℚ) (2219081640400,2219081640425) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (3798517/33554432:ℚ) (316526597361,316526597372) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (37352949/33554432:ℚ) (11852763901750,11852763901767) (by decide +kernel)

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

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000 : Fin 3 → ℚ := ![(-995633/8388608:ℚ), (1700513/16777216:ℚ), (-6591379/8388608:ℚ)]

private def mixed_000 : ℚ := (-1929603/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (501287/1048576:ℚ) (3104546486307,3104546486335) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (23001/1048576:ℚ) (23484422835,23484422839) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1549863/1048576:ℚ) (18576233914542,18576233914622) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15210415/33554432:ℚ) (2853598660767,2853598660794) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (18344017/33554432:ℚ) (3840032944181,3840032944209) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (48764847/33554432:ℚ) (18085466523349,18085466523424) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (22574209/33554432:ℚ) (5335421754616,5335421754641) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (5796993/33554432:ℚ) (618573650964,618573650979) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10980223/33554432:ℚ) (1702445835381,1702445835405) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (39351425/33554432:ℚ) (12873485893623,12873485893647) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(776085/2097152:ℚ), (512407/4194304:ℚ), (-13160787/16777216:ℚ)]

private def mixed_0010 : ℚ := (1248757/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw31,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (9466995/16777216:ℚ) (4037611586325,4037611586352) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1078387/16777216:ℚ) (129065887595,129065887602) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (3115917/16777216:ℚ) (693713271001,693713271016) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (22049907/16777216:ℚ) (15421060186584,15421060186632) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (12996987/16777216:ℚ) (6672118911463,6672118911484) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3780229/16777216:ℚ) (942343931331,942343931349) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (414075/16777216:ℚ) (28310626617,28310626621) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (17191291/16777216:ℚ) (10393995568358,10393995568364) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.1)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (HlawkaLower.criticalCornerPowers.2.2.2.2.2.1.2.2.2.2.1)

private def shift_00110 : Fin 3 → ℚ := ![(-1223937/4194304:ℚ), (-1196811/8388608:ℚ), (-14634999/16777216:ℚ)]

private def mixed_00110 : ℚ := (-2525435/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (12066707/16777216:ℚ) (5931199453609,5931199453632) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (516205/16777216:ℚ) (40151230348,40151230352) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (20455315/16777216:ℚ) (13691263188440,13691263188472) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (1677719/2097152:ℚ) (7021019782374,7021019782394) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (104855/2097152:ℚ) (86676063000,86676063006) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (419433/2097152:ℚ) (780122889951,780122889968) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (2202007/2097152:ℚ) (10803971544964,10803971544973) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2414343/4194304:ℚ), (-74991/4194304:ℚ), (-14335583/16777216:ℚ)]

private def mixed_001110 : ℚ := (930129/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw46,pw19,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def pw57 := cornerPower qLo qHi (32395483/33554432:ℚ) (9458120928508,9458120928514) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (1158949/33554432:ℚ) (48226216249,48226216254) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw57,pw58,pw58,pw57]⟩

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw61 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def shift_001111 : Fin 3 → ℚ := ![(-2207205/4194304:ℚ), (-1357675/4194304:ℚ), (-15618267/16777216:ℚ)]

private def mixed_001111 : ℚ := (-3691419/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 2 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw43,pw60,pw61] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw62 := cornerPower qLo qHi (8513803/16777216:ℚ) (3412525561319,3412525561347) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (16652021/16777216:ℚ) (9881985277511,9881985277515) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (16902411/16777216:ℚ) (10118530999010,10118530999014) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw62,pw63,pw62,pw64]⟩

private def pw65 := cornerPower qLo qHi (13260833/16777216:ℚ) (6888069535121,6888069535142) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (11904991/16777216:ℚ) (5805707213040,5805707213064) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (4872225/16777216:ℚ) (1408921930346,1408921930367) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw65,pw66,pw67,pw65]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0100 : Fin 3 → ℚ := ![(-995633/8388608:ℚ), (291607/1048576:ℚ), (-6591379/8388608:ℚ)]

private def mixed_0100 : ℚ := (-109819/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw68,pw69,pw56] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def pw70 := cornerPower qLo qHi (729859/1048576:ℚ) (5631042462083,5631042462108) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1367293/1048576:ℚ) (15229492662122,15229492662168) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw70,pw71,pw70,pw70]⟩

private def pw72 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw73 := cornerPower qLo qHi (10748085/16777216:ℚ) (4937260001534,4937260001560) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (14417739/16777216:ℚ) (7864541904634,7864541904650) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (6553781/16777216:ℚ) (2254104127733,2254104127758) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (14942389/16777216:ℚ) (8322937089183,8322937089196) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw72,pw7,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (6934525/8388608:ℚ) (7395475566955,7395475566973) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (9842691/8388608:ℚ) (12883514743227,12883514743252) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (4837373/8388608:ℚ) (4178944965541,4178944965568) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw72,pw0,![pw77,pw78,pw79,pw79]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw80.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_01010 : Fin 3 → ℚ := ![(-90053/1048576:ℚ), (1202267/4194304:ℚ), (-3035143/4194304:ℚ)]

private def mixed_01010 : ℚ := (1343/32768:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw82,pw83,pw84] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half false true

private def pw85 := cornerPower qLo qHi (8065423/8388608:ℚ) (9396284972295,9396284972302) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (8711793/8388608:ℚ) (10617477649290,10617477649298) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3871119/8388608:ℚ) (2935519634895,2935519634922) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw85,pw86,pw87,pw87]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.1)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_01011 : Fin 3 → ℚ := ![(-166637/524288:ℚ), (1826195/4194304:ℚ), (-1882403/2097152:ℚ)]

private def mixed_01011 : ℚ := (31369/131072:ℚ)

private def form_01011 : CornerBilinear := cornerBilinearOf 2 shift_01011 mixed_01011

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011) (cross:=mixed_01011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011) (ps:=profiles) box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw88,pw89,pw90] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw91 := cornerPower qLo qHi (11665051/16777216:ℚ) (5621344622088,5621344622113) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (9306469/16777216:ℚ) (3929639262631,3929639262659) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (3276443/16777216:ℚ) (751205418264,751205418280) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (15859355/16777216:ℚ) (9146868412487,9146868412495) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (14331883/16777216:ℚ) (7790443608535,7790443608551) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (6639637/16777216:ℚ) (2301085916856,2301085916882) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1748971/16777216:ℚ) (277757772871,277757772880) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw95,pw96,pw97,pw95]⟩

private def gap9Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw99 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_011000 : Fin 3 → ℚ := ![(-1223937/4194304:ℚ), (1609089/4194304:ℚ), (-14634999/16777216:ℚ)]

private def mixed_011000 : ℚ := (84577/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt18 pt8 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw32,pw60,pw99] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw100 := cornerPower qLo qHi (979757/1048576:ℚ) (8979928265857,8979928265867) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (593107/1048576:ℚ) (4052978510778,4052978510806) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (193325/1048576:ℚ) (685714263820,685714263835) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (717613/1048576:ℚ) (5482030351098,5482030351123) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw100,pw101,pw102,pw103]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_011001 : Fin 3 → ℚ := ![(-821233/2097152:ℚ), (251119/524288:ℚ), (-7517431/8388608:ℚ)]

private def mixed_011001 : ℚ := (251553/524288:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt13 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw83,pw105,pw59] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw106 := cornerPower qLo qHi (29350145/33554432:ℚ) (8088180787940,8088180787954) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (4204287/33554432:ℚ) (371768535673,371768535684) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (9983/33554432:ℚ) (25742305,25742308) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (33544449/33554432:ℚ) (9995284884055,9995284884058) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (15666427/16777216:ℚ) (8971136529923,8971136529933) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (5305093/16777216:ℚ) (1612412376990,1612412377012) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (986363/16777216:ℚ) (112050397003,112050397009) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (13569275/16777216:ℚ) (7143724573084,7143724573103) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw115 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw115.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100 : Fin 3 → ℚ := ![(-1259019/2097152:ℚ), (1449339/2097152:ℚ), (-3982275/4194304:ℚ)]

private def mixed_0110100 : ℚ := (687083/524288:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt19 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw45,pw115,pw84] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw116 := cornerPower qLo qHi (15098095/16777216:ℚ) (8460816887026,8460816887039) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (3776273/16777216:ℚ) (940781382371,940781382389) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (418031/16777216:ℚ) (28740515302,28740515307) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw116,pw117,pw118,pw116]⟩

private def pw119 := cornerPower qLo qHi (7747779/8388608:ℚ) (8816550567246,8816550567256) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (640829/8388608:ℚ) (169699167464,169699167472) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (116541/8388608:ℚ) (11386492266,11386492269) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (8272067/8388608:ℚ) (9780701271908,9780701271912) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw114,pw3,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (31744777/33554432:ℚ) (9158785532800,9158785532808) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (6003959/33554432:ℚ) (653940489854,653940489869) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (287497/33554432:ℚ) (5292949433,5292949436) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (29647625/33554432:ℚ) (8218497799973,8218497799987) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw114,pw42,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw128 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw128.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw114.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw114 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def shift_011010100 : Fin 3 → ℚ := ![(-592395/1048576:ℚ), (1435875/2097152:ℚ), (-15854871/16777216:ℚ)]

private def mixed_011010100 : ℚ := (2887/4096:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw43,pw129,pw68] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw130 := cornerPower qLo qHi (491537/524288:ℚ) (9028161744221,9028161744230) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (65519/524288:ℚ) (370218108461,370218108472) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (17/524288:ℚ) (767204,767207) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw114,pw114,![pw130,pw131,pw132,pw130]⟩

private def pw133 := cornerPower qLo qHi (7914053/8388608:ℚ) (9118319366384,9118319366392) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (474555/8388608:ℚ) (105417441642,105417441648) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (212411/8388608:ℚ) (29484035588,29484035592) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (8176197/8388608:ℚ) (9601648666547,9601648666553) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw127,pw3,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (32384141/33554432:ℚ) (9452873040469,9452873040476) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (3267443/33554432:ℚ) (249312506972,249312506981) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (121715/33554432:ℚ) (1355340259,1355340262) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (31335565/33554432:ℚ) (8972366818553,8972366818562) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw127,pw114,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw129.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw127.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-17601/65536:ℚ), (29985/524288:ℚ), (-3886023/4194304:ℚ)]

private def mixed_01101010100 : ℚ := (-260677/32768:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw115,pw129,pw68] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def pw142 := cornerPower qLo qHi (16072029/16777216:ℚ) (9342040279093,9342040279100) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1229475/16777216:ℚ) (158879276957,158879276964) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (180899/16777216:ℚ) (7619545379,7619545382) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw127,pw127,![pw142,pw143,pw144,pw142]⟩

private def pw145 := cornerPower qLo qHi (128215/131072:ℚ) (9656732070322,9656732070327) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (6953/131072:ℚ) (95200137281,95200137287) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (2857/131072:ℚ) (23250206078,23250206082) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (124119/131072:ℚ) (9172364591643,9172364591651) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw127,![pw145,pw146,pw147,pw148]⟩

private def gap16Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def shift_011010101010 : Fin 3 → ℚ := ![(-214983/524288:ℚ), (96731/524288:ℚ), (-15618267/16777216:ℚ)]

private def mixed_011010101010 : ℚ := (60289/16384:ℚ)

private def form_011010101010 : CornerBilinear := cornerBilinearOf 2 shift_011010101010 mixed_011010101010

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010) (cross:=mixed_011010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010) (ps:=profiles) box_011010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt11 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw149,pw128,pw68] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw150 := cornerPower qLo qHi (33162127/33554432:ℚ) (9815327224742,9815327224747) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (2489457/33554432:ℚ) (162014774230,162014774237) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (392305/33554432:ℚ) (8662687877,8662687881) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (31064975/33554432:ℚ) (8849876815262,8849876815272) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw114,![pw150,pw151,pw152,pw153]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw129.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(-27845/262144:ℚ), (185201/524288:ℚ), (-15706737/16777216:ℚ)]

private def mixed_011010101011 : ℚ := (-24751/4096:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 2 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw115,pw129,pw59] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw154 := cornerPower qLo qHi (16295809/16777216:ℚ) (9549041513167,9549041513173) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2578559/16777216:ℚ) (513904150609,513904150622) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (42881/16777216:ℚ) (778136977,778136980) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (14722945/16777216:ℚ) (8130039868008,8130039868022) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw127,pw42,![pw154,pw155,pw156,pw157]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw128.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-480417/524288:ℚ), (920031/1048576:ℚ), (-16404153/16777216:ℚ)]

private def mixed_01101010110 : ℚ := (19733/8192:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw46,pw129,pw59] (by decide +kernel) (gx:=gap14Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_omitted (r:=box_01101010111) (main:=2) ![⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw158 := cornerPower qLo qHi (255779/262144:ℚ) (9617904642364,9617904642369) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (71901/262144:ℚ) (1286945501008,1286945501029) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (10019/262144:ℚ) (56620542208,56620542213) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (206627/262144:ℚ) (6857875645066,6857875645087) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw114,pw15,![pw158,pw159,pw160,pw161]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw115.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010110 : Fin 3 → ℚ := ![(-160435/262144:ℚ), (621973/1048576:ℚ), (-7831471/8388608:ℚ)]

private def mixed_011010110 : ℚ := (141729/131072:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt22 pt25 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw19,pw128,pw90] (by decide +kernel) (gx:=gap12Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted (r:=box_011010111) (main:=2) ![⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def pw162 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw163 := cornerPower qLo qHi (14996589/16777216:ℚ) (8370837046096,8370837046109) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (8072083/16777216:ℚ) (3136195198497,3136195198525) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (2413677/16777216:ℚ) (462803885942,462803885955) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (12899437/16777216:ℚ) (6592921327368,6592921327389) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (16288905/16777216:ℚ) (9542630158414,9542630158420) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (6779767/16777216:ℚ) (2378532716923,2378532716949) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1608841/16777216:ℚ) (243321480717,243321480726) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (12094601/16777216:ℚ) (5952945333701,5952945333725) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw42,pw162,![pw167,pw168,pw169,pw170]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_01101100 : Fin 3 → ℚ := ![(-46303/131072:ℚ), (234163/524288:ℚ), (-7451863/8388608:ℚ)]

private def mixed_01101100 : ℚ := (10557/32768:ℚ)

private def form_01101100 : CornerBilinear := cornerBilinearOf 2 shift_01101100 mixed_01101100

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101100) (cross:=mixed_01101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101100) (ps:=profiles) box_01101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt34 pt22 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw16,pw171,pw98] (by decide +kernel) (gx:=gap11Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted (r:=box_01101101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def box_0111000 : RayRectangle := box_011100.half false false

private def pw172 := cornerPower qLo qHi (29384009/33554432:ℚ) (8102976789079,8102976789094) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (29336247/33554432:ℚ) (8082111304354,8082111304368) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (12606793/33554432:ℚ) (2119145079777,2119145079802) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (20995401/33554432:ℚ) (4756208373234,4756208373261) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw72,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (1806507/2097152:ℚ) (7894231666370,7894231666386) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1339221/2097152:ℚ) (4912298122282,4912298122308) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (495787/2097152:ℚ) (1016910824860,1016910824879) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1544363/2097152:ℚ) (6157286438598,6157286438621) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw162,pw7,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (15864471/16777216:ℚ) (9151545520613,9151545520622) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (13495657/16777216:ℚ) (7082393458962,7082393458982) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (5378711/16777216:ℚ) (1648019910025,1648019910048) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (9573015/16777216:ℚ) (4109512959999,4109512960027) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw162,pw72,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw184.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000 : Fin 3 → ℚ := ![(-2815/16384:ℚ), (1482013/4194304:ℚ), (-3462413/4194304:ℚ)]

private def mixed_0111000 : ℚ := (37513/524288:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 2 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw98,pw45,pw55] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=2) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw185 := cornerPower qLo qHi (19127757/33554432:ℚ) (4103298273848,4103298273875) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (22815283/33554432:ℚ) (5426011278233,5426011278258) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (44293581/33554432:ℚ) (15528591190858,15528591190907) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw185,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (26775601/33554432:ℚ) (6992891228996,6992891229016) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (9998385/33554432:ℚ) (1467556941953,1467556941975) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (15167439/33554432:ℚ) (2840830227008,2840830227035) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (35164209/33554432:ℚ) (10770987207803,10770987207811) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(-145569/2097152:ℚ), (512407/4194304:ℚ), (-13160787/16777216:ℚ)]

private def mixed_10000 : ℚ := (-142025/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw89,pw18,pw192] (by decide +kernel) (gx:=gap9Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw193 := cornerPower qLo qHi (5880081/8388608:ℚ) (5694162261416,5694162261440) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (6702831/8388608:ℚ) (7007684147526,7007684147546) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (10074385/8388608:ℚ) (13367491530216,13367491530245) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw193,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (30649747/33554432:ℚ) (8663123852227,8663123852238) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (13872531/33554432:ℚ) (2466139260382,2466139260409) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (19681901/33554432:ℚ) (4293301348695,4293301348722) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw196,pw197,pw198,pw196]⟩

private def shift_10001 : Fin 3 → ℚ := ![(838579/4194304:ℚ), (222343/8388608:ℚ), (-1786313/2097152:ℚ)]

private def mixed_10001 : ℚ := (518421/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw83,pw55,pw56] (by decide +kernel) (gx:=gap10Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw199 := cornerPower qLo qHi (7665479/8388608:ℚ) (8668576054239,8668576054251) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1374023/8388608:ℚ) (568462034535,568462034549) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (2820281/8388608:ℚ) (1776980593921,1776980593944) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw199,pw200,pw201,pw199]⟩

private def shift_100100 : Fin 3 → ℚ := ![(94859/524288:ℚ), (-74991/4194304:ℚ), (-14335583/16777216:ℚ)]

private def mixed_100100 : ℚ := (95745/262144:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt40 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw105,pw31,pw88] (by decide +kernel) (gx:=gap9Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw202 := cornerPower qLo qHi (29481085/33554432:ℚ) (8145446926194,8145446926208) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (120957/33554432:ℚ) (1341986609,1341986612) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (4073347/33554432:ℚ) (353584929121,353584929132) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (33675389/33554432:ℚ) (10057194929647,10057194929650) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (28838151/33554432:ℚ) (7865697420733,7865697420749) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3672327/33554432:ℚ) (300022955137,300022955147) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (8910585/33554432:ℚ) (1222670320398,1222670320419) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (33032455/33554432:ℚ) (9754565462518,9754565462522) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (121305/131072:ℚ) (8844957916437,8844957916447) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (6617/131072:ℚ) (88012284942,88012284948) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (26151/131072:ℚ) (777126956494,777126956510) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw210,pw211,pw212,pw210]⟩

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw214 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def shift_10010100 : Fin 3 → ℚ := ![(945809/2097152:ℚ), (-540429/2097152:ℚ), (-7670725/8388608:ℚ)]

private def mixed_10010100 : ℚ := (105413/65536:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw115,pw213,pw214] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw215 := cornerPower qLo qHi (15591067/16777216:ℚ) (8902835770428,8902835770438) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (137573/16777216:ℚ) (4937104615,4937104618) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1186149/16777216:ℚ) (150097278356,150097278363) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (16639643/16777216:ℚ) (9870345296224,9870345296228) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw114,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (30272973/33554432:ℚ) (8494941440379,8494941440391) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (912845/33554432:ℚ) (33035009159,33035009163) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (5378611/33554432:ℚ) (549323782513,549323782527) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (32370125/33554432:ℚ) (9446389390798,9446389390804) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw114,pw42,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (15819981/16777216:ℚ) (9110901773447,9110901773456) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (91341/16777216:ℚ) (2579639972,2579639975) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (2005811/16777216:ℚ) (345130403474,345130403485) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw114,pw114,![pw223,pw224,pw225,pw223]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(115601/131072:ℚ), (-652473/1048576:ℚ), (-16105967/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (83515/16384:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw129,pw46,pw84] (by decide +kernel) (gx:=gap15Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw226 := cornerPower qLo qHi (15728879/16777216:ℚ) (9027884278391,9027884278401) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (239/16777216:ℚ) (208333,208336) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1572625/16777216:ℚ) (234697476859,234697476868) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (16253167/16777216:ℚ) (9509467711012,9509467711018) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw127,pw114,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (32904307/33554432:ℚ) (9694654737616,9694654737621) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (650125/33554432:ℚ) (19290819730,19290819734) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (1698701/33554432:ℚ) (88403683466,88403683471) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (31855731/33554432:ℚ) (9209574700083,9209574700091) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw127,pw3,![pw230,pw231,pw232,pw233]⟩

private def gap24Cap : ℚ := 4*(pw127.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(1933/65536:ℚ), (-164773/1048576:ℚ), (-15618267/16777216:ℚ)]

private def mixed_10010101010 : ℚ := (-14575/2048:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt11 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw128,pw149,pw68] (by decide +kernel) (gx:=gap17Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw234 := cornerPower qLo qHi (16651513/16777216:ℚ) (9881507466580,9881507466584) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (125703/16777216:ℚ) (4279189392,4279189395) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (1174279/16777216:ℚ) (147723563737,147723563744) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (15602937/16777216:ℚ) (8913581079717,8913581079727) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw114,pw3,![pw234,pw235,pw236,pw237]⟩

private def shift_10010101011 : Fin 3 → ℚ := ![(125569/524288:ℚ), (-90729/524288:ℚ), (-3932093/4194304:ℚ)]

private def mixed_10010101011 : ℚ := (-216515/32768:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 2 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt49 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw129,pw115,pw68] (by decide +kernel) (gx:=gap18Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw238 := cornerPower qLo qHi (32278767/33554432:ℚ) (9404168415835,9404168415842) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (821487/33554432:ℚ) (27950458761,27950458765) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (5469969/33554432:ℚ) (564185569231,564185569244) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (30181615/33554432:ℚ) (8454345067737,8454345067750) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw42,pw114,![pw238,pw239,pw240,pw241]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(552073/1048576:ℚ), (-460715/1048576:ℚ), (-983327/1048576:ℚ)]

private def mixed_1001010110 : ℚ := (71151/32768:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt46 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw128,pw60,pw59] (by decide +kernel) (gx:=gap19Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw242 := cornerPower qLo qHi (8125727/8388608:ℚ) (9507879233112,9507879233118) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (737/8388608:ℚ) (3724255,3724258) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (787169/8388608:ℚ) (235102796751,235102796760) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (7863583/8388608:ℚ) (9026325979605,9026325979615) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw114,pw127,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (16473277/16777216:ℚ) (9714390662989,9714390662994) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (220349/16777216:ℚ) (10416470586,10416470590) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (2401091/16777216:ℚ) (458984784242,458984784254) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (14900413/16777216:ℚ) (8285910006229,8285910006243) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw42,pw127,![pw246,pw247,pw248,pw249]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(800089/1048576:ℚ), (-533817/524288:ℚ), (-16340151/16777216:ℚ)]

private def mixed_10010101110 : ℚ := (195159/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw129,pw46,pw59] (by decide +kernel) (gx:=gap19Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_omitted (r:=box_10010101111) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 true check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw250 := cornerPower qLo qHi (32755809/33554432:ℚ) (9625400684030,9625400684035) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (3395681/33554432:ℚ) (264998148183,264998148192) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (9187231/33554432:ℚ) (1283379701570,1283379701591) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (28561505/33554432:ℚ) (7746438374335,7746438374351) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw250,pw251,pw252,pw253]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(517459/2097152:ℚ), (-240813/2097152:ℚ), (-3728275/4194304:ℚ)]

private def mixed_10010110 : ℚ := (30509/65536:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt43 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw46,pw19,pw68] (by decide +kernel) (gx:=gap20Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def pw254 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw255 := cornerPower qLo qHi (31888799/33554432:ℚ) (9224731612388,9224731612396) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (2528671/33554432:ℚ) (166078291270,166078291277) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (7957089/33554432:ℚ) (1021892685420,1021892685439) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (29791647/33554432:ℚ) (8281865298511,8281865298525) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw254,pw42,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (16521007/16777216:ℚ) (9759039867438,9759039867442) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (792367/16777216:ℚ) (79189389267,79189389273) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (3401937/16777216:ℚ) (797317110953,797317110969) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (14423855/16777216:ℚ) (7869830211113,7869830211129) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw254,pw114,![pw259,pw260,pw261,pw262]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw115.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(356801/1048576:ℚ), (-319055/1048576:ℚ), (-479459/524288:ℚ)]

private def mixed_1001011100 : ℚ := (4467/4096:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 2 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt53 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw149,pw43,pw104] (by decide +kernel) (gx:=gap25Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1001011101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted (r:=box_100101111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 true check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def pw263 := cornerPower qLo qHi (28709223/33554432:ℚ) (7810034312928,7810034312944) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (11932007/33554432:ℚ) (1942200926760,1942200926784) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (17428121/33554432:ℚ) (3540619347691,3540619347719) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (32903527/33554432:ℚ) (9694290495482,9694290495487) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw162,pw7,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (16263065/16777216:ℚ) (9518648119242,9518648119248) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (3680153/16777216:ℚ) (903110897286,903110897303) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (6805607/16777216:ℚ) (2392917041203,2392917041229) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (14165913/16777216:ℚ) (7647938096826,7647938096843) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw162,pw15,![pw267,pw268,pw269,pw270]⟩

private def shift_1001100 : Fin 3 → ℚ := ![(151173/1048576:ℚ), (169173/4194304:ℚ), (-14181403/16777216:ℚ)]

private def mixed_1001100 : ℚ := (2169/16384:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt43 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw184,pw69,pw214] (by decide +kernel) (gx:=gap21Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw271 := cornerPower qLo qHi (30585957/33554432:ℚ) (8634564082673,8634564082685) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (9614437/33554432:ℚ) (1379243964972,1379243964993) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (15551387/33554432:ℚ) (2955650071863,2955650071890) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw162,pw162,![pw271,pw272,pw273,pw271]⟩

private def pw274 := cornerPower qLo qHi (32505883/33554432:ℚ) (9509258597553,9509258597559) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (11534363/33554432:ℚ) (1840618116022,1840618116045) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (17825765/33554432:ℚ) (3669510064872,3669510064900) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (28311579/33554432:ℚ) (7639277283487,7639277283504) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw7,pw162,![pw274,pw275,pw276,pw277]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw184.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw278 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_10011010 : Fin 3 → ℚ := ![(59755/524288:ℚ), (4957/65536:ℚ), (-13864547/16777216:ℚ)]

private def mixed_10011010 : ℚ := (10299/131072:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt42 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw278,pw89,pw68] (by decide +kernel) (gx:=gap26Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw279 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw280 := cornerPower qLo qHi (31547159/33554432:ℚ) (9068582954705,9068582954714) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (8478487/33554432:ℚ) (1130038977371,1130038977390) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (14590185/33554432:ℚ) (2671384186490,2671384186517) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (29450007/33554432:ℚ) (8131841580989,8131841581003) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw162,pw279,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw285 := cornerPower qLo qHi (1971535/2097152:ℚ) (9067398839436,9067398839445) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (660815/2097152:ℚ) (1603474404292,1603474404315) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (1043121/2097152:ℚ) (3305890383787,3305890383815) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (1840463/2097152:ℚ) (8130704169612,8130704169626) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw284,pw162,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (4062293/4194304:ℚ) (9505763269337,9505763269343) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1178709/4194304:ℚ) (1337470411885,1337470411906) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1967019/4194304:ℚ) (3011500519498,3011500519525) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3538005/4194304:ℚ) (7636053342453,7636053342469) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw284,pw279,![pw289,pw290,pw291,pw292]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw184.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw105.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(134481/1048576:ℚ), (21433/524288:ℚ), (-14091383/16777216:ℚ)]

private def mixed_1001101100 : ℚ := (3709/32768:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw19,pw16,pw104] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted (r:=box_1001101101) (main:=2) ![⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted (r:=box_100110111) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def pw293 := cornerPower qLo qHi (990373/1048576:ℚ) (9134634033803,9134634033812) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (138405/1048576:ℚ) (403745492576,403745492588) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (320347/1048576:ℚ) (1526782582476,1526782582499) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (924837/1048576:ℚ) (8195293629591,8195293629605) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw15,pw254,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (31590203/33554432:ℚ) (9088202278591,9088202278600) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (6424379/33554432:ℚ) (727990516866,727990516882) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (12449989/33554432:ℚ) (2077520807249,2077520807274) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (29493051/33554432:ℚ) (8150687646671,8150687646685) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw279,pw15,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (509427/524288:ℚ) (9554479966179,9554479966185) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (83443/524288:ℚ) (543143540232,543143540246) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (178701/524288:ℚ) (1816019372556,1816019372580) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (443891/524288:ℚ) (7680993364655,7680993364672) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw279,pw254,![pw301,pw302,pw303,pw304]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw46.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(187869/1048576:ℚ), (-383/8192:ℚ), (-455061/524288:ℚ)]

private def mixed_1001110000 : ℚ := (16895/65536:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw60,pw184,pw104] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted (r:=box_1001110001) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted (r:=box_100111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw305 := cornerPower qLo qHi (3383289/4194304:ℚ) (7113609466949,7113609466968) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (2334713/4194304:ℚ) (3951333549353,3951333549381) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (2908167/4194304:ℚ) (5596630980910,5596630980934) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (4431865/4194304:ℚ) (10912463210777,10912463210786) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw7,pw72,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (27561815/33554432:ℚ) (7321119739562,7321119739580) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (31158441/33554432:ℚ) (8892116504672,8892116504682) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (35950423/33554432:ℚ) (11155168791434,11155168791445) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw72,pw0,![pw309,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (3874293/4194304:ℚ) (8818006117602,8818006117612) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (2825717/4194304:ℚ) (5347236794200,5347236794226) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (3465739/4194304:ℚ) (7390325830383,7390325830401) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw72,pw72,![pw312,pw313,pw314,pw312]⟩

private def pw315 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_101000 : Fin 3 → ℚ := ![(606649/4194304:ℚ), (210699/2097152:ℚ), (-6875875/8388608:ℚ)]

private def mixed_101000 : ℚ := (113459/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw81,pw104,pw315] (by decide +kernel) (gx:=gap23Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw316 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw317 := cornerPower qLo qHi (7257487/8388608:ℚ) (7948773087696,7948773087711) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (5160335/8388608:ℚ) (4629711046714,4629711046741) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (6374001/8388608:ℚ) (6470669269628,6470669269650) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (8306063/8388608:ℚ) (9844487098026,9844487098030) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw316,pw72,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (16297641/16777216:ℚ) (9550743054864,9550743054870) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (7909033/16777216:ℚ) (3036384609431,3036384609458) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (10965335/16777216:ℚ) (5096365994884,5096365994910) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (14200489/16777216:ℚ) (7677545707136,7677545707152) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw316,pw7,![pw321,pw322,pw323,pw324]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(187819/2097152:ℚ), (538465/4194304:ℚ), (-13402069/16777216:ℚ)]

private def mixed_1010010 : ℚ := (18101/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt42 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw17,pw44,pw214] (by decide +kernel) (gx:=gap31Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw325 := cornerPower qLo qHi (15397519/16777216:ℚ) (8728302696956,8728302696967) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (9106063/16777216:ℚ) (3796365325801,3796365325828) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (11865457/16777216:ℚ) (5775179547700,5775179547724) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw316,pw316,![pw325,pw326,pw327,pw325]⟩

private def pw328 := cornerPower qLo qHi (32753507/33554432:ℚ) (9624328557924,9624328557930) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (20170595/33554432:ℚ) (4463482791183,4463482791211) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (25966749/33554432:ℚ) (6661046431597,6661046431618) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (28559203/33554432:ℚ) (7745448830460,7745448830476) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw72,pw316,![pw328,pw329,pw330,pw331]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw17.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw17.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(84159/1048576:ℚ), (302427/2097152:ℚ), (-6599551/8388608:ℚ)]

private def mixed_10100110 : ℚ := (5927/262144:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt71 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw18,pw81,pw68] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw332 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.1)

private def pw333 := cornerPower qLo qHi (31690523/33554432:ℚ) (9133988531387,9133988531395) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (17010459/33554432:ℚ) (3407080515863,3407080515891) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (22835429/33554432:ℚ) (5433607100371,5433607100396) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (29593371/33554432:ℚ) (8194673468618,8194673468632) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw316,pw332,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw338 := cornerPower qLo qHi (15887033/16777216:ℚ) (9172182494325,9172182494334) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (9595577/16777216:ℚ) (4124874592558,4124874592585) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (12424519/16777216:ℚ) (6212365480954,6212365480977) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (14838457/16777216:ℚ) (8231369962695,8231369962709) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw337,pw316,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (32667395/33554432:ℚ) (9584254705446,9584254705452) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (17987331/33554432:ℚ) (3722363984603,3722363984631) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (23955709/33554432:ℚ) (5862126963625,5862126963649) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (28473091/33554432:ℚ) (7708466025831,7708466025847) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw337,pw332,![pw342,pw343,pw344,pw345]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw17.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw32.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(22777/262144:ℚ), (131531/1048576:ℚ), (-1674749/2097152:ℚ)]

private def mixed_1010011100 : ℚ := (539/16384:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw89,pw80,pw104] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted (r:=box_1010011101) (main:=2) ![⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted (r:=box_101001111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw346 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw347 := cornerPower qLo qHi (7382629/8388608:ℚ) (8167104146853,8167104146867) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (8346011/8388608:ℚ) (9919635887372,9919635887375) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (8431205/8388608:ℚ) (10080603183017,10080603183020) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw346,pw0,![pw347,pw347,pw348,pw349]⟩

private def pw350 := cornerPower qLo qHi (32959339/33554432:ℚ) (9720366167489,9720366167494) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (24570731/33554432:ℚ) (6102448867994,6102448868017) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (29955221/33554432:ℚ) (8354053007640,8354053007653) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (28765035/33554432:ℚ) (7834112560864,7834112560880) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw346,pw72,![pw350,pw351,pw352,pw353]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw80.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw354 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1010100 : Fin 3 → ℚ := ![(143275/2097152:ℚ), (739539/4194304:ℚ), (-12791453/16777216:ℚ)]

private def mixed_1010100 : ℚ := (1853/262144:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw90,pw68,pw354] (by decide +kernel) (gx:=gap36Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw355 := cornerPower qLo qHi (31232263/33554432:ℚ) (8925531004824,8925531004834) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (27037959/33554432:ℚ) (7101802296208,7101802296227) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (31682297/33554432:ℚ) (9130230972651,9130230972659) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw346,pw346,![pw355,pw356,pw357,pw355]⟩

private def pw358 := cornerPower qLo qHi (31499217/33554432:ℚ) (9046749563573,9046749563582) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (35609647/33554432:ℚ) (10988039406443,10988039406453) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw358,pw358,pw359,pw358]⟩

private def pw360 := cornerPower qLo qHi (33200189/33554432:ℚ) (9833188758335,9833188758339) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (29005885/33554432:ℚ) (7938332684052,7938332684067) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (33908675/33554432:ℚ) (10167844602878,10167844602882) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw346,![pw360,pw361,pw362,pw361]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw98.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw98.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(134651/2097152:ℚ), (97495/524288:ℚ), (-12629769/16777216:ℚ)]

private def mixed_10101010 : ℚ := (775/262144:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw59,pw214,pw84] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw363 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw364 := cornerPower qLo qHi (16046269/16777216:ℚ) (9318319322714,9318319322721) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (12900541/16777216:ℚ) (6593815674407,6593815674428) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (15411011/16777216:ℚ) (8740427805917,8740427805928) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (14997693/16777216:ℚ) (8371813774493,8371813774506) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw346,pw363,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw369 := cornerPower qLo qHi (32216213/33554432:ℚ) (9375299449047,9375299449054) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (28021909/33554432:ℚ) (7515765823119,7515765823137) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (32795499/33554432:ℚ) (9643892707566,9643892707571) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (30119061/33554432:ℚ) (8426589625554,8426589625567) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw368,pw346,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower qLo qHi (33075971/33554432:ℚ) (9774940682621,9774940682626) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (26784515/33554432:ℚ) (6996581442132,6996581442152) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (31935741/33554432:ℚ) (9246263547547,9246263547555) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (28881667/33554432:ℚ) (7884517843550,7884517843566) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw368,pw363,![pw373,pw374,pw375,pw376]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw98.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw55.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(8983/131072:ℚ), (181063/1048576:ℚ), (-12824929/16777216:ℚ)]

private def mixed_1010101100 : ℚ := (517/65536:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw81,pw68,pw104] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted (r:=box_1010101101) (main:=2) ![⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def pw377 := cornerPower qLo qHi (31870119/33554432:ℚ) (9216168394016,9216168394024) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (21384359/33554432:ℚ) (4896618780168,4896618780194) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (26850137/33554432:ℚ) (7023769710639,7023769710659) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (29772967/33554432:ℚ) (8273636245647,8273636245661) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw72,pw337,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (31976775/33554432:ℚ) (9265100700643,9265100700651) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (23588167/33554432:ℚ) (5720216396725,5720216396750) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (28840633/33554432:ℚ) (7866770425188,7866770425204) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (29879623/33554432:ℚ) (8320661717615,8320661717628) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw363,pw72,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (8212849/8388608:ℚ) (9669957964635,9669957964640) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (5591409/8388608:ℚ) (5257500385595,5257500385620) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (6991503/8388608:ℚ) (7492017689248,7492017689265) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (7164273/8388608:ℚ) (7787568828933,7787568828949) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw363,pw337,![pw385,pw386,pw387,pw388]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw80.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw18.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(79993/1048576:ℚ), (158953/1048576:ℚ), (-1637929/2097152:ℚ)]

private def mixed_1010110000 : ℚ := (577/32768:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw83,pw98,pw104] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted (r:=box_1010110001) (main:=2) ![⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def pw389 := cornerPower qLo qHi (31621977/33554432:ℚ) (9102694807528,9102694807537) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (14844761/33554432:ℚ) (2745637771888,2745637771915) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (20806823/33554432:ℚ) (4688677419254,4688677419281) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (29524825/33554432:ℚ) (8164609666116,8164609666130) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw332,pw7,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (33469501/33554432:ℚ) (9959912073580,9959912073583) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (12497981/33554432:ℚ) (2090228109634,2090228109659) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (18959299/33554432:ℚ) (4046169070379,4046169070406) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (27178045/33554432:ℚ) (7160209383357,7160209383376) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw332,pw162,![pw393,pw394,pw395,pw396]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000 : Fin 3 → ℚ := ![(55397/524288:ℚ), (21515/262144:ℚ), (-13794819/16777216:ℚ)]

private def mixed_101100000 : ℚ := (2153/32768:ℚ)

private def form_101100000 : CornerBilinear := cornerBilinearOf 2 shift_101100000 mixed_101100000

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000) (cross:=mixed_101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000) (ps:=profiles) box_101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt62 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw31,pw17,pw104] (by decide +kernel) (gx:=gap43Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_101100001 : RayRectangle := box_10110000.half false true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted (r:=box_101100001) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted (r:=box_10111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def pw397 := cornerPower qLo qHi (510349/524288:ℚ) (9581902323478,9581902323484) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (13939/524288:ℚ) (31852818670,31852818674) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (22131/524288:ℚ) (66276546661,66276546666) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (502157/524288:ℚ) (9339271994439,9339271994447) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw141,pw3,![pw397,pw398,pw399,pw400]⟩

private def pw401 := cornerPower qLo qHi (16563445/16777216:ℚ) (9798802078513,9798802078517) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (738059/16777216:ℚ) (70761038825,70761038831) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (475915/16777216:ℚ) (35298891853,35298891857) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (15777013/16777216:ℚ) (9071711863199,9071711863208) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw141,pw127,![pw401,pw402,pw403,pw404]⟩

private def pw405 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap44Cap : ℚ := 4*(pw405.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw405 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000 : Fin 3 → ℚ := ![(-4709/262144:ℚ), (96731/524288:ℚ), (-15618267/16777216:ℚ)]

private def mixed_1100000000000 : ℚ := (-36997/8192:ℚ)

private def form_1100000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000 mixed_1100000000000

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000) (cross:=mixed_1100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000) (ps:=profiles) box_1100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt30 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw128,pw128,pw59] (by decide +kernel) (gx:=gap44Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def pw406 := cornerPower qLo qHi (32901663/33554432:ℚ) (9693420070635,9693420070640) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (1177057/33554432:ℚ) (49425948253,49425948258) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (31853087/33554432:ℚ) (9208363204322,9208363204330) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw141,pw141,![pw406,pw407,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (16584351/16777216:ℚ) (9818411849475,9818411849479) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (455009/16777216:ℚ) (32873004142,32873004146) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (717153/16777216:ℚ) (67610638822,67610638827) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (15797919/16777216:ℚ) (9090771852636,9090771852645) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw127,pw141,![pw409,pw410,pw411,pw412]⟩

private def pw413 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.1)

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw413.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw413 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010 : Fin 3 → ℚ := ![(20173/262144:ℚ), (47885/262144:ℚ), (-15643149/16777216:ℚ)]

private def mixed_11000000000010 : ℚ := (-6267/1024:ℚ)

private def form_11000000000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010 mixed_11000000000010

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010) (cross:=mixed_11000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010) (ps:=profiles) box_11000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt94 pt51 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw128,pw128,pw59] (by decide +kernel) (gx:=gap45Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9629511313651,9629511313660),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000001) (main:=2) ![⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001) (main:=2) ![⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000001) (main:=2) ![⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted (r:=box_1100001) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted (r:=box_110001) (main:=2) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted (r:=box_11001) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted (r:=box_1101) (main:=2) ![⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def pw414 := cornerPower qLo qHi (37594825/33554432:ℚ) (11974642520468,11974642520486) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (4040393/33554432:ℚ) (349061795091,349061795102) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (12736823/33554432:ℚ) (2153892690205,2153892690230) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (20817609/33554432:ℚ) (4692530337790,4692530337816) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (51615339/33554432:ℚ) (19789452591806,19789452591900) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (15493525/33554432:ℚ) (2938239092388,2938239092416) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (1283691/33554432:ℚ) (56708669224,56708669229) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw418,pw419,pw420,pw420]⟩

private def pw421 := cornerPower qLo qHi (44486247/33554432:ℚ) (15635784374997,15635784375048) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (10931815/33554432:ℚ) (1690565257375,1690565257398) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (22622617/33554432:ℚ) (5353567071893,5353567071918) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw421,pw422,pw423,pw422]⟩

private def pw424 := cornerPower qLo qHi (64194231/33554432:ℚ) (27961278013987,27961278014183) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (2914633/33554432:ℚ) (208013566855,208013566863) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw424,pw425,pw425,pw425]⟩

private def gap46Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw426 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(748593/4194304:ℚ), (2111043/4194304:ℚ), (-13926187/16777216:ℚ)]

private def mixed_111 : ℚ := (-2843735/4194304:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw426,pw31,pw18,pw17] (by decide +kernel) (gx:=gap7Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox1111Ray2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10101100Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)]⟩,
  ⟨![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(781640309/1677721600:ℚ), (3735236193/8388608000:ℚ), (372585131/4194304000:ℚ)]⟩,
  ⟨![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)]⟩,
  ⟨![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(390666829/838860800:ℚ), (238525019/524288000:ℚ), (332769703/4194304000:ℚ)]⟩,
  ⟨![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)]⟩,
  ⟨![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(1983678693/4194304000:ℚ), (3755711203/8388608000:ℚ), (665539411/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)],![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)],![(3986617501/8388608000:ℚ), (477009773/1048576000:ℚ), (117182463/1677721600:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (13282233/33554432:ℚ) (2301898655222,2301898655248) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (37049415/33554432:ℚ) (11700468609697,11700468609713) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (30059449/33554432:ℚ) (8400170918850,8400170918863) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (20935301/33554432:ℚ) (4734647504331,4734647504357) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (29396347/33554432:ℚ) (8108370040084,8108370040098) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (37712517/33554432:ℚ) (12034112490646,12034112490664) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (729437/4194304:ℚ) (625098106627,625098106642) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (3464867/4194304:ℚ) (7387378890698,7387378890716) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2826589/4194304:ℚ) (5349852418863,5349852418889) (by decide +kernel)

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

private def shift_0000 : Fin 3 → ℚ := ![(161229/8388608:ℚ), (1198159/8388608:ℚ), (-6454909/8388608:ℚ)]

private def mixed_0000 : ℚ := (8009/131072:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (731281/4194304:ℚ) (627604568966,627604568980) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (4511599/4194304:ℚ) (11225267340900,11225267340911) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3877009/4194304:ℚ) (8827805883933,8827805883943) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw23 := cornerPower qLo qHi (9378763/33554432:ℚ) (1326043882903,1326043882924) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (32564277/33554432:ℚ) (9536348034374,9536348034380) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (26155979/33554432:ℚ) (6738147006226,6738147006247) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (17767371/33554432:ℚ) (3650476040086,3650476040114) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (137715/2097152:ℚ) (133519967638,133519967645) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1959437/2097152:ℚ) (8979368985944,8979368985953) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1710579/2097152:ℚ) (7240220340542,7240220340561) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (662003/2097152:ℚ) (1608045768399,1608045768422) (by decide +kernel)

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

private def shift_000100 : Fin 3 → ℚ := ![(1634895/16777216:ℚ), (402079/2097152:ℚ), (-2211033/4194304:ℚ)]

private def mixed_000100 : ℚ := (128331/524288:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw18,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half false false

private def box_00010100 : RayRectangle := box_0001010.half true false

private def pw37 := cornerPower qLo qHi (36075/524288:ℚ) (143779615177,143779615184) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (553749/524288:ℚ) (10905154524007,10905154524016) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (494827/524288:ℚ) (9124125357705,9124125357714) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw41 := cornerPower qLo qHi (3909983/33554432:ℚ) (331374127925,331374127936) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (33838753/33554432:ℚ) (10134633076950,10134633076954) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (29075807/33554432:ℚ) (7968684312840,7968684312855) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (8104287/33554432:ℚ) (1052016467297,1052016467316) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw40,pw13,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (587763/33554432:ℚ) (16441364099,16441364103) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (32966669/33554432:ℚ) (9723792703857,9723792703861) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (29947891/33554432:ℚ) (8350813219731,8350813219745) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (4782067/33554432:ℚ) (455941335426,455941335439) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw40,pw31,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw50 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw50.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00010100 : Fin 3 → ℚ := ![(220631/1048576:ℚ), (595343/2097152:ℚ), (38691/262144:ℚ)]

private def mixed_00010100 : ℚ := (54807/65536:ℚ)

private def form_00010100 : CornerBilinear := cornerBilinearOf 0 shift_00010100 mixed_00010100

private theorem check_00010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100) (cross:=mixed_00010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100) (ps:=profiles) box_00010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw33] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00010101 : RayRectangle := box_0001010.half true true

private def pw54 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw55 := cornerPower qLo qHi (9041/524288:ℚ) (16038025837,16038025840) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (533329/524288:ℚ) (10274691548331,10274691548336) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (515247/524288:ℚ) (9728065513090,9728065513095) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw54,![pw55,pw56,pw57,pw55]⟩

private def pw58 := cornerPower qLo qHi (565289/8388608:ℚ) (139105477942,139105477949) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (7905321/8388608:ℚ) (9102378630432,9102378630441) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (7823319/8388608:ℚ) (8953182586992,8953182587001) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (483287/8388608:ℚ) (108508333168,108508333175) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw40,pw54,![pw58,pw59,pw60,pw61]⟩

private def gap5Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def pw63 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw64 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_00010101 : Fin 3 → ℚ := ![(85573/524288:ℚ), (103655/524288:ℚ), (-60279/262144:ℚ)]

private def mixed_00010101 : ℚ := (38505/262144:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 0 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw63,pw64,pw65] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 true check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half false true

private def pw66 := cornerPower qLo qHi (2021579/16777216:ℚ) (349440481523,349440481534) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (14604491/16777216:ℚ) (8026610852265,8026610852280) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (14755637/16777216:ℚ) (8158671120126,8158671120140) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2172725/16777216:ℚ) (391746207369,391746207381) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw22,pw54,![pw66,pw67,pw68,pw69]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001011 : Fin 3 → ℚ := ![(1021023/8388608:ℚ), (157575/1048576:ℚ), (-313131/524288:ℚ)]

private def mixed_0001011 : ℚ := (-75459/524288:ℚ)

private def form_0001011 : CornerBilinear := cornerBilinearOf 0 shift_0001011 mixed_0001011

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011) (cross:=mixed_0001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011) (ps:=profiles) box_0001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt6 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw70,pw35,pw71] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 false check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw72 := cornerPower qLo qHi (7750309/33554432:ℚ) (980123790398,980123790416) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (24527525/33554432:ℚ) (6085449778850,6085449778874) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (25804123/33554432:ℚ) (6595047500122,6595047500143) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (9026907/33554432:ℚ) (1248064610800,1248064610820) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw54,![pw72,pw73,pw74,pw75]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_00011 : Fin 3 → ℚ := ![(1612605/16777216:ℚ), (487153/4194304:ℚ), (-5524965/8388608:ℚ)]

private def mixed_00011 : ℚ := (-40971/524288:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw64,pw17,pw77] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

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

private def pw78 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def pw79 := cornerPower qLo qHi (341167/8388608:ℚ) (62482209757,62482209762) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (8467631/8388608:ℚ) (10149718683781,10149718683785) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (8309585/8388608:ℚ) (9851104081823,9851104081827) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw78,![pw79,pw80,pw81,pw79]⟩

private def pw82 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw83 := cornerPower qLo qHi (1397445/33554432:ℚ) (64877442901,64877442906) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (32854725/33554432:ℚ) (9671511125414,9671511125419) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (32156987/33554432:ℚ) (9347996571976,9347996571984) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (699707/33554432:ℚ) (21674129229,21674129233) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw82,pw54,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (2169711/33554432:ℚ) (130295080454,130295080461) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (32578415/33554432:ℚ) (9542911039782,9542911039788) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (32433297/33554432:ℚ) (9475625046583,9475625046590) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (72559/33554432:ℚ) (597010612,597010615) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw82,pw78,![pw87,pw88,pw89,pw90]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw35.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap11Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def shift_00100000000 : Fin 3 → ℚ := ![(193591/1048576:ℚ), (229755/1048576:ℚ), (-10327/131072:ℚ)]

private def mixed_00100000000 : ℚ := (6889/16384:ℚ)

private def form_00100000000 : CornerBilinear := cornerBilinearOf 0 shift_00100000000 mixed_00100000000

private theorem check_00100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000000) (cross:=mixed_00100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000000) (ps:=profiles) box_00100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw70,pw64,pw92] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private def pw93 := cornerPower qLo qHi (549763/8388608:ℚ) (133098778175,133098778181) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (8414083/8388608:ℚ) (10048175774082,10048175774085) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8363133/8388608:ℚ) (9951909731759,9951909731762) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw49,![pw93,pw94,pw95,pw93]⟩

private def pw96 := cornerPower qLo qHi (2985077/33554432:ℚ) (216038102395,216038102404) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32345205/33554432:ℚ) (9434865724136,9434865724142) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (32666507/33554432:ℚ) (9583841779334,9583841779340) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (887925/33554432:ℚ) (31617096316,31617096320) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw82,pw49,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw100.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000001 : Fin 3 → ℚ := ![(765489/4194304:ℚ), (224515/1048576:ℚ), (-363/32768:ℚ)]

private def mixed_00100000001 : ℚ := (9509/16384:ℚ)

private def form_00100000001 : CornerBilinear := cornerBilinearOf 0 shift_00100000001 mixed_00100000001

private theorem check_00100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000001) (cross:=mixed_00100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000001) (ps:=profiles) box_00100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw70,pw64,pw62] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_0010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private def pw101 := cornerPower qLo qHi (3943867/33554432:ℚ) (335937180495,335937180506) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (31206843/33554432:ℚ) (8914019774613,8914019774623) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (31707717/33554432:ℚ) (9141844430115,9141844430123) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (250437/33554432:ℚ) (4253077490,4253077493) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw40,pw49,![pw101,pw102,pw103,pw104]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000001 : Fin 3 → ℚ := ![(1212053/8388608:ℚ), (184865/1048576:ℚ), (-1965241/1048576:ℚ)]

private def mixed_0010000001 : ℚ := (-95079/65536:ℚ)

private def form_0010000001 : CornerBilinear := cornerBilinearOf 0 shift_0010000001 mixed_0010000001

private theorem check_0010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000001) (cross:=mixed_0010000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000001) (ps:=profiles) box_0010000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt11 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw64,pw64,pw92] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private def box_00100000100 : RayRectangle := box_0010000010.half false false

private def box_001000001000 : RayRectangle := box_00100000100.half true false

private def box_0010000010000 : RayRectangle := box_001000001000.half false false

private theorem check_0010000010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000010000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(148795504765,148795504772),
    (1669361864012,1669361864069),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000010001 : RayRectangle := box_001000001000.half false true

private def pw105 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2408473/33554432:ℚ) (153741121867,153741121875) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33341465/33554432:ℚ) (9899590743933,9899590743937) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (33243111/33554432:ℚ) (9853345341728,9853345341731) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1884185/33554432:ℚ) (104184745108,104184745114) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw105,pw49,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw111 := cornerPower qLo qHi (1637477/16777216:ℚ) (250221466614,250221466623) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16579685/16777216:ℚ) (9814033899954,9814033899958) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16712603/16777216:ℚ) (9939028164518,9939028164522) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1375333/16777216:ℚ) (189773761036,189773761044) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw105,pw110,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (654889/8388608:ℚ) (175638143166,175638143174) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (8257065/8388608:ℚ) (9752602093650,9752602093655) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (8258007/8388608:ℚ) (9754365608768,9754365608773) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (392745/8388608:ℚ) (78102829909,78102829915) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw115,pw49,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (872761/8388608:ℚ) (276890121681,276890121691) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8212793/8388608:ℚ) (9669853459676,9669853459681) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (8302279/8388608:ℚ) (9837379708514,9837379708518) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (610617/8388608:ℚ) (157194690085,157194690092) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw115,pw110,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw53.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw92.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000010001 : Fin 3 → ℚ := ![(1717179/8388608:ℚ), (61075/262144:ℚ), (-328817/262144:ℚ)]

private def mixed_0010000010001 : ℚ := (-5007/8192:ℚ)

private def form_0010000010001 : CornerBilinear := cornerBilinearOf 0 shift_0010000010001 mixed_0010000010001

private theorem check_0010000010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000010001) (cross:=mixed_0010000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000010001) (ps:=profiles) box_0010000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw64,pw64,pw62] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_001000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001000 :=
  adaptiveCornerCheck_split box_001000001000 false check_0010000010000 check_0010000010001

private def box_001000001001 : RayRectangle := box_00100000100.half true true

private theorem check_001000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001001 :=
  adaptiveCornerCheck_omitted (r:=box_001000001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000100 :=
  adaptiveCornerCheck_split box_00100000100 true check_001000001000 check_001000001001

private def box_00100000101 : RayRectangle := box_0010000010.half false true

private def pw125 := cornerPower qLo qHi (2188773/16777216:ℚ) (396342166804,396342166816) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (16344549/16777216:ℚ) (9594348790928,9594348790933) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (16685595/16777216:ℚ) (9913582964214,9913582964217) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1664485/16777216:ℚ) (256794200978,256794200988) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw115,pw31,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (4819923/33554432:ℚ) (461675238029,461675238041) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (32082899/33554432:ℚ) (9313883784329,9313883784337) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (32928813/33554432:ℚ) (9706101050189,9706101050194) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (2722771/33554432:ℚ) (186732513527,186732513535) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw82,pw31,![pw129,pw130,pw131,pw132]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw35.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw92.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100000101 : Fin 3 → ℚ := ![(6967035/16777216:ℚ), (235623/524288:ℚ), (-1545975/524288:ℚ)]

private def mixed_00100000101 : ℚ := (-9607/4096:ℚ)

private def form_00100000101 : CornerBilinear := cornerBilinearOf 0 shift_00100000101 mixed_00100000101

private theorem check_00100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000101) (cross:=mixed_00100000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000101) (ps:=profiles) box_00100000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt18 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw64,pw64,pw50] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0010000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_split box_0010000010 false check_00100000100 check_00100000101

private def box_0010000011 : RayRectangle := box_001000001.half false true

private def pw133 := cornerPower qLo qHi (5631219/33554432:ℚ) (590772568050,590772568065) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (30797043/33554432:ℚ) (8729203418796,8729203418807) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (32117517/33554432:ℚ) (9329817431409,9329817431417) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1436915/33554432:ℚ) (67805666940,67805666945) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw40,pw31,![pw133,pw134,pw135,pw136]⟩

private def shift_0010000011 : Fin 3 → ℚ := ![(-967275/16777216:ℚ), (-14427/262144:ℚ), (356535/262144:ℚ)]

private def mixed_0010000011 : ℚ := (73747/32768:ℚ)

private def form_0010000011 : CornerBilinear := cornerBilinearOf 0 shift_0010000011 mixed_0010000011

private theorem check_0010000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000011) (cross:=mixed_0010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000011) (ps:=profiles) box_0010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt25 pt19 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw53,pw64,pw62] (by decide +kernel) (gx:=gap13Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def pw137 := cornerPower qLo qHi (7595087/33554432:ℚ) (949194100843,949194100861) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (28566607/33554432:ℚ) (7748631699983,7748631699999) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (30153649/33554432:ℚ) (8441932286246,8441932286258) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (793521/33554432:ℚ) (26457420859,26457420863) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw137,pw138,pw139,pw140]⟩

private def gap19Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001 : Fin 3 → ℚ := ![(1021023/8388608:ℚ), (157575/1048576:ℚ), (-2545973/2097152:ℚ)]

private def mixed_00100001 : ℚ := (-90933/131072:ℚ)

private def form_00100001 : CornerBilinear := cornerBilinearOf 0 shift_00100001 mixed_00100001

private theorem check_00100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001) (cross:=mixed_00100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001) (ps:=profiles) box_00100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt26 pt12 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw53,pw53,pw65] (by decide +kernel) (gx:=gap6Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half true false

private def box_00100010000 : RayRectangle := box_0010001000.half false false

private def box_001000100000 : RayRectangle := box_00100010000.half true false

private theorem check_001000100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100000 :=
  adaptiveCornerCheck_omitted (r:=box_001000100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(446386514298,446386514310),
    (2962962962958,2962962963027),
    (3376097236044,3376097236114)⟩,⟨(370370370368,370370370380),
    (2504042796019,2504042796085),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000100001 : RayRectangle := box_00100010000.half true true

private theorem check_001000100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100001 :=
  adaptiveCornerCheck_omitted (r:=box_001000100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010000 :=
  adaptiveCornerCheck_split box_00100010000 true check_001000100000 check_001000100001

private def box_00100010001 : RayRectangle := box_0010001000.half false true

private def box_001000100010 : RayRectangle := box_00100010001.half false false

private def box_0010001000100 : RayRectangle := box_001000100010.half true false

private def pw141 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.1)

private def pw142 := cornerPower qLo qHi (5275385/33554432:ℚ) (532708217404,532708217417) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (32538361/33554432:ℚ) (9524321887544,9524321887550) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (33521927/33554432:ℚ) (9984650430976,9984650430979) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4226809/33554432:ℚ) (374929980723,374929980735) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw115,pw141,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (4598297/33554432:ℚ) (428484448142,428484448154) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (32385561/33554432:ℚ) (9453530008670,9453530008677) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33150439/33554432:ℚ) (9809844747656,9809844747660) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (3025433/33554432:ℚ) (220685529707,220685529716) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw146,pw31,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (343685/2097152:ℚ) (568932266214,568932266228) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2014853/2097152:ℚ) (9385188113444,9385188113451) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2081147/2097152:ℚ) (9879309458026,9879309458030) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (245381/2097152:ℚ) (333541143211,333541143222) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw146,pw141,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw155.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw50.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001000100 : Fin 3 → ℚ := ![(187801/1048576:ℚ), (52689/262144:ℚ), (-548639/524288:ℚ)]

private def mixed_0010001000100 : ℚ := (-353/1024:ℚ)

private def form_0010001000100 : CornerBilinear := cornerBilinearOf 0 shift_0010001000100 mixed_0010001000100

private theorem check_0010001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001000100) (cross:=mixed_0010001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001000100) (ps:=profiles) box_0010001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw64,pw64,pw65] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0010001000101 : RayRectangle := box_001000100010.half true true

private theorem check_0010001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000101 :=
  adaptiveCornerCheck_omitted (r:=box_0010001000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(407724319354,407724319366),
    (2740331535159,2740331535227),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100010 :=
  adaptiveCornerCheck_split box_001000100010 true check_0010001000100 check_0010001000101

private def box_001000100011 : RayRectangle := box_00100010001.half false true

private def pw156 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw157 := cornerPower qLo qHi (1602033/8388608:ℚ) (725074666236,725074666252) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (8024561/8388608:ℚ) (9320945396152,9320945396159) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (8359439/8388608:ℚ) (9944943511625,9944943511629) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1208817/8388608:ℚ) (464007011720,464007011733) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw146,pw156,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (6634705/33554432:ℚ) (766125790351,766125790368) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (31800529/33554432:ℚ) (9184293040448,9184293040456) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (33211183/33554432:ℚ) (9838350195003,9838350195008) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (4537553/33554432:ℚ) (419547770488,419547770500) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw82,pw156,![pw161,pw162,pw163,pw164]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw35.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw50.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001000100011 : Fin 3 → ℚ := ![(2882937/16777216:ℚ), (12603/65536:ℚ), (-531513/524288:ℚ)]

private def mixed_001000100011 : ℚ := (-4947/16384:ℚ)

private def form_001000100011 : CornerBilinear := cornerBilinearOf 0 shift_001000100011 mixed_001000100011

private theorem check_001000100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000100011) (cross:=mixed_001000100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000100011) (ps:=profiles) box_001000100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt25 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw165,pw53,pw64,pw65] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_00100010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010001 :=
  adaptiveCornerCheck_split box_00100010001 false check_001000100010 check_001000100011

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_split box_0010001000 false check_00100010000 check_00100010001

private def box_0010001001 : RayRectangle := box_001000100.half true true

private def box_00100010010 : RayRectangle := box_0010001001.half false false

private theorem check_00100010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010010 :=
  adaptiveCornerCheck_omitted (r:=box_00100010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(799522910413,799522910430),
    (3376097236044,3376097236114),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100010011 : RayRectangle := box_0010001001.half false true

private def box_001000100110 : RayRectangle := box_00100010011.half false false

private theorem check_001000100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100110 :=
  adaptiveCornerCheck_omitted (r:=box_001000100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(658322613190,658322613205),
    (3174304101681,3174304101751),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000100111 : RayRectangle := box_00100010011.half false true

private def box_0010001001110 : RayRectangle := box_001000100111.half true false

private theorem check_0010001001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001110 :=
  adaptiveCornerCheck_omitted (r:=box_0010001001110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(799522910413,799522910430),
    (3756064194031,3756064194101),
    (4110497302741,4110497302810)⟩,⟨(486326261651,486326261664),
    (2962962962958,2962962963027),
    (3569670374969,3569670375039)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010001001111 : RayRectangle := box_001000100111.half true true

private theorem check_0010001001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001111 :=
  adaptiveCornerCheck_omitted (r:=box_0010001001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(658322613190,658322613205),
    (3376097236044,3376097236114),
    (3936112789734,3936112789804)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100111 :=
  adaptiveCornerCheck_split box_001000100111 true check_0010001001110 check_0010001001111

private theorem check_00100010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010011 :=
  adaptiveCornerCheck_split box_00100010011 false check_001000100110 check_001000100111

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_split box_0010001001 false check_00100010010 check_00100010011

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 true check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def box_0010001010 : RayRectangle := box_001000101.half true false

private def pw166 := cornerPower qLo qHi (1886775/8388608:ℚ) (939706402453,939706402471) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (7653943/8388608:ℚ) (8647908386929,8647908386940) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (8074697/8388608:ℚ) (9413415120587,9413415120594) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (838199/8388608:ℚ) (259713326288,259713326297) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw40,pw156,![pw166,pw167,pw168,pw169]⟩

private def shift_0010001010 : Fin 3 → ℚ := ![(6450387/16777216:ℚ), (219739/524288:ℚ), (-2282691/1048576:ℚ)]

private def mixed_0010001010 : ℚ := (-101099/65536:ℚ)

private def form_0010001010 : CornerBilinear := cornerBilinearOf 0 shift_0010001010 mixed_0010001010

private theorem check_0010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001010) (cross:=mixed_0010001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001010) (ps:=profiles) box_0010001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt32 pt26 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw53,pw64,pw65] (by decide +kernel) (gx:=gap13Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0010001011 : RayRectangle := box_001000101.half true true

private def pw170 := cornerPower qLo qHi (8476661/33554432:ℚ) (1129653261533,1129653261553) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (31545333/33554432:ℚ) (9067751015507,9067751015515) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (33466379/33554432:ℚ) (9958439604078,9958439604081) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (6379509/33554432:ℚ) (719948209079,719948209095) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw82,pw13,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (9402541/33554432:ℚ) (1331376353370,1331376353391) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (30374061/33554432:ℚ) (8539945082904,8539945082916) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (32540499/33554432:ℚ) (9525313800197,9525313800203) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (5208237/33554432:ℚ) (522001296288,522001296301) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw40,pw13,![pw174,pw175,pw176,pw177]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw51.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001011 : Fin 3 → ℚ := ![(2589279/16777216:ℚ), (44159/262144:ℚ), (-995655/1048576:ℚ)]

private def mixed_0010001011 : ℚ := (-13485/65536:ℚ)

private def form_0010001011 : CornerBilinear := cornerBilinearOf 0 shift_0010001011 mixed_0010001011

private theorem check_0010001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001011) (cross:=mixed_0010001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001011) (ps:=profiles) box_0010001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw53,pw64,pw165] (by decide +kernel) (gx:=gap13Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_split box_001000101 true check_0010001010 check_0010001011

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw178 := cornerPower qLo qHi (11276579/33554432:ℚ) (1775846022056,1775846022080) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (28053795/33554432:ℚ) (7529325178607,7529325178624) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (30666461/33554432:ℚ) (8670612721964,8670612721976) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2887971/33554432:ℚ) (205005728435,205005728443) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw178,pw179,pw180,pw181]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw50.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100011 : Fin 3 → ℚ := ![(541433/16777216:ℚ), (21727/1048576:ℚ), (-65335/131072:ℚ)]

private def mixed_00100011 : ℚ := (44915/131072:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt35 pt27 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw35,pw64,pw65] (by decide +kernel) (gx:=gap6Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def box_0010010010 : RayRectangle := box_001001001.half false false

private def box_00100100100 : RayRectangle := box_0010010010.half true false

private def box_001001001000 : RayRectangle := box_00100100100.half false false

private theorem check_001001001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001000 :=
  adaptiveCornerCheck_omitted (r:=box_001001001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(848807304047,848807304064),
    (3569670374969,3569670375039),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001001001 : RayRectangle := box_00100100100.half false true

private def pw182 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (8707391/33554432:ℚ) (1178775077484,1178775077504) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (31251775/33554432:ℚ) (8934370566508,8934370566518) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (33235649/33554432:ℚ) (9849840020955,9849840020959) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (6085951/33554432:ℚ) (668151303532,668151303547) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw182,pw13,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw188 := cornerPower qLo qHi (5285991/16777216:ℚ) (1603220099757,1603220099780) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (15509607/16777216:ℚ) (8829223321759,8829223321769) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16734105/16777216:ℚ) (9959303172701,9959303172704) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (3975271/16777216:ℚ) (1020560367499,1020560367518) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw182,pw187,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (2234655/8388608:ℚ) (1228773020022,1228773020042) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (7739679/8388608:ℚ) (8801945866864,8801945866874) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (8251105/8388608:ℚ) (9741447125146,9741447125151) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1448223/8388608:ℚ) (617880213147,617880213161) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw192,pw13,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (10805955/33554432:ℚ) (1659819929327,1659819929350) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (30728899/33554432:ℚ) (8698609791576,8698609791587) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (33234237/33554432:ℚ) (9849176776994,9849176776998) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (7660227/33554432:ℚ) (962129379789,962129379807) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw192,pw187,![pw197,pw198,pw199,pw200]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw17.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw33.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001001001 : Fin 3 → ℚ := ![(1266631/8388608:ℚ), (41891/262144:ℚ), (-977911/1048576:ℚ)]

private def mixed_001001001001 : ℚ := (-343/2048:ℚ)

private def form_001001001001 : CornerBilinear := cornerBilinearOf 0 shift_001001001001 mixed_001001001001

private theorem check_001001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001001001) (cross:=mixed_001001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001001001) (ps:=profiles) box_001001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw35,pw64,pw33] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_00100100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100100 :=
  adaptiveCornerCheck_split box_00100100100 false check_001001001000 check_001001001001

private def box_00100100101 : RayRectangle := box_0010010010.half true true

private theorem check_00100100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100101 :=
  adaptiveCornerCheck_omitted (r:=box_00100100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1223172958066,1223172958086),
    (4110497302741,4110497302810),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010010 :=
  adaptiveCornerCheck_split box_0010010010 true check_00100100100 check_00100100101

private def box_0010010011 : RayRectangle := box_001001001.half false true

private def box_00100100110 : RayRectangle := box_0010010011.half true false

private def pw201 := cornerPower qLo qHi (5637585/16777216:ℚ) (1775494346606,1775494346629) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (15074769/16777216:ℚ) (8440108175763,8440108175776) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (16382511/16777216:ℚ) (9629691958312,9629691958317) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3540433/16777216:ℚ) (849373416287,849373416305) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw40,pw187,![pw201,pw202,pw203,pw204]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100110 : Fin 3 → ℚ := ![(2468331/16777216:ℚ), (81543/524288:ℚ), (-972285/1048576:ℚ)]

private def mixed_00100100110 : ℚ := (-2647/16384:ℚ)

private def form_00100100110 : CornerBilinear := cornerBilinearOf 0 shift_00100100110 mixed_00100100110

private theorem check_00100100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100110) (cross:=mixed_00100100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100110) (ps:=profiles) box_00100100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt35 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw35,pw64,pw33] (by decide +kernel) (gx:=gap28Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_00100100111 : RayRectangle := box_0010010011.half true true

private theorem check_00100100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1003074095170,1003074095188),
    (3756064194031,3756064194101),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010011 :=
  adaptiveCornerCheck_split box_0010010011 true check_00100100110 check_00100100111

private theorem check_001001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_split box_001001001 false check_0010010010 check_0010010011

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 false check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half true true

private def box_001001010 : RayRectangle := box_00100101.half false false

private def box_0010010100 : RayRectangle := box_001001010.half false false

private def box_00100101000 : RayRectangle := box_0010010100.half true false

private theorem check_00100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101000 :=
  adaptiveCornerCheck_omitted (r:=box_00100101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(2254005459782,2254005459808),
    (5354505562457,5354505562521),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100101001 : RayRectangle := box_0010010100.half true true

private theorem check_00100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101001 :=
  adaptiveCornerCheck_omitted (r:=box_00100101001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(2851796025968,2851796025995),
    (5904169184603,5904169184663),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010100 :=
  adaptiveCornerCheck_split box_0010010100 true check_00100101000 check_00100101001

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
  adaptiveCornerCheck_split box_00100101 false check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 true check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half false true

private def box_00100110 : RayRectangle := box_0010011.half false false

private def box_001001100 : RayRectangle := box_00100110.half true false

private def pw205 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw206 := cornerPower qLo qHi (3290347/8388608:ℚ) (2268792854813,2268792854839) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (7484651/8388608:ℚ) (8346709123179,8346709123192) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (8243989/8388608:ℚ) (9728134714082,9728134714087) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (2241771/8388608:ℚ) (1234980570194,1234980570214) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw40,pw205,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw211 := cornerPower qLo qHi (10336001/33554432:ℚ) (1546872002247,1546872002270) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (29210369/33554432:ℚ) (8027214963998,8027214964013) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (31607039/33554432:ℚ) (9095880332609,9095880332618) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (4044545/33554432:ℚ) (349630498115,349630498126) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw210,pw13,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (14113171/33554432:ℚ) (2534285407962,2534285407988) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (28793235/33554432:ℚ) (7846288921247,7846288921263) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (32024173/33554432:ℚ) (9286876930556,9286876930564) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (7821715/33554432:ℚ) (994474813232,994474813251) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw210,pw205,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw219.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw219 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw33.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw220 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_001001100 : Fin 3 → ℚ := ![(2336973/16777216:ℚ), (75881/524288:ℚ), (-1918217/2097152:ℚ)]

private def mixed_001001100 : ℚ := (-18323/131072:ℚ)

private def form_001001100 : CornerBilinear := cornerBilinearOf 0 shift_001001100 mixed_001001100

private theorem check_001001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001100) (cross:=mixed_001001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001100) (ps:=profiles) box_001001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw220,pw17,pw64,pw76] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_001001101 : RayRectangle := box_00100110.half true true

private def pw221 := cornerPower qLo qHi (16965391/33554432:ℚ) (3392784439834,3392784439862) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (29548303/33554432:ℚ) (8174902362681,8174902362695) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (33366257/33554432:ℚ) (9911260386357,9911260386361) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (12771087/33554432:ℚ) (2163083662387,2163083662412) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw40,pw3,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (17931099/33554432:ℚ) (3703936876664,3703936876692) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (28416859/33554432:ℚ) (7684351159035,7684351159051) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (32400549/33554432:ℚ) (9460465289265,9460465289271) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (11639643/33554432:ℚ) (1867316891804,1867316891828) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw210,pw3,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw229.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw229 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_001001101 : Fin 3 → ℚ := ![(2287725/16777216:ℚ), (17321/131072:ℚ), (-1901801/2097152:ℚ)]

private def mixed_001001101 : ℚ := (-13925/131072:ℚ)

private def form_001001101 : CornerBilinear := cornerBilinearOf 0 shift_001001101 mixed_001001101

private theorem check_001001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001101) (cross:=mixed_001001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001101) (ps:=profiles) box_001001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw17,pw64,pw34] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_00100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_split box_00100110 true check_001001100 check_001001101

private def box_00100111 : RayRectangle := box_0010011.half false true

private def pw231 := cornerPower qLo qHi (2362729/4194304:ℚ) (4026747966140,4026747966168) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (3411305/4194304:ℚ) (7207198597247,7207198597266) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (3928727/4194304:ℚ) (9015177898343,9015177898352) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1314153/4194304:ℚ) (1589120212816,1589120212839) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw231,pw232,pw233,pw234]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw235 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100111 : Fin 3 → ℚ := ![(1100407/8388608:ℚ), (138153/1048576:ℚ), (-3792809/4194304:ℚ)]

private def mixed_00100111 : ℚ := (-30155/262144:ℚ)

private def form_00100111 : CornerBilinear := cornerBilinearOf 0 shift_00100111 mixed_00100111

private theorem check_00100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100111) (cross:=mixed_00100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100111) (ps:=profiles) box_00100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt46 pt36 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw235,pw15,pw53,pw229] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 false check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw236 := cornerPower qLo qHi (15188909/33554432:ℚ) (2847206454332,2847206454359) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (23577517/33554432:ℚ) (5716123512066,5716123512091) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (26754131/33554432:ℚ) (6984006039291,6984006039310) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1588307/33554432:ℚ) (79472560305,79472560311) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw236,pw237,pw238,pw239]⟩

private def gap34Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw240 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def shift_001010 : Fin 3 → ℚ := ![(1612605/16777216:ℚ), (487153/4194304:ℚ), (-1827327/2097152:ℚ)]

private def mixed_001010 : ℚ := (-205179/1048576:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt36 pt13 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw240,pw15,pw35,pw76] (by decide +kernel) (gx:=gap8Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw241 := cornerPower qLo qHi (11417239/16777216:ℚ) (5433248448356,5433248448381) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (13748585/16777216:ℚ) (7293922457699,7293922457717) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (3028631/16777216:ℚ) (663166119640,663166119655) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw241,pw241,pw242,pw243]⟩

private def pw244 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(181231/2097152:ℚ), (151145/2097152:ℚ), (-3491897/4194304:ℚ)]

private def mixed_001011 : ℚ := (-5079/262144:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw244,pw35,pw71] (by decide +kernel) (gx:=gap8Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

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

private def pw245 := cornerPower qLo qHi (8060919/16777216:ℚ) (3129323239821,3129323239848) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (16449527/16777216:ℚ) (9692201804473,9692201804478) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (17104905/16777216:ℚ) (10311335228112,10311335228117) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw245,pw246,pw247,pw245]⟩

private def pw248 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw249 := cornerPower qLo qHi (19942383/33554432:ℚ) (4383707054260,4383707054287) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (32525295/33554432:ℚ) (9518260821393,9518260821399) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (34583569/33554432:ℚ) (10490461129119,10490461129125) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw248,![pw249,pw250,pw251,pw249]⟩

private def pw252 := cornerPower qLo qHi (8291971/16777216:ℚ) (3272676023276,3272676023304) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (16156291/16777216:ℚ) (9419787834759,9419787834766) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (16873853/16777216:ℚ) (10091447743281,10091447743284) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (7767683/16777216:ℚ) (2950825468657,2950825468684) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw115,pw3,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (10205143/16777216:ℚ) (4547841560008,4547841560036) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (15972311/16777216:ℚ) (9250339277988,9250339277996) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (17057833/16777216:ℚ) (10266395954717,10266395954722) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (9680855/16777216:ℚ) (4183128047649,4183128047676) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw115,pw248,![pw256,pw257,pw258,pw259]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw53.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw260 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0011000000 : Fin 3 → ℚ := ![(946251/8388608:ℚ), (21345/131072:ℚ), (-1908961/2097152:ℚ)]

private def mixed_0011000000 : ℚ := (-5799/65536:ℚ)

private def form_0011000000 : CornerBilinear := cornerBilinearOf 0 shift_0011000000 mixed_0011000000

private theorem check_0011000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000000) (cross:=mixed_0011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000000) (ps:=profiles) box_0011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw260,pw64,pw70,pw260] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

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

private def pw261 := cornerPower qLo qHi (23789403/33554432:ℚ) (5797756071058,5797756071082) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (32178011/33554432:ℚ) (9357685161689,9357685161697) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (34930853/33554432:ℚ) (10657917029477,10657917029484) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw261,pw262,pw263,pw261]⟩

private def pw264 := cornerPower qLo qHi (20879269/33554432:ℚ) (4714578615393,4714578615420) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (31365029/33554432:ℚ) (8985741997238,8985741997247) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (33646683/33554432:ℚ) (10043610305915,10043610305918) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (18782117/33554432:ℚ) (3986400881915,3986400881943) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw82,pw248,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (6183991/8388608:ℚ) (6167619873876,6167619873899) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (7756855/8388608:ℚ) (8832925657655,8832925657666) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (8496073/8388608:ℚ) (10203806252004,10203806252008) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (5659703/8388608:ℚ) (5359642701128,5359642701154) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw82,pw22,![pw268,pw269,pw270,pw271]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw260.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw260 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw272 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def shift_001100001 : Fin 3 → ℚ := ![(1853757/16777216:ℚ), (160065/1048576:ℚ), (-476167/524288:ℚ)]

private def mixed_001100001 : ℚ := (-9675/131072:ℚ)

private def form_001100001 : CornerBilinear := cornerBilinearOf 0 shift_001100001 mixed_001100001

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100001) (cross:=mixed_001100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100001) (ps:=profiles) box_001100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw64,pw63,pw272] (by decide +kernel) (gx:=gap10Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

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

private def pw273 := cornerPower qLo qHi (3942821/4194304:ℚ) (9066491314537,9066491314546) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (4445787/4194304:ℚ) (10966845258548,10966845258558) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw273,pw273,pw274,pw273]⟩

private def pw275 := cornerPower qLo qHi (16262727/16777216:ℚ) (9518334569876,9518334569882) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (15214151/16777216:ℚ) (8564128942602,8564128942614) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (17291705/16777216:ℚ) (10490384685665,10490384685672) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw82,pw0,![pw275,pw276,pw277,pw276]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw32.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110010 : Fin 3 → ℚ := ![(711483/4194304:ℚ), (105495/524288:ℚ), (-4140061/4194304:ℚ)]

private def mixed_00110010 : ℚ := (-36325/262144:ℚ)

private def form_00110010 : CornerBilinear := cornerBilinearOf 0 shift_00110010 mixed_00110010

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110010) (cross:=mixed_00110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110010) (ps:=profiles) box_00110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt57 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw53,pw63,pw53] (by decide +kernel) (gx:=gap10Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half false false

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_omitted (r:=box_001100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (7816141442623,7816141442661),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001100111 : RayRectangle := box_00110011.half false true

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_omitted (r:=box_001100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (7596218781107,7596218781148),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 false check_001100110 check_001100111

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

private def pw278 := cornerPower qLo qHi (12824621/16777216:ℚ) (6532417524946,6532417524968) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (13873197/16777216:ℚ) (7398980747541,7398980747559) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (16535507/16777216:ℚ) (9772618906174,9772618906179) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (9678893/16777216:ℚ) (4181784417645,4181784417673) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw210,pw22,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (26640225/33554432:ℚ) (6936936722832,6936936722853) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (32080031/33554432:ℚ) (9312564179204,9312564179211) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (18251617/33554432:ℚ) (3809421013115,3809421013143) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw282,pw282,pw283,pw284]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110101 : Fin 3 → ℚ := ![(1094687/8388608:ℚ), (118343/1048576:ℚ), (-3787089/4194304:ℚ)]

private def mixed_00110101 : ℚ := (-10125/131072:ℚ)

private def form_00110101 : CornerBilinear := cornerBilinearOf 0 shift_00110101 mixed_00110101

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110101) (cross:=mixed_00110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110101) (ps:=profiles) box_00110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt59 pt47 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw15,pw64,pw235] (by decide +kernel) (gx:=gap32Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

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

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw285 := cornerPower qLo qHi (10429109/16777216:ℚ) (4707046946651,4707046946678) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (12526261/16777216:ℚ) (6293188380430,6293188380452) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (14736715/16777216:ℚ) (8142094936637,8142094936651) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (4137653/16777216:ℚ) (1087419103096,1087419103116) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw248,pw3,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (7148625/8388608:ℚ) (7760626819250,7760626819267) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (6100049/8388608:ℚ) (6035454972729,6035454972753) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (7531439/8388608:ℚ) (8429558612052,8429558612065) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (4002897/8388608:ℚ) (3095472893697,3095472893724) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw248,pw22,![pw289,pw290,pw291,pw292]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw260.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw260 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011100 : Fin 3 → ℚ := ![(794261/8388608:ℚ), (4267/65536:ℚ), (-3531423/4194304:ℚ)]

private def mixed_0011100 : ℚ := (2111/524288:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw244,pw53,pw230] (by decide +kernel) (gx:=gap40Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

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

private def pw293 := cornerPower qLo qHi (18178921/16777216:ℚ) (11356201774305,11356201774318) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (11887465/16777216:ℚ) (5792166523471,5792166523496) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (15375511/16777216:ℚ) (8708537689212,8708537689223) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw248,pw0,![pw293,pw294,pw295,pw294]⟩

private def pw296 := cornerPower qLo qHi (19182647/16777216:ℚ) (12365930770761,12365930770781) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (10794039/16777216:ℚ) (4970759603828,4970759603854) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (14371785/16777216:ℚ) (7824848956946,7824848956962) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw296,pw297,pw298,pw297]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111 : Fin 3 → ℚ := ![(846641/8388608:ℚ), (38021/524288:ℚ), (-227093/262144:ℚ)]

private def mixed_001111 : ℚ := (-3899/131072:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 0 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt49 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw32,pw35,pw272] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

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

private def pw299 := cornerPower qLo qHi (13794843/33554432:ℚ) (2444285692873,2444285692899) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (19759589/33554432:ℚ) (4320191799488,4320191799515) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (47349275/33554432:ℚ) (17260463232012,17260463232079) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw54,pw0,![pw299,pw300,pw299,pw301]⟩

private def pw302 := cornerPower qLo qHi (15523967/33554432:ℚ) (2947394517329,2947394517356) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (18030465/33554432:ℚ) (3736521766990,3736521767017) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw302,pw302,pw303,pw303]⟩

private def gap43Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw304 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw305 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.1)

private def shift_010 : Fin 3 → ℚ := ![(1253249/16777216:ℚ), (307475/4194304:ℚ), (-6270797/8388608:ℚ)]

private def mixed_010 : ℚ := (-39575/524288:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt13 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw260,pw17,pw304,pw305] (by decide +kernel) (gx:=gap9Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw306 := cornerPower qLo qHi (2896367/8388608:ℚ) (1853560508045,1853560508069) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (4993519/8388608:ℚ) (4394754162034,4394754162062) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (5492241/8388608:ℚ) (5110477720496,5110477720522) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (3395089/8388608:ℚ) (2384324346401,2384324346427) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw306,pw307,pw308,pw309]⟩

private def pw310 := cornerPower qLo qHi (26769729/33554432:ℚ) (6990460734033,6990460734053) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (18381121/33554432:ℚ) (3852350853637,3852350853665) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (23561919/33554432:ℚ) (5710131020994,5710131021018) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (1603905/33554432:ℚ) (80713111301,80713111307) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw310,pw311,pw312,pw313]⟩

private def gap44Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(1356589/16777216:ℚ), (359145/4194304:ℚ), (-6895745/8388608:ℚ)]

private def mixed_01100 : ℚ := (-25023/524288:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt49 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw219,pw32,pw244,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw314 := cornerPower qLo qHi (21221399/16777216:ℚ) (14512824562196,14512824562236) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (8638487/16777216:ℚ) (3492074533018,3492074533046) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (12333033/16777216:ℚ) (6140019607476,6140019607499) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw314,pw315,pw316,pw315]⟩

private def pw317 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw318 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_01101 : Fin 3 → ℚ := ![(943779/8388608:ℚ), (200653/2097152:ℚ), (-3713357/4194304:ℚ)]

private def mixed_01101 : ℚ := (-142253/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt64 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw317,pw77,pw15,pw318] (by decide +kernel) (gx:=gap2Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw319 := cornerPower qLo qHi (46618013/33554432:ℚ) (16839871539246,16839871539308) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (13063581/33554432:ℚ) (2242128190105,2242128190130) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (20490851/33554432:ℚ) (4576326969762,4576326969789) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw54,pw0,![pw319,pw320,pw321,pw320]⟩

private def gap45Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw322 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(1253249/16777216:ℚ), (255805/4194304:ℚ), (-7158415/8388608:ℚ)]

private def mixed_0111 : ℚ := (-59179/1048576:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw260,pw32,pw230] (by decide +kernel) (gx:=gap7Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw323 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw324 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw323,pw323,pw323,pw324]⟩

private def pw325 := cornerPower qLo qHi (33048793/16777216:ℚ) (29286640381906,29286640382120) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (505639/16777216:ℚ) (38856465233,38856465237) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw325,pw326,pw326,pw326]⟩

private def gap46Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw327 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(365631/16777216:ℚ), (254011/33554432:ℚ), (-3357303/4194304:ℚ)]

private def mixed_1 : ℚ := (-5658725/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw327,pw235,pw260,pw327] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)], ![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)], ![(781640309/1677721600:ℚ), (3735236193/8388608000:ℚ), (372585131/4194304000:ℚ)], ![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)], ![(390666829/838860800:ℚ), (238525019/524288000:ℚ), (332769703/4194304000:ℚ)], ![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)], ![(1983678693/4194304000:ℚ), (3755711203/8388608000:ℚ), (665539411/8388608000:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(3986617501/8388608000:ℚ), (477009773/1048576000:ℚ), (117182463/1677721600:ℚ)]]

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


end HlawkaExplicitHighZeroBox10101100Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)], ![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)], ![(781640309/1677721600:ℚ), (3735236193/8388608000:ℚ), (372585131/4194304000:ℚ)], ![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)], ![(390666829/838860800:ℚ), (238525019/524288000:ℚ), (332769703/4194304000:ℚ)], ![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)], ![(1983678693/4194304000:ℚ), (3755711203/8388608000:ℚ), (665539411/8388608000:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(3986617501/8388608000:ℚ), (477009773/1048576000:ℚ), (117182463/1677721600:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1111Ray2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101100Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

