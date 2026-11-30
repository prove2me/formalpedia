-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_rebin150_p04
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:35:33.592225+00:00
-- url     : https://prove2.me/submissions/db07ee69-1506-46ff-9966-5e3dd391a04f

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

namespace HlawkaExplicitHighZeroBox10101100Ray1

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

private def pw1 := cornerPower qLo qHi (3942821/4194304:ℚ) (9066491314537,9066491314546) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (4445787/4194304:ℚ) (10966845258548,10966845258558) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw4 := cornerPower qLo qHi (23789403/33554432:ℚ) (5797756071058,5797756071082) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (32178011/33554432:ℚ) (9357685161689,9357685161697) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (34930853/33554432:ℚ) (10657917029477,10657917029484) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw8 := cornerPower qLo qHi (29571157/33554432:ℚ) (8184926095195,8184926095209) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (33343403/33554432:ℚ) (9900502781464,9900502781467) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (33765461/33554432:ℚ) (10099863936642,10099863936646) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (21820459/33554432:ℚ) (5055832562258,5055832562284) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (30209067/33554432:ℚ) (8466536254425,8466536254437) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (32705493/33554432:ℚ) (9601976720533,9601976720539) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (26014763/33554432:ℚ) (6680578422345,6680578422366) (by decide +kernel)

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

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000000 : Fin 3 → ℚ := ![(135609/2097152:ℚ), (403695/4194304:ℚ), (-3539125/4194304:ℚ)]

private def mixed_0000000 : ℚ := (2467/524288:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw21] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def pw22 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw23 := cornerPower qLo qHi (8060919/16777216:ℚ) (3129323239821,3129323239848) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16449527/16777216:ℚ) (9692201804473,9692201804478) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17104905/16777216:ℚ) (10311335228112,10311335228117) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (14164205/33554432:ℚ) (2548825540668,2548825540695) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (30941421/33554432:ℚ) (8794153590650,8794153590661) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (31973139/33554432:ℚ) (9263430979660,9263430979668) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (18358509/33554432:ℚ) (3844842313740,3844842313767) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw22,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw30.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw32 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def shift_0000001 : Fin 3 → ℚ := ![(162141/2097152:ℚ), (520959/4194304:ℚ), (-3382773/4194304:ℚ)]

private def mixed_0000001 : ℚ := (11311/524288:ℚ)

private def form_0000001 : CornerBilinear := cornerBilinearOf 1 shift_0000001 mixed_0000001

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001) (cross:=mixed_0000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001) (ps:=profiles) box_0000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw20,pw33] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw34 := cornerPower qLo qHi (27035293/33554432:ℚ) (7100692453880,7100692453899) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (31684963/33554432:ℚ) (9131448713651,9131448713659) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (35423901/33554432:ℚ) (10897335197087,10897335197096) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw34,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (12209455/33554432:ℚ) (2014264448202,2014264448227) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (28986671/33554432:ℚ) (7929999791255,7929999791271) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (29733585/33554432:ℚ) (8256297288063,8256297288077) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (20598063/33554432:ℚ) (4614335673724,4614335673751) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw37,pw38,pw39,pw40]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw30.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw43 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def shift_000001 : Fin 3 → ℚ := ![(180879/524288:ℚ), (5919017/16777216:ℚ), (-1475273/4194304:ℚ)]

private def mixed_000001 : ℚ := (290557/524288:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw32,pw20] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw44 := cornerPower qLo qHi (11544809/16777216:ℚ) (5529782561857,5529782561882) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (13621015/16777216:ℚ) (7186945819901,7186945819920) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (19933417/16777216:ℚ) (13141751017234,13141751017261) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw44,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (7887403/33554432:ℚ) (1007744511566,1007744511585) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (24664619/33554432:ℚ) (6139448720757,6139448720780) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (25667029/33554432:ℚ) (6539598925752,6539598925773) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw47,pw48,pw49,pw48]⟩

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_00001 : Fin 3 → ℚ := ![(-504125/4194304:ℚ), (32773/8388608:ℚ), (-7566361/8388608:ℚ)]

private def mixed_00001 : ℚ := (-376377/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw16,pw19,pw51] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half false false

private def box_000100000 : RayRectangle := box_00010000.half true false

private def pw52 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw53 := cornerPower qLo qHi (6168179/16777216:ℚ) (2047547830726,2047547830751) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (16653939/16777216:ℚ) (9883789372820,9883789372824) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (16900493/16777216:ℚ) (10116711206017,10116711206020) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw52,![pw53,pw54,pw55,pw53]⟩

private def pw56 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw57 := cornerPower qLo qHi (15142711/33554432:ℚ) (2833492968496,2833492968523) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (31919927/33554432:ℚ) (9239007717726,9239007717734) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33091785/33554432:ℚ) (9782349057954,9782349057958) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (17239863/33554432:ℚ) (3480193219372,3480193219400) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw56,pw22,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (1420423/4194304:ℚ) (1797561397229,1797561397252) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (4041863/4194304:ℚ) (9430103786124,9430103786131) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (4084601/4194304:ℚ) (9588632218919,9588632218924) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1682567/4194304:ℚ) (2351067663291,2351067663317) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw56,pw52,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw43.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw66.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_000100000 : Fin 3 → ℚ := ![(94061/1048576:ℚ), (1242447/8388608:ℚ), (-198735/262144:ℚ)]

private def mixed_000100000 : ℚ := (6153/131072:ℚ)

private def form_000100000 : CornerBilinear := cornerBilinearOf 1 shift_000100000 mixed_000100000

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000) (cross:=mixed_000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000) (ps:=profiles) box_000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw32,pw21,pw67] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_000100001 : RayRectangle := box_00010000.half true true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private def box_00010000100 : RayRectangle := box_0001000010.half true false

private def box_000100001000 : RayRectangle := box_00010000100.half false false

private theorem check_000100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001000 :=
  adaptiveCornerCheck_omitted (r:=box_000100001000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(1907352913248,1907352913272),
    (5770253977045,5770253977105),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001001 : RayRectangle := box_00010000100.half false true

private def pw68 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (12092995/33554432:ℚ) (1983897505204,1983897505229) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (33064515/33554432:ℚ) (9769575190946,9769575190950) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (33520061/33554432:ℚ) (9983769529275,9983769529278) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (12617283/33554432:ℚ) (2121940558671,2121940558696) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw68,pw52,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw74 := cornerPower qLo qHi (10218779/33554432:ℚ) (1519158928461,1519158928483) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (33287451/33554432:ℚ) (9874183824015,9874183824018) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33297125/33554432:ℚ) (9878732475417,9878732475421) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (10743067/33554432:ℚ) (1644535679595,1644535679618) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw68,pw73,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (5924855/16777216:ℚ) (1921012152691,1921012152715) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (16410615/16777216:ℚ) (9655888071303,9655888071308) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (16619529/16777216:ℚ) (9851441362733,9851441362737) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (6449143/16777216:ℚ) (2197329651147,2197329651172) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw78,pw52,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (4988333/16777216:ℚ) (1462507448358,1462507448380) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16522669/16777216:ℚ) (9760595952616,9760595952620) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16507475/16777216:ℚ) (9746373633890,9746373633895) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (5512621/16777216:ℚ) (1713522198044,1713522198068) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw78,pw73,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw19.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw88.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_000100001001 : Fin 3 → ℚ := ![(25891/262144:ℚ), (171311/1048576:ℚ), (-187951/262144:ℚ)]

private def mixed_000100001001 : ℚ := (293/4096:ℚ)

private def form_000100001001 : CornerBilinear := cornerBilinearOf 1 shift_000100001001 mixed_000100001001

private theorem check_000100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100001001) (cross:=mixed_000100001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100001001) (ps:=profiles) box_000100001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw32,pw32,pw89] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100 :=
  adaptiveCornerCheck_split box_00010000100 false check_000100001000 check_000100001001

private def box_00010000101 : RayRectangle := box_0001000010.half true true

private def box_000100001010 : RayRectangle := box_00010000101.half false false

private theorem check_000100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001010 :=
  adaptiveCornerCheck_omitted (r:=box_000100001010) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1398595553510,1398595553531),
    (5210760961746,5210760961811),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001011 : RayRectangle := box_00010000101.half false true

private def box_0001000010110 : RayRectangle := box_000100001011.half true false

private def pw90 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (4643647/16777216:ℚ) (1305604725972,1305604725993) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (16702271/16777216:ℚ) (9929291175684,9929291175687) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (16590017/16777216:ℚ) (9823729033840,9823729033845) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (4905791/16777216:ℚ) (1424337215330,1424337215351) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw68,pw90,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (9045925/33554432:ℚ) (1252234738828,1252234738849) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (33163173/33554432:ℚ) (9815817925905,9815817925909) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32897115/33554432:ℚ) (9691296429778,9691296429783) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (10094501/33554432:ℚ) (1489980139838,1489980139861) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw78,pw90,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw100.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0001000010110 : Fin 3 → ℚ := ![(27471/262144:ℚ), (1448373/8388608:ℚ), (-360325/524288:ℚ)]

private def mixed_0001000010110 : ℚ := (93/1024:ℚ)

private def form_0001000010110 : CornerBilinear := cornerBilinearOf 1 shift_0001000010110 mixed_0001000010110

private theorem check_0001000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000010110) (cross:=mixed_0001000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000010110) (ps:=profiles) box_0001000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw32,pw32,pw101] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0001000010111 : RayRectangle := box_000100001011.half true true

private def pw102 := cornerPower qLo qHi (1045025/4194304:ℚ) (1105153163734,1105153163753) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (4190753/4194304:ℚ) (9986584644289,9986584644292) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (4132319/4194304:ℚ) (9766782811614,9766782811619) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1110561/4194304:ℚ) (1216999571736,1216999571757) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw68,pw41,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (8119715/33554432:ℚ) (1055192449265,1055192449284) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33285539/33554432:ℚ) (9873284905654,9873284905658) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (32774749/33554432:ℚ) (9634223411988,9634223411993) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (9168291/33554432:ℚ) (1279188799844,1279188799864) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw78,pw41,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-1/4:ℚ) pw110.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000010111 : Fin 3 → ℚ := ![(28731/262144:ℚ), (3015645/16777216:ℚ), (-173557/262144:ℚ)]

private def mixed_0001000010111 : ℚ := (221/2048:ℚ)

private def form_0001000010111 : CornerBilinear := cornerBilinearOf 1 shift_0001000010111 mixed_0001000010111

private theorem check_0001000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000010111) (cross:=mixed_0001000010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000010111) (ps:=profiles) box_0001000010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw32,pw32,pw88] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_000100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001011 :=
  adaptiveCornerCheck_split box_000100001011 true check_0001000010110 check_0001000010111

private theorem check_00010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101 :=
  adaptiveCornerCheck_split box_00010000101 false check_000100001010 check_000100001011

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_split box_0001000010 true check_00010000100 check_00010000101

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def pw111 := cornerPower qLo qHi (3819661/16777216:ℚ) (957971096421,957971096439) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16402573/16777216:ℚ) (9648389333472,9648389333477) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (16103283/16777216:ℚ) (9370850228948,9370850228955) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (4868237/16777216:ℚ) (1407094546676,1407094546697) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw56,pw41,![pw111,pw112,pw113,pw114]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw43.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw110.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000011 : Fin 3 → ℚ := ![(55761/524288:ℚ), (728151/4194304:ℚ), (-181115/262144:ℚ)]

private def mixed_0001000011 : ℚ := (5933/65536:ℚ)

private def form_0001000011 : CornerBilinear := cornerBilinearOf 1 shift_0001000011 mixed_0001000011

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000011) (cross:=mixed_0001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000011) (ps:=profiles) box_0001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt20 pt12 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw32,pw32,pw89] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 true check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half false true

private def pw115 := cornerPower qLo qHi (3340571/16777216:ℚ) (774642049980,774642049996) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (15923483/16777216:ℚ) (9205558753211,9205558753220) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (15533797/16777216:ℚ) (8851059397674,8851059397684) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (5437723/16777216:ℚ) (1676769579624,1676769579647) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw41,![pw115,pw116,pw117,pw118]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw110.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw120 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00010001 : Fin 3 → ℚ := ![(55361/524288:ℚ), (2845339/16777216:ℚ), (-3004195/4194304:ℚ)]

private def mixed_00010001 : ℚ := (10163/131072:ℚ)

private def form_00010001 : CornerBilinear := cornerBilinearOf 1 shift_00010001 mixed_00010001

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001) (cross:=mixed_00010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001) (ps:=profiles) box_00010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt21 pt5 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw32,pw32,pw120] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 false check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw121 := cornerPower qLo qHi (4778663/33554432:ℚ) (455427041475,455427041487) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (29944487/33554432:ℚ) (8349308842919,8349308842932) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (28775769/33554432:ℚ) (7838746527237,7838746527253) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (13167271/33554432:ℚ) (2270400416933,2270400416958) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def pw126 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001001 : Fin 3 → ℚ := ![(7717/65536:ℚ), (3023839/16777216:ℚ), (-1461431/2097152:ℚ)]

private def mixed_0001001 : ℚ := (52271/524288:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt22 pt7 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw19,pw19,pw126] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half false false

private def box_00010100000 : RayRectangle := box_0001010000.half true false

private def box_000101000000 : RayRectangle := box_00010100000.half false false

private theorem check_000101000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000000 :=
  adaptiveCornerCheck_omitted (r:=box_000101000000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(950598675321,950598675339),
    (4604886430369,4604886430437),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101000001 : RayRectangle := box_00010100000.half false true

private def box_0001010000010 : RayRectangle := box_000101000001.half true false

private theorem check_0001010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000010 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000010) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(1166645387911,1166645387931),
    (4761456152524,4761456152591),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010000011 : RayRectangle := box_000101000001.half true true

private theorem check_0001010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000011 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000011) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(950598675321,950598675339),
    (4444444444440,4444444444509),
    (3936112789734,3936112789804)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000001 :=
  adaptiveCornerCheck_split box_000101000001 true check_0001010000010 check_0001010000011

private theorem check_00010100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100000 :=
  adaptiveCornerCheck_split box_00010100000 false check_000101000000 check_000101000001

private def box_00010100001 : RayRectangle := box_0001010000.half true true

private theorem check_00010100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100001 :=
  adaptiveCornerCheck_omitted (r:=box_00010100001) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_split box_0001010000 true check_00010100000 check_00010100001

private def box_0001010001 : RayRectangle := box_000101000.half false true

private def box_00010100010 : RayRectangle := box_0001010001.half true false

private def box_000101000100 : RayRectangle := box_00010100010.half false false

private def box_0001010001000 : RayRectangle := box_000101000100.half true false

private def pw127 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw128 := cornerPower qLo qHi (3599353/16777216:ℚ) (871886137401,871886137419) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (16706553/16777216:ℚ) (9933326151516,9933326151520) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (16323591/16777216:ℚ) (9574857147747,9574857147752) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (4123641/16777216:ℚ) (1081588258878,1081588258898) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw78,pw127,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1969855/8388608:ℚ) (1006128394072,1006128394090) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (8261311/8388608:ℚ) (9760551946542,9760551946547) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (8122689/8388608:ℚ) (9502245702029,9502245702035) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (2363071/8388608:ℚ) (1342557273858,1342557273879) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw132,pw41,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (6959523/33554432:ℚ) (826419406873,826419406890) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (33173923/33554432:ℚ) (9820861507424,9820861507428) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (32362077/33554432:ℚ) (9442667215323,9442667215330) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8532387/33554432:ℚ) (1141446435501,1141446435521) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw132,pw127,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw141.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw142.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010001000 : Fin 3 → ℚ := ![(30745/262144:ℚ), (3182121/16777216:ℚ), (-327777/524288:ℚ)]

private def mixed_0001010001000 : ℚ := (139/1024:ℚ)

private def form_0001010001000 : CornerBilinear := cornerBilinearOf 1 shift_0001010001000 mixed_0001010001000

private theorem check_0001010001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010001000) (cross:=mixed_0001010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010001000) (ps:=profiles) box_0001010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw32,pw32,pw88] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0001010001001 : RayRectangle := box_000101000100.half true true

private def box_00010100010010 : RayRectangle := box_0001010001001.half false false

private theorem check_00010100010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100010010 :=
  adaptiveCornerCheck_omitted (r:=box_00010100010010) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(1029700211990,1029700212009),
    (4525169989478,4525169989546),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100010011 : RayRectangle := box_0001010001001.half false true

private def pw143 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1769771/8388608:ℚ) (849034644676,849034644693) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (8323371/8388608:ℚ) (9877020410341,9877020410345) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (8126165/8388608:ℚ) (9508691542324,9508691542330) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (2097451/8388608:ℚ) (1111362204840,1111362204860) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw143,pw127,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw149 := cornerPower qLo qHi (3082403/16777216:ℚ) (681924488594,681924488609) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (16713891/16777216:ℚ) (9940242236588,9940242236591) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16185181/16777216:ℚ) (9446499010782,9446499010789) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3737763/16777216:ℚ) (925620701720,925620701737) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw143,pw148,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (377871/2097152:ℚ) (661201837429,661201837444) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2081807/2097152:ℚ) (9884275690423,9884275690427) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2014193/2097152:ℚ) (9380315960307,9380315960314) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (476175/2097152:ℚ) (953895466204,953895466222) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw132,pw148,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw141.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw158 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-7/32:ℚ) (-3/16:ℚ) pw158.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-7/32:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100010011 : Fin 3 → ℚ := ![(4087/32768:ℚ), (1672651/8388608:ℚ), (-304997/524288:ℚ)]

private def mixed_00010100010011 : ℚ := (691/4096:ℚ)

private def form_00010100010011 : CornerBilinear := cornerBilinearOf 1 shift_00010100010011 mixed_00010100010011

private theorem check_00010100010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100010011) (cross:=mixed_00010100010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100010011) (ps:=profiles) box_00010100010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt26 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw32,pw19,pw100] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0001010001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001001 :=
  adaptiveCornerCheck_split box_0001010001001 false check_00010100010010 check_00010100010011

private theorem check_000101000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000100 :=
  adaptiveCornerCheck_split box_000101000100 true check_0001010001000 check_0001010001001

private def box_000101000101 : RayRectangle := box_00010100010.half false true

private def pw159 := cornerPower qLo qHi (5808443/33554432:ℚ) (620511249818,620511249833) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33071419/33554432:ℚ) (9772808593809,9772808593814) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (31940293/33554432:ℚ) (9248352500313,9248352500321) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (7905595/33554432:ℚ) (1011430963968,1011430963986) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw56,pw148,![pw159,pw160,pw161,pw162]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw43.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw158.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101000101 : Fin 3 → ℚ := ![(16233/131072:ℚ), (1656171/8388608:ℚ), (-626003/1048576:ℚ)]

private def mixed_000101000101 : ℚ := (2605/16384:ℚ)

private def form_000101000101 : CornerBilinear := cornerBilinearOf 1 shift_000101000101 mixed_000101000101

private theorem check_000101000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101000101) (cross:=mixed_000101000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101000101) (ps:=profiles) box_000101000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt29 pt21 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw32,pw19,pw88] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00010100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100010 :=
  adaptiveCornerCheck_split box_00010100010 false check_000101000100 check_000101000101

private def box_00010100011 : RayRectangle := box_0001010001.half true true

private def box_000101000110 : RayRectangle := box_00010100011.half false false

private def box_0001010001100 : RayRectangle := box_000101000110.half true false

private theorem check_0001010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001010001100) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(848807304047,848807304064),
    (4279782806063,4279782806133),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010001101 : RayRectangle := box_000101000110.half true true

private theorem check_0001010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001101 :=
  adaptiveCornerCheck_omitted (r:=box_0001010001101) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(658322613190,658322613205),
    (3936112789734,3936112789804),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000110 :=
  adaptiveCornerCheck_split box_000101000110 true check_0001010001100 check_0001010001101

private def box_000101000111 : RayRectangle := box_00010100011.half false true

private def box_0001010001110 : RayRectangle := box_000101000111.half true false

private def pw163 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.1)

private def pw164 := cornerPower qLo qHi (2569943/16777216:ℚ) (511185177607,511185177620) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (16725719/16777216:ℚ) (9951393898200,9951393898203) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (16042281/16777216:ℚ) (9314648984460,9314648984467) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3356375/16777216:ℚ) (780458613874,780458613891) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw132,pw163,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (1226051/8388608:ℚ) (474535662374,474535662387) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (8303939/8388608:ℚ) (9840497410407,9840497410411) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (7948989/8388608:ℚ) (9182199827977,9182199827985) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (1750339/8388608:ℚ) (834306577833,834306577850) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw56,pw163,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw172.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010001110 : Fin 3 → ℚ := ![(35517/262144:ℚ), (3562605/16777216:ℚ), (-271291/524288:ℚ)]

private def mixed_0001010001110 : ℚ := (1811/8192:ℚ)

private def form_0001010001110 : CornerBilinear := cornerBilinearOf 1 shift_0001010001110 mixed_0001010001110

private theorem check_0001010001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010001110) (cross:=mixed_0001010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010001110) (ps:=profiles) box_0001010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw32,pw19,pw110] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0001010001111 : RayRectangle := box_000101000111.half true true

private def box_00010100011110 : RayRectangle := box_0001010001111.half false false

private theorem check_00010100011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100011110 :=
  adaptiveCornerCheck_omitted (r:=box_00010100011110) (main:=1) ![⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(727658099750,727658099766),
    (4023975367341,4023975367411),
    (3569670374969,3569670375039)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100011111 : RayRectangle := box_0001010001111.half false true

private def pw173 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2510995/16777216:ℚ) (492726098142,492726098155) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (16666771/16777216:ℚ) (9895862442455,9895862442458) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (15970157/16777216:ℚ) (9248362137801,9248362137809) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (3428499/16777216:ℚ) (807206607163,807206607180) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw173,pw163,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (4126335/33554432:ℚ) (360902806814,360902806825) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (33486463/33554432:ℚ) (9967913486480,9967913486483) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (31787393/33554432:ℚ) (9178280734910,9178280734918) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (5961343/33554432:ℚ) (646598923100,646598923115) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw173,pw17,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (4009747/33554432:ℚ) (344874766246,344874766256) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (33369875/33554432:ℚ) (9912963810203,9912963810206) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (31641837/33554432:ℚ) (9111757535850,9111757535859) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (6106899/33554432:ℚ) (671800058624,671800058639) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw56,pw17,![pw182,pw183,pw184,pw185]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-121/128:ℚ) (-15/16:ℚ) pw43.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-121/128:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw186 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-5/32:ℚ) (-1/8:ℚ) pw186.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-5/32:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw186 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100011111 : Fin 3 → ℚ := ![(4819/32768:ℚ), (3793615/16777216:ℚ), (-226409/524288:ℚ)]

private def mixed_00010100011111 : ℚ := (599/2048:ℚ)

private def form_00010100011111 : CornerBilinear := cornerBilinearOf 1 shift_00010100011111 mixed_00010100011111

private theorem check_00010100011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100011111) (cross:=mixed_00010100011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100011111) (ps:=profiles) box_00010100011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw32,pw19,pw142] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0001010001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001111 :=
  adaptiveCornerCheck_split box_0001010001111 false check_00010100011110 check_00010100011111

private theorem check_000101000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000111 :=
  adaptiveCornerCheck_split box_000101000111 true check_0001010001110 check_0001010001111

private theorem check_00010100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100011 :=
  adaptiveCornerCheck_split box_00010100011 false check_000101000110 check_000101000111

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_split box_0001010001 true check_00010100010 check_00010100011

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 false check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half false false

private def box_00010100100 : RayRectangle := box_0001010010.half true false

private def pw187 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (7159765/33554432:ℚ) (864422625270,864422625287) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (32325589/33554432:ℚ) (9425798419382,9425798419388) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (31637547/33554432:ℚ) (9109799595183,9109799595191) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (10305493/33554432:ℚ) (1539641652160,1539641652182) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw187,pw41,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (2667259/16777216:ℚ) (542203402803,542203402816) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16298747/16777216:ℚ) (9551770349813,9551770349819) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (15682821/16777216:ℚ) (8986020346580,8986020346590) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (4240123/16777216:ℚ) (1130410586391,1130410586411) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw187,pw148,![pw192,pw193,pw194,pw195]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw42.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100100 : Fin 3 → ℚ := ![(67259/524288:ℚ), (422769/2097152:ℚ), (-613343/1048576:ℚ)]

private def mixed_00010100100 : ℚ := (11/64:ℚ)

private def form_00010100100 : CornerBilinear := cornerBilinearOf 1 shift_00010100100 mixed_00010100100

private theorem check_00010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100100) (cross:=mixed_00010100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100100) (ps:=profiles) box_00010100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt30 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw32,pw19,pw88] (by decide +kernel) (gx:=gap24Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_00010100101 : RayRectangle := box_0001010010.half true true

private def pw196 := cornerPower qLo qHi (3545053/33554432:ℚ) (283710269833,283710269843) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (32905181/33554432:ℚ) (9695062881597,9695062881602) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (31057955/33554432:ℚ) (8846707294400,8846707294410) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (6690781/33554432:ℚ) (776414134862,776414134879) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw187,pw17,![pw196,pw197,pw198,pw199]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw186.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw186 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100101 : Fin 3 → ℚ := ![(9757/65536:ℚ), (3802611/16777216:ℚ), (-236595/524288:ℚ)]

private def mixed_00010100101 : ℚ := (9231/32768:ℚ)

private def form_00010100101 : CornerBilinear := cornerBilinearOf 1 shift_00010100101 mixed_00010100101

private theorem check_00010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100101) (cross:=mixed_00010100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100101) (ps:=profiles) box_00010100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt35 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw32,pw19,pw100] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_split box_0001010010 true check_00010100100 check_00010100101

private def box_0001010011 : RayRectangle := box_000101001.half false true

private def pw200 := cornerPower qLo qHi (192713/2097152:ℚ) (227425639655,227425639664) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (2027721/2097152:ℚ) (9480366739226,9480366739233) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1904439/2097152:ℚ) (8583194711238,8583194711250) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (454857/2097152:ℚ) (887101214169,887101214187) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw200,pw201,pw202,pw203]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw186.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw186 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010011 : Fin 3 → ℚ := ![(79621/524288:ℚ), (1906107/8388608:ℚ), (-512599/1048576:ℚ)]

private def mixed_0001010011 : ℚ := (8489/32768:ℚ)

private def form_0001010011 : CornerBilinear := cornerBilinearOf 1 shift_0001010011 mixed_0001010011

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010011) (cross:=mixed_0001010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010011) (ps:=profiles) box_0001010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt22 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw32,pw19,pw101] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 false check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw204 := cornerPower qLo qHi (1286077/33554432:ℚ) (56875822296,56875822301) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (30646205/33554432:ℚ) (8661537131488,8661537131499) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (28074051/33554432:ℚ) (7537943621569,7537943621586) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (9674685/33554432:ℚ) (1392967734710,1392967734732) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw204,pw205,pw206,pw207]⟩

private def shift_00010101 : Fin 3 → ℚ := ![(404969/2097152:ℚ), (4417609/16777216:ℚ), (-382273/1048576:ℚ)]

private def mixed_00010101 : ℚ := (26287/65536:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt39 pt23 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw19,pw43,pw89] (by decide +kernel) (gx:=gap3Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def box_0001011000 : RayRectangle := box_000101100.half false false

private def box_00010110000 : RayRectangle := box_0001011000.half false false

private theorem check_00010110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110000 :=
  adaptiveCornerCheck_omitted (r:=box_00010110000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110001 : RayRectangle := box_0001011000.half false true

private def box_000101100010 : RayRectangle := box_00010110001.half true false

private theorem check_000101100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100010 :=
  adaptiveCornerCheck_omitted (r:=box_000101100010) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101100011 : RayRectangle := box_00010110001.half true true

private theorem check_000101100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100011 :=
  adaptiveCornerCheck_omitted (r:=box_000101100011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3376097236044,3376097236114),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110001 :=
  adaptiveCornerCheck_split box_00010110001 true check_000101100010 check_000101100011

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_split box_0001011000 false check_00010110000 check_00010110001

private def box_0001011001 : RayRectangle := box_000101100.half false true

private def box_00010110010 : RayRectangle := box_0001011001.half false false

private def box_000101100100 : RayRectangle := box_00010110010.half true false

private def box_0001011001000 : RayRectangle := box_000101100100.half false false

private def box_00010110010000 : RayRectangle := box_0001011001000.half false false

private theorem check_00010110010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110010000 :=
  adaptiveCornerCheck_omitted (r:=box_00010110010000) (main:=1) ![⟨(8968120748267,8968120748277),
    (9629511313651,9629511313660),
    (9582488958570,9582488958580)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(635784304415,635784304430),
    (3846835984695,3846835984765),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110010001 : RayRectangle := box_0001011001000.half false true

private def pw208 := cornerPower qLo qHi (119/128:ℚ) (8908720203670,8908720203680) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (3893317/33554432:ℚ) (329138229788,329138229799) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (33253445/33554432:ℚ) (9858200562430,9858200562434) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (31496123/33554432:ℚ) (9045341184272,9045341184281) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (6252613/33554432:ℚ) (697382973828,697382973844) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw208,pw17,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (HlawkaLower.criticalCornerPowers.2.2.2.1.1)

private def pw214 := cornerPower qLo qHi (1506567/16777216:ℚ) (219265301486,219265301494) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (16710919/16777216:ℚ) (9937440904402,9937440904406) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (15663865/16777216:ℚ) (8968811359178,8968811359187) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (2686215/16777216:ℚ) (548323575303,548323575317) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw208,pw213,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (3777053/33554432:ℚ) (313696464204,313696464214) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (33137181/33554432:ℚ) (9803627201044,9803627201048) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (31350243/33554432:ℚ) (8979028975462,8979028975472) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (6398493/33554432:ℚ) (723346796068,723346796084) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw218,pw17,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (2898645/33554432:ℚ) (206207960606,206207960614) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (33307349/33554432:ℚ) (9883540573515,9883540573519) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (31180075/33554432:ℚ) (8901904041716,8901904041726) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (5520085/33554432:ℚ) (572400298699,572400298713) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw218,pw213,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-119/128:ℚ) (-59/64:ℚ) pw227.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-119/128:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw228 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (HlawkaLower.criticalCornerPowers.2.1.2.1)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw228.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw228 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110010001 : Fin 3 → ℚ := ![(5477/32768:ℚ), (4159285/16777216:ℚ), (-72335/262144:ℚ)]

private def mixed_00010110010001 : ℚ := (1775/4096:ℚ)

private def form_00010110010001 : CornerBilinear := cornerBilinearOf 1 shift_00010110010001 mixed_00010110010001

private theorem check_00010110010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110010001) (cross:=mixed_00010110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110010001) (ps:=profiles) box_00010110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw186,pw32,pw19,pw142] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_0001011001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001000 :=
  adaptiveCornerCheck_split box_0001011001000 false check_00010110010000 check_00010110010001

private def box_0001011001001 : RayRectangle := box_000101100100.half false true

private def pw229 := cornerPower qLo qHi (1335225/16777216:ℚ) (181077293405,181077293412) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (16539577/16777216:ℚ) (9776431654258,9776431654262) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (15441991/16777216:ℚ) (8768292685245,8768292685255) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (2908089/16777216:ℚ) (621821452028,621821452043) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw187,pw213,![pw229,pw230,pw231,pw232]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw42.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011001001 : Fin 3 → ℚ := ![(11341/65536:ℚ), (4250617/16777216:ℚ), (-129625/524288:ℚ)]

private def mixed_0001011001001 : ℚ := (3805/8192:ℚ)

private def form_0001011001001 : CornerBilinear := cornerBilinearOf 1 shift_0001011001001 mixed_0001011001001

private theorem check_0001011001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011001001) (cross:=mixed_0001011001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011001001) (ps:=profiles) box_0001011001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt38 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw186,pw32,pw43,pw142] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_000101100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100100 :=
  adaptiveCornerCheck_split box_000101100100 false check_0001011001000 check_0001011001001

private def box_000101100101 : RayRectangle := box_00010110010.half true true

private def box_0001011001010 : RayRectangle := box_000101100101.half false false

private theorem check_0001011001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011001010) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011001011 : RayRectangle := box_000101100101.half false true

private theorem check_0001011001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001011 :=
  adaptiveCornerCheck_omitted (r:=box_0001011001011) (main:=1) ![⟨(8672578755516,8672578755527),
    (9535302314482,9535302314493),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(569926980189,569926980203),
    (3756064194031,3756064194101),
    (3174304101681,3174304101751)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100101 :=
  adaptiveCornerCheck_split box_000101100101 false check_0001011001010 check_0001011001011

private theorem check_00010110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110010 :=
  adaptiveCornerCheck_split box_00010110010 true check_000101100100 check_000101100101

private def box_00010110011 : RayRectangle := box_0001011001.half false true

private def pw233 := cornerPower qLo qHi (1816595/33554432:ℚ) (98323657614,98323657620) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (33273875/33554432:ℚ) (9867801781727,9867801781731) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (30689261/33554432:ℚ) (8680832333471,8680832333483) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (4962323/33554432:ℚ) (483479784743,483479784756) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw187,pw15,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (1377939/33554432:ℚ) (63448002349,63448002355) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (32835219/33554432:ℚ) (9662411819127,9662411819132) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (30079341/33554432:ℚ) (8408983205012,8408983205025) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (5572243/33554432:ℚ) (580996191762,580996191776) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.1)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw241.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010110011 : Fin 3 → ℚ := ![(108621/524288:ℚ), (2405505/8388608:ℚ), (-13201/1048576:ℚ)]

private def mixed_00010110011 : ℚ := (22989/32768:ℚ)

private def form_00010110011 : CornerBilinear := cornerBilinearOf 1 shift_00010110011 mixed_00010110011

private theorem check_00010110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010110011) (cross:=mixed_00010110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010110011) (ps:=profiles) box_00010110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt46 pt39 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw186,pw32,pw43,pw142] (by decide +kernel) (gx:=gap26Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_split box_0001011001 false check_00010110010 check_00010110011

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private def box_00010110100 : RayRectangle := box_0001011010.half true false

private theorem check_00010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_omitted (r:=box_00010110100) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(175838397709,175838397717),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110101 : RayRectangle := box_0001011010.half true true

private theorem check_00010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_omitted (r:=box_00010110101) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(78251337374,78251337380),
    (2504042796019,2504042796085),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 true check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half false true

private def box_00010110110 : RayRectangle := box_0001011011.half true false

private def box_000101101100 : RayRectangle := box_00010110110.half false false

private theorem check_000101101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101100 :=
  adaptiveCornerCheck_omitted (r:=box_000101101100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(370370370368,370370370380),
    (3376097236044,3376097236114),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101101 : RayRectangle := box_00010110110.half false true

private def box_0001011011010 : RayRectangle := box_000101101101.half false false

private theorem check_0001011011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011010) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011011 : RayRectangle := box_000101101101.half false true

private def pw242 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (199515/4194304:ℚ) (80093062802,80093062807) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (4131675/4194304:ℚ) (9764370448095,9764370448099) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (3798181/4194304:ℚ) (8545019990560,8545019990572) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (658267/4194304:ℚ) (531228679164,531228679177) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw242,pw15,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (788149/33554432:ℚ) (26174097429,26174097433) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (33294005/33554432:ℚ) (9877265387396,9877265387400) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (30144843/33554432:ℚ) (8438025113947,8438025113960) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (4458165/33554432:ℚ) (407973328899,407973328911) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw242,pw65,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (292781/16777216:ℚ) (16343887927,16343887931) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (16545709/16777216:ℚ) (9782177106201,9782177106205) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (14911571/16777216:ℚ) (8295746546041,8295746546055) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (2389933/16777216:ℚ) (455608772469,455608772482) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw7,pw65,![pw251,pw252,pw253,pw254]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw255 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.1)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw255.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw255 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011011011 : Fin 3 → ℚ := ![(75151/262144:ℚ), (6098793/16777216:ℚ), (605175/524288:ℚ)]

private def mixed_0001011011011 : ℚ := (7797/4096:ℚ)

private def form_0001011011011 : CornerBilinear := cornerBilinearOf 1 shift_0001011011011 mixed_0001011011011

private theorem check_0001011011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011011011) (cross:=mixed_0001011011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011011011) (ps:=profiles) box_0001011011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt47 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw241,pw32,pw42,pw158] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_000101101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101101 :=
  adaptiveCornerCheck_split box_000101101101 false check_0001011011010 check_0001011011011

private theorem check_00010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110110 :=
  adaptiveCornerCheck_split box_00010110110 false check_000101101100 check_000101101101

private def box_00010110111 : RayRectangle := box_0001011011.half true true

private theorem check_00010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110111 :=
  adaptiveCornerCheck_omitted (r:=box_00010110111) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_split box_0001011011 true check_00010110110 check_00010110111

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def pw256 := cornerPower qLo qHi (41231/16777216:ℚ) (731217622,731217625) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (15687409/16777216:ℚ) (8990187339574,8990187339583) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (13672719/16777216:ℚ) (7230233038423,7230233038442) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (4153073/16777216:ℚ) (1093849224000,1093849224019) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw256,pw257,pw258,pw259]⟩

private def shift_000101110 : Fin 3 → ℚ := ![(973681/2097152:ℚ), (8585389/16777216:ℚ), (1701617/1048576:ℚ)]

private def mixed_000101110 : ℚ := (168465/65536:ℚ)

private def form_000101110 : CornerBilinear := cornerBilinearOf 1 shift_000101110 mixed_000101110

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110) (cross:=mixed_000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110) (ps:=profiles) box_000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt47 pt40 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw32,pw43,pw88] (by decide +kernel) (gx:=gap3Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private def box_00010111100 : RayRectangle := box_0001011110.half true false

private def pw260 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw261 := cornerPower qLo qHi (541033/33554432:ℚ) (14418274603,14418274606) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (31998313/33554432:ℚ) (9274993640917,9274993640925) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (28819095/33554432:ℚ) (7857461036311,7857461036327) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (6832489/33554432:ℚ) (802638452628,802638452644) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw260,pw15,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (47311/33554432:ℚ) (303115604,303115608) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (32458545/33554432:ℚ) (9487319006519,9487319006525) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (28358863/33554432:ℚ) (7659509032402,7659509032419) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (6244145/33554432:ℚ) (695886608846,695886608861) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw260,pw65,![pw265,pw266,pw267,pw268]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw50.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111100 : Fin 3 → ℚ := ![(77467/131072:ℚ), (10566641/16777216:ℚ), (2588373/524288:ℚ)]

private def mixed_00010111100 : ℚ := (204033/32768:ℚ)

private def form_00010111100 : CornerBilinear := cornerBilinearOf 1 shift_00010111100 mixed_00010111100

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111100) (cross:=mixed_00010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111100) (ps:=profiles) box_00010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt50 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw241,pw32,pw42,pw142] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_00010111101 : RayRectangle := box_0001011110.half true true

private def box_000101111010 : RayRectangle := box_00010111101.half false false

private def box_0001011110100 : RayRectangle := box_000101111010.half true false

private theorem check_0001011110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110100 :=
  adaptiveCornerCheck_omitted (r:=box_0001011110100) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(569926980189,569926980203),
    (3756064194031,3756064194101),
    (3174304101681,3174304101751)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011110101 : RayRectangle := box_000101111010.half true true

private theorem check_0001011110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110101 :=
  adaptiveCornerCheck_omitted (r:=box_0001011110101) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111010 :=
  adaptiveCornerCheck_split box_000101111010 true check_0001011110100 check_0001011110101

private def box_000101111011 : RayRectangle := box_00010111101.half false true

private def pw269 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (104001/16777216:ℚ) (3168883059,3168883063) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (16356929/16777216:ℚ) (9605869478225,9605869478231) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (14576063/16777216:ℚ) (8001861508365,8001861508380) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2725441/16777216:ℚ) (561068473814,561068473827) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw269,pw65,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw275 := cornerPower qLo qHi (341575/33554432:ℚ) (6955631446,6955631449) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (33212857/33554432:ℚ) (9839136188186,9839136188190) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (28653127/33554432:ℚ) (7785861117886,7785861117902) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (4901305/33554432:ℚ) (474091141217,474091141229) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw269,pw274,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (739795/33554432:ℚ) (23675006149,23675006153) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (32814637/33554432:ℚ) (9652814000117,9652814000122) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (28002771/33554432:ℚ) (7507631820760,7507631820777) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (5551661/33554432:ℚ) (577598530103,577598530117) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw260,pw274,![pw279,pw280,pw281,pw282]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw50.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := 4*(pw99.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw99 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111011 : Fin 3 → ℚ := ![(31517/131072:ℚ), (5683701/16777216:ℚ), (-1941889/262144:ℚ)]

private def mixed_000101111011 : ℚ := (-142907/16384:ℚ)

private def form_000101111011 : CornerBilinear := cornerBilinearOf 1 shift_000101111011 mixed_000101111011

private theorem check_000101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111011) (cross:=mixed_000101111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111011) (ps:=profiles) box_000101111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt53 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw255,pw32,pw16,pw158] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_00010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101 :=
  adaptiveCornerCheck_split box_00010111101 false check_000101111010 check_000101111011

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_split box_0001011110 true check_00010111100 check_00010111101

private def box_0001011111 : RayRectangle := box_000101111.half false true

private def pw283 := cornerPower qLo qHi (804941/16777216:ℚ) (81190355380,81190355386) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (15972275/16777216:ℚ) (9250306232581,9250306232589) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (13387853/16777216:ℚ) (6992934692660,6992934692680) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (3389363/16777216:ℚ) (792651298507,792651298524) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw274,![pw283,pw284,pw285,pw286]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011111 : Fin 3 → ℚ := ![(178489/1048576:ℚ), (2363145/8388608:ℚ), (-859487/262144:ℚ)]

private def mixed_0001011111 : ℚ := (-3853/1024:ℚ)

private def form_0001011111 : CornerBilinear := cornerBilinearOf 1 shift_0001011111 mixed_0001011111

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011111) (cross:=mixed_0001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011111) (ps:=profiles) box_0001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt56 pt51 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw241,pw32,pw16,pw110] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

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

private def pw287 := cornerPower qLo qHi (1102351/33554432:ℚ) (44547064573,44547064578) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (26268175/33554432:ℚ) (6784015034113,6784015034133) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (24063473/33554432:ℚ) (5903978322615,5903978322639) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (17879567/33554432:ℚ) (3687079604097,3687079604124) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw22,pw41,![pw287,pw288,pw289,pw290]⟩

private def shift_000110 : Fin 3 → ℚ := ![(290933/1048576:ℚ), (5033371/16777216:ℚ), (-324817/1048576:ℚ)]

private def mixed_000110 : ℚ := (161435/262144:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt23 pt9 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw42,pw42,pw18] (by decide +kernel) (gx:=gap2Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw291 := cornerPower qLo qHi (5444595/33554432:ℚ) (560043140702,560043140716) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (28109837/33554432:ℚ) (7553178598714,7553178598731) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (22221811/33554432:ℚ) (5204015250273,5204015250298) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (11332621/33554432:ℚ) (1789854499699,1789854499723) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw22,pw274,![pw291,pw292,pw293,pw294]⟩

private def gap39Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000111 : Fin 3 → ℚ := ![(359591/4194304:ℚ), (3663195/16777216:ℚ), (-667361/1048576:ℚ)]

private def mixed_000111 : ℚ := (-158401/1048576:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 1 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw19,pw16,pw120] (by decide +kernel) (gx:=gap2Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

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

private def box_0010000000 : RayRectangle := box_001000000.half false false

private def box_00100000000 : RayRectangle := box_0010000000.half true false

private theorem check_00100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000000 :=
  adaptiveCornerCheck_omitted (r:=box_00100000000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(13717421123,13717421127),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100000001 : RayRectangle := box_0010000000.half true true

private theorem check_00100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000001 :=
  adaptiveCornerCheck_omitted (r:=box_00100000001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_split box_0010000000 true check_00100000000 check_00100000001

private def box_0010000001 : RayRectangle := box_001000000.half false true

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def box_0010000010 : RayRectangle := box_001000001.half false false

private def pw295 := cornerPower qLo qHi (168815/8388608:ℚ) (20486209267,20486209271) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (8744081/8388608:ℚ) (10679914965307,10679914965315) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (8033135/8388608:ℚ) (9336735203482,9336735203489) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw295,pw296,pw297,pw295]⟩

private def pw298 := cornerPower qLo qHi (36075/524288:ℚ) (143779615177,143779615184) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (553749/524288:ℚ) (10905154524007,10905154524016) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (494827/524288:ℚ) (9124125357705,9124125357714) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw298,pw299,pw300,pw298]⟩

private def pw301 := cornerPower qLo qHi (375321/8388608:ℚ) (72682632057,72682632062) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (8537575/8388608:ℚ) (10282919936823,10282919936828) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (7715353/8388608:ℚ) (8758138631672,8758138631683) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (148967/8388608:ℚ) (16802152338,16802152342) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw56,pw15,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (3210233/33554432:ℚ) (242429285192,242429285201) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (34538503/33554432:ℚ) (10468802688387,10468802688394) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (30473209/33554432:ℚ) (8584170243096,8584170243108) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1113081/33554432:ℚ) (45236273513,45236273518) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw56,pw17,![pw305,pw306,pw307,pw308]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw241.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000010 : Fin 3 → ℚ := ![(297961/1048576:ℚ), (715707/2097152:ℚ), (-447877/262144:ℚ)]

private def mixed_0010000010 : ℚ := (-75409/65536:ℚ)

private def form_0010000010 : CornerBilinear := cornerBilinearOf 1 shift_0010000010 mixed_0010000010

private theorem check_0010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000010) (cross:=mixed_0010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000010) (ps:=profiles) box_0010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw186,pw20,pw19,pw228] (by decide +kernel) (gx:=gap5Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_0010000011 : RayRectangle := box_001000001.half false true

private theorem check_0010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000011 :=
  adaptiveCornerCheck_omitted (r:=box_0010000011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(0,0),
    (1975308641971,1975308642033),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_split box_001000001 false check_0010000010 check_0010000011

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def box_0010000100 : RayRectangle := box_001000010.half false false

private def box_00100001000 : RayRectangle := box_0010000100.half true false

private theorem check_00100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000 :=
  adaptiveCornerCheck_omitted (r:=box_00100001000) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(446386514298,446386514310),
    (3756064194031,3756064194101),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001001 : RayRectangle := box_0010000100.half true true

private theorem check_00100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001001) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_split box_0010000100 true check_00100001000 check_00100001001

private def box_0010000101 : RayRectangle := box_001000010.half false true

private def box_00100001010 : RayRectangle := box_0010000101.half true false

private def pw309 := cornerPower qLo qHi (193501/4194304:ℚ) (76300440135,76300440141) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (4131875/4194304:ℚ) (9765119605766,9765119605771) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (3470301/4194304:ℚ) (7405750261125,7405750261143) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (592931/4194304:ℚ) (450119161856,450119161868) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw260,pw65,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (1231667/16777216:ℚ) (159328470438,159328470446) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (16069837/16777216:ℚ) (9340020921440,9340020921447) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (13290291/16777216:ℚ) (6912337366048,6912337366068) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (2962637/16777216:ℚ) (640409159217,640409159232) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw313,pw314,pw315,pw316]⟩

private def gap41Cap : ℚ := 4*(pw99.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw99 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw317 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00100001010 : Fin 3 → ℚ := ![(178489/1048576:ℚ), (2363145/8388608:ℚ), (-27251/16384:ℚ)]

private def mixed_00100001010 : ℚ := (-45239/32768:ℚ)

private def form_00100001010 : CornerBilinear := cornerBilinearOf 1 shift_00100001010 mixed_00100001010

private theorem check_00100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001010) (cross:=mixed_00100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001010) (ps:=profiles) box_00100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt64 pt57 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw32,pw317,pw142] (by decide +kernel) (gx:=gap37Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_00100001011 : RayRectangle := box_0010000101.half true true

private theorem check_00100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011 :=
  adaptiveCornerCheck_omitted (r:=box_00100001011) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_split box_0010000101 true check_00100001010 check_00100001011

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 false check_0010000100 check_0010000101

private def box_001000011 : RayRectangle := box_00100001.half true true

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_omitted (r:=box_001000011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def pw318 := cornerPower qLo qHi (731281/4194304:ℚ) (627604568966,627604568980) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (4511599/4194304:ℚ) (11225267340900,11225267340911) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (3877009/4194304:ℚ) (8827805883933,8827805883943) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw41,![pw318,pw319,pw320,pw318]⟩

private def pw321 := cornerPower qLo qHi (850951/4194304:ℚ) (798010756859,798010756875) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (4391929/4194304:ℚ) (10757019820016,10757019820024) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3734535/4194304:ℚ) (8319186269614,8319186269627) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (588807/4194304:ℚ) (445167217469,445167217482) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw56,pw41,![pw321,pw322,pw323,pw324]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw186.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw186 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw325 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001000100 : Fin 3 → ℚ := ![(101535/524288:ℚ), (560221/2097152:ℚ), (-292391/262144:ℚ)]

private def mixed_001000100 : ℚ := (-55927/131072:ℚ)

private def form_001000100 : CornerBilinear := cornerBilinearOf 1 shift_001000100 mixed_001000100

private theorem check_001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000100) (cross:=mixed_001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000100) (ps:=profiles) box_001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt66 pt63 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw325,pw19,pw158] (by decide +kernel) (gx:=gap5Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_001000101 : RayRectangle := box_00100010.half false true

private theorem check_001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_omitted (r:=box_001000101) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (0,0),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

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

private def pw326 := cornerPower qLo qHi (13282233/33554432:ℚ) (2301898655222,2301898655248) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (37049415/33554432:ℚ) (11700468609697,11700468609713) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (30059449/33554432:ℚ) (8400170918850,8400170918863) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw22,![pw326,pw327,pw328,pw326]⟩

private def pw329 := cornerPower qLo qHi (971973/4194304:ℚ) (985234865086,985234865105) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (4270907/4194304:ℚ) (10291013269455,10291013269460) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (3593413/4194304:ℚ) (7826460140654,7826460140670) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (447685/4194304:ℚ) (288344697828,288344697837) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw7,pw41,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower qLo qHi (15297091/33554432:ℚ) (2879414862514,2879414862541) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (35034557/33554432:ℚ) (10708111333374,10708111333382) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (27880003/33554432:ℚ) (7455530522215,7455530522233) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (11102787/33554432:ℚ) (1732663259477,1732663259500) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw7,pw22,![pw333,pw334,pw335,pw336]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw110.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw337 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.1)

private def shift_0010010 : Fin 3 → ℚ := ![(130469/1048576:ℚ), (3669241/16777216:ℚ), (-3952257/4194304:ℚ)]

private def mixed_0010010 : ℚ := (-44661/262144:ℚ)

private def form_0010010 : CornerBilinear := cornerBilinearOf 1 shift_0010010 mixed_0010010

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010) (cross:=mixed_0010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010) (ps:=profiles) box_0010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw337,pw43,pw89] (by decide +kernel) (gx:=gap0Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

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

private def pw338 := cornerPower qLo qHi (2567055/16777216:ℚ) (510274995795,510274995808) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (16307313/16777216:ℚ) (9559728157948,9559728157954) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (13052815/16777216:ℚ) (6717600655589,6717600655610) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1627249/16777216:ℚ) (247748807526,247748807535) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw343 := cornerPower qLo qHi (3481471/33554432:ℚ) (275687661786,275687661796) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (30072961/33554432:ℚ) (8406156451801,8406156451814) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (24452991/33554432:ℚ) (6056166072327,6056166072351) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (9101441/33554432:ℚ) (1264437219314,1264437219335) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw342,pw274,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (7128973/33554432:ℚ) (858537749632,858537749649) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (30619763/33554432:ℚ) (8649695216545,8649695216557) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (23906189/33554432:ℚ) (5842932185828,5842932185852) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (5453939/33554432:ℚ) (561567283344,561567283358) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw342,pw17,![pw347,pw348,pw349,pw350]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw126.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00101000 : Fin 3 → ℚ := ![(225563/2097152:ℚ), (492225/2097152:ℚ), (-33855/32768:ℚ)]

private def mixed_00101000 : ℚ := (-61637/131072:ℚ)

private def form_00101000 : CornerBilinear := cornerBilinearOf 1 shift_00101000 mixed_00101000

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000) (cross:=mixed_00101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000) (ps:=profiles) box_00101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw32,pw50,pw100] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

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

private def pw351 := cornerPower qLo qHi (1359553/4194304:ℚ) (1677008578346,1677008578369) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (3883327/4194304:ℚ) (8850617785048,8850617785058) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (2932417/4194304:ℚ) (5670778180292,5670778180317) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (213311/4194304:ℚ) (89046850996,89046851002) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw342,pw41,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (12962845/33554432:ℚ) (2214786822568,2214786822594) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (28980195/33554432:ℚ) (7927191951713,7927191951729) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (21351453/33554432:ℚ) (4884681686686,4884681686712) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (3814371/33554432:ℚ) (318623042547,318623042558) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw22,pw41,![pw355,pw356,pw357,pw358]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw30.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010101 : Fin 3 → ℚ := ![(33507/524288:ℚ), (3480125/16777216:ℚ), (-1908567/2097152:ℚ)]

private def mixed_0010101 : ℚ := (-123297/524288:ℚ)

private def form_0010101 : CornerBilinear := cornerBilinearOf 1 shift_0010101 mixed_0010101

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010101) (cross:=mixed_0010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010101) (ps:=profiles) box_0010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt59 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw43,pw18,pw101] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private theorem check_0010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_omitted (r:=box_0010110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010111 : RayRectangle := box_001011.half false true

private theorem check_0010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_omitted (r:=box_0010111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw359 := cornerPower qLo qHi (14319163/16777216:ℚ) (7779487602278,7779487602294) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (19235269/16777216:ℚ) (12419739507522,12419739507543) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw359,pw360,pw359,pw359]⟩

private def pw361 := cornerPower qLo qHi (30781665/33554432:ℚ) (8722295916993,8722295917004) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (36327199/33554432:ℚ) (11341035524945,11341035524958) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (26587361/33554432:ℚ) (6915131694540,6915131694560) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw361,pw362,pw363,pw363]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw30.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw364 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001100 : Fin 3 → ℚ := ![(210775/2097152:ℚ), (940015/4194304:ℚ), (-7995333/8388608:ℚ)]

private def mixed_001100 : ℚ := (-128481/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 1 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt76 pt70 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw364,pw42,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half true false

private theorem check_0011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_omitted (r:=box_0011010) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private theorem check_0011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_omitted (r:=box_0011011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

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

private def pw365 := cornerPower qLo qHi (15231897/33554432:ℚ) (2859989013900,2859989013927) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (18322535/33554432:ℚ) (3832907935328,3832907935356) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (48786329/33554432:ℚ) (18098095626292,18098095626368) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw274,pw0,![pw365,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (14089357/33554432:ℚ) (2527511054955,2527511054982) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (19465075/33554432:ℚ) (4218578930001,4218578930028) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw274,pw274,![pw368,pw369,pw368,pw369]⟩

private def gap49Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap49 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := 4*(pw22.cert.values.hi)

private theorem gap50 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw370 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(-128077/4194304:ℚ), (2687859/16777216:ℚ), (-6272019/8388608:ℚ)]

private def mixed_010 : ℚ := (-787041/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt59 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw317,pw50,pw370] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw371 := cornerPower qLo qHi (2583443/4194304:ℚ) (4639029927961,4639029927988) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (3708013/4194304:ℚ) (8225739207207,8225739207221) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (486291/4194304:ℚ) (328737818853,328737818864) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw371,pw372,pw371,pw373]⟩

private def pw374 := cornerPower qLo qHi (9916079/33554432:ℚ) (1448455441180,1448455441202) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (23638353/33554432:ℚ) (5739517846370,5739517846394) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (18304687/33554432:ℚ) (3826991942905,3826991942932) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (15249745/33554432:ℚ) (2865302355146,2865302355174) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw41,pw274,![pw374,pw375,pw376,pw377]⟩

private def pw378 := cornerPower qLo qHi (24949871/33554432:ℚ) (6252367686803,6252367686826) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (25381777/33554432:ℚ) (6424781702584,6424781702606) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (16561263/33554432:ℚ) (3265585400817,3265585400845) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (215953/33554432:ℚ) (3363008733,3363008737) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw41,pw22,![pw378,pw379,pw380,pw381]⟩

private def gap51Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap51 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw382 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_01100 : Fin 3 → ℚ := ![(-69295/1048576:ℚ), (2389653/16777216:ℚ), (-6456027/8388608:ℚ)]

private def mixed_01100 : ℚ := (189157/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 1 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw42,pw382,pw119] (by decide +kernel) (gx:=gap14Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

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

private def pw383 := cornerPower qLo qHi (10153603/8388608:ℚ) (13534473981509,13534473981540) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (6623613/8388608:ℚ) (6876870574534,6876870574554) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3862147/8388608:ℚ) (2924743522025,2924743522053) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw383,pw384,pw385,pw385]⟩

private def pw386 := cornerPower qLo qHi (45157751/33554432:ℚ) (16011509883319,16011509883373) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (21951113/33554432:ℚ) (5103897654848,5103897654874) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (11603319/33554432:ℚ) (1858089174756,1858089174780) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw274,pw0,![pw386,pw387,pw388,pw388]⟩

private def gap52Cap : ℚ := 4*(pw22.cert.values.hi)

private theorem gap52 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw389 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def pw390 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0111 : Fin 3 → ℚ := ![(10513/2097152:ℚ), (2687859/16777216:ℚ), (-7145589/8388608:ℚ)]

private def mixed_0111 : ℚ := (-370061/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt83 pt79 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw389,pw50,pw120,pw390] (by decide +kernel) (gx:=gap39Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw391 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw392 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw391,pw391,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (33048793/16777216:ℚ) (29286640381906,29286640382120) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (505639/16777216:ℚ) (38856465233,38856465237) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw393,pw394,pw394,pw394]⟩

private def gap53Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap53 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw395 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def pw396 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (HlawkaLower.criticalCornerPowers.2.2.1.1)

private def shift_1 : Fin 3 → ℚ := ![(-2643305/33554432:ℚ), (1814289/16777216:ℚ), (-1677201/2097152:ℚ)]

private def mixed_1 : ℚ := (-5681933/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw395,pw396,pw120,pw395] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)], ![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)], ![(781640309/1677721600:ℚ), (3735236193/8388608000:ℚ), (372585131/4194304000:ℚ)], ![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)], ![(390666829/838860800:ℚ), (238525019/524288000:ℚ), (332769703/4194304000:ℚ)], ![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)], ![(1983678693/4194304000:ℚ), (3755711203/8388608000:ℚ), (665539411/8388608000:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(3986617501/8388608000:ℚ), (477009773/1048576000:ℚ), (117182463/1677721600:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox10101100Ray1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1111Ray0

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

private def pw1 := cornerPower qLo qHi (729859/1048576:ℚ) (5631042462083,5631042462108) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1367293/1048576:ℚ) (15229492662122,15229492662168) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (HlawkaLower.criticalCornerPowers.1.1)

private def pw4 := cornerPower qLo qHi (9263465/33554432:ℚ) (1300299288760,1300299288780) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (41068183/33554432:ℚ) (13774927775062,13774927775095) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (26040681/33554432:ℚ) (6691130577893,6691130577914) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (8513803/16777216:ℚ) (3412525561319,3412525561347) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (16652021/16777216:ℚ) (9881985277511,9881985277515) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16902411/16777216:ℚ) (10118530999010,10118530999014) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (414991/4194304:ℚ) (255689579347,255689579356) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (3779313/4194304:ℚ) (8477838383773,8477838383785) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2512143/4194304:ℚ) (4437748700513,4437748700540) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (HlawkaLower.criticalCornerPowers.1.2.2.2.1)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.1)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.1)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.1)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.1)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.1)

private def shift_0000 : Fin 3 → ℚ := ![(415137/8388608:ℚ), (353677/1048576:ℚ), (-4934725/8388608:ℚ)]

private def mixed_0000 : ℚ := (384345/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (HlawkaLower.criticalCornerPowers.1.2.2.1)

private def pw20 := cornerPower qLo qHi (2103381/33554432:ℚ) (124038490521,124038490528) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (35657813/33554432:ℚ) (11011605297150,11011605297160) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (31451051/33554432:ℚ) (9024833726405,9024833726414) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (4125651/16777216:ℚ) (1082423973635,1082423973654) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (12514259/16777216:ℚ) (6283634052361,6283634052384) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12651565/16777216:ℚ) (6393257539296,6393257539318) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4262957/16777216:ℚ) (1140074248806,1140074248826) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw28 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.1)

private def pw30 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.1)

private def shift_0001 : Fin 3 → ℚ := ![(2377993/16777216:ℚ), (2240687/8388608:ℚ), (-1693503/4194304:ℚ)]

private def mixed_0001 : ℚ := (-6387/131072:ℚ)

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

private def pw32 := cornerPower qLo qHi (5177549/33554432:ℚ) (517134774003,517134774017) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (34537677/33554432:ℚ) (10468405872085,10468405872092) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (32571187/33554432:ℚ) (9539555519442,9539555519448) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw36 := cornerPower qLo qHi (5057397/33554432:ℚ) (498243461868,498243461881) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (30223221/33554432:ℚ) (8472824451577,8472824451589) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (28497035/33554432:ℚ) (7718742776840,7718742776856) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3331211/33554432:ℚ) (257068245845,257068245855) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw35,pw19,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (4131567/16777216:ℚ) (1084885101306,1084885101325) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (14617327/16777216:ℚ) (8037795082430,8037795082445) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (14742801/16777216:ℚ) (8147425079739,8147425079753) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (62737/16777216:ℚ) (1422280063,1422280066) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw35,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.1)

private def gap3Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw48 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (HlawkaLower.criticalCornerPowers.1.2.1)

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (HlawkaLower.criticalCornerPowers.2.2.1.2.1)

private def shift_0010000 : Fin 3 → ℚ := ![(2857771/16777216:ℚ), (38759/131072:ℚ), (-375823/524288:ℚ)]

private def mixed_0010000 : ℚ := (-131569/524288:ℚ)

private def form_0010000 : CornerBilinear := cornerBilinearOf 0 shift_0010000 mixed_0010000

private theorem check_0010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000) (cross:=mixed_0010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000) (ps:=profiles) box_0010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def box_001000100 : RayRectangle := box_00100010.half false false

private def box_0010001000 : RayRectangle := box_001000100.half true false

private def pw50 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw51 := cornerPower qLo qHi (6801087/33554432:ℚ) (796799529453,796799529469) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (34064063/33554432:ℚ) (10241794211460,10241794211465) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33044801/33554432:ℚ) (9760344557202,9760344557207) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw50,![pw51,pw52,pw53,pw51]⟩

private def pw54 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw55 := cornerPower qLo qHi (5924171/33554432:ℚ) (640220220939,640220220954) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (33187147/33554432:ℚ) (9827067127958,9827067127962) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (31824565/33554432:ℚ) (9195298002834,9195298002842) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (3827019/33554432:ℚ) (320299204171,320299204182) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw54,pw31,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (7570291/33554432:ℚ) (944287193994,944287194012) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (32736115/33554432:ℚ) (9616229888126,9616229888131) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (32275597/33554432:ℚ) (9402704657975,9402704657982) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (5473139/33554432:ℚ) (564703878485,564703878499) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw54,pw50,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.1)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw29.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_0010001000 : Fin 3 → ℚ := ![(3623415/16777216:ℚ), (173559/524288:ℚ), (-468137/524288:ℚ)]

private def mixed_0010001000 : ℚ := (-11291/32768:ℚ)

private def form_0010001000 : CornerBilinear := cornerBilinearOf 0 shift_0010001000 mixed_0010001000

private theorem check_0010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001000) (cross:=mixed_0010001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001000) (ps:=profiles) box_0010001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw18,pw48,pw65] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0010001001 : RayRectangle := box_001000100.half true true

private def pw66 := cornerPower qLo qHi (8460521/33554432:ℚ) (1126246036030,1126246036049) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (33626345/33554432:ℚ) (10033989797176,10033989797179) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (33482519/33554432:ℚ) (9966052788360,9966052788363) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw66,pw67,pw68,pw66]⟩

private def pw69 := cornerPower qLo qHi (1155993/4194304:ℚ) (1296847886167,1296847886188) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (4039577/4194304:ℚ) (9421651810266,9421651810273) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (4086887/4194304:ℚ) (9597139157909,9597139157915) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (893849/4194304:ℚ) (862706200521,862706200538) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (HlawkaLower.criticalCornerPowers.2.1.1)

private def gap6Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010001001 : Fin 3 → ℚ := ![(3521679/16777216:ℚ), (334029/1048576:ℚ), (-451181/524288:ℚ)]

private def mixed_0010001001 : ℚ := (-18219/65536:ℚ)

private def form_0010001001 : CornerBilinear := cornerBilinearOf 0 shift_0010001001 mixed_0010001001

private theorem check_0010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001001) (cross:=mixed_0010001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001001) (ps:=profiles) box_0010001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw18,pw48,pw27] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000100 :=
  adaptiveCornerCheck_split box_001000100 true check_0010001000 check_0010001001

private def box_001000101 : RayRectangle := box_00100010.half false true

private def pw74 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.1)

private def pw75 := cornerPower qLo qHi (6576945/33554432:ℚ) (755581531413,755581531429) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (31742769/33554432:ℚ) (9157867326487,9157867326496) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (31171791/33554432:ℚ) (8898155769839,8898155769849) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (2382641/33554432:ℚ) (151135815929,151135815937) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw74,pw31,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (627855/2097152:ℚ) (1478574855788,1478574855810) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1938575/2097152:ℚ) (8828314744373,8828314744384) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (1993585/2097152:ℚ) (9228657095954,9228657095962) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (365711/2097152:ℚ) (627796375943,627796375958) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw74,pw13,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw83.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw64.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (HlawkaLower.criticalCornerPowers.2.1.2.2.1)

private def shift_001000101 : Fin 3 → ℚ := ![(3279819/8388608:ℚ), (135191/262144:ℚ), (-3401051/2097152:ℚ)]

private def mixed_001000101 : ℚ := (-72481/65536:ℚ)

private def form_001000101 : CornerBilinear := cornerBilinearOf 0 shift_001000101 mixed_001000101

private theorem check_001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000101) (cross:=mixed_001000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000101) (ps:=profiles) box_001000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw48,pw48,pw65] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_split box_00100010 false check_001000100 check_001000101

private def box_00100011 : RayRectangle := box_0010001.half false true

private def pw85 := cornerPower qLo qHi (5770395/16777216:ℚ) (1842243919825,1842243919849) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (14159003/16777216:ℚ) (7642026090862,7642026090879) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (15201125/16777216:ℚ) (8552510263423,8552510263435) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (1576091/16777216:ℚ) (235517848376,235517848385) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw35,pw13,![pw85,pw86,pw87,pw88]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.1)

private def shift_00100011 : Fin 3 → ℚ := ![(264065/8388608:ℚ), (54971/524288:ℚ), (-17015/1048576:ℚ)]

private def mixed_00100011 : ℚ := (191079/262144:ℚ)

private def form_00100011 : CornerBilinear := cornerBilinearOf 0 shift_00100011 mixed_00100011

private theorem check_00100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100011) (cross:=mixed_00100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100011) (ps:=profiles) box_00100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt8 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw90,pw90,pw73] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def pw91 := cornerPower qLo qHi (15119061/33554432:ℚ) (2826482126681,2826482126708) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (23507669/33554432:ℚ) (5689307148608,5689307148633) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (26823979/33554432:ℚ) (7012927358659,7012927358679) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1658155/33554432:ℚ) (85082692186,85082692192) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw91,pw92,pw93,pw94]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.1)

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_001001 : Fin 3 → ℚ := ![(267263/2097152:ℚ), (1000399/4194304:ℚ), (-3442187/4194304:ℚ)]

private def mixed_001001 : ℚ := (-192183/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 0 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt16 pt5 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw96,pw96,pw27] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def box_00101000 : RayRectangle := box_0010100.half true false

private def box_001010000 : RayRectangle := box_00101000.half false false

private def box_0010100000 : RayRectangle := box_001010000.half true false

private def box_00101000000 : RayRectangle := box_0010100000.half false false

private def box_001010000000 : RayRectangle := box_00101000000.half true false

private def box_0010100000000 : RayRectangle := box_001010000000.half false false

private theorem check_0010100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010100000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(1223172958066,1223172958086),
    (4444444444440,4444444444509),
    (4761456152524,4761456152591)⟩,⟨(1166645387911,1166645387931),
    (4279782806063,4279782806133),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010100000001 : RayRectangle := box_001010000000.half false true

private def pw97 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4328193/16777216:ℚ) (1167849878891,1167849878911) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16648961/16777216:ℚ) (9879107254066,9879107254070) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (16643327/16777216:ℚ) (9873809114311,9873809114315) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (4066049/16777216:ℚ) (1057744147929,1057744147948) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw97,pw13,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (4749481/16777216:ℚ) (1353080615893,1353080615914) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (16545961/16777216:ℚ) (9782413247314,9782413247318) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (16746327/16777216:ℚ) (9970834531569,9970834531572) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4487337/16777216:ℚ) (1236637778664,1236637778684) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw97,pw102,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (2213229/8388608:ℚ) (1210152147137,1210152147158) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (8242541/8388608:ℚ) (9725426659497,9725426659502) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8272531/8388608:ℚ) (9781570832898,9781570832902) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (1951085/8388608:ℚ) (990975738156,990975738175) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw107,pw13,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (2424375/8388608:ℚ) (1398177798430,1398177798452) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (8191543/8388608:ℚ) (9630227660254,9630227660260) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8323529/8388608:ℚ) (9877317580494,9877317580498) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2162231/8388608:ℚ) (1166254678973,1166254678993) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw107,pw102,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.1)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw90.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.1)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw46.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010100000001 : Fin 3 → ℚ := ![(218255/1048576:ℚ), (40839/131072:ℚ), (-55599/65536:ℚ)]

private def mixed_0010100000001 : ℚ := (-251/1024:ℚ)

private def form_0010100000001 : CornerBilinear := cornerBilinearOf 0 shift_0010100000001 mixed_0010100000001

private theorem check_0010100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100000001) (cross:=mixed_0010100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100000001) (ps:=profiles) box_0010100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw48,pw48,pw27] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_001010000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000000 :=
  adaptiveCornerCheck_split box_001010000000 false check_0010100000000 check_0010100000001

private def box_001010000001 : RayRectangle := box_00101000000.half true true

private theorem check_001010000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000001 :=
  adaptiveCornerCheck_omitted (r:=box_001010000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000000 :=
  adaptiveCornerCheck_split box_00101000000 true check_001010000000 check_001010000001

private def box_00101000001 : RayRectangle := box_0010100000.half false true

private def pw118 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw119 := cornerPower qLo qHi (2636991/8388608:ℚ) (1597451056418,1597451056440) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (8142015/8388608:ℚ) (9538103978695,9538103978701) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8373057/8388608:ℚ) (9970633525615,9970633525618) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2374847/8388608:ℚ) (1353176795236,1353176795258) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw107,pw118,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (1368815/4194304:ℚ) (1695152308795,1695152308818) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3990255/4194304:ℚ) (9239977089427,9239977089435) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (4136209/4194304:ℚ) (9781359062184,9781359062188) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1106671/4194304:ℚ) (1210250077541,1210250077561) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw54,pw118,![pw123,pw124,pw125,pw126]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw29.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw46.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_00101000001 : Fin 3 → ℚ := ![(106003/524288:ℚ), (39843/131072:ℚ), (-27495/32768:ℚ)]

private def mixed_00101000001 : ℚ := (-941/4096:ℚ)

private def form_00101000001 : CornerBilinear := cornerBilinearOf 0 shift_00101000001 mixed_00101000001

private theorem check_00101000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000001) (cross:=mixed_00101000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000001) (ps:=profiles) box_00101000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt13 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw48,pw48,pw84] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0010100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100000 :=
  adaptiveCornerCheck_split box_0010100000 false check_00101000000 check_00101000001

private def box_0010100001 : RayRectangle := box_001010000.half true true

private def box_00101000010 : RayRectangle := box_0010100001.half false false

private def box_001010000100 : RayRectangle := box_00101000010.half true false

private theorem check_001010000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000100 :=
  adaptiveCornerCheck_omitted (r:=box_001010000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1709780940572,1709780940595),
    (5064145854069,5064145854135),
    (5354505562457,5354505562521)⟩,⟨(1582545579396,1582545579418),
    (4761456152524,4761456152591),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010000101 : RayRectangle := box_00101000010.half true true

private theorem check_001010000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000101 :=
  adaptiveCornerCheck_omitted (r:=box_001010000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000010 :=
  adaptiveCornerCheck_split box_00101000010 true check_001010000100 check_001010000101

private def box_00101000011 : RayRectangle := box_0010100001.half false true

private def box_001010000110 : RayRectangle := box_00101000011.half true false

private def box_0010100001100 : RayRectangle := box_001010000110.half false false

private def box_00101000011000 : RayRectangle := box_0010100001100.half true false

private theorem check_00101000011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000011000 :=
  adaptiveCornerCheck_omitted (r:=box_00101000011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(1645709407092,1645709407115),
    (5064145854069,5064145854135),
    (5210760961746,5210760961811)⟩,⟨(1339159542896,1339159542917),
    (4604886430369,4604886430437),
    (4914454854596,4914454854663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101000011001 : RayRectangle := box_0010100001100.half true true

private theorem check_00101000011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000011001 :=
  adaptiveCornerCheck_omitted (r:=box_00101000011001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(1774751145532,1774751145556),
    (5210760961746,5210760961811),
    (5354505562457,5354505562521)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100001100 :=
  adaptiveCornerCheck_split box_0010100001100 true check_00101000011000 check_00101000011001

private def box_0010100001101 : RayRectangle := box_001010000110.half false true

private def pw128 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (10748949/33554432:ℚ) (1645963023300,1645963023323) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (32244757/33554432:ℚ) (9388468576475,9388468576482) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (33291243/33554432:ℚ) (9875966705429,9875966705433) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (9176085/33554432:ℚ) (1280912785343,1280912785363) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw128,pw118,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (11606439/33554432:ℚ) (1858881114354,1858881114378) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (32053671/33554432:ℚ) (9300438823202,9300438823210) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33482329/33554432:ℚ) (9965963153503,9965963153506) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (10033575/33554432:ℚ) (1475751961290,1475751961312) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw128,pw133,![pw134,pw135,pw136,pw137]⟩

private def pw138 := cornerPower qLo qHi (11809685/33554432:ℚ) (1910738065160,1910738065184) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (31732629/33554432:ℚ) (9153231086536,9153231086545) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (33279083/33554432:ℚ) (9870249868932,9870249868936) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (9712533/33554432:ℚ) (1401614676191,1401614676212) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw54,pw133,![pw138,pw139,pw140,pw141]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw29.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw84.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010100001101 : Fin 3 → ℚ := ![(1664543/8388608:ℚ), (77323/262144:ℚ), (-435377/524288:ℚ)]

private def mixed_0010100001101 : ℚ := (-1675/8192:ℚ)

private def form_0010100001101 : CornerBilinear := cornerBilinearOf 0 shift_0010100001101 mixed_0010100001101

private theorem check_0010100001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100001101) (cross:=mixed_0010100001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100001101) (ps:=profiles) box_0010100001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw90,pw48,pw84] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_001010000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000110 :=
  adaptiveCornerCheck_split box_001010000110 false check_0010100001100 check_0010100001101

private def box_001010000111 : RayRectangle := box_00101000011.half true true

private def box_0010100001110 : RayRectangle := box_001010000111.half false false

private theorem check_0010100001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100001110 :=
  adaptiveCornerCheck_omitted (r:=box_0010100001110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(1645709407092,1645709407115),
    (4914454854596,4914454854663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010100001111 : RayRectangle := box_001010000111.half false true

private def box_00101000011110 : RayRectangle := box_0010100001111.half true false

private theorem check_00101000011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000011110 :=
  adaptiveCornerCheck_omitted (r:=box_00101000011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(1907352913248,1907352913272),
    (5354505562457,5354505562521),
    (5495562684031,5495562684094)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101000011111 : RayRectangle := box_0010100001111.half true true

private theorem check_00101000011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000011111 :=
  adaptiveCornerCheck_omitted (r:=box_00101000011111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(2043448135087,2043448135112),
    (5495562684031,5495562684094),
    (5634096291049,5634096291111)⟩,⟨(1582545579396,1582545579418),
    (4914454854596,4914454854663),
    (5210760961746,5210760961811)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100001111 :=
  adaptiveCornerCheck_split box_0010100001111 true check_00101000011110 check_00101000011111

private theorem check_001010000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000111 :=
  adaptiveCornerCheck_split box_001010000111 false check_0010100001110 check_0010100001111

private theorem check_00101000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000011 :=
  adaptiveCornerCheck_split box_00101000011 true check_001010000110 check_001010000111

private theorem check_0010100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100001 :=
  adaptiveCornerCheck_split box_0010100001 false check_00101000010 check_00101000011

private theorem check_001010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_split box_001010000 true check_0010100000 check_0010100001

private def box_001010001 : RayRectangle := box_00101000.half false true

private def box_0010100010 : RayRectangle := box_001010001.half true false

private def pw142 := cornerPower qLo qHi (2940647/8388608:ℚ) (1898674715000,1898674715025) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (7659239/8388608:ℚ) (8657394334027,8657394334039) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (8069401/8388608:ℚ) (9403631387018,9403631387025) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1892071/8388608:ℚ) (943890437347,943890437365) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw74,pw118,![pw142,pw143,pw144,pw145]⟩

private def shift_0010100010 : Fin 3 → ℚ := ![(202091/1048576:ℚ), (38521/131072:ℚ), (-217245/262144:ℚ)]

private def mixed_0010100010 : ℚ := (-3583/16384:ℚ)

private def form_0010100010 : CornerBilinear := cornerBilinearOf 0 shift_0010100010 mixed_0010100010

private theorem check_0010100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100010) (cross:=mixed_0010100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100010) (ps:=profiles) box_0010100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt23 pt15 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw90,pw48,pw27] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0010100011 : RayRectangle := box_001010001.half true true

private def pw146 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.1)

private def pw147 := cornerPower qLo qHi (12673497/33554432:ℚ) (2136944178878,2136944178903) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (31547865/33554432:ℚ) (9068904621114,9068904621123) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33463847/33554432:ℚ) (9957245462964,9957245462968) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (10576345/33554432:ℚ) (1604268901388,1604268901411) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw54,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (6749059/16777216:ℚ) (2361480187462,2361480187488) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (15137667/16777216:ℚ) (8495991539272,8495991539284) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (16319613/16777216:ℚ) (9571159126418,9571159126424) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (4651907/16777216:ℚ) (1309287519617,1309287519638) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw74,pw146,![pw151,pw152,pw153,pw154]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw84.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.1)

private def shift_0010100011 : Fin 3 → ℚ := ![(800509/4194304:ℚ), (299273/1048576:ℚ), (-107837/131072:ℚ)]

private def mixed_0010100011 : ℚ := (-12553/65536:ℚ)

private def form_0010100011 : CornerBilinear := cornerBilinearOf 0 shift_0010100011 mixed_0010100011

private theorem check_0010100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100011) (cross:=mixed_0010100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100011) (ps:=profiles) box_0010100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw155,pw90,pw48,pw127] (by decide +kernel) (gx:=gap7Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_split box_001010001 true check_0010100010 check_0010100011

private theorem check_00101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 false check_001010000 check_001010001

private def box_00101001 : RayRectangle := box_0010100.half true true

private def box_001010010 : RayRectangle := box_00101001.half false false

private def box_0010100100 : RayRectangle := box_001010010.half true false

private def box_00101001000 : RayRectangle := box_0010100100.half false false

private theorem check_00101001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001000 :=
  adaptiveCornerCheck_omitted (r:=box_00101001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(2254005459782,2254005459808),
    (5354505562457,5354505562521),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001001 : RayRectangle := box_0010100100.half false true

private def box_001010010010 : RayRectangle := box_00101001001.half true false

private theorem check_001010010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010010010 :=
  adaptiveCornerCheck_omitted (r:=box_001010010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(2254005459782,2254005459808),
    (5634096291049,5634096291111),
    (5904169184603,5904169184663)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010010011 : RayRectangle := box_00101001001.half true true

private theorem check_001010010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010010011 :=
  adaptiveCornerCheck_omitted (r:=box_001010010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(2112786109142,2112786109167),
    (5354505562457,5354505562521),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001001 :=
  adaptiveCornerCheck_split box_00101001001 true check_001010010010 check_001010010011

private theorem check_0010100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100100 :=
  adaptiveCornerCheck_split box_0010100100 false check_00101001000 check_00101001001

private def box_0010100101 : RayRectangle := box_001010010.half true true

private def box_00101001010 : RayRectangle := box_0010100101.half true false

private theorem check_00101001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001010 :=
  adaptiveCornerCheck_omitted (r:=box_00101001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2851796025968,2851796025995),
    (6165745954114,6165745954171),
    (6419674209098,6419674209153)⟩,⟨(2546421912146,2546421912172),
    (5634096291049,5634096291111),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101001011 : RayRectangle := box_0010100101.half true true

private theorem check_00101001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001011 :=
  adaptiveCornerCheck_omitted (r:=box_00101001011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(3169748692871,3169748692899),
    (6419674209098,6419674209153),
    (6666666666663,6666666666715)⟩,⟨(2851796025968,2851796025995),
    (5904169184603,5904169184663),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100101 :=
  adaptiveCornerCheck_split box_0010100101 true check_00101001010 check_00101001011

private theorem check_001010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010010 :=
  adaptiveCornerCheck_split box_001010010 true check_0010100100 check_0010100101

private def box_001010011 : RayRectangle := box_00101001.half false true

private def box_0010100110 : RayRectangle := box_001010011.half true false

private def box_00101001100 : RayRectangle := box_0010100110.half false false

private def box_001010011000 : RayRectangle := box_00101001100.half true false

private def box_0010100110000 : RayRectangle := box_001010011000.half false false

private theorem check_0010100110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100110000 :=
  adaptiveCornerCheck_omitted (r:=box_0010100110000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(2254005459782,2254005459808),
    (5634096291049,5634096291111),
    (5904169184603,5904169184663)⟩,⟨(1645709407092,1645709407115),
    (4914454854596,4914454854663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010100110001 : RayRectangle := box_001010011000.half false true

private def pw156 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (3219713/8388608:ℚ) (2192084561270,2192084561295) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (7807233/8388608:ℚ) (8924022277741,8924022277751) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (8314623/8388608:ℚ) (9860572114037,9860572114041) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2564353/8388608:ℚ) (1528271927721,1528271927744) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw156,pw146,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (13748399/33554432:ℚ) (2431255352972,2431255352998) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (31049903/33554432:ℚ) (8843072342858,8843072342869) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33437521/33554432:ℚ) (9944832734228,9944832734231) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (11126959/33554432:ℚ) (1738645861414,1738645861437) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw156,pw161,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (6542371/16777216:ℚ) (2247887348701,2247887348727) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (15455267/16777216:ℚ) (8780243765356,8780243765367) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (16526301/16777216:ℚ) (9763996813635,9763996813639) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (4969507/16777216:ℚ) (1453768889943,1453768889965) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw166,pw146,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (6977867/16777216:ℚ) (2489623711619,2489623711646) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (15366475/16777216:ℚ) (8700427402101,8700427402112) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (16615093/16777216:ℚ) (9847274034704,9847274034708) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (5405003/16777216:ℚ) (1660806269380,1660806269403) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw166,pw161,![pw171,pw172,pw173,pw174]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw96.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw89.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw175 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.1)

private def shift_0010100110001 : Fin 3 → ℚ := ![(1604239/8388608:ℚ), (36797/131072:ℚ), (-215257/262144:ℚ)]

private def mixed_0010100110001 : ℚ := (-1445/8192:ℚ)

private def form_0010100110001 : CornerBilinear := cornerBilinearOf 0 shift_0010100110001 mixed_0010100110001

private theorem check_0010100110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100110001) (cross:=mixed_0010100110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100110001) (ps:=profiles) box_0010100110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw175,pw29,pw48,pw127] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_001010011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010011000 :=
  adaptiveCornerCheck_split box_001010011000 false check_0010100110000 check_0010100110001

private def box_001010011001 : RayRectangle := box_00101001100.half true true

private theorem check_001010011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010011001 :=
  adaptiveCornerCheck_omitted (r:=box_001010011001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001100 :=
  adaptiveCornerCheck_split box_00101001100 true check_001010011000 check_001010011001

private def box_00101001101 : RayRectangle := box_0010100110.half false true

private def pw176 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw177 := cornerPower qLo qHi (14830523/33554432:ℚ) (2741465081641,2741465081668) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (30559163/33554432:ℚ) (8622578377651,8622578377663) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (33403973/33554432:ℚ) (9929023109631,9929023109635) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (11684795/33554432:ℚ) (1878810768882,1878810768906) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw166,pw176,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (15249439/33554432:ℚ) (2865211228425,2865211228452) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (29929503/33554432:ℚ) (8342687945881,8342687945894) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (32985057/33554432:ℚ) (9732390456569,9732390456574) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (11055135/33554432:ℚ) (1720891633725,1720891633748) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw74,pw176,![pw181,pw182,pw183,pw184]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw83.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw89.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00101001101 : Fin 3 → ℚ := ![(196451/1048576:ℚ), (18019/65536:ℚ), (-857865/1048576:ℚ)]

private def mixed_00101001101 : ℚ := (-1385/8192:ℚ)

private def form_00101001101 : CornerBilinear := cornerBilinearOf 0 shift_00101001101 mixed_00101001101

private theorem check_00101001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101001101) (cross:=mixed_00101001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101001101) (ps:=profiles) box_00101001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt29 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw29,pw48,pw89] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_0010100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100110 :=
  adaptiveCornerCheck_split box_0010100110 false check_00101001100 check_00101001101

private def box_0010100111 : RayRectangle := box_001010011.half true true

private theorem check_0010100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100111 :=
  adaptiveCornerCheck_omitted (r:=box_0010100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (5064145854069,5064145854135),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010011 :=
  adaptiveCornerCheck_split box_001010011 true check_0010100110 check_0010100111

private theorem check_00101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_split box_00101001 false check_001010010 check_001010011

private theorem check_0010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 true check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half false true

private def box_00101010 : RayRectangle := box_0010101.half true false

private def pw185 := cornerPower qLo qHi (15172671/33554432:ℚ) (2842383556409,2842383556436) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (27755583/33554432:ℚ) (7402864885568,7402864885586) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (30964673/33554432:ℚ) (8804630387735,8804630387745) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (6784063/33554432:ℚ) (793640649229,793640649245) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw35,pw146,![pw185,pw186,pw187,pw188]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw46.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00101010 : Fin 3 → ℚ := ![(1420711/4194304:ℚ), (30029/65536:ℚ), (-2611387/2097152:ℚ)]

private def mixed_00101010 : ℚ := (-179443/262144:ℚ)

private def form_00101010 : CornerBilinear := cornerBilinearOf 0 shift_00101010 mixed_00101010

private theorem check_00101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101010) (cross:=mixed_00101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101010) (ps:=profiles) box_00101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt29 pt16 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw29,pw48,pw27] (by decide +kernel) (gx:=gap9Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_00101011 : RayRectangle := box_0010101.half true true

private def pw189 := cornerPower qLo qHi (17014395/33554432:ℚ) (3408330112464,3408330112492) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (29597307/33554432:ℚ) (8196401008926,8196401008940) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33317253/33554432:ℚ) (9888199006715,9888199006719) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (12820091/33554432:ℚ) (2176253573553,2176253573578) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw74,pw3,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (18729257/33554432:ℚ) (3968633444210,3968633444237) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (27117865/33554432:ℚ) (7135096461739,7135096461758) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (31602391/33554432:ℚ) (9093760374124,9093760374133) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (10340649/33554432:ℚ) (1547974668444,1547974668466) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw193,pw194,pw195,pw196]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw89.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.1)

private def shift_00101011 : Fin 3 → ℚ := ![(2952547/16777216:ℚ), (271763/1048576:ℚ), (-212661/262144:ℚ)]

private def mixed_00101011 : ℚ := (-40309/262144:ℚ)

private def form_00101011 : CornerBilinear := cornerBilinearOf 0 shift_00101011 mixed_00101011

private theorem check_00101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101011) (cross:=mixed_00101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101011) (ps:=profiles) box_00101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw96,pw48,pw155] (by decide +kernel) (gx:=gap9Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_split box_0010101 true check_00101010 check_00101011

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def pw198 := cornerPower qLo qHi (5519657/8388608:ℚ) (5150969621552,5150969621578) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (7063255/8388608:ℚ) (7614248603849,7614248603866) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1325353/8388608:ℚ) (536879831735,536879831749) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw198,pw198,pw199,pw200]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw46.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw201 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.1)

private def shift_001011 : Fin 3 → ℚ := ![(250845/4194304:ℚ), (387133/4194304:ℚ), (-2307463/4194304:ℚ)]

private def mixed_001011 : ℚ := (57225/262144:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt38 pt17 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw83,pw90,pw84] (by decide +kernel) (gx:=gap10Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def box_0011000 : RayRectangle := box_001100.half false false

private def box_00110000 : RayRectangle := box_0011000.half true false

private def box_001100000 : RayRectangle := box_00110000.half false false

private def box_0011000000 : RayRectangle := box_001100000.half true false

private def box_00110000000 : RayRectangle := box_0011000000.half false false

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

private def box_00110000001 : RayRectangle := box_0011000000.half false true

private theorem check_00110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000001 :=
  adaptiveCornerCheck_omitted (r:=box_00110000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(3169748692871,3169748692899),
    (6165745954114,6165745954171),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000000 :=
  adaptiveCornerCheck_split box_0011000000 false check_00110000000 check_00110000001

private def box_0011000001 : RayRectangle := box_001100000.half true true

private def box_00110000010 : RayRectangle := box_0011000001.half false false

private theorem check_00110000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000010 :=
  adaptiveCornerCheck_omitted (r:=box_00110000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(4195786660534,4195786660562),
    (6907329645557,6907329645606),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110000011 : RayRectangle := box_0011000001.half false true

private theorem check_00110000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000011 :=
  adaptiveCornerCheck_omitted (r:=box_00110000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(3842044763828,3842044763856),
    (6666666666663,6666666666715),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000001 :=
  adaptiveCornerCheck_split box_0011000001 false check_00110000010 check_00110000011

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_split box_001100000 true check_0011000000 check_0011000001

private def box_001100001 : RayRectangle := box_00110000.half false true

private def box_0011000010 : RayRectangle := box_001100001.half true false

private theorem check_0011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000010 :=
  adaptiveCornerCheck_omitted (r:=box_0011000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011000011 : RayRectangle := box_001100001.half true true

private theorem check_0011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000011 :=
  adaptiveCornerCheck_omitted (r:=box_0011000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(3333333333331,3333333333358),
    (6165745954114,6165745954171),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_split box_001100001 true check_0011000010 check_0011000011

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 false check_001100000 check_001100001

private def box_00110001 : RayRectangle := box_0011000.half true true

private def box_001100010 : RayRectangle := box_00110001.half false false

private def box_0011000100 : RayRectangle := box_001100010.half false false

private def box_00110001000 : RayRectangle := box_0011000100.half true false

private theorem check_00110001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001000 :=
  adaptiveCornerCheck_omitted (r:=box_00110001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(4937128221282,4937128221309),
    (7371682281898,7371682281942),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110001001 : RayRectangle := box_0011000100.half true true

private theorem check_00110001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001001 :=
  adaptiveCornerCheck_omitted (r:=box_00110001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(5722058739749,5722058739773),
    (7816141442623,7816141442661),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000100 :=
  adaptiveCornerCheck_split box_0011000100 true check_00110001000 check_00110001001

private def box_0011000101 : RayRectangle := box_001100010.half false true

private theorem check_0011000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000101 :=
  adaptiveCornerCheck_omitted (r:=box_0011000101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4937128221282,4937128221309),
    (7142184228789,7142184228836),
    (8243344026051,8243344026083)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100010 :=
  adaptiveCornerCheck_split box_001100010 false check_0011000100 check_0011000101

private def box_001100011 : RayRectangle := box_00110001.half false true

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
  adaptiveCornerCheck_split box_00110001 false check_001100010 check_001100011

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 true check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half false true

private def box_00110010 : RayRectangle := box_0011001.half true false

private def box_001100100 : RayRectangle := box_00110010.half false false

private def box_0011001000 : RayRectangle := box_001100100.half false false

private theorem check_0011001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001000 :=
  adaptiveCornerCheck_omitted (r:=box_0011001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2546421912146,2546421912172),
    (5354505562457,5354505562521),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011001001 : RayRectangle := box_001100100.half false true

private theorem check_0011001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001001 :=
  adaptiveCornerCheck_omitted (r:=box_0011001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2254005459782,2254005459808),
    (5064145854069,5064145854135),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_split box_001100100 false check_0011001000 check_0011001001

private def box_001100101 : RayRectangle := box_00110010.half false true

private def pw202 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.2.2.2.2.2.2.1)

private def pw203 := cornerPower qLo qHi (17868005/33554432:ℚ) (3683301313844,3683301313872) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (28353765/33554432:ℚ) (7657326764299,7657326764315) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (32463643/33554432:ℚ) (9489680861498,9489680861505) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (11576549/33554432:ℚ) (1851299352013,1851299352037) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw202,pw3,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw208 := cornerPower qLo qHi (21449801/33554432:ℚ) (4920390685894,4920390685920) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (27741257/33554432:ℚ) (7396809694734,7396809694752) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (33076151/33554432:ℚ) (9775024995461,9775024995465) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (15158345/33554432:ℚ) (2838131053567,2838131053594) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw202,pw207,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (22328001/33554432:ℚ) (5243485320261,5243485320287) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (26522305/33554432:ℚ) (6888332573810,6888332573831) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (32197951/33554432:ℚ) (9366877628668,9366877628675) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (13939393/33554432:ℚ) (2485004904068,2485004904095) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw35,pw207,![pw212,pw213,pw214,pw215]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw44.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100101 : Fin 3 → ℚ := ![(2921415/16777216:ℚ), (63779/262144:ℚ), (-213121/262144:ℚ)]

private def mixed_001100101 : ℚ := (-4237/32768:ℚ)

private def form_001100101 : CornerBilinear := cornerBilinearOf 0 shift_001100101 mixed_001100101

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101) (cross:=mixed_001100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101) (ps:=profiles) box_001100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt38 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw201,pw83,pw48,pw95] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 false check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half true true

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_omitted (r:=box_00110011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 true check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half false false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def box_001101000 : RayRectangle := box_00110100.half true false

private def pw216 := cornerPower qLo qHi (757269/1048576:ℚ) (5969885081071,5969885081095) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1019413/1048576:ℚ) (9562789862011,9562789862017) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (1077739/1048576:ℚ) (10444381935689,10444381935696) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw216,pw217,pw218,pw216]⟩

private def pw219 := cornerPower qLo qHi (1740799/2097152:ℚ) (7443997241902,7443997241919) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (2002943/2097152:ℚ) (9297411614082,9297411614089) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (2191361/2097152:ℚ) (10721300157271,10721300157279) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw74,![pw219,pw220,pw221,pw219]⟩

private def pw222 := cornerPower qLo qHi (25055745/33554432:ℚ) (6294471641200,6294471641222) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (31347201/33554432:ℚ) (8977648100557,8977648100567) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (33664511/33554432:ℚ) (10052046304694,10052046304697) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (22958593/33554432:ℚ) (5480129905058,5480129905083) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw54,pw35,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (28688717/33554432:ℚ) (7801194548304,7801194548320) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (30785869/33554432:ℚ) (8724184072483,8724184072494) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (34225843/33554432:ℚ) (10318995735782,10318995735787) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (26591565/33554432:ℚ) (6916864808042,6916864808063) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw54,pw74,![pw226,pw227,pw228,pw229]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw44.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (HlawkaLower.criticalCornerPowers.2.2.2.1.2.2.1)

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (HlawkaLower.criticalCornerPowers.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001101000 : Fin 3 → ℚ := ![(145243/1048576:ℚ), (302215/1048576:ℚ), (-107985/131072:ℚ)]

private def mixed_001101000 : ℚ := (-3199/32768:ℚ)

private def form_001101000 : CornerBilinear := cornerBilinearOf 0 shift_001101000 mixed_001101000

private theorem check_001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101000) (cross:=mixed_001101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101000) (ps:=profiles) box_001101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw48,pw230,pw231] (by decide +kernel) (gx:=gap4Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_001101001 : RayRectangle := box_00110100.half true true

private def pw232 := cornerPower qLo qHi (31499217/33554432:ℚ) (9046749563573,9046749563582) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (35609647/33554432:ℚ) (10988039406443,10988039406453) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw232,pw232,pw233,pw232]⟩

private def pw234 := cornerPower qLo qHi (4043353/4194304:ℚ) (9435614234837,9435614234844) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3781209/4194304:ℚ) (8484580454621,8484580454634) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (4345255/4194304:ℚ) (10576395315213,10576395315220) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw54,pw0,![pw234,pw235,pw236,pw235]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw83.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw83 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001101001 : Fin 3 → ℚ := ![(2382023/16777216:ℚ), (294361/1048576:ℚ), (-1736065/2097152:ℚ)]

private def mixed_001101001 : ℚ := (-5837/65536:ℚ)

private def form_001101001 : CornerBilinear := cornerBilinearOf 0 shift_001101001 mixed_001101001

private theorem check_001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101001) (cross:=mixed_001101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101001) (ps:=profiles) box_001101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw90,pw230,pw90] (by decide +kernel) (gx:=gap4Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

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

private def box_00110110 : RayRectangle := box_0011011.half true false

private theorem check_00110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_omitted (r:=box_00110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00110111 : RayRectangle := box_0011011.half true true

private theorem check_00110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_omitted (r:=box_00110111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 true check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw237 := cornerPower qLo qHi (3245089/4194304:ℚ) (6658592087135,6658592087156) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4094943/4194304:ℚ) (9627140304736,9627140304741) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (2196513/4194304:ℚ) (3587092895425,3587092895453) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw237,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (29470039/33554432:ℚ) (8140610240262,8140610240276) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (21081431/33554432:ℚ) (4787134497220,4787134497247) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (29250217/33554432:ℚ) (8044578036728,8044578036743) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (12692823/33554432:ℚ) (2142111331545,2142111331570) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw240,pw241,pw242,pw243]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw244 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (HlawkaLower.criticalCornerPowers.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

private def pw245 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def shift_001110 : Fin 3 → ℚ := ![(855623/4194304:ℚ), (1164845/4194304:ℚ), (-3517019/4194304:ℚ)]

private def mixed_001110 : ℚ := (-39989/262144:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 0 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt49 pt39 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw244,pw48,pw245] (by decide +kernel) (gx:=gap10Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_omitted (r:=box_0011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half false true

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
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw246 := cornerPower qLo qHi (2797873/8388608:ℚ) (1754655110868,1754655110892) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (5590735/8388608:ℚ) (5256495951079,5256495951105) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (11186481/8388608:ℚ) (15780690457565,15780690457617) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw246,pw247,pw246,pw248]⟩

private def pw249 := cornerPower qLo qHi (1892335/4194304:ℚ) (2832297559612,2832297559639) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2301969/4194304:ℚ) (3863860899482,3863860899510) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw249,pw249,pw250,pw250]⟩

private def gap31Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(204817/2097152:ℚ), (750615/4194304:ℚ), (-2388239/4194304:ℚ)]

private def mixed_010 : ℚ := (-8213/65536:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw245,pw48,pw17,pw251] (by decide +kernel) (gx:=gap1Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw252 := cornerPower qLo qHi (11613967/33554432:ℚ) (1860792435200,1860792435224) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (20002575/33554432:ℚ) (4404696709289,4404696709316) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (21940465/33554432:ℚ) (5099974180467,5099974180493) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (13551857/33554432:ℚ) (2376398674890,2376398674916) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (25728439/33554432:ℚ) (6564415241448,6564415241469) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (17339831/33554432:ℚ) (3512232657484,3512232657512) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (24603209/33554432:ℚ) (6115238621628,6115238621651) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (562615/33554432:ℚ) (15340443818,15340443822) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw256,pw257,pw258,pw259]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw46.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(225073/2097152:ℚ), (831639/4194304:ℚ), (-3006505/4194304:ℚ)]

private def mixed_01100 : ℚ := (-143573/1048576:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt39 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw44,pw231,pw155] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw260 := cornerPower qLo qHi (36791021/33554432:ℚ) (11571395534744,11571395534759) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (20013805/33554432:ℚ) (4408616836433,4408616836461) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (30317843/33554432:ℚ) (8514906406084,8514906406096) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw260,pw261,pw262,pw261]⟩

private def pw263 := cornerPower qLo qHi (40551343/33554432:ℚ) (13501177464201,13501177464231) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (15385519/33554432:ℚ) (2905841217431,2905841217458) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (26557521/33554432:ℚ) (6902834659089,6902834659109) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw263,pw264,pw265,pw264]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw266 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (HlawkaLower.criticalCornerPowers.2.2.2.2.1.1)

private def shift_01101 : Fin 3 → ℚ := ![(2332381/16777216:ℚ), (163751/1048576:ℚ), (-6544807/8388608:ℚ)]

private def mixed_01101 : ℚ := (-110511/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt55 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw266,pw201,pw96,pw30] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw267 := cornerPower qLo qHi (44486247/33554432:ℚ) (15635784374997,15635784375048) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (10931815/33554432:ℚ) (1690565257375,1690565257398) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (22622617/33554432:ℚ) (5353567071893,5353567071918) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw267,pw268,pw269,pw268]⟩

private def gap35Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap35 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap36 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0111 : Fin 3 → ℚ := ![(204817/2097152:ℚ), (669591/4194304:ℚ), (-12570351/16777216:ℚ)]

private def mixed_0111 : ℚ := (-410191/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt56 pt52 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw30,pw244,pw197] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw270 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1)

private def pw271 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw270,pw270,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (64194231/33554432:ℚ) (27961278013987,27961278014183) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2914633/33554432:ℚ) (208013566855,208013566863) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw272,pw273,pw273,pw273]⟩

private def gap37Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw274 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw275 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (HlawkaLower.criticalCornerPowers.2.2.1.2.2.2.2.2.2.2.2.2.2.1)

private def shift_1 : Fin 3 → ℚ := ![(259677/33554432:ℚ), (2628951/33554432:ℚ), (-22123307/33554432:ℚ)]

private def mixed_1 : ℚ := (-8490487/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw274,pw201,pw201,pw275] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1111Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(79/990:ℚ), (1181/2640:ℚ), (749/1584:ℚ), (0:ℚ)], ![(79/1000:ℚ), (3543/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(139/1980:ℚ), (329/720:ℚ), (749/1584:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3619/8000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(139/1980:ℚ), (1181/2640:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(139/2000:ℚ), (3543/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (329/720:ℚ), (3821/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3619/8000:ℚ), (3821/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(749/1584:ℚ), (1181/2640:ℚ), (79/990:ℚ)], ![(781640309/1677721600:ℚ), (3735236193/8388608000:ℚ), (372585131/4194304000:ℚ)], ![(749/1584:ℚ), (329/720:ℚ), (139/1980:ℚ)], ![(390666829/838860800:ℚ), (238525019/524288000:ℚ), (332769703/4194304000:ℚ)], ![(3821/7920:ℚ), (1181/2640:ℚ), (139/1980:ℚ)], ![(1983678693/4194304000:ℚ), (3755711203/8388608000:ℚ), (665539411/8388608000:ℚ)], ![(3821/7920:ℚ), (329/720:ℚ), (2/33:ℚ)], ![(3986617501/8388608000:ℚ), (477009773/1048576000:ℚ), (117182463/1677721600:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨?_,?_⟩
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10101100Ray1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1111Ray0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj

#print axioms solution

