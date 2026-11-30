-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:28:27.058151+00:00
-- url     : https://prove2.me/submissions/ff8160b4-7306-4b42-96e9-b8185aca6d9d

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p6_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_0_0_valid : cap_Hlawka330_advB3Span2Cap64p6_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p6_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_0_1_valid : cap_Hlawka330_advB3Span2Cap64p6_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p6_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_0_2_valid : cap_Hlawka330_advB3Span2Cap64p6_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p6_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_0_3_valid : cap_Hlawka330_advB3Span2Cap64p6_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p6_0 : ChartReplay 64 26 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 7498095787679503811138760966497445201958156429533773830367358487170616886697280607663762932621134326401004946425098174563108422623795817695854849979995243441594526970045498946222843771977227943178788347991820580767837299759192432560007703750698982088684335276197124765729384070494683834599268447108216819522302887856858276986361555372384246383834078128042004980898661895485679123828626561967152943916104352543495661857921969597763473307594764531442422750678885757457336237326612713710952331676633025073413137747046599686263377141170786111144993003869401062084782840352946664043940293508377465025435175591239019853152681023744541889087894969076968259098229345372050583636806 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p6_0_0,cap_Hlawka330_advB3Span2Cap64p6_0_1,cap_Hlawka330_advB3Span2Cap64p6_0_2,cap_Hlawka330_advB3Span2Cap64p6_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p6_0_0 : ReplayLeaf 26 4 := (decodeReplayLeaf 12 14785119843027649699420116890588345040636646007196850702332138325367183748162624830790427478251268357172482603020831530073312661888882851172392629077783403049477932550233756212319453440 (-546641724717785097117/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_0_1 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3583144605071237041599704338662757259544836310415578158646251335795335907065203785507078832117218851481836043351322474162741053961635593654711632108741128267100073646797131676545420949151944518103625505317801877178050131998527778140237858104901889 (-560391459714795381387/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_0_2 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3429060987104984337781586521251110745368810965076841650306981515803094767184748407522310583903025297293788799301242744523487522407857420731554212380899439405250075927672712438138831202098094735198169101148262480948875784257619030506073534801871104 (-1107724625010751480623/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_0_3 : ReplayLeaf 26 4 := (decodeReplayLeaf 12 15031524302995174441841071965471220076369062280481800240646889465665971713614076939096951127834825966674653984794837571402387709404776982138116478360379314620652279150267881444532060289 (-281176321516628172219/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_0_4 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3086025609731833807878938957717622147824461164348080686487108079492751881537516286885789732860327396836371982210219920426860895054999973337854367626971049107547917769500535926772973573504949567117094069129394858122538618362037919104716612675010816 (-224182842959907943533/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_0_5 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 2727720244885005520503559864864589575307076694183315193032896491452975311437510475242774275595611482254369620471912513497547714755341513623698629870461765602189066427678093190204382403517174950819647085182324168590903923795485834118983543403471105 (-70692361483196678703/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_0_6 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3084708077801918409940036821294832230309046647240083058484819136454971859052186776937397359994339771567442602216099569236047368995812837090954045482214170294910863077369414667282346770564942001462768867310448233889482882614604820806496227241931010 (-139882702121398513359/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_0_7 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 2761244000009485652699970618952282869555493493883697635402927022206266398840567657010963404432156455311815591124951759803925910186981315498198295745174018619783286984158885799432884618511980826449971676810337782382057309577794591016914226381332738 (-141467128369868421069/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_0_8 : ReplayLeaf 26 4 := (decodeReplayLeaf 14 105298730957153920312509093872934685688267193607203676064204689342937548246598231826748975731033206276518430121581767884927573638231381998896221116935320766820967125044353698500708460123053653980667158314718529028354 (-17641741855419991977/3906250000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p6_0 : ChartTree 26 4 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_5)))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_6)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p6_0_8))

private theorem support_Hlawka330_advB3Span2Cap64p6_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p6_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_0.Valid model_Hlawka330_advB3Span2Cap64p6_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_1.Valid model_Hlawka330_advB3Span2Cap64p6_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_2.Valid model_Hlawka330_advB3Span2Cap64p6_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_3.Valid model_Hlawka330_advB3Span2Cap64p6_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_4.Valid model_Hlawka330_advB3Span2Cap64p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_5.Valid model_Hlawka330_advB3Span2Cap64p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_6.Valid model_Hlawka330_advB3Span2Cap64p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p6_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_7.Valid model_Hlawka330_advB3Span2Cap64p6_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p6_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p6_0_8.Valid model_Hlawka330_advB3Span2Cap64p6_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p6_0_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p6_0 : tree_Hlawka330_advB3Span2Cap64p6_0.Valid model_Hlawka330_advB3Span2Cap64p6_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p6_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p6_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_0_4_valid,leaf_Hlawka330_advB3Span2Cap64p6_0_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_0_6_valid,leaf_Hlawka330_advB3Span2Cap64p6_0_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_0_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p6_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p6_0.orders model_Hlawka330_advB3Span2Cap64p6_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p6_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p6_0.orders model_Hlawka330_advB3Span2Cap64p6_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p6_0.orders model_Hlawka330_advB3Span2Cap64p6_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p6_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p6_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p6_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p6_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p6_0.signs i (model_Hlawka330_advB3Span2Cap64p6_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p6_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p6_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p6_0 valid_Hlawka330_advB3Span2Cap64p6_0
private def model_Hlawka330_advB3Span2Cap64p6_1 : ChartReplay 64 30 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 229368384407835506454129702560675544033033082585881193641980703457360667075994766685577784324054287507136223449314867814437880233843976608020034109884926733012523101454067499812013449555930579588448319059753654096113145635356510780294562557400964326371985758671771317613313224131097008450739432261489646875614451236032327097649752253678622320281542970574758414578866355547931344243155990524593663344759651156578447512417800584547557313348956223100174945989099408798229505182371627063302347649908058297624738944018878481581542570840475828808554348072655637919014783967629119743442104197524088353920438509241146160847600804894723839043325262145889428394487875110654504834667235767283510377645676917837273497789288176133455852935324448244854681243021059788480697705950728342194950 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p6_0_0,cap_Hlawka330_advB3Span2Cap64p6_0_1,cap_Hlawka330_advB3Span2Cap64p6_0_2,cap_Hlawka330_advB3Span2Cap64p6_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p6_1_0 : ReplayLeaf 30 4 := (decodeReplayLeaf 12 14091996377195713427934895398230176925604164057842784026712459760632422070896810068304776118145903224125129667187520408754549216783602699576120198112724392257236586689894161146167918848 (-137266899613158850161/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_1_1 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3569621272721934530731128195424310090861041612711794281128658157466190005937276484470401056653858490299708738907289795691792690994292581710550190860883558529205176509653701444687410889570371270405398113907745250648276278103127679302885837523353857 (-34986310812889085379/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_1_2 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3389383644442348991087418764035801767096857617289762779884924868074403966455301668984962236974839432856396454145346158878081077679169569125651553576966783816984826242906653866622892697538026408891350476528089092339386513174898326590884518275547392 (-110428713590358660699/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_1_3 : ReplayLeaf 30 4 := (decodeReplayLeaf 11 634048570612275053327984188509702029142259059798906698935346126841253243198377886806006690477201234220769507131055177775070134152933065056683268752535817610501586649345 (-1122700243285189090503/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_1_4 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3059085268607116490401016092958403596395684560503944446180192046478421434700322204788579329063097053299708105665314695836430294127818737134434878537514984472751434359485382934975134517051906723909312635801677597920299240136078453776494451017875712 (-112163059094569575939/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_1_5 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 2799864227962127400155987644489199193949406284024147303615835634343366467432812409713147610890788498994738997236348624953891692940208229200399711112232028937400600541345502610388574165680763120841007621208797910109170960036841574344222525419938049 (-565512974452392541431/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_1_6 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3099923783470602516786718333409734022457093799146910677097421744625854081342724038414126894840079823853635310523739954720900537800067114439313964333759538715266962885966973577431284778171633915802910829534339533792612072785442463367950365791453314 (-111937693009413745293/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_1_7 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 2777970323510394215294656180242126104675913788486552897609723035167350281536756490199897592270835609392876639257312095152429676914298875305213320858468065817021738589284361663183098177941874651727466294604327285438179428691031726480451510867161218 (-1130629911914819599947/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_1_8 : ReplayLeaf 30 4 := (decodeReplayLeaf 11 2875775546722987551624718774897507135894332573874178718303565699433292599999997136405777517186482915839222909162090415200049533224758161978629349482328340055371350507778 (-1750302562858149873/390625000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p6_1 : ChartTree 30 4 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_5)))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_6)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p6_1_8))

private theorem support_Hlawka330_advB3Span2Cap64p6_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p6_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_0.Valid model_Hlawka330_advB3Span2Cap64p6_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_1.Valid model_Hlawka330_advB3Span2Cap64p6_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_2.Valid model_Hlawka330_advB3Span2Cap64p6_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_3.Valid model_Hlawka330_advB3Span2Cap64p6_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_4.Valid model_Hlawka330_advB3Span2Cap64p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_5.Valid model_Hlawka330_advB3Span2Cap64p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_6.Valid model_Hlawka330_advB3Span2Cap64p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p6_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_7.Valid model_Hlawka330_advB3Span2Cap64p6_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p6_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p6_1_8.Valid model_Hlawka330_advB3Span2Cap64p6_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p6_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p6_1 : tree_Hlawka330_advB3Span2Cap64p6_1.Valid model_Hlawka330_advB3Span2Cap64p6_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p6_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p6_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_1_4_valid,leaf_Hlawka330_advB3Span2Cap64p6_1_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_1_6_valid,leaf_Hlawka330_advB3Span2Cap64p6_1_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_1_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p6_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p6_1.orders model_Hlawka330_advB3Span2Cap64p6_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p6_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p6_1.orders model_Hlawka330_advB3Span2Cap64p6_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p6_1.orders model_Hlawka330_advB3Span2Cap64p6_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p6_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p6_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p6_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p6_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p6_1.signs i (model_Hlawka330_advB3Span2Cap64p6_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p6_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p6_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p6_1 valid_Hlawka330_advB3Span2Cap64p6_1
private def cap_Hlawka330_advB3Span2Cap64p6_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_2_2_valid : cap_Hlawka330_advB3Span2Cap64p6_2_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_2_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p6_2_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_2_3_valid : cap_Hlawka330_advB3Span2Cap64p6_2_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_2_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p6_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_2_5_valid : cap_Hlawka330_advB3Span2Cap64p6_2_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_2_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p6_2_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_2_6_valid : cap_Hlawka330_advB3Span2Cap64p6_2_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_2_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p6_2_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_2_7_valid : cap_Hlawka330_advB3Span2Cap64p6_2_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_2_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p6_2 : ChartReplay 64 97 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 857183918766782454235246490470182767714163050801144210852766590758084537120218784378199546133758484334006456560882662932323272748407782381765748247024989250580746035555328582995375379647318702673966353353652590794028421716781345112127232438224804124133040314950866271277482361328212583315715290372960066552972012296454368490336423589332810010345533465895337868921853842832165633903669982226756883982136862488594396287632127668438620438517876718911828640886860112403267750169191283129930427935556675795260014649056554511945425386538880674660727342356882696450450940538536597243035052189367996371195733714744926981972528298987328191282858516227966715877104264245657845962564709386545293503131871085998919166092096325309600708743984301615919971742012600806004682385512707597832488587730509003893120983717562816755159270017031515583234058565538267994626942336585392767747673600260490401882411754700632469434657222489097562770357667928450228131570569220988995487453198781995391296012023411463170120316416780166204501447708079464511847240357300729282395265144224582987461673454627040034917580356547736284069924018640974097372135365955095365144172208250886001480931819508234715538465997370758049309091659979601077455802395249212390265979338594155417261088514031844126912953855484648915549537693466026451261127425036845316606698852617280992198436920507879183531068197585154106091895860531853402223644329887596258763713905545973065515580700743095554888666511851002592135506464428750325030241133004607664736105665076405430481162970268676075772079663253512988460723680699934246320876619155075803399065027587618599142599821514387749256148433707537677484713247335164273962994538112709014732624691033442421413384371339258431272705854946707843736003765715888198477736908208845640409571828521246940783374413070989191827669284286666126585400900964220724093226263214629693763640365498383561516964364455658883931853447178975875321300122210386590333118902731123195064293698213437290745628701086050530544457601589705866931650401238242669476255302147436749658531769114670591718851430041634283806931814657866734028433909574056667886955835704834833326478208259055715318037196946346031131464267548926295924278033666410175007266704668364790922476882325516938925768284147836761871470540819109365723679280210186187857298476475239426659153087249995477827332309192849036578081242706097244884694674457187378121603062223552080833698623792030034390812361553076028340182740748507302755809553916151146251893173594822986788266588686480230787143291 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p6_0_0,cap_Hlawka330_advB3Span2Cap64p6_0_1,cap_Hlawka330_advB3Span2Cap64p6_2_2,cap_Hlawka330_advB3Span2Cap64p6_2_3,cap_Hlawka330_advB3Span2Cap64p6_0_3,cap_Hlawka330_advB3Span2Cap64p6_2_5,cap_Hlawka330_advB3Span2Cap64p6_2_6,cap_Hlawka330_advB3Span2Cap64p6_2_7,cap_Hlawka330_advB3Span2Cap64p6_0_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p6_2_0 : ReplayLeaf 97 9 := (decodeReplayLeaf 11 220096328128768729881984089242968966039912047660663187906642923971175793907570612088849280449872359204635433497242600732172922783083142826973232954997019935824791175424 (-1105405159491764520057/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_1 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1884135647591498927371389306492980925596363657671442940130311338140530649597499173890901684528584081486679417419233538621168431084883862979678818208994037608363782325619162691515933624832543155220189084234768866480397133082594115950630870832873729 (-9009198014963170467/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_2 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1714558637621136710554014367414947469706086754563701350663498352037525546059777567692163156388791520212187715957767870999016513970346651097334408326795736588311922185206311029999736878990623073735731072144559754179699398603813969815324608412221697 (-223749837008407797897/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_3 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1854804823292594307559006829877013181757796474657129071501499254499332553279976633254951025428508248356363618633273442582165943466297583638880298705207714261557077031802287395644093201832540762820182510811575809976507615356719052727195392898203904 (-225248095812920371557/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_4 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1853413213889838351425150401922655206753714038064206178611348081087399784601509493458435154531226268528872933007389061128689685414004969860378963757405532104269336489967923836642712756588025572613388922202832039847857446335390605728099058422636674 (-559028497938270820827/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_5 : ReplayLeaf 97 9 := (decodeReplayLeaf 11 391633851750020644973044289793387795299116454983370500655078717375223853408610222306390495762431126572039816512838687880647258248751585738673020876273392072683909251329 (-223700130665003716431/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_6 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 242177752754716711805801054100309914301065984547921587765492496137245808454966670747302712585829339834627933403821403087086990452687250774971045663709170277394693723117525525182492243409104379051928155774761741694041234123136514264728640814788869 (-225697258126478189007/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_7 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2354692086498897803928640145490795750092342625439344465365561793120533535127085377305705729275505101020478933226596237489100903486896308404261387834832236082655633538105120243286856352493711224092562958708219273228949806443080408195391435404202240 (-2246785678085051381799/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_8 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 706557839105934735201160346551546669981784040687674111708896451798484217651119052457943668017393513564700531507455400423065549485976818191194325905781584818462518395817628836930665861327804589506404957667430595524748675032422703097228028372771072 (-1128876765304365917133/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_9 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1451440481150236979682495361409839732344690857862297070563710820502129198038041602064220161689598926427322614329842692235846099552475863191109749908879693117586351533645370943511295025140235718369825832452015574051287925861987319953251682084110593 (-1130838427649856339321/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_10 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 809707464169595053261355117335924211617060119024029606021373356757119284986265512548392303088148695736306259148364893701363971826551183387649239087197930337274927166258149349945252113772955456833154372817540997128463438704491802726344400038232321 (-447073470920158842579/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_11 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1109419709895070446421314912907350215861989851377038986662682632050560940429866562438391328493505288153564084363818848745803211311543105141865215635115742848666719078625836645392053463250759806268093695170970104294230133813154560854815651246473346 (-108859154815177451073/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_12 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 945280257319270593718246758936857052111283230678958144540393211410372336693460034510272952853368436105367337741742605381098091886417278066126248150594329444435756781306792040728501080186777293368652000149009154753988139348137370078622589977358466 (-546067020229043120787/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_13 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 76218948069064112684521935668745058953012269628221447381693661410561936833180184159915831223802085954459928363482886771017740759371422251934815610146566999099449240010203495391999613086999709702936143936396271449600294523642487871513744683053185 (-28213598778443958963/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_14 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 2932707302703342190632229579161835226400265982849927845729368491445133711343288368887358549779857874598772970658838335376259744153615949705381540000717245541340922946954685214078582216446612657035468384970756651294840044028364642260146989370536199 (-2245430019009269249037/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_15 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 906569906984059590879185855949868395125144167458885588451213902361437820849729619563253360951774273113583569474207829879324931087514401865240174314501125290332745149363520787442334462184974731227878099342142676830010262341625504513385045598232839 (-2258018174536662142167/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_16 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 970141245865116188550249643340207160355701313332665663161840990066314213949970672792648330279958728534189052160677699309743296431624710392558321609547251684646245228134838053939998490387387623304462594088333265461288927632501674329391036567175431 (-226179766037017047711/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_17 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 589888528263366098076208378883478890554211544031149904709943899474867328125225041513029593313753705199708608832729067216699816081129768992474422711361016173369318108368828703466566915131334778888541833738433181306886554794066095214029154465194247 (-447099495534342829029/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_18 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1115384248805281477393873023387923971421586610658457527235415488986121159728252795536697518078839769209658955334362585909006014374505458615601060125463734937677285200620753680630505811394304820306757861911956448086212077428064150646785873725096065 (-43536748278595011/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_19 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 1062881006427932710978837061261715890198927608168280618644229653880770914847392090024778746640822916699367273059261977335596639853519933442496018604367451997990793589420492936384356383694019972796732853494281104839681065771857622267316031261212935 (-546138032789767186719/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_20 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 154913421824686355553118379379220707450791358811668848022748313345941198638895532206351260709712262094207334917824329796060613802337877320849067261082448218221100257427858439355881987221866020452514073394748279112695955247629701235954186216698120 (-1107590969593672357719/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_21 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 611079373943332088723208771947904972958231511214999967492826635981610365153338331230526438442437398305280874930511824095872199051452608029510796267386028089469861910479883459866166888602984174472798052686075168619864792841221154101565586634776706 (-271552920582754574679/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_2_22 : ReplayLeaf 97 9 := (decodeReplayLeaf 12 2090828056995120641519921083193483696170031051961694114839745051599872191490900275966519524221269303388057220962036516376567747296321144342967690286960873872609754042012480312839389313 (-54850977557488248837/12500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p6_2 : ChartTree 97 9 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_0)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_1)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_2)))
        (.split 0 false
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_3)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_4))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_5)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_6)
        (.split 2 true
          (.split 0 false
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_7)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_8))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_9)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_10)))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_11)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_12)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_13)
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_15))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_16)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_17)))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_18)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_19))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_20)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_21)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_2_22))))

private theorem support_Hlawka330_advB3Span2Cap64p6_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p6_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_0.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_1.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_2.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_3.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_4.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_5.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_6.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_7.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_8.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_9.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_10.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_11.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_12.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_13.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_14.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_15.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_16.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_17.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_18.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_19.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_20_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_20.Valid model_Hlawka330_advB3Span2Cap64p6_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_21_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_21.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_2_22_valid : leaf_Hlawka330_advB3Span2Cap64p6_2_22.Valid model_Hlawka330_advB3Span2Cap64p6_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_2_22 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p6_2 : tree_Hlawka330_advB3Span2Cap64p6_2.Valid model_Hlawka330_advB3Span2Cap64p6_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_2_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p6_2_1_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_2_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_2_3_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_2_5_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_2_6_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_2_7_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_2_9_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_10_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_2_11_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_12_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_2_13_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_2_14_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_15_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_2_16_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_17_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_2_18_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_19_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_2_20_valid,⟨leaf_Hlawka330_advB3Span2Cap64p6_2_21_valid,leaf_Hlawka330_advB3Span2Cap64p6_2_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p6_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p6_2.orders model_Hlawka330_advB3Span2Cap64p6_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p6_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p6_2.orders model_Hlawka330_advB3Span2Cap64p6_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p6_2.orders model_Hlawka330_advB3Span2Cap64p6_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p6_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p6_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p6_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p6_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p6_2.signs i (model_Hlawka330_advB3Span2Cap64p6_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p6_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p6_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p6_2 valid_Hlawka330_advB3Span2Cap64p6_2
private def cap_Hlawka330_advB3Span2Cap64p6_3_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3641922310739/5000000000000:ℚ),(26596373/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_3_7_valid : cap_Hlawka330_advB3Span2Cap64p6_3_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_3_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p6_3_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2911807585739/5000000000000:ℚ),(4882503/10000000:ℚ),(2098269/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p6_3_8_valid : cap_Hlawka330_advB3Span2Cap64p6_3_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p6_3_8) (p:=(69/20:ℚ)) (caps:=![⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p6_3 : ChartReplay 64 89 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 689169838143263227305907813956580535503422041892737603180753461703304581492479330209560933134526024213622714185768542480496221424561753053606833980066655580032310853809153636190129772736984562693394770438976522278380216384446956405972513839506745111831056260009114475973947455952722777635765799170652123778993087921174198774713764445345566655740066186349470568984806389451602063251949170616496088204621625507248346600612449159272167183175020673009447307290755522861982547670094869237273123197260781025668855891230880006442105075415882928297377658003793570638601154791105554626919163922176312473580222671984937695863914221261377142543804967254321807820582484672764038476239544116274975587461485503627710895227106714509527912624525972693751658758888247135739350784927432513454004298016932075098201834096411398671421218313527829302371911725577053470640555498594064362059496482635132660735044029803450715282884367571207073998322911981150973882040446388794248927488051362416300012264010384729832421647808741284537796515691146647006464685931173016035371060881221001149243949445301802443258572810754687759774682391635616980516425339095788403554820524321310192637803809528990625110706778499089768892628942384465242279302294532605111702214333874893446758651233797511261625558613518165911027645006772222644857135383112303832685142976575612195668652581397575311411630919134084353779551536366534392264690289088008215774411210712133640161597046967501324182534040009606229805232695973775523392459128939995308155134013897697625086636129395084433584514434466720886382446486992418828899340386456457443342950922524495146506328985795935214775092995363827302454349011799017055229564963173708111376532808077492371870137888199813245732886145701054816241152154174800109084999892799859541595199857220120846857672998695966396323312247926410593259952720446338389255161256204921337114308643018826374775306512386252227417641588481581325201565476217452929099905177001574465566874852112823042990056048555681537093003767766641969106701485237822506952855134608749873718108138150819307277852029760404585930893140221315778415483914873233143263745103240861849874599442381114169553421415667630060190869270554322142721363743829020098732339237505176538095264214752985565877077911260129604471223265776250346610571898826919351310160758120653422 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p6_0_0,cap_Hlawka330_advB3Span2Cap64p6_0_3,cap_Hlawka330_advB3Span2Cap64p6_0_1,cap_Hlawka330_advB3Span2Cap64p6_2_5,cap_Hlawka330_advB3Span2Cap64p6_2_6,cap_Hlawka330_advB3Span2Cap64p6_2_7,cap_Hlawka330_advB3Span2Cap64p6_0_2,cap_Hlawka330_advB3Span2Cap64p6_3_7,cap_Hlawka330_advB3Span2Cap64p6_3_8,cap_Hlawka330_advB3Span2Cap64p6_2_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p6_3_0 : ReplayLeaf 89 10 := (decodeReplayLeaf 11 1550712941122659669149210751072390397202185142160010289847386089438524440399669441237202486141455264046840606533316813860183864987273053461142827026443916980144758030592 (-110227077069571279827/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_1 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 1766475615667019820103586484490005503919698469775295621812001062063695733287484786505743316863652062126728010528020363897649301731578607869421065719066183895464272982658283583765170174582306915356744265047307319572016738649817770281184914807161090 (-1124083053107034665493/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_2 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 1822703855747729804495546116100640735147010715557428348692371857711776518250579667665872075586449059405174869858148275814931623763082775529338908744803842500938407315681737720974232465150776064347213427588364648342310543497242783018060453654790400 (-1124088400353152403609/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_3 : ReplayLeaf 89 10 := (decodeReplayLeaf 11 418021176141236697937616662853872718789381913286029814833381555863911855836566477547548094755801542548114754181829066810224836048364325623392073372863876588690109071618 (-1119790243439343613473/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_4 : ReplayLeaf 89 10 := (decodeReplayLeaf 15 503776220645538526028142303434462453969201287619842236057548971386728794561138658688383759573633901447990200562608456137316926492212040068141712060452519341468849690650124713051735911705436310734268484468597630147353322095285915907 (-282926432023675942623/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_5 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 1847148874799461789991675795485982246589882786043546036993687898458095837519660135137429831886932058025609525601883311247236305675100085320200377261188588721922181965008706118518316729687086623867442284354572918156976815088330518586773792320418048 (-2252352460628182698471/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_6 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 1142228763269457338386016078960739441368520604007792234293321570481285674049191935145392542733380759316521979328805115176938324815052871891249671687012309448444395989658638674462482216303539934021256539065675043727067406918416477019870823536472320 (-2256960617649907325709/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_7 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 743951360778377686748499040948566103823000768166832752757708791200876674800691475126801693876021355520212315067486325277697120400335277416928315433903545299890127095349297931258590410825479827476702697864485488316971364012791905739223968880447744 (-112846015470177910263/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_8 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 592386272700969824067032284644468519935265536611472449636789385432404457517929678651140342599620892088476908575160408632374263933636405253666399016536801824948964286784691848767144375669693243241082196630050953586574816183669215897546421369626882 (-446578271427629585079/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_9 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 721377058385176736598932080115287053997797516152174568654874424694431331294547480787514025974750076527766300150936025185782820663018164650049799682926177633381694153350146026107462353700068148915921710299406384215904520698869729979025922592276738 (-280877479529955311457/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_10 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 1312086663347805813063864058925074309723940474316039146921569125430880317870792330933059645865369934484336277979326607659523302865852048436533952913714106712839661141870160884236294605645375482334592115782001151761795689712470614663915196361179394 (-1118040312232873187967/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_11 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 435342499124352084223014434485033136494736463663220994891483444236310989191508439439889697886068410165807834012853005730737778355032421175047494468456219448975768110975759156823670030491742790388319644103275798712554867988991875215213870324953346 (-1128825029547090376551/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_12 : ReplayLeaf 89 10 := (decodeReplayLeaf 15 637742356184705701711295687913932585388065515431007344944494277892998088360290407828877340297381701094587431521159071606863765935419633983964385842579192870305705723262167432297337001656892698620207054488206573475699853702705950849 (-113174834100582188259/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_13 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 1961081408515167499187993914853656597419218600876992174337331867857304262952913500898056494719240095022784867920888631106043306086807375574479066535743999911559349924124611682274069544062246839241271034335903133367071623357499821026355174315446533 (-1126342246994288705517/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_14 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 806217566068855267906787774645319165320962086853236957635106070572176210531827587444063971278600294335696009635318625293497223309617406430998740454454657277436152236093620225160950908652479346423817665005559178444088944417802019569458017446142213 (-452182942621632775191/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_15 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 575036307522067847718575408372857500004049341519323145392692175926155636243114481050382883614773480804964350306745880732445264653280741335876994275572949497156291001033144137002865296500408064639382319998133174343810223890143384356262734191722757 (-1128581841335579045487/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_16 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 500396455386400654343671297585891961511260137072451004050046547609074203056400044052112885104050847541727502267911987063395943047380326393388607722107995314493608827217318064666863993292129735468228426353781228921420819497392262215543153597231367 (-1116454776061581977457/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_17 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 742149355924823270661118783808244509509183150587490940003375003465378469677029870595275711649940785789761257364149136692607998971669180668381348564445237942722865665701781904637306013971644982040332465345712068200940594039834405819551622164775176 (-1123502038328684929521/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_18 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 1607700606749403235921497189334944458598877208515570431113853684388945439948578099744203132884152667994975259639090097747080264446792457808449604074001892127830615358721576996078333577577267918549409077363484525426713915826304948695587986214457605 (-1118391204054783641961/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_19 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 412933412416884468887776339875331156164980503858105351561281021389747876270159616240363354264124203001296176128706000339723636312985113759475528040266123654579316528612028102204995514446207942338639332472661750314809722101649797578824693123117317 (-2257699404191582112021/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_20 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 157151869060418234676014189502397897366472108843473779413311198060147466067052663124929305416930698645271680887468933624202224804993319875546027913529317484342057166408680949975666755878167317244917076917769197053921477108835343825224128575521030 (-1120232101583056182987/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_21 : ReplayLeaf 89 10 := (decodeReplayLeaf 16 33832880824659878886321970433540314695581128920018762485794513415092987597896082601148856220221348600191792461163250142043585986698446631133489047744875550533849726345347858610380935516051339078965933033980371980209865022095399863264795754033282 (-137400743728111345521/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p6_3_22 : ReplayLeaf 89 10 := (decodeReplayLeaf 11 1014549870849026174860194754874381461340583407856419635073958518742938317789272852765896246976903073842432560707229523103101652566769632010597625921420926559296932512005 (-34419521992800504807/7812500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p6_3 : ChartTree 89 10 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_4)
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_5)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_6))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_7))
          (.split 2 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_8)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_9))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_10))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_11)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_12)
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_14))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_15))
          (.split 2 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_16)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_17))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_18))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_19))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_20)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_21)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p6_3_22))))

private theorem support_Hlawka330_advB3Span2Cap64p6_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p6_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_0.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_1.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_2.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_3.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_4.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_5.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_6.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_7_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_7.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p6_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_8_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_8.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_9_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_9.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_10_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_10.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p6_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_11_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_11.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_12_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_12.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_13_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_13.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_14_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_14.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_15_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_15.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p6_3_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_16_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_16.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_17_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_17.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_18_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_18.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p6_3_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_19_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_19.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_20_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_20.Valid model_Hlawka330_advB3Span2Cap64p6_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_21_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_21.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p6_3_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p6_3_22_valid : leaf_Hlawka330_advB3Span2Cap64p6_3_22.Valid model_Hlawka330_advB3Span2Cap64p6_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p6_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p6_3_22 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p6_3 : tree_Hlawka330_advB3Span2Cap64p6_3.Valid model_Hlawka330_advB3Span2Cap64p6_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p6_3_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_3_2_valid,leaf_Hlawka330_advB3Span2Cap64p6_3_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_3_4_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_3_5_valid,leaf_Hlawka330_advB3Span2Cap64p6_3_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_3_7_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_3_8_valid,leaf_Hlawka330_advB3Span2Cap64p6_3_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_3_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_3_11_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_3_12_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_3_13_valid,leaf_Hlawka330_advB3Span2Cap64p6_3_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_3_15_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p6_3_16_valid,leaf_Hlawka330_advB3Span2Cap64p6_3_17_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_3_18_valid⟩,leaf_Hlawka330_advB3Span2Cap64p6_3_19_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p6_3_20_valid,⟨leaf_Hlawka330_advB3Span2Cap64p6_3_21_valid,leaf_Hlawka330_advB3Span2Cap64p6_3_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p6_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p6_3.orders model_Hlawka330_advB3Span2Cap64p6_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p6_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p6_3.orders model_Hlawka330_advB3Span2Cap64p6_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p6_3.orders model_Hlawka330_advB3Span2Cap64p6_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p6_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_3_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_3_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p6_2_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p6_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p6_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p6_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p6_3.signs i (model_Hlawka330_advB3Span2Cap64p6_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p6_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p6_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p6_3 valid_Hlawka330_advB3Span2Cap64p6_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![false,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p6_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p6_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p6_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p6_3 p ha hb X h

#print axioms solution
