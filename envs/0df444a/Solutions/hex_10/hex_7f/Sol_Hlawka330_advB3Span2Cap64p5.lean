-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:27:28.37608+00:00
-- url     : https://prove2.me/submissions/42de4618-016a-4eab-8c31-d6daa7715bb8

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
private def cap_Hlawka330_advB3Span2Cap64p5_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_0_valid : cap_Hlawka330_advB3Span2Cap64p5_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p5_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_1_valid : cap_Hlawka330_advB3Span2Cap64p5_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p5_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_2_valid : cap_Hlawka330_advB3Span2Cap64p5_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p5_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_3_valid : cap_Hlawka330_advB3Span2Cap64p5_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p5_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_4_valid : cap_Hlawka330_advB3Span2Cap64p5_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p5_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_5_valid : cap_Hlawka330_advB3Span2Cap64p5_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p5_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3641922310739/5000000000000:ℚ),(26596373/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_6_valid : cap_Hlawka330_advB3Span2Cap64p5_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p5_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2911807585739/5000000000000:ℚ),(4882503/10000000:ℚ),(2098269/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_7_valid : cap_Hlawka330_advB3Span2Cap64p5_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p5_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p5_0_8_valid : cap_Hlawka330_advB3Span2Cap64p5_0_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p5_0_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p5_0 : ChartReplay 64 74 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 31952065130337451294386976919395324747397320572663527676680163943796148138858550666185451923326659182450808067991289364602593836923018626356095834188497892514218386135775119311000113930644754125491748761485256779418180268336285362380564828399044157412977428753474063755381435138587357465182492474101746563828062232602985489452959586915109729816113557043183208106824326473386361478406866286587587342173760993287251238766291836894193563822645351066946097713933454113767594687266897036414788009216398437899280389109897723884414521388437997922154155124319212260851477288168901571958588580542904686866092185947528459835078414895352934518227965145493100941627154115211710695564243967239783243784066817918229211327867567899538534961917207470537188661085536011097788852819805314521422842173323109742171392567868461242433970867225263321937331693277479424359318831463021033103029287803373986111603778851274439155995945094279462029949997653438572076476435328418695210008354234462606800906252809052991434130384872067183237180445454255745997654346804415319100149954465199989686970083004729524418076334960439215227157200654451443885703732768654667914143627182439971817426311408029554310165000143530247982636792372130110810056794360670357469043030685127416983868702599788698310118880273569573688860839380733735599416499087086578688644523204377294579232971651059514840165233948141603566457298587221622845886988195772822449447688913155700663934313304261312699584313593865248908281942647270435557252225854435937497520130360349704436411876059055986631072043799278412606597154599881792510497994177839811148429604380512843067552884918840883664953470567570575025143734205837863814925525275436376104943949143937252694245012061155439082430699685653806477912961527039856194260169149054412806280048810152176641264708051928376842808111266616547453495563873672416938109734909191566427398295057677391039438633631347992393787718584613515673842447 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p5_0_0,cap_Hlawka330_advB3Span2Cap64p5_0_1,cap_Hlawka330_advB3Span2Cap64p5_0_2,cap_Hlawka330_advB3Span2Cap64p5_0_3,cap_Hlawka330_advB3Span2Cap64p5_0_4,cap_Hlawka330_advB3Span2Cap64p5_0_5,cap_Hlawka330_advB3Span2Cap64p5_0_6,cap_Hlawka330_advB3Span2Cap64p5_0_7,cap_Hlawka330_advB3Span2Cap64p5_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p5_0_0 : ReplayLeaf 74 9 := (decodeReplayLeaf 11 1555916975299863781437240944525346145325877256752791752068223952023748927344034068396183077674742264460166255816256789348644023653465235721443078115573639923662337310976 (-1102909885234779997689/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_1 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3435371507404695222687283521251205167248696081845737069419522592727346771831921683998332176332475833284074759566676347915015860367392619166975265872660834731921260448271013075314834999622793053254018867189373564460889976619507980757892136245887233 (-222932924685271311/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_2 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3385638981305796200243815938329067780934453481878921159914686762031601858786974888096549638548251001134102364921109628046534362618104497676833802298999232006811963391193207500476973918587408115447043246367788240144854710138744264532991621462982912 (-555495347267331891/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_3 : ReplayLeaf 74 9 := (decodeReplayLeaf 13 30395883621165729526030649513569424208528993485584275825093560176879541535278371835877783857667179509177182992543815276016741392347417417830464094203641323960326529780792689133595036210730958133887233 (-112454037092286326439/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_4 : ReplayLeaf 74 9 := (decodeReplayLeaf 15 98373276488459506314561872116631758653172222375005652034255456202786142410014456018479220263979890334382247222763572955854442159446576833151399197225864154309155733687037001785306351449281553708191319146921063533599375578935668995 (-113149075825577199837/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_5 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3065234219791486588020147424313899776362844008057660104149508497737111977243849438051717523308545772979365917700790150357091150207644380425476303972909445182969973722200330302976713791020293050834571209613484261034937205740723177717384805388103936 (-89862538799515236849/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_6 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 461197099961490651307359923723307642313380833745660489123586895045726373807099965150199303270485572895577512286947759652271233133831459564873017491536045953094321781390177526684804639088468216508005021901372940194720204637429610111713379223458049 (-447786857246068351017/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_7 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1050241316225644282058334906911522749911613986619177441352544192297184100504680680844095391296717906315290821715136426824857874647301624429096134185364349917474048369718944716457538459794969409582627557645121240725259438897019563786929197291344129 (-1125426635648200489389/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_8 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 496233739001224272995970006031672245598429326926959828289172496153834787143400576284974916998201178182885329627042841435347702134395295049245862528980756411502166543202205159276493158894074861072371739384141804094153452141036495052441671443644673 (-2171839774588967947773/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_9 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 544241593585831285321865341595694669991541431064948708173468589747518136557236743800934174378699220297293625970715595508470168343366027011399962421584488127826281929634906929726323121115846756022301043202709800675354708201711285659767061873520771 (-1043741306999491573401/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_10 : ReplayLeaf 74 9 := (decodeReplayLeaf 15 689048644158291176102003590146782732586618283907690320512044083284086620592939671177564681227912377573993239096266997677964804943616469602365372028677427372873226516780166004708500973342019059264490517165138382987063839355674128513 (-226299184618233103053/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_11 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3401345932100278008891986798715809360180641387614677429012239953836644895612561434683796672334605129358392000017004552309865033946065705188567402159609030594125463496193314845509169001153802986464602293593129734157503193738519378638461462878585093 (-2242139733057257493/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_12 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 379667209349874372665062881891926188141514991652837327620089462734130747598958301670409965328109086221839855197933503082885301163335505553333452669703576877003201341045577431456873355220575715397162500975973188442026720125694140827671825942114566 (-2238948015815092780671/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_13 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 969699281533486742867382537552900999878768166393328401253932607007750730143047764943068694776364049213751484467975619822126784224097995189429102200217914264334138309904549038037690791440869498107418530465223190835736639373329375361588519820140673 (-562722605990608750743/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_14 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 808245580145980269088416585438210776686251479858855966388248931686616576036455750076503151464213545386777899751340552595155975002860956574775137474478648910168034227713190756004629840460622319578210424072556114525514241324671137402635997384220933 (-434249417449624139469/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_15 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 413078233355349132873369254502166936850421872383880129344663123856957344512020405795363540504112620936994099755266570076657227647908906979372282203572482414509428184349554288084461807210829311787069465467437992476056483222368291820772543928090885 (-1043882077898624077179/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_16 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 422660065907672092341177019017103307353998385499167247499511171550608909598822679319303569288179725358247178470048383010546932235823265674804151147056528810495953218183919485762277810462471758949898571194991384668381760212986545056744765444571400 (-1124816106344006027337/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_17 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 1071516033024649983302430535133159547624342556050296574730659327006784159822925559342157937912901366472833030282488144049604813105561527832873789848314612486076863180077721928848435217624870726137105285561838874961494412920041051339488898462691458 (-552820634264662794027/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_0_18 : ReplayLeaf 74 9 := (decodeReplayLeaf 11 795873797045792760665489726462901356763616738103433184333161113646255649613733843126851644678720706018477457391830604132641342386003925762973867837435409357416566849797 (-140220309341022137703/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p5_0 : ChartTree 74 9 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_4)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_5)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_6)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_7))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_8))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_9)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_10)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_11)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_12)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_13))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_14))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_15))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_16)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_17)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_0_18))))

private theorem support_Hlawka330_advB3Span2Cap64p5_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p5_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_0.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_1.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_2.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_3.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_4.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_5.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_6.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_7.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p5_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_8.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_9.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p5_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_10.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_11.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_12.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_13.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_14.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_15.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p5_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_16.Valid model_Hlawka330_advB3Span2Cap64p5_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_17_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_17.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_0_18_valid : leaf_Hlawka330_advB3Span2Cap64p5_0_18.Valid model_Hlawka330_advB3Span2Cap64p5_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_0_18 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p5_0 : tree_Hlawka330_advB3Span2Cap64p5_0.Valid model_Hlawka330_advB3Span2Cap64p5_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p5_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p5_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_0_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p5_0_5_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_0_6_valid,leaf_Hlawka330_advB3Span2Cap64p5_0_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_0_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_0_9_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_0_10_valid,⟨leaf_Hlawka330_advB3Span2Cap64p5_0_11_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_0_12_valid,leaf_Hlawka330_advB3Span2Cap64p5_0_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_0_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_0_15_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_0_16_valid,⟨leaf_Hlawka330_advB3Span2Cap64p5_0_17_valid,leaf_Hlawka330_advB3Span2Cap64p5_0_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p5_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p5_0.orders model_Hlawka330_advB3Span2Cap64p5_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p5_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p5_0.orders model_Hlawka330_advB3Span2Cap64p5_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p5_0.orders model_Hlawka330_advB3Span2Cap64p5_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p5_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_8_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p5_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p5_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p5_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p5_0.signs i (model_Hlawka330_advB3Span2Cap64p5_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p5_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p5_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p5_0 valid_Hlawka330_advB3Span2Cap64p5_0
private def model_Hlawka330_advB3Span2Cap64p5_1 : ChartReplay 64 73 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 406689058395529392047484527143235982244780605174705468595752024795498833226981647414529972222706232846011090772112173042226844744234305855015103318512078603541387599522888138019632909378541417267296439244771033669490029725664217133253401312828552122635392694763334631209578458388685287051015371829310127252733570600632542945482798214754066587233442672270399191371304620730247629374961458788766974058433672105408238972869439605177823361773048302102943558620432221428614184597777990365392457922339648398763364302261680874927093097595118795382952925289294521219864765696513527741104647371075342239135152096512036560687286767837409647634464941278073223891011945509164897363440215802413511797222384111348256249901823530287115118652742334436322829352917638088060595444238440768495492720808773584512327076234771240933622598363987354169666064775022556334444984467622780739046300163821788827567999194206145484230221755841394050470438924368954254038112316547742423516325906561489521832170122959248077565242977239149756097618798681139119447187038756821640895126235548678693900192615311403660519117887839449456566786401440000876096304475961973090883102270921535598619462091076248600569978668902519003789951845255177729505510276751028818599513871034502986996404244677969346590169158143963223716450410268603699889672102328048946508060334152995631795977048588232143455313223044189754356833612890263501538209296968350133035817338663552827585168022657633554154055223712546184703114828044096541369334937402529440220359988102202110814066425044660140376779257609766624730013374862303316748511800227946590268702801910692683297027318655561779255406983521494164257788740711345039622758769508711896384697549007091794958310184505626865659445686963532343858597378480802103005625370995258476143544154004206423244418535858725735373229482056132582637332085618457159217027023338807153974854515796075744112651975243023719 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p5_0_0,cap_Hlawka330_advB3Span2Cap64p5_0_1,cap_Hlawka330_advB3Span2Cap64p5_0_3,cap_Hlawka330_advB3Span2Cap64p5_0_4,cap_Hlawka330_advB3Span2Cap64p5_0_5,cap_Hlawka330_advB3Span2Cap64p5_0_2,cap_Hlawka330_advB3Span2Cap64p5_0_6,cap_Hlawka330_advB3Span2Cap64p5_0_7,cap_Hlawka330_advB3Span2Cap64p5_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p5_1_0 : ReplayLeaf 73 9 := (decodeReplayLeaf 11 927382164531031163720253861197586483358981518791053760294077300425074920787576263516426929171596155975778524125847963662666619768114608334906025191876975820780717703424 (-109997569958046736929/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_1 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1899820328259652102284979208546600670354335875794316258448516790386028769159532710494668878839109157983812673887927013892862671057233991193873310034044904706661716786176081677515823031935560746775955755793905017717313324167842019245317812078477568 (-565724128243074007929/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_2 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1780151765362718787000391669588979604253810709814982010203198511322711970545456818179459877253382348750068722535113639049737557646321579934152586998152307096447270645242478564593072942716507362118937779507950386054849660266394941025882581891010690 (-141262590234825963639/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_3 : ReplayLeaf 73 9 := (decodeReplayLeaf 11 656398527641869750451716563934177611514264559159503188047255321977172051130694743554855305589636234404186983754668777294596283927078260233326551765045950256049900454145 (-560646765188610104559/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_4 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 445146069203499835472271234883451218135874647090078070546890022984235362438977740248334663190944291514186948957707505093648017413291466577493459520588227264894657208881611966163108957269957435140003748882574154776308790730884042082189950545617154 (-113163090329311918947/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_5 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1887351245457892400407027290601709207336087894179181982354445943086578381744653339302979211224560516207514197697389055473626964898233446729034443684651192537619230295783956618284750392230913244158370689201014195288638724500058639691524162972733696 (-2254262091935789168403/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_6 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 685826331060826883494889427743682915475200587966305973005717817011669177150887497525318309830204538773153905636841453625524269342778802851781540568779352402294515198619655165564994727704583396617517630442984747771644105859307689705640335131992321 (-1119362742471669220581/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_7 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1325005394325950742821159652250160572690336480499418767335516754455317530513738627139418130898672290491224833253785951002143494955122818471251493106110081671839190471447195820108521548475495255609901631340794168917880410028519026895810485017698561 (-562883147611229439363/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_8 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1293479673260579307469985563865914953011768439322558588023745636848411000015086260913094156137318593233285069986003385240633030488376495437300973481683682864782528238902369309467142239606636571747376757745039975059531037719875432615460568568406273 (-1120967509380540812583/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_9 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 59978608213814652920930879638927868846482170488828880986925862990886799420737730379398989692800349153581963793579273798236817190113252388237263600672719718583706264520662262648462336779118841555204429446850811486775502380394268565509008820355202 (-138615403109955357459/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_10 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 442492902726360543208057602183887654209520569906515584608863613961366220433313384789012095862633841880364869021418699887011668671003699708738333722992576904940787669098280502283856298314042923656962229767400622123871995715195762331846316980510849 (-56581919690210289339/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_11 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1686543912670921666328863576301307823276000883573051318503218792329650165646202367062669507591043650701993828260828562388788676766526308504455933080508894903663795661344761910203334299838656565290958329433015047583405828099853650692096737848295684 (-2252739252945503640291/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_12 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 794940000143002196389530937523985152794285213244633731107086945726839404333500725909557601468278368294985392474175148058842058002367501749391189023654804840645729748128173869301594939311745719387722018937053259364704055488355092786683334330835206 (-2238828426101377100379/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_13 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1433241750665437210722981333394579866117257016086303862830147221051853201945999149460711978082553726924197654778823856690504067187432525127241400424135179070647777084475998987574576050816770393682783569039952198160162759258274844409382294667972737 (-281436916662099597153/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_14 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 1106657719338632651313834012878435959145813932637899682397141136148272059184360424879420194047156527697761970635444102859300558067737490287346465946600082318942780632285236658142463825947265369444187438036029883403567923927677372859351455222350084 (-2241639122328319647471/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_15 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 60899601660424699079137363974140787565927591056455669002123884018092033651356433703073862881723631747928481530134447886840680392057238030655791620098865643134014571127345180744213741733784338189770431302976532812288128085696794591558401125794052 (-138616010161490641917/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_16 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 243346061814764786318613529541252895213597529166637315517647704445526289673262362217037225662859067005017470371677540984996621006178401343088780320157099361338667439849790345260511676365343138102720287119668340285460857317888777246701755102146690 (-224975310905767963071/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_17 : ReplayLeaf 73 9 := (decodeReplayLeaf 16 992393764468067675476326965181951941393821429343994491824576315508979867645367091704633488914466744852463313853949606390239112160790874187883063111967446077900661682706561282948246455724536617100022083528342166998290613202432214865257707485589764 (-221066783798737455669/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_1_18 : ReplayLeaf 73 9 := (decodeReplayLeaf 11 966383543697412021381465598354774785153382152224985840173722531411168085958388097616764232384371579337569462940793363422494111304724215367781162900928922160328206156036 (-1121882320343401657143/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p5_1 : ChartTree 73 9 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_4)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_5)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_6)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_7))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_8))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_9)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_10)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_11)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_12)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_13))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_14))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_15))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_16)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_17)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_1_18))))

private theorem support_Hlawka330_advB3Span2Cap64p5_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p5_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_0.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_1.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p5_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_2.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_3.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p5_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_4.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_5.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_6.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_7.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p5_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_8.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_9.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p5_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_10.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_11.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_12_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_12.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_13_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_13.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_14_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_14.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_15_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_15.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p5_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_16_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_16.Valid model_Hlawka330_advB3Span2Cap64p5_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_17_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_17.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_1_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_1_18_valid : leaf_Hlawka330_advB3Span2Cap64p5_1_18.Valid model_Hlawka330_advB3Span2Cap64p5_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p5_1_18 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p5_1 : tree_Hlawka330_advB3Span2Cap64p5_1.Valid model_Hlawka330_advB3Span2Cap64p5_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p5_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p5_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_1_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p5_1_5_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_1_6_valid,leaf_Hlawka330_advB3Span2Cap64p5_1_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_1_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_1_9_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_1_10_valid,⟨leaf_Hlawka330_advB3Span2Cap64p5_1_11_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_1_12_valid,leaf_Hlawka330_advB3Span2Cap64p5_1_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_1_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_1_15_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_1_16_valid,⟨leaf_Hlawka330_advB3Span2Cap64p5_1_17_valid,leaf_Hlawka330_advB3Span2Cap64p5_1_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p5_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p5_1.orders model_Hlawka330_advB3Span2Cap64p5_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p5_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p5_1.orders model_Hlawka330_advB3Span2Cap64p5_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p5_1.orders model_Hlawka330_advB3Span2Cap64p5_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p5_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_8_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p5_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p5_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p5_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p5_1.signs i (model_Hlawka330_advB3Span2Cap64p5_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p5_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p5_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p5_1 valid_Hlawka330_advB3Span2Cap64p5_1
private def model_Hlawka330_advB3Span2Cap64p5_2 : ChartReplay 64 90 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 38850822859633357465155970971045460446653521487059782981232399566070540972272419558997528717657011977905748361609137644717327086992674140565932070077699872650652132406837998084326044719484610540025822492731647875904068976840936951226020705435685799763218168240098970589756565655528978269533482492107516968362696784442430755542152573415339914818420232137392699758752437990677167927555232805608882002352260877758857677240834479060517841350286964362557694828421354545670867726746468178137421422854168289165666961544785990542457864742427435078429008344727961086197771622741219980788478273183728958314526920574286909935616749658938241503744084126233255921662423827141955733019979023410111854191539456417350911437408896671360205735271194604009226215590912339565326255510274858944653426508480392666435113315697060632254478711821275931809864709169181379456944233279712486783588754702281097497385712451854567541743135653570067229734507634064036178305746561562495930458314444333274863286875805250280526076458930946803241952351609366439010101251386432630917120496989086097647073954231361927489325815066230280802516063551529259253134183335162385896518135545329716725973681314759965963254850607588644247969652928376681056301894252463407885596614097602415550401492366693554827333244670324715533710326070560005457910972317950721251923282691090268612657115174111701259803186176353343483993306451747755026232346646726984907112384509651143563346398028403917636283154026825211043804475276358350282406252548174707215017885009226025706723123138843519474818535502929655226468592230158070405963807173530059274794215504976431554220994996242146215640602692731502417169741835583187254353136192354094653779091131035044915771462356120180709590028294002090135638239365449386530322118780566228980304842985631646113820172256613922990153951137818328476578306830662208623859747177091067566633139789266782423093292581897577797977553376341712467616518361404394031886712812885274703332469060981675251054919953020185109637671185272393691023154425840176090531620751124043076845965057247997506736443568078543583794968264430777572126359296159809365899019696378398792692775567671562595744446224685934370590879606075017219025549800758878702475690468915585653905949844953097308110839327983847886785276407808090768225735055787566387725565555478700789032741774908190447737710 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p5_0_0,cap_Hlawka330_advB3Span2Cap64p5_0_2,cap_Hlawka330_advB3Span2Cap64p5_0_1,cap_Hlawka330_advB3Span2Cap64p5_0_3,cap_Hlawka330_advB3Span2Cap64p5_0_4,cap_Hlawka330_advB3Span2Cap64p5_0_5,cap_Hlawka330_advB3Span2Cap64p5_0_6,cap_Hlawka330_advB3Span2Cap64p5_0_7,cap_Hlawka330_advB3Span2Cap64p5_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p5_2_0 : ReplayLeaf 90 9 := (decodeReplayLeaf 11 1228906944895806375429002649427047766755886932314338279430135549972798601609324003684859954117106488343613212645080828946948817028242951432554725717001363684612614619392 (-220593892513624388937/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_1 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1801591645753594751121365713829955073255847000820088177041554399907783354202501275469961883871606667936837235072729263349497142798666655124330506120766189180846483844679233868758981104303492940347266063729455652446133665458674210874589397065367810 (-564126795000423225021/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_2 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1822640822173793974901156407637820828862740289078653945746815124467949709736037032562910432520589929234412486578314551664838710046357380845159057518547704670434785089729741590273512295371462708625239055995539120055395629020453000179728444155936898 (-1128067684817408746851/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_3 : ReplayLeaf 90 9 := (decodeReplayLeaf 12 4514544738969789953916154039193819196875452082175190600950244939517184466117653119727880374148644720812270517278255217063153853373519230627180951638255636386534023009528736553483534466 (-560761983084613617183/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_4 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 445743455574663869910750029655455725690860785345136387591489464731116198605358821074732742880534886912949927508713202088312112250545000815814519450098030560006882526784908200453705378705516200669527316087069480808332958910603238294438033344131331 (-141446149093823582049/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_5 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 2810266538852870770881163825561881386111871233427875309408258667297426771157770946588167994829906008234709927754304093094928256301024411065648394153450024147798613479917488321051238621049472439978603497425383282751391066158341238253303475670380800 (-140812343962608755109/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_6 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 2051764399188617042128361359314211679592658936390368283096904690953295660586234083632127090354179161586986763977789173835134672983606042636739051911371136490214342530158997849821401692648670374892586938258447471085708423040066153317268648401129728 (-448789283807344882377/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_7 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 2550419772775377585970227154098406285018520332348833402611119688121418435205823524276972327504849298048464330540802447152132249138886169000685442123229433058594276191747347902835035035700370889003994854591924565671654003403008279652051786203840768 (-1116731975696993132253/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_8 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1411489567567333951748364145801851328193771020942079900801552865440239078926694335869921183940301701549745688042681001128657825037447693500602524603431579487061589874109317285815574315043755982683047039066655231552735509190712450456577424240533760 (-4490885388266424753/1000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_9 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1294722502591301376009242885312455956276932785355509146570474700325306790994289387291542618344631495982988488499021125973822956284187464022468447858411378009792966967386781609316303555977301563001549447443050899833298026413665888721600945336250626 (-2237632679612397858549/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_10 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1927073466983293285267523981314092564113020439738693808177619042576362327817929459007131193113713389251368310030341820244740296007452498463891544308953181293554183233260668680009724480810937878339614972653752356538377324568562532763583422971076866 (-2247793955938970464107/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_11 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 568535879045676078008715356368345000111739154022701638204825334569218201931855519362327815305822171465451107794296464219619808516961252374395086483588537487506046946715216604456838272973370797237579292905717249266451691244703216784458105540804866 (-1123245401727680848677/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_12 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 489549653611683968437936471816198568198990882119707675779921142794385020753896231930877975051975165038794336158841338342773052960608649854770370547078808408437673053760521470306264666227257553597979136372050636735529768740600838969452037815505154 (-2255312270882366828001/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_13 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 495678704940481438785718705958516968342505492069201493882241951581112894529571564791777364073910090463300113336639395998765388758673586977760283906682694228276048004278603302329181261987764918528862181452622337246471681165529471674723871336317057 (-9052559073698324211/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_14 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 2865749576226844032421056285779182895397683140382864543230111696027942833135160296503904482271799962466854155966355433391891197081098370113523244671689063344597614002238606824508298220609236647678654704611957634886036706243790134897325285849551109 (-45058433283178195359/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_15 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 2038033342561572087779296162027665640662542048663320908445645143290509328921490491496440243030445595890109576684112413863578873086437694365929525578813655875449207440938195367932455170742702053064295839191775931774912086580529579452523664302977285 (-1121087963819577676809/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_16 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 2571540838726180872085957462202350478274864789451064223293339991119490562668924308797730688120135579757676309298076497453594009659160015093145381426402731872833797282931435927099354562054591799300434749635565455143678413123357172122251821740810501 (-2233889296115544111/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_17 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1342790812103637887683801743412085057800975653332251340911012209607771269838605135845888315435130123364172665910841096796301468319211132930061204465911263232273515747352471932464401173224856511426343287056653078773796462964092204872242946072678661 (-1122774429021174595437/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_18 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1170795136179336846021208470603258713584766654901118867368658351618574151627113979488848012395280959163038147177985985256046478157759697160779537462849185531795110038524617768514594988439938532156450131723023757318585182528972510585106554529067270 (-223811653886750315133/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_19 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1535320430098541214399006373803935890487405376847969492990948730776140731025544263004777882967365652478298385715296199846307292723209220962755044612455420819974866698998982950588860795911585752967497630205181113620779930434274217195261421992358017 (-1123769310368340770679/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_20 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 697361475091081484691704354102728833873957877620409350284489496910630912969143885761917163981554983909652549802449090748037545089124247350380322317069716141113062116427038720401848503171663308905312947367522718786939761271734090507491047899373829 (-449443435327658422797/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_21 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 459822342923337055244537055017907086647656475148395386650320362674656936318409439597365465227591247058619633015009706756708482205584338121928726114699209033588420410584539949563824566323099523276038641256152531346616739005678685789332379995021573 (-140950049349324336723/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_22 : ReplayLeaf 90 9 := (decodeReplayLeaf 15 549790850564686253755434900750615384220499368370547490556695926147749923855011626199217835081010992878443080251638979168093395196995261677023012066491584579809726837050255504124853879042547376757460920511011977272092463989258035464 (-1123421405145954286287/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_23 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 227340535045892688938511900856969767771077354799461069271352954443167493166726289402425778912097292185071823837032715989923967250847176291532543300487529072091359978971596646080613497805356780726537506501294136400941242140501424112578526914474114 (-1107313225915766501889/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p5_2_24 : ReplayLeaf 90 9 := (decodeReplayLeaf 11 1238540075541319151972731484749695143059739520074480536173459792252380521892646534532314246428150762157771503869282469972888837538392607542630502822257280292716574376197 (-111897340418191953579/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p5_2 : ChartTree 90 9 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_4)
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_5)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_6))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_7)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_8)))
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_9)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_10))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_11))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_12)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_13)
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_15))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_16)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_17)))
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_18)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_19))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_20))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_21))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_22)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_23)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p5_2_24))))

private theorem support_Hlawka330_advB3Span2Cap64p5_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p5_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_0.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_1.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_2.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_3.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_4.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_5.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_6.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_7.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_8.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_9.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_10.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_11.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_12.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p5_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_13.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_14.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_15.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_16.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_17.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_18.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_19.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_20_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_20.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_21_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_21.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p5_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_22_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_22.Valid model_Hlawka330_advB3Span2Cap64p5_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_23_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_23.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p5_2_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p5_2_24_valid : leaf_Hlawka330_advB3Span2Cap64p5_2_24.Valid model_Hlawka330_advB3Span2Cap64p5_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p5_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p5_2_24 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p5_2 : tree_Hlawka330_advB3Span2Cap64p5_2.Valid model_Hlawka330_advB3Span2Cap64p5_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_2_2_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_2_4_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_2_5_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_6_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_2_7_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_8_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_2_9_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_2_11_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_2_12_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_2_13_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_2_14_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_15_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_2_16_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_17_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p5_2_18_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_19_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_2_20_valid⟩,leaf_Hlawka330_advB3Span2Cap64p5_2_21_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p5_2_22_valid,⟨leaf_Hlawka330_advB3Span2Cap64p5_2_23_valid,leaf_Hlawka330_advB3Span2Cap64p5_2_24_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p5_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p5_2.orders model_Hlawka330_advB3Span2Cap64p5_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p5_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p5_2.orders model_Hlawka330_advB3Span2Cap64p5_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p5_2.orders model_Hlawka330_advB3Span2Cap64p5_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p5_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p5_0_8_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p5_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p5_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p5_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p5_2.signs i (model_Hlawka330_advB3Span2Cap64p5_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p5_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p5_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p5_2 valid_Hlawka330_advB3Span2Cap64p5_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![true,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p5_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p5_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p5_2 p ha hb X h

#print axioms solution
