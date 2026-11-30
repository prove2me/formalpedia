-- Prove2me | solution 1 for Hlawka350.advB4Span17p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:30:41.651818+00:00
-- url     : https://prove2.me/submissions/e5f27b50-1570-4501-9f19-9b7845853d95

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span17N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerB4Span17N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span17N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span17N64 : supportGridAdverse375BLowerB4Span17N64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span17_48_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_48_0_valid : cap_adv350B4Span17_48_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_48_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_48_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_48_1_valid : cap_adv350B4Span17_48_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_48_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_48_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_48_2_valid : cap_adv350B4Span17_48_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_48_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_48_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_48_3_valid : cap_adv350B4Span17_48_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_48_3) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_48_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_48_4_valid : cap_adv350B4Span17_48_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_48_4) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_48_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_48_5_valid : cap_adv350B4Span17_48_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_48_5) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_48_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_48_6_valid : cap_adv350B4Span17_48_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_48_6) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_48_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_48_7_valid : cap_adv350B4Span17_48_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_48_7) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_48 : ChartReplay 64 63 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 43922704719979722419433917373844280919361968792844130204270891960971531080301420545328045280285206922161821071605767944398310528423696868984198193176159819283943168382201144179094626425997672514229560645217612537694886386614311197392556575193182320991559023521325135194976164848173338974017586901685979451966710165658660997597861698144666802757036586101574690793792842606124443162798123485235525308653430153052400337283641883302272504639036989522278645268714210196926828792576738942833151481405890019363996844912015712998973302622591685698665668084884466626075040514473739230353111427032536031378295125177809165301768238039644772274168725735501375321124466839960297474999495922644994889105564901979603953046001605281374807609895412500341968643669853979421095442694955045968461314746845867306263571409399156407140730727799270296430597779413321316584270008918148831403476528652145446247214001323873978891414317788235225137747245861029877208043601518741239733121179180505135799351628413632259085806800922365931957881771103846499249182817473235098675327362879491695774126715903741797529060188341061313366030376099371976943421284284177561615886880180185927921374969853255437977983865127591884531195487317674364819924969306676518916297945609711214557528382279240692542240765609405685848134963253028495284950764076617054710634149190865921131841161028835536609623183734987635163188724907216203038421375914784042166913581817228031097716176178943071095623194759526470814396651675300688100321485674026826493474170797345581238757951181578900348120752895179768159335204675429722712670115965324981861543202967420568986439703736463891191194922522 j.val
  caps := ![cap_adv350B4Span17_48_0,cap_adv350B4Span17_48_1,cap_adv350B4Span17_48_2,cap_adv350B4Span17_48_3,cap_adv350B4Span17_48_4,cap_adv350B4Span17_48_5,cap_adv350B4Span17_48_6,cap_adv350B4Span17_48_7]
  extra := asRow 0 0

private def leaf_adv350B4Span17_48_0 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 4420925216739548099673476580490093609201739375062022534928912822981678803104617125726676547908565465704344349870902115662333449976239244490894810091391811224066202005158278952527339195609095931358096860265999241197401098406474200879294194749964544 (-10183753180377447/2000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_1 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 4184347867512952364571153138502765635536726530737955535521273009302736604453017710083165732679440541098239479538399440056146496193383725274375635167772127829111085914489077245909537402798424167542390414382061791178120412734116515092854182550601984 (-1204848642687981261/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_2 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 4284007959132911790748949836049317675043618499513564557912989247926278289543653234770603046229502306272358436992883997508242257993322125379230243775736732826058798442808790451563823803491700903197851309460780147425484330047252937315714742699188354 (-2467089880612633719/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_3 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3920084766079451147681513611407209891624319390179212788287933648447023282082941621877485048246570279139366693833736178891982907794732798614373959348521095426182524914230233208143041762563452742427015263253437701267016246696969605926996053424505090 (-12446625685119309/2500000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_4 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 4386066816851237300314557178959440156088546269671943982610313091912501998300296774856976299429064172819072784878773205313757606498582736436784298800780846906484069113620074204563498107885502827971412836282902426174374813434974896440829346937209088 (-10103455704912411/2000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_5 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 4155833041480271418416961583618371577676421615421403843954214777609289098713262828265604699283335992975012229647591150090039647189042361476538294990036530309396272914590213847896115155216256316069918740305726584214493808770927782088082717836247169 (-2491637291744395983/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_6 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 4372172107354341473400964330906221921811741262386339710419179414387124317147778785911047915890346802105341895599230692793468440320875368178445993368930592338231118249743490137738528757537508887652686703263913875252862051665496724540779812233363584 (-1258931089685325825969/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_7 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3759195345413327249567455626947419275986648659187258186977791154325816301611362654984715770872127893288044840472854991416217632078378614788381995256528544882746007611755688538506227365384420287483560563876177639480627468583573185147657114077004038 (-2539262598914540101407/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_8 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 4091187657383824647280611178066274624983485565948235897177849987661322128983131743428477817019691443680296832151846774732635229509950378801160092534727131184924522294026479057424269164211463302108809554355130270942313597598952012423752939271782659 (-1246742230231776994101/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_9 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 2868090492090618270199509993935875292385489708304530543119465682573085195842600148526259879796297062034562313268482771438431217495613637663533942801364365951123832969737326565233589363017907676248706851479077842355020203638543732283752323192885510 (-2535453535751115181881/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_10 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3871551206278833304961586656341064841402507409280038694518614074737717708706764037038009538742338238198809641924438045915875062029852771319664028881021970463624959030281627878412935281113582027395672958686044826426257782014010413875775805663949061 (-2523346588912342689957/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_11 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 2515888496298248931718259669369970616851105650564094097111002790358402396949796771577098663500202599778101711779308494175049685216145195301459265745805340905096166049261663964135521528266247300738297279655889891880597145454328313746023571453358341 (-2481929422439497496943/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_48_12 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 2325074980377213451548860872448482891207491391652672017895316719609576665695987965407772220465350515741625638596479271506306944899278838881422927424730217244335459303858977137400975497262023683670026177297782114740828026373035313793866387614359682 (-2506587415386229137993/500000000000000000000:ℚ) true)

private def tree_adv350B4Span17_48 : ChartTree 63 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.leaf leaf_adv350B4Span17_48_0)
              (.leaf leaf_adv350B4Span17_48_1))
            (.leaf leaf_adv350B4Span17_48_2))
          (.leaf leaf_adv350B4Span17_48_3))
        (.split 0 true
          (.leaf leaf_adv350B4Span17_48_4)
          (.leaf leaf_adv350B4Span17_48_5)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B4Span17_48_6)
          (.leaf leaf_adv350B4Span17_48_7))
        (.split 0 true
          (.leaf leaf_adv350B4Span17_48_8)
          (.leaf leaf_adv350B4Span17_48_9))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350B4Span17_48_10)
        (.leaf leaf_adv350B4Span17_48_11))
      (.leaf leaf_adv350B4Span17_48_12))

private theorem support_adv350B4Span17_48 : ∀ j, ((model_adv350B4Span17_48.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_48_0_valid : leaf_adv350B4Span17_48_0.Valid model_adv350B4Span17_48 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B4Span17_48_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_1_valid : leaf_adv350B4Span17_48_1.Valid model_adv350B4Span17_48 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_48_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_2_valid : leaf_adv350B4Span17_48_2.Valid model_adv350B4Span17_48 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B4Span17_48_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_3_valid : leaf_adv350B4Span17_48_3.Valid model_adv350B4Span17_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B4Span17_48_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_4_valid : leaf_adv350B4Span17_48_4.Valid model_adv350B4Span17_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_adv350B4Span17_48_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_5_valid : leaf_adv350B4Span17_48_5.Valid model_adv350B4Span17_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv350B4Span17_48_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_6_valid : leaf_adv350B4Span17_48_6.Valid model_adv350B4Span17_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350B4Span17_48_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_7_valid : leaf_adv350B4Span17_48_7.Valid model_adv350B4Span17_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv350B4Span17_48_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_8_valid : leaf_adv350B4Span17_48_8.Valid model_adv350B4Span17_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350B4Span17_48_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_9_valid : leaf_adv350B4Span17_48_9.Valid model_adv350B4Span17_48 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv350B4Span17_48_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_10_valid : leaf_adv350B4Span17_48_10.Valid model_adv350B4Span17_48 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_adv350B4Span17_48_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_11_valid : leaf_adv350B4Span17_48_11.Valid model_adv350B4Span17_48 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true) leaf_adv350B4Span17_48_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_48_12_valid : leaf_adv350B4Span17_48_12.Valid model_adv350B4Span17_48 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_48) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) leaf_adv350B4Span17_48_12 (by decide +kernel)

private theorem valid_adv350B4Span17_48 : tree_adv350B4Span17_48.Valid model_adv350B4Span17_48 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_48_0_valid,leaf_adv350B4Span17_48_1_valid⟩,leaf_adv350B4Span17_48_2_valid⟩,leaf_adv350B4Span17_48_3_valid⟩,⟨leaf_adv350B4Span17_48_4_valid,leaf_adv350B4Span17_48_5_valid⟩⟩,⟨⟨leaf_adv350B4Span17_48_6_valid,leaf_adv350B4Span17_48_7_valid⟩,⟨leaf_adv350B4Span17_48_8_valid,leaf_adv350B4Span17_48_9_valid⟩⟩⟩,⟨⟨leaf_adv350B4Span17_48_10_valid,leaf_adv350B4Span17_48_11_valid⟩,leaf_adv350B4Span17_48_12_valid⟩⟩

theorem middlePrimal_replay_adv350B4Span17_48 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_48.orders model_adv350B4Span17_48.signs := by
    simpa only [model_adv350B4Span17_48,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_48.orders model_adv350B4Span17_48.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_48.orders model_adv350B4Span17_48.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_48.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_48_0_valid
    · exact cap_adv350B4Span17_48_1_valid
    · exact cap_adv350B4Span17_48_2_valid
    · exact cap_adv350B4Span17_48_3_valid
    · exact cap_adv350B4Span17_48_4_valid
    · exact cap_adv350B4Span17_48_5_valid
    · exact cap_adv350B4Span17_48_6_valid
    · exact cap_adv350B4Span17_48_7_valid
  have hExtra : model_adv350B4Span17_48.extra.eval (chartPoint p X)≤model_adv350B4Span17_48.extra.bound := by
    simp only [model_adv350B4Span17_48,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_48.signs i (model_adv350B4Span17_48.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_48 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_48,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_48 valid_adv350B4Span17_48
private def cap_adv350B4Span17_49_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_49_1_valid : cap_adv350B4Span17_49_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_49_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_49 : ChartReplay 64 20 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 14047696563237700402752959847878883573880254874613614516345967616537211222916544845079219251774775266345458102480705087590429461664814265206251756903730016616895598642019794966308787490198521124170429752751432248724549932264682208540784661172812159666293697351238780458487819749165009532125148817944576770627164642795116559083545849625324703241418126375745579592689382438925592911372741309643911687387892041210535787709560004040539665401071481318073987032021095491469787588222030563563406480000351326451194152689241494 j.val
  caps := ![cap_adv350B4Span17_48_2,cap_adv350B4Span17_49_1,cap_adv350B4Span17_48_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_49_0 : ReplayLeaf 20 3 := (decodeReplayLeaf 16 4420904353147514136996365788533505161286286559888201163357347064746106683804589467667317781501704356556405777834908737705387379430998906809116287301120908744223170412660536764861842900453694491717680057029944051639046495891955904160799051493835008 (-1272963141089118783/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_49_1 : ReplayLeaf 20 3 := (decodeReplayLeaf 16 4275148954973272085587772817642868386526382488275201875382332838109676744850303970784754042540470170455183263590985560361856621982481103819527562803172819119134980043068626468437922532891083358852643129514373214328978362935925093612482046700249216 (-1230994066667064033/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_49_2 : ReplayLeaf 20 3 := (decodeReplayLeaf 16 4333772731332857119978127106556560490115506188692473606629255890830596696761606549153492867560889250728384212660615693712167549526422349982126869186530775058303633089948073631033483285463647060951321977142300729334695587876289349618224441071927810 (-2495748602628975531/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_49 : ChartTree 20 3 :=
  .split 1 false
    (.split 0 false
      (.leaf leaf_adv350B4Span17_49_0)
      (.leaf leaf_adv350B4Span17_49_1))
    (.leaf leaf_adv350B4Span17_49_2)

private theorem support_adv350B4Span17_49 : ∀ j, ((model_adv350B4Span17_49.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_49_0_valid : leaf_adv350B4Span17_49_0.Valid model_adv350B4Span17_49 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_49) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false) leaf_adv350B4Span17_49_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_49_1_valid : leaf_adv350B4Span17_49_1.Valid model_adv350B4Span17_49 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_49) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_49_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_49_2_valid : leaf_adv350B4Span17_49_2.Valid model_adv350B4Span17_49 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_49) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B4Span17_49_2 (by decide +kernel)

private theorem valid_adv350B4Span17_49 : tree_adv350B4Span17_49.Valid model_adv350B4Span17_49 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_49_0_valid,leaf_adv350B4Span17_49_1_valid⟩,leaf_adv350B4Span17_49_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_49 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_49.orders model_adv350B4Span17_49.signs := by
    simpa only [model_adv350B4Span17_49,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_49.orders model_adv350B4Span17_49.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_49.orders model_adv350B4Span17_49.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_49.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_48_2_valid
    · exact cap_adv350B4Span17_49_1_valid
    · exact cap_adv350B4Span17_48_4_valid
  have hExtra : model_adv350B4Span17_49.extra.eval (chartPoint p X)≤model_adv350B4Span17_49.extra.bound := by
    simp only [model_adv350B4Span17_49,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_49.signs i (model_adv350B4Span17_49.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_49 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_49,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_49 valid_adv350B4Span17_49
private def model_adv350B4Span17_50 : ChartReplay 64 32 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 757361498319271581146338650943315401114807378820008832600703056419149740516682459150607742638477420990555604830930238667593094777383733487143319649381330834082753816750640654408255637830572555239819735119077430548630805163872422865434385383480256645681608215545019750891922146347777999763957895872010847491287408264963141796356210655338064538541228003387688122219896248624179431663217214869202523092304178661891433537156560353404070640282501265020460222758319642444544948806707470015637997537607462120878802722969391765078265734412216482888655879963238801011269296650422134313750642705338318969624120048375445059978031280683998998674760596476354601525658753774567048916270431790159293770067209227646450435467997258342651906329755747906746355778953131140185882044054360528598127694930170826994800251786259084126376832360303725973 j.val
  caps := ![cap_adv350B4Span17_48_2,cap_adv350B4Span17_48_5,cap_adv350B4Span17_48_4,cap_adv350B4Span17_48_3,cap_adv350B4Span17_48_6,cap_adv350B4Span17_48_0,cap_adv350B4Span17_48_7]
  extra := asRow 0 0

private def leaf_adv350B4Span17_50_0 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4422927704823922548118284806941489436833906373883757549729906542979635032102395433902152287568847481289039271624811470715127666075981216769455292351720953240122931747375763014453775229986695111398432536382084803014832540672277073521488332360679680 (-2547091510381529883/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_50_1 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4325333629753969055997868365037843141306176546703362162594464917966160454938584021395036357381876497943467236959865134307636450348925637726068825449787729751391681655641414068943592699753001448454397083155245562034814723533734282652509839358042240 (-2490888678426050283/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_50_2 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4298422643520915641442141794950111763319139554029765122854080409765984362160101267872475099703330529666848381534146200442146721379305594131297871571981145437405671419662055552990395937059087021610604318817509446406423387223302035589594583937483267 (-1237695515312426241/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_50_3 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4333529088336743226010223812698714161007608891044774942241161673775039383325051545717782387138367040158930950827484033140441584890469219185334441531002266634384836065114661354386516274166952143335007129655544774621716198008171645690470312672748036 (-24956082802021322829/5000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_50_4 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3111654175298470568118013414334523922473337103911802980919513552027909189091105688797719030518814303441044300377887391610606150710541802363117353343071151088931743419309128643833633592182863986723074943444636254780321371321130260136277917001597444 (-60601607404434509643/12500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_50_5 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3574479468221846228438235326980705901189446417476458260016419567460677075335688884656785367327605482173049775265503115194995062054782252935521955837723166937207756795510520732268080119249435028226002399369461558720901416461103551816430216973750410 (-159046436251765053/31250000000000000:ℚ) true)

private def tree_adv350B4Span17_50 : ChartTree 32 7 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv350B4Span17_50_0)
        (.leaf leaf_adv350B4Span17_50_1))
      (.split 1 true
        (.leaf leaf_adv350B4Span17_50_2)
        (.split 2 false
          (.leaf leaf_adv350B4Span17_50_3)
          (.leaf leaf_adv350B4Span17_50_4))))
    (.leaf leaf_adv350B4Span17_50_5)

private theorem support_adv350B4Span17_50 : ∀ j, ((model_adv350B4Span17_50.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_50_0_valid : leaf_adv350B4Span17_50_0.Valid model_adv350B4Span17_50 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B4Span17_50_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_50_1_valid : leaf_adv350B4Span17_50_1.Valid model_adv350B4Span17_50 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_50_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_50_2_valid : leaf_adv350B4Span17_50_2.Valid model_adv350B4Span17_50 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_50) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv350B4Span17_50_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_50_3_valid : leaf_adv350B4Span17_50_3.Valid model_adv350B4Span17_50 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv350B4Span17_50_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_50_4_valid : leaf_adv350B4Span17_50_4.Valid model_adv350B4Span17_50 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_50) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv350B4Span17_50_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_50_5_valid : leaf_adv350B4Span17_50_5.Valid model_adv350B4Span17_50 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_50) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_50_5 (by decide +kernel)

private theorem valid_adv350B4Span17_50 : tree_adv350B4Span17_50.Valid model_adv350B4Span17_50 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_50_0_valid,leaf_adv350B4Span17_50_1_valid⟩,⟨leaf_adv350B4Span17_50_2_valid,⟨leaf_adv350B4Span17_50_3_valid,leaf_adv350B4Span17_50_4_valid⟩⟩⟩,leaf_adv350B4Span17_50_5_valid⟩

theorem middlePrimal_replay_adv350B4Span17_50 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_50.orders model_adv350B4Span17_50.signs := by
    simpa only [model_adv350B4Span17_50,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_50.orders model_adv350B4Span17_50.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_50.orders model_adv350B4Span17_50.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_50.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_48_2_valid
    · exact cap_adv350B4Span17_48_5_valid
    · exact cap_adv350B4Span17_48_4_valid
    · exact cap_adv350B4Span17_48_3_valid
    · exact cap_adv350B4Span17_48_6_valid
    · exact cap_adv350B4Span17_48_0_valid
    · exact cap_adv350B4Span17_48_7_valid
  have hExtra : model_adv350B4Span17_50.extra.eval (chartPoint p X)≤model_adv350B4Span17_50.extra.bound := by
    simp only [model_adv350B4Span17_50,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_50.signs i (model_adv350B4Span17_50.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_50 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_50,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_50 valid_adv350B4Span17_50
private def model_adv350B4Span17_51 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 5564242397661117929096504170193252982268932640137217692577579362828081143855988773055475725258811970796492854268617418591242926173182136943343016423386751079488591372280070424589010397889683557339325402357246602206354511357619316016101554752833461019312773241859217098686338041724211555796646416357463083112997849385709215408750852575640665259434940510210359336338397730079229722850470427498833864667207791846877361961932054698094744372576590142432696186242185727383 j.val
  caps := ![cap_adv350B4Span17_49_1,cap_adv350B4Span17_48_0,cap_adv350B4Span17_48_3,cap_adv350B4Span17_48_7]
  extra := asRow 0 0

private def leaf_adv350B4Span17_51_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4395528286533660066652684257924232260463281013705827745428123385088272525840538491602970954188802968847631520415978829087310470561999471538361844911827782231742012754065056003752010512265131818322041870245912126639369697713703149551125172337148160 (-2531312639785900233/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_51_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4208191358731431093725378819658056261388207269987113305152986123846122203953919680740683692145592643346702898556808344904323952066687553425008959218243277324333625460443153258396201999637566768964359317218718775378391046538478438680326004915146882 (-2423428336896668133/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_51_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4045247746822146102091135388755449867364760539322264364283583029935015086347220030507990400372941788108926580294986094450601872087754225064576233922736302763740928707363251442659765605168142004102170763871034166030846154056556670899962189360054402 (-145599487901148699/31250000000000000:ℚ) true)

private def tree_adv350B4Span17_51 : ChartTree 18 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv350B4Span17_51_0)
      (.leaf leaf_adv350B4Span17_51_1))
    (.leaf leaf_adv350B4Span17_51_2)

private theorem support_adv350B4Span17_51 : ∀ j, ((model_adv350B4Span17_51.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_51_0_valid : leaf_adv350B4Span17_51_0.Valid model_adv350B4Span17_51 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_51) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv350B4Span17_51_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_51_1_valid : leaf_adv350B4Span17_51_1.Valid model_adv350B4Span17_51 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_51) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_51_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_51_2_valid : leaf_adv350B4Span17_51_2.Valid model_adv350B4Span17_51 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_51) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_51_2 (by decide +kernel)

private theorem valid_adv350B4Span17_51 : tree_adv350B4Span17_51.Valid model_adv350B4Span17_51 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_51_0_valid,leaf_adv350B4Span17_51_1_valid⟩,leaf_adv350B4Span17_51_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_51 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_51.orders model_adv350B4Span17_51.signs := by
    simpa only [model_adv350B4Span17_51,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_51.orders model_adv350B4Span17_51.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_51.orders model_adv350B4Span17_51.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_51.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_49_1_valid
    · exact cap_adv350B4Span17_48_0_valid
    · exact cap_adv350B4Span17_48_3_valid
    · exact cap_adv350B4Span17_48_7_valid
  have hExtra : model_adv350B4Span17_51.extra.eval (chartPoint p X)≤model_adv350B4Span17_51.extra.bound := by
    simp only [model_adv350B4Span17_51,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_51.signs i (model_adv350B4Span17_51.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_51 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_51,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_51 valid_adv350B4Span17_51
private def model_adv350B4Span17_52 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 5929097521714026414578087129255803484666237635916086554737793523425245905753109745320319406269145084298331315526613408102828947193744327276233199742918480146394513591870122830230914101336170228966525411054196426880429913169228543541745915140449186944544889262664060897083260850885940651665241627826235758673614038506928117943710641432740316745071993466830301953635838110142160861506269333807870282478519270536163929109785223992671498822944232642091152652978219814294 j.val
  caps := ![cap_adv350B4Span17_49_1,cap_adv350B4Span17_48_0,cap_adv350B4Span17_48_3,cap_adv350B4Span17_48_7]
  extra := asRow 0 0

private def leaf_adv350B4Span17_52_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4410007593358414136795562523154159295038716290419977545757816730692996382784735506846388024339777226995333730877750946131305162508442338335006386280375791857190570799136788705596310758817288026558442721145472383701468135891738162369887986855792770 (-1587281879341101/312500000000000:ℚ) true)
private def leaf_adv350B4Span17_52_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4213000091108654748733652596352182144855542337037419579101370987654372880317067306567504114641737127393552035121224308602481952693067954448299675892905408102980106493573566229728808552270925856901294421990324064580325554762741916431894018343780482 (-485239515900450357/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_52_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4213005144213342220749169880540013709463707510448729529440885367956686924945536061868861715334585432104098550139123009891704444872205430915470400761598137246198504017464215662002430169498575396039309955737837132555228216085831220565850423125885056 (-2426200509622796517/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_52 : ChartTree 18 4 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv350B4Span17_52_0)
      (.leaf leaf_adv350B4Span17_52_1))
    (.leaf leaf_adv350B4Span17_52_2)

private theorem support_adv350B4Span17_52 : ∀ j, ((model_adv350B4Span17_52.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_52_0_valid : leaf_adv350B4Span17_52_0.Valid model_adv350B4Span17_52 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_52) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv350B4Span17_52_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_52_1_valid : leaf_adv350B4Span17_52_1.Valid model_adv350B4Span17_52 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_52) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_52_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_52_2_valid : leaf_adv350B4Span17_52_2.Valid model_adv350B4Span17_52 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_52) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_52_2 (by decide +kernel)

private theorem valid_adv350B4Span17_52 : tree_adv350B4Span17_52.Valid model_adv350B4Span17_52 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_52_0_valid,leaf_adv350B4Span17_52_1_valid⟩,leaf_adv350B4Span17_52_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_52 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_52.orders model_adv350B4Span17_52.signs := by
    simpa only [model_adv350B4Span17_52,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_52.orders model_adv350B4Span17_52.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_52.orders model_adv350B4Span17_52.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_52.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_49_1_valid
    · exact cap_adv350B4Span17_48_0_valid
    · exact cap_adv350B4Span17_48_3_valid
    · exact cap_adv350B4Span17_48_7_valid
  have hExtra : model_adv350B4Span17_52.extra.eval (chartPoint p X)≤model_adv350B4Span17_52.extra.bound := by
    simp only [model_adv350B4Span17_52,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_52.signs i (model_adv350B4Span17_52.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_52 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_52,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_52 valid_adv350B4Span17_52

private def model_adv350B4Span17_53 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 19314633563504305872622788603475021378133425743579585232120970814931691524637985455799171764306365549975 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B4Span17_53_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 2419808268489837927543141411084263529187147049881751032905296257861942415531490872482058039657056975928572687291313771304500464756082067893613292461189808251361750376449 (-25204490359620129/5000000000000000:ℚ) true)

private def tree_adv350B4Span17_53 : ChartTree 4 0 :=
  .leaf leaf_adv350B4Span17_53_0

private theorem support_adv350B4Span17_53 : ∀ j, ((model_adv350B4Span17_53.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_53_0_valid : leaf_adv350B4Span17_53_0.Valid model_adv350B4Span17_53 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_53) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B4Span17_53_0 (by decide +kernel)

private theorem valid_adv350B4Span17_53 : tree_adv350B4Span17_53.Valid model_adv350B4Span17_53 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B4Span17_53_0_valid

theorem middlePrimal_replay_adv350B4Span17_53 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_53.orders model_adv350B4Span17_53.signs := by
    simpa only [model_adv350B4Span17_53,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_53.orders model_adv350B4Span17_53.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_53.orders model_adv350B4Span17_53.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_53.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B4Span17_53.extra.eval (chartPoint p X)≤model_adv350B4Span17_53.extra.bound := by
    simp only [model_adv350B4Span17_53,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_53.signs i (model_adv350B4Span17_53.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_53 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_53,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_53 valid_adv350B4Span17_53

private def model_adv350B4Span17_54 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 249635787848386866983896397801157930743154753826616804064456242743531105450604 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B4Span17_54_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 4389727426540232072737929461034366117120971190163023967165872087316735286814270260296051173925762572530542190255801498535449776375791583773767253367834525975482829153335163384651257582175592053952148986277589923959811015013197157653330401887268898 (-252797203635298593/50000000000000000:ℚ) true)

private def tree_adv350B4Span17_54 : ChartTree 3 0 :=
  .leaf leaf_adv350B4Span17_54_0

private theorem support_adv350B4Span17_54 : ∀ j, ((model_adv350B4Span17_54.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_54_0_valid : leaf_adv350B4Span17_54_0.Valid model_adv350B4Span17_54 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_54) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B4Span17_54_0 (by decide +kernel)

private theorem valid_adv350B4Span17_54 : tree_adv350B4Span17_54.Valid model_adv350B4Span17_54 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B4Span17_54_0_valid

theorem middlePrimal_replay_adv350B4Span17_54 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_54.orders model_adv350B4Span17_54.signs := by
    simpa only [model_adv350B4Span17_54,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_54.orders model_adv350B4Span17_54.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_54.orders model_adv350B4Span17_54.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_54.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B4Span17_54.extra.eval (chartPoint p X)≤model_adv350B4Span17_54.extra.bound := by
    simp only [model_adv350B4Span17_54,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_54.signs i (model_adv350B4Span17_54.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_54 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_54,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_54 valid_adv350B4Span17_54
private def model_adv350B4Span17_55 : ChartReplay 64 17 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 62416198688147121692809523494633792811320184063044497616705742162191856196208054841715154654591890312445200958588561268145750600180996561576699959876380355716545168730950172116935614255521776512811608401790345437133687146177992975526703665081967871946067873742792981536671420937639288088841430726087396094442972666723528427146516796995439449521854174571679450286829767662161776061573906200384375018911892218978665533467034225485860735842924 j.val
  caps := ![cap_adv350B4Span17_49_1,cap_adv350B4Span17_48_2,cap_adv350B4Span17_48_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_55_0 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4404891871847963576712654510861006590181710253450592407571753240369188593330009669056287140826778337535958645475865717774882182323684064236009417097165888620096059943751788756473403202159146372367792314147819300442721943324758325642390582977806468 (-507340983258741423/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_55_1 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4118386436161679285911051159426609979936441581265180235766552298382810636510296463987986140961434570737296014084251942109850290732462805738695702670647189151693861325166205207354350291847807139093959901136274771377173725805927478034144910351958273 (-1256998037132133109941/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_55_2 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 3516826825651775168608003267679220010383051746282561308253548479919953205061156917135156227777214580862409803428775702933829768263006126074123618078421533770136163171782757304260602111515694375276442220243334469206111061367143459778957539832660226 (-1260021816651469251/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_55 : ChartTree 17 3 :=
  .split 2 false
    (.leaf leaf_adv350B4Span17_55_0)
    (.split 0 false
      (.leaf leaf_adv350B4Span17_55_1)
      (.leaf leaf_adv350B4Span17_55_2))

private theorem support_adv350B4Span17_55 : ∀ j, ((model_adv350B4Span17_55.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_55_0_valid : leaf_adv350B4Span17_55_0.Valid model_adv350B4Span17_55 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_55) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv350B4Span17_55_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_55_1_valid : leaf_adv350B4Span17_55_1.Valid model_adv350B4Span17_55 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_55) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) leaf_adv350B4Span17_55_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_55_2_valid : leaf_adv350B4Span17_55_2.Valid model_adv350B4Span17_55 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_55) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true) leaf_adv350B4Span17_55_2 (by decide +kernel)

private theorem valid_adv350B4Span17_55 : tree_adv350B4Span17_55.Valid model_adv350B4Span17_55 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B4Span17_55_0_valid,⟨leaf_adv350B4Span17_55_1_valid,leaf_adv350B4Span17_55_2_valid⟩⟩

theorem middlePrimal_replay_adv350B4Span17_55 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_55.orders model_adv350B4Span17_55.signs := by
    simpa only [model_adv350B4Span17_55,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_55.orders model_adv350B4Span17_55.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_55.orders model_adv350B4Span17_55.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_55.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_49_1_valid
    · exact cap_adv350B4Span17_48_2_valid
    · exact cap_adv350B4Span17_48_4_valid
  have hExtra : model_adv350B4Span17_55.extra.eval (chartPoint p X)≤model_adv350B4Span17_55.extra.bound := by
    simp only [model_adv350B4Span17_55,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_55.signs i (model_adv350B4Span17_55.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_55 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_55,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_55 valid_adv350B4Span17_55
private def model_adv350B4Span17_56 : ChartReplay 64 21 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 2148974238716150749670973118864753747637467143449783264523219121133306200854535133334397179945917462533008256051453578920056901933007742470167384682750921980915910968372483126815506248112807881523409778078313354309734423013140183386406519221885327078771921588376278288783361023295912366387041806775698346891445823515197306066995336050535067506703326997604100099226651379097422110924754741031269220197990453139950043009394279257343830414923224271175597026007846324290128285650133047931788830685496180931323006202355654336070489363005183476272535 j.val
  caps := ![cap_adv350B4Span17_48_0,cap_adv350B4Span17_48_1,cap_adv350B4Span17_48_4,cap_adv350B4Span17_48_3,cap_adv350B4Span17_48_7]
  extra := asRow 0 0

private def leaf_adv350B4Span17_56_0 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4417174979559680979654056121670658581535445601515150851677025343248989996562317504903315854538094376695732425553083072926685833305100595017606234625964005849772395766856615690959804765088283724765768135761698091491795514103810400280291354221904128 (-6359446399971621/1250000000000000:ℚ) true)
private def leaf_adv350B4Span17_56_1 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4075793660469855143301230562892233315446749774366637105694853345057643458042203736341010093365638404942379030498107830413611550151341124788803502152124278261129796341660660347248951124700089444046187580804544762778315046232064244916878186123419778 (-469436539572008817/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_56_2 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4184198826971604872648508046225591441105437625408991974016786749101452518069258309912773546134968112144619749153944502748199941144145177188837840203796828114444539085794284457392778466367109257015710106151491132860265140917714669408962670092406912 (-2409611465466303699/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_56_3 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4219279954170133820519164788577437619488838926256694755401315084595846471335611165217864713426870138918625540615130834377764668544437127982699217309102956948486189777395174939093418764569756513875081199147209993582586096522661734385633054258737284 (-10026093377633479221/2000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_56_4 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 4352872268892449241171912709403862088767461202160513923353634554052045426411323752916384642550229786625080220616495914801593829485427192923050379183020283753632589568392483631058269024706903456092261525577871960990778185694238723285790051114356870 (-1253373841751652483/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_56 : ChartTree 21 5 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B4Span17_56_0)
          (.leaf leaf_adv350B4Span17_56_1))
        (.leaf leaf_adv350B4Span17_56_2))
      (.leaf leaf_adv350B4Span17_56_3))
    (.leaf leaf_adv350B4Span17_56_4)

private theorem support_adv350B4Span17_56 : ∀ j, ((model_adv350B4Span17_56.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_56_0_valid : leaf_adv350B4Span17_56_0.Valid model_adv350B4Span17_56 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B4Span17_56_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_56_1_valid : leaf_adv350B4Span17_56_1.Valid model_adv350B4Span17_56 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B4Span17_56_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_56_2_valid : leaf_adv350B4Span17_56_2.Valid model_adv350B4Span17_56 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_56) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B4Span17_56_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_56_3_valid : leaf_adv350B4Span17_56_3.Valid model_adv350B4Span17_56 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_56) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_56_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_56_4_valid : leaf_adv350B4Span17_56_4.Valid model_adv350B4Span17_56 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_56) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_56_4 (by decide +kernel)

private theorem valid_adv350B4Span17_56 : tree_adv350B4Span17_56.Valid model_adv350B4Span17_56 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_56_0_valid,leaf_adv350B4Span17_56_1_valid⟩,leaf_adv350B4Span17_56_2_valid⟩,leaf_adv350B4Span17_56_3_valid⟩,leaf_adv350B4Span17_56_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_56 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_56.orders model_adv350B4Span17_56.signs := by
    simpa only [model_adv350B4Span17_56,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_56.orders model_adv350B4Span17_56.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_56.orders model_adv350B4Span17_56.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_56.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_48_0_valid
    · exact cap_adv350B4Span17_48_1_valid
    · exact cap_adv350B4Span17_48_4_valid
    · exact cap_adv350B4Span17_48_3_valid
    · exact cap_adv350B4Span17_48_7_valid
  have hExtra : model_adv350B4Span17_56.extra.eval (chartPoint p X)≤model_adv350B4Span17_56.extra.bound := by
    simp only [model_adv350B4Span17_56,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_56.signs i (model_adv350B4Span17_56.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_56 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_56,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_56 valid_adv350B4Span17_56

private def model_adv350B4Span17_57 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 808902130807536158513229232601047582391665580867426469875203028692660084711221392385127760626708529800376171584310618037133802092 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B4Span17_57_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 15 977715935218653351827711555559178468812292086917486051436798886838299081040917190550218038944648790635369339232331006472223403129122049486432993804369658876234986901044392406968856544767120028125511916736416760988854252434710143010 (-2535754269369897231/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_57 : ChartTree 5 0 :=
  .leaf leaf_adv350B4Span17_57_0

private theorem support_adv350B4Span17_57 : ∀ j, ((model_adv350B4Span17_57.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_57_0_valid : leaf_adv350B4Span17_57_0.Valid model_adv350B4Span17_57 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_57) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B4Span17_57_0 (by decide +kernel)

private theorem valid_adv350B4Span17_57 : tree_adv350B4Span17_57.Valid model_adv350B4Span17_57 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B4Span17_57_0_valid

theorem middlePrimal_replay_adv350B4Span17_57 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_57.orders model_adv350B4Span17_57.signs := by
    simpa only [model_adv350B4Span17_57,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_57.orders model_adv350B4Span17_57.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_57.orders model_adv350B4Span17_57.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_57.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B4Span17_57.extra.eval (chartPoint p X)≤model_adv350B4Span17_57.extra.bound := by
    simp only [model_adv350B4Span17_57,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_57.signs i (model_adv350B4Span17_57.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_57 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_57,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_57 valid_adv350B4Span17_57

private def model_adv350B4Span17_58 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 45678936233631719929746034788024886155586885923774039890999670039848449579972558925124628384949078454270222005133608236990725507364432606350561850258651756 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B4Span17_58_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4422330865438317354694329500802012885159377493147949900914378201639506037379869555063592608017881105738384956928502935421431281731005864702519573943542357355275163773575454053894783107997898961442102561537328793237867799505628951898759991335751714 (-2546747799098489367/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_58 : ChartTree 6 0 :=
  .leaf leaf_adv350B4Span17_58_0

private theorem support_adv350B4Span17_58 : ∀ j, ((model_adv350B4Span17_58.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_58_0_valid : leaf_adv350B4Span17_58_0.Valid model_adv350B4Span17_58 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_58) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B4Span17_58_0 (by decide +kernel)

private theorem valid_adv350B4Span17_58 : tree_adv350B4Span17_58.Valid model_adv350B4Span17_58 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B4Span17_58_0_valid

theorem middlePrimal_replay_adv350B4Span17_58 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_58.orders model_adv350B4Span17_58.signs := by
    simpa only [model_adv350B4Span17_58,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_58.orders model_adv350B4Span17_58.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_58.orders model_adv350B4Span17_58.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_58.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B4Span17_58.extra.eval (chartPoint p X)≤model_adv350B4Span17_58.extra.bound := by
    simp only [model_adv350B4Span17_58,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_58.signs i (model_adv350B4Span17_58.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_58 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_58,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_58 valid_adv350B4Span17_58
private def model_adv350B4Span17_59 : ChartReplay 64 19 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 465963188673288772603958054325203573776300603033101250020330171406252148045571069658497836333644984499952834523941298933172099027873508953526844064851150433384938242211134627942584379679303542601292206970049797644529954051876230732055563735511220913285090244886909455887115917970764252567673898609772323856857393142755923769946138283088095189026932330462706432224057407019297841145204311531285938553256050406199107937277211688567832218365679870424910457861719838230633591812890888658891078252 j.val
  caps := ![cap_adv350B4Span17_49_1,cap_adv350B4Span17_48_2,cap_adv350B4Span17_48_0,cap_adv350B4Span17_48_3,cap_adv350B4Span17_48_7,cap_adv350B4Span17_48_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_59_0 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4403022535676796271242014981818698948147288535332156617170106211713346221883692643169474913435669095636891639990453438477956769910890860766241563039573146313677118567361816299248380644717006995483648930141020709540001684387482767141277312684703872 (-25356284175381927/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_59_1 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4208191358731431093725378819658021581675640602805255285655614107003120510331992290772907179816917892396504546908659682280245418653991970733714438861351489819171000619683200391961369743885557002294282123811729203654194678644492434176103124794970242 (-2423428334888247633/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_59_2 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4035023102050334916413470341662711991434844882926473661245960783503694605472558923673855141954004999426934170928658781699411931172200401186301729756629157861445294305730514234237198404869272788269890558274390346857588907346718493180057156379082882 (-1161851787768779259/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_59_3 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 4165474339176931305712437813460430875614400179114988743706174738505313485176746333315532119611049222065547307837732250961464837860129497000799930964173857188860303895811706135364361600478658845858430822636723307615591768409848272609097604727783554 (-2398828306538480949/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_59 : ChartTree 19 6 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv350B4Span17_59_0)
        (.leaf leaf_adv350B4Span17_59_1))
      (.leaf leaf_adv350B4Span17_59_2))
    (.leaf leaf_adv350B4Span17_59_3)

private theorem support_adv350B4Span17_59 : ∀ j, ((model_adv350B4Span17_59.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_59_0_valid : leaf_adv350B4Span17_59_0.Valid model_adv350B4Span17_59 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B4Span17_59_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_59_1_valid : leaf_adv350B4Span17_59_1.Valid model_adv350B4Span17_59 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_59_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_59_2_valid : leaf_adv350B4Span17_59_2.Valid model_adv350B4Span17_59 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_59) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv350B4Span17_59_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_59_3_valid : leaf_adv350B4Span17_59_3.Valid model_adv350B4Span17_59 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_59) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B4Span17_59_3 (by decide +kernel)

private theorem valid_adv350B4Span17_59 : tree_adv350B4Span17_59.Valid model_adv350B4Span17_59 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_59_0_valid,leaf_adv350B4Span17_59_1_valid⟩,leaf_adv350B4Span17_59_2_valid⟩,leaf_adv350B4Span17_59_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_59 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_59.orders model_adv350B4Span17_59.signs := by
    simpa only [model_adv350B4Span17_59,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_59.orders model_adv350B4Span17_59.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_59.orders model_adv350B4Span17_59.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_59.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_49_1_valid
    · exact cap_adv350B4Span17_48_2_valid
    · exact cap_adv350B4Span17_48_0_valid
    · exact cap_adv350B4Span17_48_3_valid
    · exact cap_adv350B4Span17_48_7_valid
    · exact cap_adv350B4Span17_48_4_valid
  have hExtra : model_adv350B4Span17_59.extra.eval (chartPoint p X)≤model_adv350B4Span17_59.extra.bound := by
    simp only [model_adv350B4Span17_59,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_59.signs i (model_adv350B4Span17_59.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_59 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_59,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_59 valid_adv350B4Span17_59
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 12) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 12 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 12 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,true,false]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_48 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_49 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_50 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_51 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_52 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_53 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_54 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_55 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_56 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_57 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_58 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_59 p ha hb X h

#print axioms solution
