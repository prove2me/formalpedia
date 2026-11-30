-- Prove2me | solution 1 for Hlawka350.advCommonp9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:29:00.000841+00:00
-- url     : https://prove2.me/submissions/2bad1aba-baac-49c8-ae75-17e93adfb77b

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350Common_27_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_0_valid : cap_adv350Common_27_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_1_valid : cap_adv350Common_27_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_2_valid : cap_adv350Common_27_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_3_valid : cap_adv350Common_27_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_4_valid : cap_adv350Common_27_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_5_valid : cap_adv350Common_27_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_5) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_6_valid : cap_adv350Common_27_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2218440518583/2500000000000:ℚ),(13711841/50000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_7_valid : cap_adv350Common_27_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3575871629713/5000000000000:ℚ),(50383933/100000000:ℚ),(3953287/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_8_valid : cap_adv350Common_27_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_9_valid : cap_adv350Common_27_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_9) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_27_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_27_10_valid : cap_adv350Common_27_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_27_10) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_27 : ChartReplay 64 106 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 63230224627649119730218032216647405517688415264142382953515690107003098686920193446431355083502154277912236991538435439564233054456462016106688112982782680256514020650380769705714608400289489868542066116571922927775898222706382463251684926288443805985461380378456859482161788148425977942050363718687206995428558261533229766058111463648149333806635284424492958732851767965071134691166475363079581679788124946806423023788603276212682313530335298319174074646809911826728982254485925794147283758325608521838717977659274428058138734936780452923859064067833288729417462134782391966464589407741325528456713113904922116460176988828528696692715234995599611175760013329023373391203822932928969196834543126669590333039634761621983711755881492631071170797148746063151178229049534472677032866837555077309349876076099617096533399630785858610658436289273986530245745730099516285485676110379738654806140758938113102920245562584695696631295723463796270529489338916593957684893300222669100536194048080215419199456487005988017545918466645327266235767935752253534492331423812288329464195013288086367712390702288136424897461171629572124734118120708660148218027241726751038415708703102094955384631643375987360822642382859372596916038025883980321830466261270102055283635219477934330943815283470411462103153815660256212248245070017385061493374594174750958105123336561488310137642643153165360302765152964284195544734032736396579013694163244487402971772606200454939074940994241628335989705033143305055719041350388243626480153318695707065727086634839099969870582141435639672369755880828609963734117965188539392136940710497217576413200561284054730672818420566430745193805057713092243278813836781211876908777991475682378727683912319995458658809763717852852191711181616090889654313148145879858561991788190950259492624433878232274718293223432901530288928072329988003718416471741320467775459337258408850031920561850721881396573874092428994463892614845679213045434634652452312866140195740365215752877241311026007481805222172304113713077538362005926874888221793375725351994539175123131228571794705577115487090075092348001045428828457022330291958219793188402176387548839604358646460691254913157757243181831074688507911979491530735107232971419618565573017024841427420597765602547958524810312212772098087326017422383268493657424644091916930325745164364470924588836110349164739120648355644871847004194340489196725026616276442604666510876780595632535053031360728726558291752871383863905120292178152048118776049146822023041629719881141780618011063911064456063274605685950995210093328847512781021146941783122317735273211448294353253808306120733982115248808733681612008071367302330962024504263847210189771324669374990549150307191334257713648548710623253496492529773834233945403247495058 j.val
  caps := ![cap_adv350Common_27_0,cap_adv350Common_27_1,cap_adv350Common_27_2,cap_adv350Common_27_3,cap_adv350Common_27_4,cap_adv350Common_27_5,cap_adv350Common_27_6,cap_adv350Common_27_7,cap_adv350Common_27_8,cap_adv350Common_27_9,cap_adv350Common_27_10]
  extra := asRow 0 0

private def leaf_adv350Common_27_0 : ReplayLeaf 106 11 := (decodeReplayLeaf 11 1064723655173275202011050496601382922781966786269040453427612115915861128840145906909143742014851260968817134693916939997994736495383141334425956325351311083585320091904 (-1127331045387382937229/250000000000000000000:ℚ) true)
private def leaf_adv350Common_27_1 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 730430581028350816437800407958230331289039923755186879891787849257575547669457464331267122836569246339635594970405363394758690510525009237613954435445234299206672701754615491235766894222946287941333528283020031881961550639781014129860339949469952 (-445882011701402654019/100000000000000000000:ℚ) true)
private def leaf_adv350Common_27_2 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 3473066496260912548702420889334907660808236360912362520351805203680480879096942888172337785832230684464686954978585312471469819141447006648590313621156392200305908168729914072822224503023573980417400914842226361325228234071336908639105533831381251 (-2295274064153525721/500000000000000000:ℚ) true)
private def leaf_adv350Common_27_3 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2626704045829758509070992294099422818047328068344295180822232242176928000300345996390202685765662213196424424688629533067614485023831754629628388852609478811147088212617195335242497664671591261648713988113498282937069348441816619390974081696366851 (-2255649484715174758959/500000000000000000000:ℚ) true)
private def leaf_adv350Common_27_4 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 3463822700784018753804561005497501284815292159814682578212458944806177458819679104294477878764650052990485623443339659461536336025263525630938146158966613158663872052830305886219004653027909718092071787235682506176784141856397229594759822639726848 (-2294118527017394121/500000000000000000:ℚ) true)
private def leaf_adv350Common_27_5 : ReplayLeaf 106 11 := (decodeReplayLeaf 11 2227425059262937673549647467559870409166286837261239070346682952590484802275658543164733615018367479170343013233941906127555536566962968452153868501558451114229166604547 (-144470121934609601127/31250000000000000000:ℚ) true)
private def leaf_adv350Common_27_6 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2693331288840927330948570980919963683307887952596234444513638590381552977302169238334292005959714320905671608231933476744576532561609496395592924224199345143885436584940121132451478092778802565886260987253641061668058686177064743588794637560676608 (-142897730164027953/31250000000000000:ℚ) true)
private def leaf_adv350Common_27_7 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 3530613674805832568486535914106270499983227110813027712323689163781429214711190762366738192589370256455706359356712072676164569991471575766924135502165913852207315897440640098700788864389794671926662575701453880364697824995198501025903672801579137 (-572122407078182619/125000000000000000:ℚ) true)
private def leaf_adv350Common_27_8 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2481828799513725174979070013750566769150299845827570829413116539613172055066798627720781039834097987738601837439596989674182368682441782736450526511195996330248039281225914879322803956293997211161239723110136274221992676855877180858391307909955840 (-1129573494938758531053/250000000000000000000:ℚ) true)
private def leaf_adv350Common_27_9 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 583127135581493991203881029833251150133125394042086026499025288022117312284684354040770937071080906575062420110339203618401722898113732262776941528697965009596125474264692782366564656456219428757714965166101157456969353473063690511434225212817664 (-57128125657419551949/12500000000000000000:ℚ) true)
private def leaf_adv350Common_27_10 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 892605105194824284925682162936758876772912502284498043409448409962956518887565334596567875571428222137155466593563319884746736992381370852509167890993143743284402116986836538918277225383442355772951044976703050134421802421672139755935950866837763 (-288681507358963850313/62500000000000000000:ℚ) true)
private def leaf_adv350Common_27_11 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2440810144072825885789660890977154649500099828956339687588196756054684325724042118029769150296312380889979386295168244476488032359726837969648212321876329807237680641507427431907283914126845778531541365987564733599664173126986434135150640747315463 (-144278192733274524237/31250000000000000000:ℚ) true)
private def leaf_adv350Common_27_12 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 369556545949775271074879133592121212257464695036200523026747947667287542993066962706270304776314235766283051719654133856467581402350840320338784134572881692027994460756332576619297638539069449807771483704164419565122423077701735225500765899845896 (-1149031891621350480639/250000000000000000000:ℚ) true)
private def leaf_adv350Common_27_13 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 1780444975669246112392439090828044708642622949048508881808218841953468533724862991777345737044757289174750207228309694934543123115908547016829913557787368186329015309208064924037811333355218266279442354105462205002777085324507340581299866890764547 (-229835363856990835113/50000000000000000000:ℚ) true)
private def leaf_adv350Common_27_14 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 611278372499063481489040085936174022971003488850417399930365515464482616733347375192616632510848832184060024685495489698118163737520553395792966491392256667316959568695593930435924784875310614628470502461740087364810436054791373252648676950638851 (-57945347466680192871/12500000000000000000:ℚ) true)
private def leaf_adv350Common_27_15 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 589716566422405063707822100701072584838659711409977527904077261380058184059564461393377151268224083824411226215253851365360742355477089658347654485894270146581834901832466124885026082373987290241801481592149010051557497941030650065383841486401665 (-1121017806685344789753/250000000000000000000:ℚ) true)
private def leaf_adv350Common_27_16 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2394073119270172439753240865357773404837743272871367916622523589636608956194503553577118359854191335980289124531755391240666578393891854192756152145731455612589002115420632609515762554775286855568213846978949627918347392342897113114101452509765761 (-70574328625961103171/15625000000000000000:ℚ) true)
private def leaf_adv350Common_27_17 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2451392152743149224427811263961172335383977214107645306404988514458973192768625066991669834275114792061829901575451975916599258057464468099402211786277423187256605643137479974787591669348973113791891467093275148679522020822027346681602238971146369 (-285748573157818430007/62500000000000000000:ℚ) true)
private def leaf_adv350Common_27_18 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 3528077172534337765973888726293757308711540158949675576095316928194897551523361883251244345706195627591330908535091363179926607400121952894284945983630756903767770859479600674312797923724869279619800669610990884889643307283062074012067737870893317 (-572139926454725427/125000000000000000:ℚ) true)
private def leaf_adv350Common_27_19 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2500800003842416843052319631244707220623238572227326633548991896065888893733551914585316894907490636891127871339940563500526624319666920883382696787947583576928430616891828528371881691036641566634375457520866148229004622934741195692181136098820608 (-1130209531404130429269/250000000000000000000:ℚ) true)
private def leaf_adv350Common_27_20 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 560797413873937963737385111366977080356352490693857131351483806958602321552803488064271653194974677176995162120563102883350669731419461467450552065259725624240042570940134101625011540998467653356061730478753684988719259430401016758989339090846208 (-2285547864055999986141/500000000000000000000:ℚ) true)
private def leaf_adv350Common_27_21 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 642872492806235224037779904424867142528869378947309059336080720813596266322230841990515803402885763197690322095886500614226782154634414138313426032616469232751477901434665620645746615750934769633162586834768145748178654301456315820231025504383236 (-288694333379899711299/62500000000000000000:ℚ) true)
private def leaf_adv350Common_27_22 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2218390708584704657157242397496125081752022269910145038580407315580873780910768511990016310405759784324399392195182753366243455787328302148471599444990739318232650987816101990913930755150745623913790271576595093846904498393882932270748579223941249 (-4507062076369767099/976562500000000000:ℚ) true)
private def leaf_adv350Common_27_23 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 337048074163495871308620084270479720770329597356857428096841699782264256315275520544263297299551186023688034880870830763769497580116969620776190935024303744209923033168071956309988423650366465628833092339440682837339881913229792296278371414921345 (-45962442782472447441/10000000000000000000:ℚ) true)
private def leaf_adv350Common_27_24 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 2272576296212855126954367077587595162806375718202797339487453558591360981918003105096491541814957223923483030393234925632472179316320955611210652958674909782545491687570961934195217476854079567437521944335841477675814842748387272880223839284789513 (-57442850588107244367/12500000000000000000:ℚ) true)
private def leaf_adv350Common_27_25 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 614742614372395594049086898661761668952864045418443321594963323852432375467428647863339493228574109529120865956727260729132144553935234432748640764617677243065978356324459483601813916864794031488158204984052848540882611369083741837192311602282761 (-1159863912593566398807/250000000000000000000:ℚ) true)
private def leaf_adv350Common_27_26 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 173951019781461055100553344053345376332180736326176259578332331824813431203161901495666705793941760211824230357051886603043804572169781409427287458517069639141619004755247537790128855989435160205321050217849275662080572948620909702275101505249546 (-1158076754823735453987/250000000000000000000:ℚ) true)
private def leaf_adv350Common_27_27 : ReplayLeaf 106 11 := (decodeReplayLeaf 16 346018559189435376998029057739344631528539058935268975640615783432445575860645703092120536774539579515733890457419812815685908523179098415276905583831669901493885572567541455182463395608385331893443357074075445317066080389178793354326166455722114 (-71500773499789838553/15625000000000000000:ℚ) true)
private def leaf_adv350Common_27_28 : ReplayLeaf 106 11 := (decodeReplayLeaf 11 81924310036298985613178649090729328967833477372389179400094253756444462453936552191981642181077657682841190801230575346019580719454160204663069669813556857850744111369 (-115501028022609731991/25000000000000000000:ℚ) true)

private def tree_adv350Common_27 : ChartTree 106 11 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_27_0)
          (.leaf leaf_adv350Common_27_1))
        (.split 1 true
          (.leaf leaf_adv350Common_27_2)
          (.leaf leaf_adv350Common_27_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_27_4)
          (.leaf leaf_adv350Common_27_5))
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_adv350Common_27_6)
                (.leaf leaf_adv350Common_27_7))
              (.leaf leaf_adv350Common_27_8))
            (.leaf leaf_adv350Common_27_9))
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv350Common_27_10)
                (.split 0 false
                  (.leaf leaf_adv350Common_27_11)
                  (.leaf leaf_adv350Common_27_12)))
              (.leaf leaf_adv350Common_27_13))
            (.leaf leaf_adv350Common_27_14)))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_27_15)
          (.leaf leaf_adv350Common_27_16))
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv350Common_27_17)
                (.leaf leaf_adv350Common_27_18))
              (.leaf leaf_adv350Common_27_19))
            (.leaf leaf_adv350Common_27_20))
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_27_21)
                (.split 1 false
                  (.leaf leaf_adv350Common_27_22)
                  (.leaf leaf_adv350Common_27_23)))
              (.leaf leaf_adv350Common_27_24))
            (.leaf leaf_adv350Common_27_25))))
      (.split 1 false
        (.leaf leaf_adv350Common_27_26)
        (.split 0 false
          (.leaf leaf_adv350Common_27_27)
          (.leaf leaf_adv350Common_27_28))))

private theorem support_adv350Common_27 : ∀ j, ((model_adv350Common_27.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_27_0_valid : leaf_adv350Common_27_0.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_27_0 (by decide +kernel)
private theorem leaf_adv350Common_27_1_valid : leaf_adv350Common_27_1.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_27_1 (by decide +kernel)
private theorem leaf_adv350Common_27_2_valid : leaf_adv350Common_27_2.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_27_2 (by decide +kernel)
private theorem leaf_adv350Common_27_3_valid : leaf_adv350Common_27_3.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_27_3 (by decide +kernel)
private theorem leaf_adv350Common_27_4_valid : leaf_adv350Common_27_4.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_27_4 (by decide +kernel)
private theorem leaf_adv350Common_27_5_valid : leaf_adv350Common_27_5.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv350Common_27_5 (by decide +kernel)
private theorem leaf_adv350Common_27_6_valid : leaf_adv350Common_27_6.Valid model_adv350Common_27 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_adv350Common_27_6 (by decide +kernel)
private theorem leaf_adv350Common_27_7_valid : leaf_adv350Common_27_7.Valid model_adv350Common_27 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv350Common_27_7 (by decide +kernel)
private theorem leaf_adv350Common_27_8_valid : leaf_adv350Common_27_8.Valid model_adv350Common_27 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv350Common_27_8 (by decide +kernel)
private theorem leaf_adv350Common_27_9_valid : leaf_adv350Common_27_9.Valid model_adv350Common_27 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true) leaf_adv350Common_27_9 (by decide +kernel)
private theorem leaf_adv350Common_27_10_valid : leaf_adv350Common_27_10.Valid model_adv350Common_27 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_27_10 (by decide +kernel)
private theorem leaf_adv350Common_27_11_valid : leaf_adv350Common_27_11.Valid model_adv350Common_27 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_27_11 (by decide +kernel)
private theorem leaf_adv350Common_27_12_valid : leaf_adv350Common_27_12.Valid model_adv350Common_27 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_27_12 (by decide +kernel)
private theorem leaf_adv350Common_27_13_valid : leaf_adv350Common_27_13.Valid model_adv350Common_27 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_27_13 (by decide +kernel)
private theorem leaf_adv350Common_27_14_valid : leaf_adv350Common_27_14.Valid model_adv350Common_27 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_adv350Common_27_14 (by decide +kernel)
private theorem leaf_adv350Common_27_15_valid : leaf_adv350Common_27_15.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_27_15 (by decide +kernel)
private theorem leaf_adv350Common_27_16_valid : leaf_adv350Common_27_16.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_27_16 (by decide +kernel)
private theorem leaf_adv350Common_27_17_valid : leaf_adv350Common_27_17.Valid model_adv350Common_27 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_27_17 (by decide +kernel)
private theorem leaf_adv350Common_27_18_valid : leaf_adv350Common_27_18.Valid model_adv350Common_27 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_adv350Common_27_18 (by decide +kernel)
private theorem leaf_adv350Common_27_19_valid : leaf_adv350Common_27_19.Valid model_adv350Common_27 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv350Common_27_19 (by decide +kernel)
private theorem leaf_adv350Common_27_20_valid : leaf_adv350Common_27_20.Valid model_adv350Common_27 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_adv350Common_27_20 (by decide +kernel)
private theorem leaf_adv350Common_27_21_valid : leaf_adv350Common_27_21.Valid model_adv350Common_27 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_27_21 (by decide +kernel)
private theorem leaf_adv350Common_27_22_valid : leaf_adv350Common_27_22.Valid model_adv350Common_27 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_27_22 (by decide +kernel)
private theorem leaf_adv350Common_27_23_valid : leaf_adv350Common_27_23.Valid model_adv350Common_27 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_27_23 (by decide +kernel)
private theorem leaf_adv350Common_27_24_valid : leaf_adv350Common_27_24.Valid model_adv350Common_27 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_27_24 (by decide +kernel)
private theorem leaf_adv350Common_27_25_valid : leaf_adv350Common_27_25.Valid model_adv350Common_27 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_27_25 (by decide +kernel)
private theorem leaf_adv350Common_27_26_valid : leaf_adv350Common_27_26.Valid model_adv350Common_27 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_adv350Common_27_26 (by decide +kernel)
private theorem leaf_adv350Common_27_27_valid : leaf_adv350Common_27_27.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv350Common_27_27 (by decide +kernel)
private theorem leaf_adv350Common_27_28_valid : leaf_adv350Common_27_28.Valid model_adv350Common_27 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv350Common_27_28 (by decide +kernel)

private theorem valid_adv350Common_27 : tree_adv350Common_27.Valid model_adv350Common_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_27_0_valid,leaf_adv350Common_27_1_valid⟩,⟨leaf_adv350Common_27_2_valid,leaf_adv350Common_27_3_valid⟩⟩,⟨⟨leaf_adv350Common_27_4_valid,leaf_adv350Common_27_5_valid⟩,⟨⟨⟨⟨leaf_adv350Common_27_6_valid,leaf_adv350Common_27_7_valid⟩,leaf_adv350Common_27_8_valid⟩,leaf_adv350Common_27_9_valid⟩,⟨⟨⟨leaf_adv350Common_27_10_valid,⟨leaf_adv350Common_27_11_valid,leaf_adv350Common_27_12_valid⟩⟩,leaf_adv350Common_27_13_valid⟩,leaf_adv350Common_27_14_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350Common_27_15_valid,leaf_adv350Common_27_16_valid⟩,⟨⟨⟨⟨leaf_adv350Common_27_17_valid,leaf_adv350Common_27_18_valid⟩,leaf_adv350Common_27_19_valid⟩,leaf_adv350Common_27_20_valid⟩,⟨⟨⟨leaf_adv350Common_27_21_valid,⟨leaf_adv350Common_27_22_valid,leaf_adv350Common_27_23_valid⟩⟩,leaf_adv350Common_27_24_valid⟩,leaf_adv350Common_27_25_valid⟩⟩⟩,⟨leaf_adv350Common_27_26_valid,⟨leaf_adv350Common_27_27_valid,leaf_adv350Common_27_28_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_27 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_27.orders model_adv350Common_27.signs := by
    simpa only [model_adv350Common_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_27.orders model_adv350Common_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_27.orders model_adv350Common_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_27.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_27_0_valid
    · exact cap_adv350Common_27_1_valid
    · exact cap_adv350Common_27_2_valid
    · exact cap_adv350Common_27_3_valid
    · exact cap_adv350Common_27_4_valid
    · exact cap_adv350Common_27_5_valid
    · exact cap_adv350Common_27_6_valid
    · exact cap_adv350Common_27_7_valid
    · exact cap_adv350Common_27_8_valid
    · exact cap_adv350Common_27_9_valid
    · exact cap_adv350Common_27_10_valid
  have hExtra : model_adv350Common_27.extra.eval (chartPoint p X)≤model_adv350Common_27.extra.bound := by
    simp only [model_adv350Common_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_27.signs i (model_adv350Common_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_27 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_27 valid_adv350Common_27
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_27 p ha hb X h

#print axioms solution
