-- Prove2me | solution 1 for Hlawka350.advCommonp44
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:37:25.390976+00:00
-- url     : https://prove2.me/submissions/4a7fdc32-0ad0-42cb-9fba-16f99fa0cbf8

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
private def cap_adv350Common_204_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_0_valid : cap_adv350Common_204_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_1_valid : cap_adv350Common_204_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_2_valid : cap_adv350Common_204_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_3_valid : cap_adv350Common_204_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_4_valid : cap_adv350Common_204_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_5_valid : cap_adv350Common_204_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_6_valid : cap_adv350Common_204_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_7_valid : cap_adv350Common_204_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_8_valid : cap_adv350Common_204_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_8) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_9_valid : cap_adv350Common_204_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_9) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(746249/2000000:ℚ),(26085389/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_10_valid : cap_adv350Common_204_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_10) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_204_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(33210593/100000000:ℚ),(48539511/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_204_11_valid : cap_adv350Common_204_11.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_204_11) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_204 : ChartReplay 64 110 12 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2306177966380937657858003822829134896111985136267473995144717979769464959329995382726922077280127648786012361736000850655556898389699095218720766675965719355236290093974393307363349521846023159164397344010098149532092181541512440760294971609767007557734744146458888221163874891682961511758636610939207371700859688917458959511162069180645338165274031568510544633229600162572930146131679707966352046828162130348800109263362239396355954212212125773464830471327440605857408326584513916651601766404381503629034617869380821624435202259992393132856168289959049485728239053814371224153442599817078102972078098590811724244682280919405156172947207274361242389804738499267035031605626668380040484499725922048267830330204440196371547948979689691425621127958383923016039881766295195814710507710079191444586422069060435510659176647723967010301478482778985933356402069666986998146867931536185100138895556292445228551172662036663943294237117751965824869925055791069742630170177208171055327667421350597093101714803835614568925680386031293584719785976298130835761071062221842396563619969604068624173809586946254209265057592820143623778784580357879770756701284420095626569644210428005066043372971944138532471447105331116384475062638504675264585299479472514779440083981452493908603662216139069283925801145674467833522542622103534089266305053365861422831029256042057058603630045257270531420185060222015163551179356741834161290564211490944169169757188150837005960780976413023611082734121973326983114968119877537586048416288063430537307928493808037673962903544941277264046744429673525168389515799131500198697770033362411545501865134040663637073378559655015437690672922403571783962438163606523720096121933225199605132420625349647174128565864531479047406733695906343133234631481073481199386894578652899977237395753003267106629609059534633067456110164147606016582938290041612453627229643117473329836229655683573419446617260177417802697857219534243511572210075569174146104763097300686381284925516824400357966494383260524984722223056333167932316151376176804795982595968419822696589315622338966753100179712577268581373044861916465807062965795968235456697314816377495656289326100944088565150989701945890408663557941903071261688019901416449429430807139510840702427955041037081464348909131040915083450876651336916943750390360044689756086323358030645830605048520931399939753937232202130730618539065941337003296529849660643932811483554935944653656045687060974573332349165701940532253780773278103096522023953750733266991119744676044045810873052996039988860903533735774380197345710717615358559055572323471997285380231752759468062881690161676808456305423726248778686787912316598034850590871711143341029819455023781912804761887280024864825791466349542578591782065564568166825377038075007076442321900626314598498702781228914994247356374353181335128696529876786619057320113955745264020107 j.val
  caps := ![cap_adv350Common_204_0,cap_adv350Common_204_1,cap_adv350Common_204_2,cap_adv350Common_204_3,cap_adv350Common_204_4,cap_adv350Common_204_5,cap_adv350Common_204_6,cap_adv350Common_204_7,cap_adv350Common_204_8,cap_adv350Common_204_9,cap_adv350Common_204_10,cap_adv350Common_204_11]
  extra := asRow 0 0

private def leaf_adv350Common_204_0 : ReplayLeaf 110 12 := (decodeReplayLeaf 11 1223460630155092786120864011173998975349481499036005012996489295510199735323890789236101215511165243383643381382515199584492581199973041854388031861153986057605699698944 (-140573054696397265023/31250000000000000000:ℚ) true)
private def leaf_adv350Common_204_1 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 834339187625447691658578646942773981692753085179429826616223550495431310994413709173803743425434314062090083455841243102143078620250478440974486149272348991304409969980442375981212313256962796974456332943731382082545735611898215494928895552094464 (-2220314630256330287451/500000000000000000000:ℚ) true)
private def leaf_adv350Common_204_2 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 359054136701744789715182841548799467813855919615767417636756336089381496107762880895188377202618618874325453467043753758328666166129760782221702200444152124081718274588801835668242624774401718261224907598550551405408040554716502639885435310137603 (-573085937368545662079/125000000000000000000:ℚ) true)
private def leaf_adv350Common_204_3 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 420622284231279264404787124562949730196240275878393813095487122059502834517400274460589240356117892790221160349398168468688862410744130124787521118936199414393121528690453586887241691407924866427680630839465733885380313870574209645298438556975363 (-138592992965144317629/31250000000000000000:ℚ) true)
private def leaf_adv350Common_204_4 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1706526441204242578103256119650232959062939276480659738716448500289910116143469782587029745527203200922717446527219632000614365652822067499734071927168598604267904950156441024453181411488997557907415672259880575015058571103933501950012890308247808 (-578884866966117990093/125000000000000000000:ℚ) true)
private def leaf_adv350Common_204_5 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1560903674004579735761601032722903816268217675962986484145377200418194399950592977263092493855434703785631078085663155047554350716555759806285690939693718958615859143573887521435545246926197103098266328954746918868187200763733798954587947360604416 (-1152310338387869781327/250000000000000000000:ℚ) true)
private def leaf_adv350Common_204_6 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 2866721491424298628283580920456586031333616717658417108539451805543476221485897447046957167525094314363245485556308804576093007470664117479776086817267543288617656061267613196480851379372494409398243604380134605254048071950088782077706110701240576 (-1143204168803547875229/250000000000000000000:ℚ) true)
private def leaf_adv350Common_204_7 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1525755423863889245689732686236305082744119920103874571753628542297892219169633879744311417503521524963189424725027182672517810402577876102712715259663654134068266923367410370390452613389211038446869973455577734469528091606860465361924479327940867 (-1155096861353631036549/250000000000000000000:ℚ) true)
private def leaf_adv350Common_204_8 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1174877028936445800447362398886686980406158611152746136134273778382044553571252247239322422742980209633129070019967895848381972750888844927742493210985905129932640405032088026301225564544473194231857466016492055844078371762775675808627372436578563 (-23115283232352730551/5000000000000000000:ℚ) true)
private def leaf_adv350Common_204_9 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 924045783029245029329664076488247128055159454426408064010225667070705999664457687188411309423520175837511209871741253649307454792843370865979370325707578328455402524735603838320900053879841871736071277393274235747645128712006382107075196758966531 (-289070358560776265913/62500000000000000000:ℚ) true)
private def leaf_adv350Common_204_10 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1456866291378747870682768294367390433426858291756928160567172763207706718049990796539787773352251449753294220918702578872707780477572592246076270230922750948906990201527185960851834577783772654849394563382350917004555135296910081149061971861143811 (-1150262527627457728107/250000000000000000000:ℚ) true)
private def leaf_adv350Common_204_11 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1034155773283576604042288037793029462965148557661068228113575837062793893223302724482792504778595290303734243355140591147815229751001372439971206001768707493682592305002777581041202333728009162411432434328676921572064953426659592976954118431813761 (-139176220189876173/31250000000000000:ℚ) true)
private def leaf_adv350Common_204_12 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 674512012914798529147375369614422425946353743737533256333916247549694281317738589985265932098650416125670504541355119029663946681173906132546323275438727924618685935124052330940388463100964737639262494670730548752991794553537507591996316881850497 (-1141779668505423537/250000000000000000:ℚ) true)
private def leaf_adv350Common_204_13 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3210308594897907723009791504197006076477874006552771500078925818269843756574605102382822823011249727755870695362918598919684754092398791187696437489216648813972220427849632206351304404987444153666742970132152687548256860989709556384665302390112518 (-1142187194885744949/250000000000000000:ℚ) true)
private def leaf_adv350Common_204_14 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 810163545938031738941601371523744030658919023216930208878034847709126538090721065258931526730755822315164983017419235112691362985829325080393376473777873661782369050380640429446270399812586402844334295349111779076701198887001746577151345690624264 (-576996276870371948517/125000000000000000000:ℚ) true)
private def leaf_adv350Common_204_15 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1172332426069291692532349985714401361062221008408042183514540274910782874855350014387275050559850328849176229256221475225896338057373380257299996056503038152651223399730220418453660719577696160589791832685652321818587152824231943286030198929281289 (-4606870437792909/1000000000000000:ℚ) true)
private def leaf_adv350Common_204_16 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 390232391702527366783379917811853305367083326287333871787090852006656786006427536205528221773403643895690258592729816123563563064963723187158350735876231570408396986659882595955356416839610236673263869168129009043960946136178738426245962452341002 (-575804518401818490339/125000000000000000000:ℚ) true)
private def leaf_adv350Common_204_17 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1707728038242592818964637731985750572147883443772712137794204356909896323078499754900641563990349986176669844385054095091823253280244052140438037811846035854940904522549344365436302715717297391805925443496975563251314569794703558953633161115959563 (-1137440460339992297319/250000000000000000000:ℚ) true)
private def leaf_adv350Common_204_18 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 1223859377364713907300277551962060346732626114607232422648620380163028283673816041085834402439469598753100082716917341605857348314604820724948470807122412614563215624719486447261267777908806079884896444311926708711126456594182841150057421063946502 (-1139641616713287081369/250000000000000000000:ℚ) true)
private def leaf_adv350Common_204_19 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 514743183330438087477958315392726724004852412494357828479567565154514688707890429166761276059471336537085893587545004998032374139244851365021119667519851775619109273813302418459815776606714615194170990188112135657148462267837940861798433380343937 (-286512013692306039051/62500000000000000000:ℚ) true)
private def leaf_adv350Common_204_20 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 589549162794436858212127526665901451768861513349934800144871048271884695874137827928467268468287646915299015525204051246551529016803907192417743006578537379888712877559110380048909357724811379034198608019386205086035823737619431446746301235593478 (-8802603655609513047/1953125000000000000:ℚ) true)
private def leaf_adv350Common_204_21 : ReplayLeaf 110 12 := (decodeReplayLeaf 11 311221518104184481603164496926508236714858837412151243496695760178898399691306098351825521960786907031990470522104183402299391493907115070282470844471404834124758876422 (-287289748142400527889/62500000000000000000:ℚ) true)

private def tree_adv350Common_204 : ChartTree 110 12 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_204_0)
          (.leaf leaf_adv350Common_204_1))
        (.split 1 true
          (.leaf leaf_adv350Common_204_2)
          (.leaf leaf_adv350Common_204_3)))
      (.split 0 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_adv350Common_204_4)
            (.leaf leaf_adv350Common_204_5))
          (.leaf leaf_adv350Common_204_6))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_204_7)
              (.leaf leaf_adv350Common_204_8))
            (.leaf leaf_adv350Common_204_9))
          (.leaf leaf_adv350Common_204_10))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_204_11)
          (.leaf leaf_adv350Common_204_12))
        (.split 1 false
          (.leaf leaf_adv350Common_204_13)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_204_14)
                (.leaf leaf_adv350Common_204_15))
              (.split 0 true
                (.leaf leaf_adv350Common_204_16)
                (.leaf leaf_adv350Common_204_17)))
            (.leaf leaf_adv350Common_204_18))))
      (.split 0 false
        (.leaf leaf_adv350Common_204_19)
        (.split 1 false
          (.leaf leaf_adv350Common_204_20)
          (.leaf leaf_adv350Common_204_21))))

private theorem support_adv350Common_204 : ∀ j, ((model_adv350Common_204.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_204_0_valid : leaf_adv350Common_204_0.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_204_0 (by decide +kernel)
private theorem leaf_adv350Common_204_1_valid : leaf_adv350Common_204_1.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_204_1 (by decide +kernel)
private theorem leaf_adv350Common_204_2_valid : leaf_adv350Common_204_2.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_204_2 (by decide +kernel)
private theorem leaf_adv350Common_204_3_valid : leaf_adv350Common_204_3.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_204_3 (by decide +kernel)
private theorem leaf_adv350Common_204_4_valid : leaf_adv350Common_204_4.Valid model_adv350Common_204 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_adv350Common_204_4 (by decide +kernel)
private theorem leaf_adv350Common_204_5_valid : leaf_adv350Common_204_5.Valid model_adv350Common_204 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350Common_204_5 (by decide +kernel)
private theorem leaf_adv350Common_204_6_valid : leaf_adv350Common_204_6.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv350Common_204_6 (by decide +kernel)
private theorem leaf_adv350Common_204_7_valid : leaf_adv350Common_204_7.Valid model_adv350Common_204 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_204_7 (by decide +kernel)
private theorem leaf_adv350Common_204_8_valid : leaf_adv350Common_204_8.Valid model_adv350Common_204 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_204_8 (by decide +kernel)
private theorem leaf_adv350Common_204_9_valid : leaf_adv350Common_204_9.Valid model_adv350Common_204 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_204_9 (by decide +kernel)
private theorem leaf_adv350Common_204_10_valid : leaf_adv350Common_204_10.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_adv350Common_204_10 (by decide +kernel)
private theorem leaf_adv350Common_204_11_valid : leaf_adv350Common_204_11.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_204_11 (by decide +kernel)
private theorem leaf_adv350Common_204_12_valid : leaf_adv350Common_204_12.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_204_12 (by decide +kernel)
private theorem leaf_adv350Common_204_13_valid : leaf_adv350Common_204_13.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_204_13 (by decide +kernel)
private theorem leaf_adv350Common_204_14_valid : leaf_adv350Common_204_14.Valid model_adv350Common_204 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_204_14 (by decide +kernel)
private theorem leaf_adv350Common_204_15_valid : leaf_adv350Common_204_15.Valid model_adv350Common_204 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_204_15 (by decide +kernel)
private theorem leaf_adv350Common_204_16_valid : leaf_adv350Common_204_16.Valid model_adv350Common_204 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 true false) leaf_adv350Common_204_16 (by decide +kernel)
private theorem leaf_adv350Common_204_17_valid : leaf_adv350Common_204_17.Valid model_adv350Common_204 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 true true) leaf_adv350Common_204_17 (by decide +kernel)
private theorem leaf_adv350Common_204_18_valid : leaf_adv350Common_204_18.Valid model_adv350Common_204 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_204_18 (by decide +kernel)
private theorem leaf_adv350Common_204_19_valid : leaf_adv350Common_204_19.Valid model_adv350Common_204 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv350Common_204_19 (by decide +kernel)
private theorem leaf_adv350Common_204_20_valid : leaf_adv350Common_204_20.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv350Common_204_20 (by decide +kernel)
private theorem leaf_adv350Common_204_21_valid : leaf_adv350Common_204_21.Valid model_adv350Common_204 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_204) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv350Common_204_21 (by decide +kernel)

private theorem valid_adv350Common_204 : tree_adv350Common_204.Valid model_adv350Common_204 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_204_0_valid,leaf_adv350Common_204_1_valid⟩,⟨leaf_adv350Common_204_2_valid,leaf_adv350Common_204_3_valid⟩⟩,⟨⟨⟨leaf_adv350Common_204_4_valid,leaf_adv350Common_204_5_valid⟩,leaf_adv350Common_204_6_valid⟩,⟨⟨⟨leaf_adv350Common_204_7_valid,leaf_adv350Common_204_8_valid⟩,leaf_adv350Common_204_9_valid⟩,leaf_adv350Common_204_10_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_204_11_valid,leaf_adv350Common_204_12_valid⟩,⟨leaf_adv350Common_204_13_valid,⟨⟨⟨leaf_adv350Common_204_14_valid,leaf_adv350Common_204_15_valid⟩,⟨leaf_adv350Common_204_16_valid,leaf_adv350Common_204_17_valid⟩⟩,leaf_adv350Common_204_18_valid⟩⟩⟩,⟨leaf_adv350Common_204_19_valid,⟨leaf_adv350Common_204_20_valid,leaf_adv350Common_204_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_204 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_204.orders model_adv350Common_204.signs := by
    simpa only [model_adv350Common_204,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_204.orders model_adv350Common_204.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_204.orders model_adv350Common_204.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_204.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_204_0_valid
    · exact cap_adv350Common_204_1_valid
    · exact cap_adv350Common_204_2_valid
    · exact cap_adv350Common_204_3_valid
    · exact cap_adv350Common_204_4_valid
    · exact cap_adv350Common_204_5_valid
    · exact cap_adv350Common_204_6_valid
    · exact cap_adv350Common_204_7_valid
    · exact cap_adv350Common_204_8_valid
    · exact cap_adv350Common_204_9_valid
    · exact cap_adv350Common_204_10_valid
    · exact cap_adv350Common_204_11_valid
  have hExtra : model_adv350Common_204.extra.eval (chartPoint p X)≤model_adv350Common_204.extra.bound := by
    simp only [model_adv350Common_204,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_204.signs i (model_adv350Common_204.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_204 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_204,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_204 valid_adv350Common_204
private def model_adv350Common_205 : ChartReplay 64 103 11 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 176868637121650283133490294270236335742254031851305955096899089309202466649502226911418893149740544937064531722625580617835210556849496750040586687411448020662925337301307346201402225380248715911691110882896260600822035364206319233639274133372168096274694276790350112693995672926293347151026061734993074070773031681782172218593188375186554876200548295383647128525405290678293557462881993384617546338262132820745861478998321992918413077019913660883433429836607436153115030622318192440103466109455284332384960098977731196636725366583707541866495813880025338137534171772148900437542186869296692441776249190552146902056831657918476667512168548462079895914673043516258281266196771366335752492224653728391713000796240838707975086555108006019991682145339803654550096865809119171566302587257122518810829075499918484941694351691265403888836029224115596470277598303067956944135057522891965202302396514050277420733197255419118927992707526562385007225674960447276888216144209059772448573315664161156915541480327702783390245885679238584035788307729549351239077235419643068717041421909630951240235921097744253739056078903357938055333785363868956696217883094604533935939532764182337004758617382691529619049933715549487307352160456411230010518709365540614076204683173676421436015186325449707419713312949607332830691326096049866502686088826852355736577492209766969797799544286767199679370620883787123734276081478060461570824990058786712196828488886424366198913326955009402464375308635494340688975725568329806852494344124462639442010586095633796346606883861581318327392533477159022718803283348660696202935533234549532599329273973878839657978523772729602078788869343110644395206390299540064646801995216624099250539446362745286672162775666288945059505209894649311482234741723037576259236383819650315405173339394577665734864966902914240216700455951899674187475220278033716232298085562141061728646376465810232927578500163076322387364993075490541016425223990645763069319719792925096488622972525885203506792268061041166106463694643200179732048388210267030914658015628744625603353209795785513852535725870647905476869660373732304627848363646777604857148911049884313789864535255752063342821039364917778737786670778079759512066566564596668061646541011942923260540924674272359614390200233024609382738525664021136907831646468697433078796654266479537670418419225101360512463086867653755059854740145590768001351929913466669033525835961210389391800872153175872488701318811832702676444563490985657678359503134358387237817830202935139723332445618823815850127686846609590796575436716130902092371732199077830156732017492847403395177113641736294745861886535971332611258485687144573316453360150545080084064 j.val
  caps := ![cap_adv350Common_204_0,cap_adv350Common_204_1,cap_adv350Common_204_2,cap_adv350Common_204_4,cap_adv350Common_204_3,cap_adv350Common_204_6,cap_adv350Common_204_7,cap_adv350Common_204_8,cap_adv350Common_204_9,cap_adv350Common_204_10,cap_adv350Common_204_11]
  extra := asRow 0 0

private def leaf_adv350Common_205_0 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 179402668565899086758955379100547133739845667155760478715382633683267772331553091009461730979865974526325221976825019248431930027247429071188059301102121014902343365305141176122259014878215130785694945431392682062114897926195963759160691338084608 (-1123684786347622079121/250000000000000000000:ℚ) true)
private def leaf_adv350Common_205_1 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 1090306992588200788710838205372810958669375470202444143655555248373467190322467569869571443560528026990383097592388679387530525867947973265103765691618632441496116266006562980564041923161796496022520785635765110602258743666377260178272254998708480 (-2226617176823387613987/500000000000000000000:ℚ) true)
private def leaf_adv350Common_205_2 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 3592549775882598165124609560669189043229994494716242587214091921069041519517870255697439113433033050106653065644992512082608815635349632612001817269431011122945045701672869993527766545285562532069414652398749662614899265654633695944678196027521 (-460398815720554044123/100000000000000000000:ℚ) true)
private def leaf_adv350Common_205_3 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 371808589683686745781284420905732413026829667020342519430255695240286888555354814471997045352233375211159516324158452056017368353539165739287795566120224567087091449055861285325368884613748787366881611182796986884948254861125317947298654870495492 (-287278786532745382629/62500000000000000000:ℚ) true)
private def leaf_adv350Common_205_4 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 154628989334034490822558801717649939680483493611492539337441307732144187699325113676891574828125584835268265899461005227280639992410499013650709187645744996311528293937234476617612521866224016497437620468944356171266012689646737791918589378199681 (-1124321669932981034541/250000000000000000000:ℚ) true)
private def leaf_adv350Common_205_5 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 1994662701311062049263238312257396453120226182181804950019113140807129137041727871416371193192254135974001068669447108875543571582373017807078248488932900490653473733770379250101596464199326716204631314095416409546730876445029204822340743369687301 (-72200030327054340399/15625000000000000000:ℚ) true)
private def leaf_adv350Common_205_6 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 1667257670707208955093720342809764586019904745018463533912907796994587612160382376738500961491158381128718584748056669407673977243052618553273044219873293732936175912311966023504286475373378605720815676397210666330012584339048413855516177179181317 (-1140095242808724537/250000000000000000:ℚ) true)
private def leaf_adv350Common_205_7 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 2864234816932531470268883980266908708399152752571018505388061620243468490773913581623658818721268438952702310732562753182329191437765719906960668974537165002536167506090569807004792228638769132251667826460118111685496507577649526411760442060931328 (-1153006861432533782097/250000000000000000000:ℚ) true)
private def leaf_adv350Common_205_8 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 3145112969376092481626628805913661878084336021910471934586021833574932699542896924716471262375019361073096777660171022772922559665100022083047978585585059313513035076651300488449105737222895057597849304571920105520946151629806474588200821161521408 (-576886364624486674089/125000000000000000000:ℚ) true)
private def leaf_adv350Common_205_9 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 2585677003276954786680148585705021256246453669742199620451297227415334612324348056910335022742195727288772680046549028542614275732830735099317996163404996360821327794183559010090867922423356220594664736721869561002868281086241355117577891059159300 (-576469053375474629433/125000000000000000000:ℚ) true)
private def leaf_adv350Common_205_10 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 1306101130610902849111514848819601156045307466722228075598572672372328026504583043977380752574526801813917765057009342126477622360213102103962451753717076604080694357169223962199721582643354540386120565987102261194716896539850788932561608508539140 (-288765301199834136861/62500000000000000000:ℚ) true)
private def leaf_adv350Common_205_11 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 1222134627709627967245974735833305311306506220962906393084365512507556218474510943426056065542114105909594825208549892565736521322951235754539025058042658499785334602621537851884945801228777958354471568950766837271537292541972174157138656004485249 (-554128656786018369/125000000000000000:ℚ) true)
private def leaf_adv350Common_205_12 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 1252955076014065627838483017092149912981069897568176888416743765479980082611118525510062188606070067109337485970929890382292023588956776911102416141202942213053058405539624551923662841341965191050518621769535595178609969308223090170484352577798404 (-144637791433238997969/31250000000000000000:ℚ) true)
private def leaf_adv350Common_205_13 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 1201622643202178389034443307184069618217023686197668204146454677894490022894534570392490039348955368561124539691458793036549679989119358346310835878862560418467738395401823205206484729002572061673521218922034060922958338733379646595949124159713409 (-456489903202603268991/100000000000000000000:ℚ) true)
private def leaf_adv350Common_205_14 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 601917652347212700363791921087844392687654717111577897019758671152373298936525102741355183100390293151869060138361729063495235310156506034607358006182360728376459183858871233408829306450323285608544106443881053748941376619091292282048529014812802 (-457935116983184964063/100000000000000000000:ℚ) true)
private def leaf_adv350Common_205_15 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 336952403784542471068937087995545838672805231201576470799988702684309531337045002579265358311847564657244562716083469050758118144777500889673819488167154850378327422839019646897576158584115674252385887260628027113441702805110023080761767572750599 (-577640810619003307527/125000000000000000000:ℚ) true)
private def leaf_adv350Common_205_16 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 510228572902338740437084493948211065140291267666957709047328571526016136742458691145807995815507387530210722196698370812262137742179671650376450402919084847705853387696270571995816804965743862437899018877419746396321207265196170961021644939510024 (-288709025306007798543/62500000000000000000:ℚ) true)
private def leaf_adv350Common_205_17 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 366660413696738032711100128912950980797816910117270024187284547221331715645062574217152187131725175385043426912691843379912723146827939278090853759202979724119223450919810126553603748493651818646527952768626152977903917377987921762508181058248969 (-1151866458318547371339/250000000000000000000:ℚ) true)
private def leaf_adv350Common_205_18 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 2038095907290743056849916348311245175964625936088472408385141484959567855295857066090288366783629179136193651601676020251282329768590996183599539369549274447788066241562710447677553093306084689628293125097216126964524413522813842591627833561415946 (-284592322556369526417/62500000000000000000:ℚ) true)
private def leaf_adv350Common_205_19 : ReplayLeaf 103 11 := (decodeReplayLeaf 16 327343638705175022261129010104101616873447585709028925846661102766118999108006753646678412363093151453895079345226972071018940520578626802744912691452751176690566017753756039656675085985903283666697482339668641292212594896066663042278818467684481 (-17237341559845497171/3906250000000000000:ℚ) true)
private def leaf_adv350Common_205_20 : ReplayLeaf 103 11 := (decodeReplayLeaf 14 150116062589303273592800858013146907575525764366665056035854099557170322485598229007787417343143922303282823428856859653741880181741330147394382872322511616870604973427758209278719788891119811081051251343380436521089 (-463424040750829357071/100000000000000000000:ℚ) true)

private def tree_adv350Common_205 : ChartTree 103 11 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_205_0)
          (.leaf leaf_adv350Common_205_1))
        (.leaf leaf_adv350Common_205_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_205_3)
          (.leaf leaf_adv350Common_205_4))
        (.split 1 true
          (.leaf leaf_adv350Common_205_5)
          (.leaf leaf_adv350Common_205_6))))
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_205_7)
          (.leaf leaf_adv350Common_205_8))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_205_9)
              (.leaf leaf_adv350Common_205_10))
            (.leaf leaf_adv350Common_205_11))
          (.leaf leaf_adv350Common_205_12)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_205_13)
          (.leaf leaf_adv350Common_205_14))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_205_15)
                (.leaf leaf_adv350Common_205_16))
              (.split 0 true
                (.leaf leaf_adv350Common_205_17)
                (.leaf leaf_adv350Common_205_18)))
            (.leaf leaf_adv350Common_205_19))
          (.leaf leaf_adv350Common_205_20))))

private theorem support_adv350Common_205 : ∀ j, ((model_adv350Common_205.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_205_0_valid : leaf_adv350Common_205_0.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_205_0 (by decide +kernel)
private theorem leaf_adv350Common_205_1_valid : leaf_adv350Common_205_1.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_205_1 (by decide +kernel)
private theorem leaf_adv350Common_205_2_valid : leaf_adv350Common_205_2.Valid model_adv350Common_205 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350Common_205_2 (by decide +kernel)
private theorem leaf_adv350Common_205_3_valid : leaf_adv350Common_205_3.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv350Common_205_3 (by decide +kernel)
private theorem leaf_adv350Common_205_4_valid : leaf_adv350Common_205_4.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350Common_205_4 (by decide +kernel)
private theorem leaf_adv350Common_205_5_valid : leaf_adv350Common_205_5.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_205_5 (by decide +kernel)
private theorem leaf_adv350Common_205_6_valid : leaf_adv350Common_205_6.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_205_6 (by decide +kernel)
private theorem leaf_adv350Common_205_7_valid : leaf_adv350Common_205_7.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_205_7 (by decide +kernel)
private theorem leaf_adv350Common_205_8_valid : leaf_adv350Common_205_8.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_205_8 (by decide +kernel)
private theorem leaf_adv350Common_205_9_valid : leaf_adv350Common_205_9.Valid model_adv350Common_205 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_205_9 (by decide +kernel)
private theorem leaf_adv350Common_205_10_valid : leaf_adv350Common_205_10.Valid model_adv350Common_205 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_205_10 (by decide +kernel)
private theorem leaf_adv350Common_205_11_valid : leaf_adv350Common_205_11.Valid model_adv350Common_205 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_205_11 (by decide +kernel)
private theorem leaf_adv350Common_205_12_valid : leaf_adv350Common_205_12.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_205_12 (by decide +kernel)
private theorem leaf_adv350Common_205_13_valid : leaf_adv350Common_205_13.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) leaf_adv350Common_205_13 (by decide +kernel)
private theorem leaf_adv350Common_205_14_valid : leaf_adv350Common_205_14.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_adv350Common_205_14 (by decide +kernel)
private theorem leaf_adv350Common_205_15_valid : leaf_adv350Common_205_15.Valid model_adv350Common_205 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_205_15 (by decide +kernel)
private theorem leaf_adv350Common_205_16_valid : leaf_adv350Common_205_16.Valid model_adv350Common_205 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_205_16 (by decide +kernel)
private theorem leaf_adv350Common_205_17_valid : leaf_adv350Common_205_17.Valid model_adv350Common_205 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false) leaf_adv350Common_205_17 (by decide +kernel)
private theorem leaf_adv350Common_205_18_valid : leaf_adv350Common_205_18.Valid model_adv350Common_205 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true) leaf_adv350Common_205_18 (by decide +kernel)
private theorem leaf_adv350Common_205_19_valid : leaf_adv350Common_205_19.Valid model_adv350Common_205 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_205_19 (by decide +kernel)
private theorem leaf_adv350Common_205_20_valid : leaf_adv350Common_205_20.Valid model_adv350Common_205 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_205) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_adv350Common_205_20 (by decide +kernel)

private theorem valid_adv350Common_205 : tree_adv350Common_205.Valid model_adv350Common_205 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_205_0_valid,leaf_adv350Common_205_1_valid⟩,leaf_adv350Common_205_2_valid⟩,⟨⟨leaf_adv350Common_205_3_valid,leaf_adv350Common_205_4_valid⟩,⟨leaf_adv350Common_205_5_valid,leaf_adv350Common_205_6_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_205_7_valid,leaf_adv350Common_205_8_valid⟩,⟨⟨⟨leaf_adv350Common_205_9_valid,leaf_adv350Common_205_10_valid⟩,leaf_adv350Common_205_11_valid⟩,leaf_adv350Common_205_12_valid⟩⟩,⟨⟨leaf_adv350Common_205_13_valid,leaf_adv350Common_205_14_valid⟩,⟨⟨⟨⟨leaf_adv350Common_205_15_valid,leaf_adv350Common_205_16_valid⟩,⟨leaf_adv350Common_205_17_valid,leaf_adv350Common_205_18_valid⟩⟩,leaf_adv350Common_205_19_valid⟩,leaf_adv350Common_205_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_205 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_205.orders model_adv350Common_205.signs := by
    simpa only [model_adv350Common_205,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_205.orders model_adv350Common_205.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_205.orders model_adv350Common_205.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_205.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_204_0_valid
    · exact cap_adv350Common_204_1_valid
    · exact cap_adv350Common_204_2_valid
    · exact cap_adv350Common_204_4_valid
    · exact cap_adv350Common_204_3_valid
    · exact cap_adv350Common_204_6_valid
    · exact cap_adv350Common_204_7_valid
    · exact cap_adv350Common_204_8_valid
    · exact cap_adv350Common_204_9_valid
    · exact cap_adv350Common_204_10_valid
    · exact cap_adv350Common_204_11_valid
  have hExtra : model_adv350Common_205.extra.eval (chartPoint p X)≤model_adv350Common_205.extra.bound := by
    simp only [model_adv350Common_205,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_205.signs i (model_adv350Common_205.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_205 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_205,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_205 valid_adv350Common_205
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_204 p ha hb X h
  · exact middlePrimal_replay_adv350Common_205 p ha hb X h

#print axioms solution
