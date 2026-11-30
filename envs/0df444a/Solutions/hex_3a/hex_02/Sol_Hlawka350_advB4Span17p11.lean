-- Prove2me | solution 1 for Hlawka350.advB4Span17p11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:26:59.011954+00:00
-- url     : https://prove2.me/submissions/8ced25e2-ba59-495f-9911-d63bb5698cdd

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
private def cap_adv350B4Span17_16_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_0_valid : cap_adv350B4Span17_16_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(127741/20000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_1_valid : cap_adv350B4Span17_16_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127741/20000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_2_valid : cap_adv350B4Span17_16_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(635967/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_3_valid : cap_adv350B4Span17_16_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(7456141/100000000:ℚ),(4030653/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_4_valid : cap_adv350B4Span17_16_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_4) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_5_valid : cap_adv350B4Span17_16_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_5) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_6_valid : cap_adv350B4Span17_16_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_6) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_7_valid : cap_adv350B4Span17_16_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_7) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_8_valid : cap_adv350B4Span17_16_8.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_8) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_9_valid : cap_adv350B4Span17_16_9.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_9) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_10_valid : cap_adv350B4Span17_16_10.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_10) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_16_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_16_11_valid : cap_adv350B4Span17_16_11.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_16_11) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_16 : ChartReplay 64 122 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 117359094271970321423338605206514097756529295734265675757325721563699497204230267162235216218115804652102903409207905519507522166207880310871961024280670600047241921160173898905619298581889526255444504965723172731259421827797827168655785483591253263750734424676619806209843148105070268410837052578883514922055945733747411510368483035851559348318669247983298161183617255764938935620264333523213655542548197305734371882660419303825281275940596290166970392257385810483632217365393295566542762328979289100411027552832551267350057052483229405348806945905007365377755610893630830789001473698411084299713360897241551938940709448063447131346340729775187554561847540443767459530450044863470722283445234408835516639523739970647930927252985687560629093797311568964560968395317342591134264569270646998788385820015764358556825409760874434220565508714785077130085403040633342835422266999111047559405936191924176401350473482831734399883964807437810636316385283131033464947207698355107457992930940209182215587044480815520326523035328335584370734182859381784627346618632938809291376357668502257209205262371513878243693750180392801690606138296845630070926369771701419803815420597778009332238828263254400476394742820056242013430861456960831430056608215002935137458990081628601761488766848899183913691857252902408517613517943397843784203698674954465960490110855048820273208217012562311955877443801128178875980977040376694033897674450836009429900700644999842997789397487668229574853296615599580352804675781593481478810358952287557700373282845971459162919819346307856775036931574012792282413451087759149670286559786248840208305032061173977662148692621486245679226038635582265437151120143382529822973375283277526720018902680093883590327863292182636729858598920939297488762194574201958921340678840029674157678695771526647036516980336991125964121892531419247989965907722077829510097795470361115103350432964098080698860082019430030629921251237106243062540692719438181227982356974814052393804525604754026208768898902527861871327004870588309671839040517065911261924650216755199599172254918113432865882139149828639565504800703653353379221815865836729682308699162355279265677864335038151794179950039987745092860955867287490067944368802868108151806361116127907366476169278713709469416290291192446273446183772951168443698334320062537097886411879278678368821761723517180251007053457070000149216245118798036861217214816029867506624760768950732591447280589144423375567265688419989817408098854966922839770024286900452021980825490325763133285174450263254413474456329988976133842718155691187456997420313078373332777143906670189490801011584908152177925024445101057731927666484920711457707247400622733152602250171941561270319484560973752970733789275413578271757519085792037592464169735901444597214974488042140419534636557785791482473421830598957878193983566538412572435793458388168409675998646052512150873673515562900791220740820654385834776422083501478388964517445528227572042454361156796076779249276771425203685707864393640135705972889816989699359503755215991412169484218119491286333390792185772102978389718967386606567488586589008236511567734515761512195600292148913220613769427912696953106674522 j.val
  caps := ![cap_adv350B4Span17_16_0,cap_adv350B4Span17_16_1,cap_adv350B4Span17_16_2,cap_adv350B4Span17_16_3,cap_adv350B4Span17_16_4,cap_adv350B4Span17_16_5,cap_adv350B4Span17_16_6,cap_adv350B4Span17_16_7,cap_adv350B4Span17_16_8,cap_adv350B4Span17_16_9,cap_adv350B4Span17_16_10,cap_adv350B4Span17_16_11]
  extra := asRow 0 0

private def leaf_adv350B4Span17_16_0 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4420432903689564513876392848249355809264055708328749987119869369906314181857092880681901153484735070023043946509714128167487343450893134141331272044382616644101552092564527801065974875886345291552263679129886816105292186407258504884630833068146944 (-2545654747133247741/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_1 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4362685788899383391542858525514485911244069181839932045121562350013469912935688742321534571674777037969736175987575605111827292854201849575531267700769799620146853388659955950286609280484061018518210068633666658961171813224279765754992318449090816 (-2512399145980984617/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_2 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4385411111400716354202508026010961050462789902887219690035360591281668980369067060387008154937760727360548053487482661529298125696290008850933075717378836462088668484133542965774037132057169948972656561527064726633753259797739012346621972982874242 (-631371570725211657/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_3 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4405059431757520762540869167590431748057964695173918491896963698978965678056172361633101603772877359021515964421990534287659736847251692793547665958320774348718172122403359812991921156829809526575454300889600262470426425363012410266537996270600448 (-1268400710098500243/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_4 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4202138598864640410559614549912065240305450090551315596617872163504346070539585916318435446562213796288961055169185207498891859865751673165066646135354463340775789218852302287878534633956298230845954827575308004957580853011276824386067043974492290 (-2419942657866034581/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_5 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4219381016263881822953407850685243803139836870271821733078163330500745315729505768630155697094231684587561949072754441633354121843216288429582960997590614191930888908590194213848389607300976993343084839798110098633065699642344752213377077787918598 (-2429872290640951917/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_6 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4367362880085421130328409503512569702339925168912210438721307647049448385231406413704570776567008610354292215007479284455422061276776544533373176695509205470278508515813125443676862681349408440098942378268606416746202069714795204166758207928303879 (-2515092623055645831/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_7 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4384270959073488693930147971203886530260626933206570351371962162415097310102990559382976283396848826072444469785191594753611738374352629156369590533448709827434697553555683870009110343935261443294862372375237237567998182857558167820187892130677254 (-1262414849753355999/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_8 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4369170927827054929931062860911507576738044175467778271951991192862112517015382715087469604954727586473609614970414727991122651559124375965338670555202053733112123555922653103282817904196077193650221699856564760745208134831559799960589478436999300 (-503226765169993407/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_9 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4271451671204897717642499822128225570531806820341962715798473698606304334795361361898764424551347732413356869101897432723715115526649585816048710061368973993159440815198859711186204702959737012108331585186569802055709776429607448263961481348022793 (-2459858900339046339/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_10 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 3617960626602195258539285552977007481505308858324488589025574110401954043207229610124111560990154665826520112773721101372920109886935415752829712970323250584715935661564104356668561488639016555242970722945318525407712050251506573689511639509008905 (-2440912197530897283/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_11 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 4383076264471953691055818428535250964527255208132150694775672375294495564328206106687965190968105248490289072814224954975263055310938095168209113509347440267232579441999493956657345995884556927699855163663083025150469590427289564675484445034316038 (-2524141668842682603/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_12 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 3688406766504344645432190729127087690001974241537422391115319520916386767479392954532914359618120330330665020027438963330384770827362309865760350669938277127757484801215656046835555470110123820412282306220864897886334267754030630132221208202215686 (-77068550446571613/15625000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_13 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 3228817518288494313081734844100801304760973006186024971258217572596129193792391379418965295748002421682556174589847481795306387023401696167156314721367181062320925025685112106910432407931651680684606759358767185500378081109481002431446595982754055 (-1272996907477404783/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_14 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 3746027319254958470576982383594474268301363821235853355434973746384375413324080326237392210207162148848014025964148444719824461704891318276617368502089944218447462302813674064939530338472008904080763181631021999962829292290798824221342358042739200 (-1253795837920410679911/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_15 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 2959584766535712223367521227044911848327073903113069513578518189106484836070942386476192388092129858918311121640758787406317170697806934349880038005317721837455106813373540173955688701766764698234813620974736776107904189058756778783760599522082950 (-494034332166482697/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_16 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 3895991510835985102497683245398922036721918853536586161765928882340743756698237485700826743113541369604738746178798983767574862790017911620535827087136789059328546584240433497190913236854545331876085694665025229825356841558721892608277764209017094 (-2485991898565921167/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_17 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 3249647223264898898552638915795008838511496632063585532570678442595515956620660074988622825650187229500510626480058954455610984097600021788658275342707229590110826047024298180471446147425431835072071824682843344089178894261203382905435952278307078 (-494559809479791513/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_18 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 2914781413824731662490713665314216989707714974483990034986498701511288479016504776045630679305271961675280722780770448369996676508007165199683521598947190247505702111422894392129435517398352472394700348284387294819381267979682071884883405905318151 (-1264965023416203204783/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_19 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 3352611029520105168349268986428553357943987558964847496134896490468542979028755760346632011983225277865066290941789467846326606617686090532125733197240356602422565430402720585865344562731572202908431360384175405696902224038856536474348881629577482 (-2463883974931496169/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_20 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 2791680568639267366635656133290239615873584020613569720773532914633577935679275787264866455071003272668888684879933732391744317321621181858252356370130669202814903722977744734723174051029089447263897689352790238469384139842426249487761821204357250 (-24717659566436007/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_16_21 : ReplayLeaf 122 12 := (decodeReplayLeaf 16 2284914128527398984590083842310024516795081244022123569790749028904142108542148232342042598090533301502264023079452833742342516024422157954420125456557436727399995854334521783921275849003219659968615804084762768240799618764606059391393162003120395 (-1268546325818407750569/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_16 : ChartTree 122 12 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.split 0 true
              (.split 2 false
                (.split 1 false
                  (.split 2 true
                    (.leaf leaf_adv350B4Span17_16_0)
                    (.leaf leaf_adv350B4Span17_16_1))
                  (.leaf leaf_adv350B4Span17_16_2))
                (.leaf leaf_adv350B4Span17_16_3))
              (.leaf leaf_adv350B4Span17_16_4))
            (.leaf leaf_adv350B4Span17_16_5))
          (.leaf leaf_adv350B4Span17_16_6))
        (.leaf leaf_adv350B4Span17_16_7))
      (.split 1 true
        (.leaf leaf_adv350B4Span17_16_8)
        (.split 2 true
          (.leaf leaf_adv350B4Span17_16_9)
          (.leaf leaf_adv350B4Span17_16_10))))
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.leaf leaf_adv350B4Span17_16_11)
            (.leaf leaf_adv350B4Span17_16_12))
          (.leaf leaf_adv350B4Span17_16_13))
        (.split 1 true
          (.leaf leaf_adv350B4Span17_16_14)
          (.leaf leaf_adv350B4Span17_16_15)))
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.leaf leaf_adv350B4Span17_16_16)
            (.leaf leaf_adv350B4Span17_16_17))
          (.leaf leaf_adv350B4Span17_16_18))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv350B4Span17_16_19)
            (.leaf leaf_adv350B4Span17_16_20))
          (.leaf leaf_adv350B4Span17_16_21))))

private theorem support_adv350B4Span17_16 : ∀ j, ((model_adv350B4Span17_16.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_16_0_valid : leaf_adv350B4Span17_16_0.Valid model_adv350B4Span17_16 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B4Span17_16_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_1_valid : leaf_adv350B4Span17_16_1.Valid model_adv350B4Span17_16 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B4Span17_16_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_2_valid : leaf_adv350B4Span17_16_2.Valid model_adv350B4Span17_16 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_16_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_3_valid : leaf_adv350B4Span17_16_3.Valid model_adv350B4Span17_16 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_adv350B4Span17_16_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_4_valid : leaf_adv350B4Span17_16_4.Valid model_adv350B4Span17_16 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B4Span17_16_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_5_valid : leaf_adv350B4Span17_16_5.Valid model_adv350B4Span17_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_16_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_6_valid : leaf_adv350B4Span17_16_6.Valid model_adv350B4Span17_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv350B4Span17_16_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_7_valid : leaf_adv350B4Span17_16_7.Valid model_adv350B4Span17_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B4Span17_16_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_8_valid : leaf_adv350B4Span17_16_8.Valid model_adv350B4Span17_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B4Span17_16_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_9_valid : leaf_adv350B4Span17_16_9.Valid model_adv350B4Span17_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B4Span17_16_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_10_valid : leaf_adv350B4Span17_16_10.Valid model_adv350B4Span17_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B4Span17_16_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_11_valid : leaf_adv350B4Span17_16_11.Valid model_adv350B4Span17_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_adv350B4Span17_16_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_12_valid : leaf_adv350B4Span17_16_12.Valid model_adv350B4Span17_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_16_12 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_13_valid : leaf_adv350B4Span17_16_13.Valid model_adv350B4Span17_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv350B4Span17_16_13 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_14_valid : leaf_adv350B4Span17_16_14.Valid model_adv350B4Span17_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_16_14 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_15_valid : leaf_adv350B4Span17_16_15.Valid model_adv350B4Span17_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_16_15 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_16_valid : leaf_adv350B4Span17_16_16.Valid model_adv350B4Span17_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_adv350B4Span17_16_16 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_17_valid : leaf_adv350B4Span17_16_17.Valid model_adv350B4Span17_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_16_17 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_18_valid : leaf_adv350B4Span17_16_18.Valid model_adv350B4Span17_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv350B4Span17_16_18 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_19_valid : leaf_adv350B4Span17_16_19.Valid model_adv350B4Span17_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_adv350B4Span17_16_19 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_20_valid : leaf_adv350B4Span17_16_20.Valid model_adv350B4Span17_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_16_20 (by decide +kernel)
private theorem leaf_adv350B4Span17_16_21_valid : leaf_adv350B4Span17_16_21.Valid model_adv350B4Span17_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B4Span17_16_21 (by decide +kernel)

private theorem valid_adv350B4Span17_16 : tree_adv350B4Span17_16.Valid model_adv350B4Span17_16 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_16_0_valid,leaf_adv350B4Span17_16_1_valid⟩,leaf_adv350B4Span17_16_2_valid⟩,leaf_adv350B4Span17_16_3_valid⟩,leaf_adv350B4Span17_16_4_valid⟩,leaf_adv350B4Span17_16_5_valid⟩,leaf_adv350B4Span17_16_6_valid⟩,leaf_adv350B4Span17_16_7_valid⟩,⟨leaf_adv350B4Span17_16_8_valid,⟨leaf_adv350B4Span17_16_9_valid,leaf_adv350B4Span17_16_10_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B4Span17_16_11_valid,leaf_adv350B4Span17_16_12_valid⟩,leaf_adv350B4Span17_16_13_valid⟩,⟨leaf_adv350B4Span17_16_14_valid,leaf_adv350B4Span17_16_15_valid⟩⟩,⟨⟨⟨leaf_adv350B4Span17_16_16_valid,leaf_adv350B4Span17_16_17_valid⟩,leaf_adv350B4Span17_16_18_valid⟩,⟨⟨leaf_adv350B4Span17_16_19_valid,leaf_adv350B4Span17_16_20_valid⟩,leaf_adv350B4Span17_16_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_16 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_16.orders model_adv350B4Span17_16.signs := by
    simpa only [model_adv350B4Span17_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_16.orders model_adv350B4Span17_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_16.orders model_adv350B4Span17_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_16.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_16_0_valid
    · exact cap_adv350B4Span17_16_1_valid
    · exact cap_adv350B4Span17_16_2_valid
    · exact cap_adv350B4Span17_16_3_valid
    · exact cap_adv350B4Span17_16_4_valid
    · exact cap_adv350B4Span17_16_5_valid
    · exact cap_adv350B4Span17_16_6_valid
    · exact cap_adv350B4Span17_16_7_valid
    · exact cap_adv350B4Span17_16_8_valid
    · exact cap_adv350B4Span17_16_9_valid
    · exact cap_adv350B4Span17_16_10_valid
    · exact cap_adv350B4Span17_16_11_valid
  have hExtra : model_adv350B4Span17_16.extra.eval (chartPoint p X)≤model_adv350B4Span17_16.extra.bound := by
    simp only [model_adv350B4Span17_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_16.signs i (model_adv350B4Span17_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_16 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_16 valid_adv350B4Span17_16
private def cap_adv350B4Span17_17_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_17_4_valid : cap_adv350B4Span17_17_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_17_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_17 : ChartReplay 64 24 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1137984964563585779809499740415842376230366877774970547305450757935861264249336351454339273732999385911952174000759469547468158659626772218530100064072625184206317358007730651115246659188897902710379678474903342095987794961829082480498711957099322909047148980781903998790415207658008252238093280034074460419127288727228591835774904106138964136079975293979796562290897934572332531236002591584151943446778751189155343745136716147361872943002669545640920157481876603123684286256024388353363554735699963022640601342592720883521193654368529911217030279216349132927415015482057636642104857476476093538911114282399053531220834924 j.val
  caps := ![cap_adv350B4Span17_16_6,cap_adv350B4Span17_16_0,cap_adv350B4Span17_16_5,cap_adv350B4Span17_16_7,cap_adv350B4Span17_17_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_17_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4410646159928087684776985209134996408374652984330855105356367933839510220832189344411379404838086384834522027770232926097256651061225254313871154653908702419132924704106103916544589415619230973630367804941313124719984258486187094968030662196625664 (-2540018721339732399/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_17_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4158668276007745877616570969467354539899151597020648927521425574475542234902881056525451278895652863220714058115041166885885003217692387554186413157947513918714591749177837064703559828267292214875745295124694575498637849473220380923762384446500994 (-2394908819676086883/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_17_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4154238266012763472067649669838445355452307878947973941932303365164090154129583171658671678094206998182810536521281084178869298292109697624568499224147581934502301770911485485933644388675904304608133546590328263988193067590154138781780250178154624 (-598089406053088029/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_17_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4273126514939462286655896999824820783977149517667036931836924440347205519974959459523085390148506711268362253705737072499374639136257510453642623459709226568537098845160632210901722958065036852708110323238044228199794488225646161084997954436030594 (-1230411700023495956361/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_17 : ChartTree 24 5 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_adv350B4Span17_17_0)
        (.leaf leaf_adv350B4Span17_17_1))
      (.leaf leaf_adv350B4Span17_17_2))
    (.leaf leaf_adv350B4Span17_17_3)

private theorem support_adv350B4Span17_17 : ∀ j, ((model_adv350B4Span17_17.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_17_0_valid : leaf_adv350B4Span17_17_0.Valid model_adv350B4Span17_17 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_17) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350B4Span17_17_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_17_1_valid : leaf_adv350B4Span17_17_1.Valid model_adv350B4Span17_17 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_17) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B4Span17_17_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_17_2_valid : leaf_adv350B4Span17_17_2.Valid model_adv350B4Span17_17 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_17) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_17_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_17_3_valid : leaf_adv350B4Span17_17_3.Valid model_adv350B4Span17_17 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_17) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B4Span17_17_3 (by decide +kernel)

private theorem valid_adv350B4Span17_17 : tree_adv350B4Span17_17.Valid model_adv350B4Span17_17 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_17_0_valid,leaf_adv350B4Span17_17_1_valid⟩,leaf_adv350B4Span17_17_2_valid⟩,leaf_adv350B4Span17_17_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_17 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_17.orders model_adv350B4Span17_17.signs := by
    simpa only [model_adv350B4Span17_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_17.orders model_adv350B4Span17_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_17.orders model_adv350B4Span17_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_17.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_16_6_valid
    · exact cap_adv350B4Span17_16_0_valid
    · exact cap_adv350B4Span17_16_5_valid
    · exact cap_adv350B4Span17_16_7_valid
    · exact cap_adv350B4Span17_17_4_valid
  have hExtra : model_adv350B4Span17_17.extra.eval (chartPoint p X)≤model_adv350B4Span17_17.extra.bound := by
    simp only [model_adv350B4Span17_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_17.signs i (model_adv350B4Span17_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_17 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_17 valid_adv350B4Span17_17
private def model_adv350B4Span17_18 : ChartReplay 64 24 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1201924326615263023585149254037955144582586297194416178555707528741050009169698052778104107248724279195726352704180099290926508407842965747325504746819374898848989656910831886101972288325611008976867818968153860428825120173120057450912123962226860149081312887517291966290608184788581779195622921605007750346733173804140893846968304451739282450961296280785315271105994235533216647852890963172954094965838366223507939713246493490466261096110069221434222392545649231341445570179148671110451053023012650519059524892382043476345760385375577338670388036845507372061767583437163934935630086053277148238536799864347129050791054743 j.val
  caps := ![cap_adv350B4Span17_16_6,cap_adv350B4Span17_16_0,cap_adv350B4Span17_16_7,cap_adv350B4Span17_17_4,cap_adv350B4Span17_16_5]
  extra := asRow 0 0

private def leaf_adv350B4Span17_18_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4425078269713183077308668248285029549752282182148210917922056630076376714337869648114668366253916156700427376239128285614902342596818122050166392155049353894163765159439052988668680530248024712470432721050031411774602624332594396730739355191247104 (-254832998924111007/50000000000000000:ℚ) true)
private def leaf_adv350B4Span17_18_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4105147432115304499754217930893787994353672302172609364963383581314706481132877894797529196321896882282652614100693383875239070578679307818872445054296541857372653564478943201118184433547987770259938095474981025413762908286137999674041554207477888 (-1182043542026596893/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_18_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4174775594184445728586067666981531548626193657906378457669447746874510887873453692984542247568520040574717725722126843282795383758742295647858283284818006716417073202401902592097249153583040603352282296161949855963149479480947290623127461925183616 (-2404184732854959/500000000000000:ℚ) true)
private def leaf_adv350B4Span17_18_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4203269791047474997176509473142190243396339853347345499489458074226455354056703583192440973802135120832279631317429242041907352126567193378287535621088812555937885758101872970372586613635887581759251072818515721587933928128279636486676142001254528 (-2420594079759930099/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_18_4 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4339897302589457483533316722899164237344612557028283383493739820332377821109545559662317910326969982078405629509026543868740407501681172192187436157415323174389367325402194472036910563085391285886899426535790606996145854815514729420374059826290816 (-2499275620353236433/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_18 : ChartTree 24 5 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350B4Span17_18_0)
          (.leaf leaf_adv350B4Span17_18_1))
        (.leaf leaf_adv350B4Span17_18_2))
      (.leaf leaf_adv350B4Span17_18_3))
    (.leaf leaf_adv350B4Span17_18_4)

private theorem support_adv350B4Span17_18 : ∀ j, ((model_adv350B4Span17_18.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_18_0_valid : leaf_adv350B4Span17_18_0.Valid model_adv350B4Span17_18 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_adv350B4Span17_18_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_18_1_valid : leaf_adv350B4Span17_18_1.Valid model_adv350B4Span17_18 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B4Span17_18_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_18_2_valid : leaf_adv350B4Span17_18_2.Valid model_adv350B4Span17_18 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_18) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_18_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_18_3_valid : leaf_adv350B4Span17_18_3.Valid model_adv350B4Span17_18 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_18) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv350B4Span17_18_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_18_4_valid : leaf_adv350B4Span17_18_4.Valid model_adv350B4Span17_18 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_18) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B4Span17_18_4 (by decide +kernel)

private theorem valid_adv350B4Span17_18 : tree_adv350B4Span17_18.Valid model_adv350B4Span17_18 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_18_0_valid,leaf_adv350B4Span17_18_1_valid⟩,leaf_adv350B4Span17_18_2_valid⟩,leaf_adv350B4Span17_18_3_valid⟩,leaf_adv350B4Span17_18_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_18 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_18.orders model_adv350B4Span17_18.signs := by
    simpa only [model_adv350B4Span17_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_18.orders model_adv350B4Span17_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_18.orders model_adv350B4Span17_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_18.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_16_6_valid
    · exact cap_adv350B4Span17_16_0_valid
    · exact cap_adv350B4Span17_16_7_valid
    · exact cap_adv350B4Span17_17_4_valid
    · exact cap_adv350B4Span17_16_5_valid
  have hExtra : model_adv350B4Span17_18.extra.eval (chartPoint p X)≤model_adv350B4Span17_18.extra.bound := by
    simp only [model_adv350B4Span17_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_18.signs i (model_adv350B4Span17_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_18 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_18 valid_adv350B4Span17_18
private def model_adv350B4Span17_19 : ChartReplay 64 32 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1483773042971609941681230531317878185414268347541562240006210572873772968402364140550612103758725977099469251475167988025616078967823325585470317603901982575960330992169914900773874158030746985198904408872418572511565808921436810999601625425507445714468313848267705183641101445973110736263247830772169759779941328036415760163360300144179755498665640164346509642809511647098400318467709989197597860312130570644055452988737146865727835168546271776836456011400583724758619413671688415818368168464456457476762070226207950397369292397593190722058049193373752560579636508982021959111490476095844999309299016797609826356418702635108901193955981632360532064181749214846469502826136205409154797135017753032357152023898672055760728910566034923772129271281363413011230870847872501055493826424712726507298928138083351629111097379758114110060 j.val
  caps := ![cap_adv350B4Span17_16_0,cap_adv350B4Span17_16_8,cap_adv350B4Span17_16_10,cap_adv350B4Span17_16_11]
  extra := asRow 0 0

private def leaf_adv350B4Span17_19_0 : ReplayLeaf 32 4 := (decodeReplayLeaf 16 4409450631824748388466308197306854231244687665562951025133989034073548857779556640747052322040967696897284855970683650255682835743315093417643731421310674778273022494899115165887385758518482363408284564589763735672272527733415804229798673949728898 (-2539330234045850433/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_19_1 : ReplayLeaf 32 4 := (decodeReplayLeaf 16 4235146546607034010892970248107038582997767774045295427502925487325660167967898850449820605384089853366173297222735694529594552557718117545254288209479454308709103717916945156291844090953414450546365765897537605144924320492330047130042281779679360 (-304868925877551171/62500000000000000:ℚ) true)
private def leaf_adv350B4Span17_19_2 : ReplayLeaf 32 4 := (decodeReplayLeaf 16 4329142238107055807174843871709787132496520096425409578779120102726660278715688222092913417434700418216997840287018714338028308496376707759221582486509345196980062644129143040546237196886369431398674436757497658138068218706488028142611895960088704 (-1246540989446227491/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_19_3 : ReplayLeaf 32 4 := (decodeReplayLeaf 16 4333023465304825000071474620028383788076012130171051627918619429637788569192621918099717421048832378270846265669757971584674344076858108538715646106848798280487143960705535104257396412846137603215688417366962537219442102119795587751006372033745024 (-499063417606480137/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_19_4 : ReplayLeaf 32 4 := (decodeReplayLeaf 16 4078157289257791355229856799334576787084182864574572793025261677747275641008666342307813822746930750453121924901755326523857381107508855727550066255090779956499980328242877618899688923214250137500118932973923814334144052838002779219126535191957632 (-126549694912008901263/25000000000000000000:ℚ) true)

private def tree_adv350B4Span17_19 : ChartTree 32 4 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_19_0)
          (.leaf leaf_adv350B4Span17_19_1))
        (.leaf leaf_adv350B4Span17_19_2))
      (.leaf leaf_adv350B4Span17_19_3))
    (.leaf leaf_adv350B4Span17_19_4)

private theorem support_adv350B4Span17_19 : ∀ j, ((model_adv350B4Span17_19.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_19_0_valid : leaf_adv350B4Span17_19_0.Valid model_adv350B4Span17_19 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_19_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_19_1_valid : leaf_adv350B4Span17_19_1.Valid model_adv350B4Span17_19 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_19_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_19_2_valid : leaf_adv350B4Span17_19_2.Valid model_adv350B4Span17_19 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_19) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_19_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_19_3_valid : leaf_adv350B4Span17_19_3.Valid model_adv350B4Span17_19 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_19) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_19_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_19_4_valid : leaf_adv350B4Span17_19_4.Valid model_adv350B4Span17_19 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_19) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_19_4 (by decide +kernel)

private theorem valid_adv350B4Span17_19 : tree_adv350B4Span17_19.Valid model_adv350B4Span17_19 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_19_0_valid,leaf_adv350B4Span17_19_1_valid⟩,leaf_adv350B4Span17_19_2_valid⟩,leaf_adv350B4Span17_19_3_valid⟩,leaf_adv350B4Span17_19_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_19 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_19.orders model_adv350B4Span17_19.signs := by
    simpa only [model_adv350B4Span17_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_19.orders model_adv350B4Span17_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_19.orders model_adv350B4Span17_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_19.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_16_0_valid
    · exact cap_adv350B4Span17_16_8_valid
    · exact cap_adv350B4Span17_16_10_valid
    · exact cap_adv350B4Span17_16_11_valid
  have hExtra : model_adv350B4Span17_19.extra.eval (chartPoint p X)≤model_adv350B4Span17_19.extra.bound := by
    simp only [model_adv350B4Span17_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_19.signs i (model_adv350B4Span17_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_19 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_19 valid_adv350B4Span17_19
private def model_adv350B4Span17_20 : ChartReplay 64 29 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1762727819889466659787458162724241788952593623442768375748316971727573491227641274289961283340082513582469994061739317693271019054623871921205018090923867425887148825093986881458243194348962624867861943760274372707076567255512554653549058187265135348434479616910772239789448951532488462455487409311458643710697770612801062300739978248564669493849891809816141604989161967237345023422427312355215775257945215505409900559414274767057732304951946086955421143804823869711107850733718169867852898652235613257046848530314426059023738512799397974622977272607561390337955088935333994312353298611155392001433038587711172043688154534118490524119368109125088976848597859948265850351843731518864451661517287351575653941227057733427282730926077954261784246533257836 j.val
  caps := ![cap_adv350B4Span17_17_4,cap_adv350B4Span17_16_0,cap_adv350B4Span17_16_8,cap_adv350B4Span17_16_10,cap_adv350B4Span17_16_11]
  extra := asRow 0 0

private def leaf_adv350B4Span17_20_0 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4419188042698194990338073001627631022387666866448159995708864261025625064028700800198969350959849853429641343116508272205752991193489709447142641951178586623748057428942816890685733478470307657764148682330927669257272681513521638953072212505424000 (-2544937904608259517/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_20_1 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4167860941358343802107616329958433797814736957780888382046776083122008185411186642100557599761221167007896856651280324378160603730691640032861434823133311493015300213537845864151414209370290063353248719976558568148404300214120510793985259863613570 (-1237685401347919022007/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_20_2 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4165358742895473898381898518800729623840903409486481709445410425070841998907471191542318890376939358623710588123336926899905538839350118391975151182397134473091910359091127500214556139392734608559892916610015776033579224820613600573991938046369920 (-2500105320951610767/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_20_3 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4291928336073398760617733560180392712451824909576679983914378821709278594798158630394666490240483957012700195284279045234270866049815158966396325508541446386320396376020544704278351242321081626015502852417779667014938620724227646814161643402678400 (-49433021515179603/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_20_4 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4362557637997001479806794397797251810895446400503467233842829023408466772590396958445314071602258399193790840074055934671307995714317699739905106740130526340427270079671187969278615007266281189854742208069998788370981593926403670473554531787210882 (-12561626798425659/2500000000000000:ℚ) true)

private def tree_adv350B4Span17_20 : ChartTree 29 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B4Span17_20_0)
          (.leaf leaf_adv350B4Span17_20_1))
        (.leaf leaf_adv350B4Span17_20_2))
      (.leaf leaf_adv350B4Span17_20_3))
    (.leaf leaf_adv350B4Span17_20_4)

private theorem support_adv350B4Span17_20 : ∀ j, ((model_adv350B4Span17_20.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_20_0_valid : leaf_adv350B4Span17_20_0.Valid model_adv350B4Span17_20 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B4Span17_20_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_20_1_valid : leaf_adv350B4Span17_20_1.Valid model_adv350B4Span17_20 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_20_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_20_2_valid : leaf_adv350B4Span17_20_2.Valid model_adv350B4Span17_20 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_20) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span17_20_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_20_3_valid : leaf_adv350B4Span17_20_3.Valid model_adv350B4Span17_20 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_20) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_20_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_20_4_valid : leaf_adv350B4Span17_20_4.Valid model_adv350B4Span17_20 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_20) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B4Span17_20_4 (by decide +kernel)

private theorem valid_adv350B4Span17_20 : tree_adv350B4Span17_20.Valid model_adv350B4Span17_20 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_20_0_valid,leaf_adv350B4Span17_20_1_valid⟩,leaf_adv350B4Span17_20_2_valid⟩,leaf_adv350B4Span17_20_3_valid⟩,leaf_adv350B4Span17_20_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_20 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_20.orders model_adv350B4Span17_20.signs := by
    simpa only [model_adv350B4Span17_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_20.orders model_adv350B4Span17_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_20.orders model_adv350B4Span17_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_20.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_17_4_valid
    · exact cap_adv350B4Span17_16_0_valid
    · exact cap_adv350B4Span17_16_8_valid
    · exact cap_adv350B4Span17_16_10_valid
    · exact cap_adv350B4Span17_16_11_valid
  have hExtra : model_adv350B4Span17_20.extra.eval (chartPoint p X)≤model_adv350B4Span17_20.extra.bound := by
    simp only [model_adv350B4Span17_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_20.signs i (model_adv350B4Span17_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_20 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_20 valid_adv350B4Span17_20
private def model_adv350B4Span17_21 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 72684067349645329281193658134343052793668224450408977165433677398943283471573104030341461298410085848541247207080425556573649454162395628764126259473009682809372647673042833139455639291058307227285864062399432183034647564757557952229146037577783146117166697052336166644798332574169059167255199552858169023565557245223909911855529023602298325200165038477042861178719952009015299365222154046230802967928445399403919532626535248851064071420524 j.val
  caps := ![cap_adv350B4Span17_17_4,cap_adv350B4Span17_16_0,cap_adv350B4Span17_16_8,cap_adv350B4Span17_16_11]
  extra := asRow 0 0

private def leaf_adv350B4Span17_21_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4396860118228903070130642106711802921730281559791898539065757952417959673374014646921814341249426206053908221039774535225258883488335252113592697792163354892554485173746636665156124712999028227226055167770333194665867453961524862415024745898737920 (-2532079615246584201/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_21_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4220405546262721218393446363060263738551763096599969887109345025604629523211977914131250949805109733272111362629555388046200940867603566928243287787576695618522975814812371686921031412880672899015177893280030919410045813136491983115339712056951040 (-1944369872664819/400000000000000:ℚ) true)
private def leaf_adv350B4Span17_21_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4024491416051434747875267315289658372461890624854688156739389592196592011938714441704420366845901611706136801332914657080227467166650435088773466585186933571210310598613908924314389738326107835692875730378283623604028447089963505282687445800030464 (-463527714694597767393/100000000000000000000:ℚ) true)

private def tree_adv350B4Span17_21 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_21_0)
      (.leaf leaf_adv350B4Span17_21_1))
    (.leaf leaf_adv350B4Span17_21_2)

private theorem support_adv350B4Span17_21 : ∀ j, ((model_adv350B4Span17_21.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_21_0_valid : leaf_adv350B4Span17_21_0.Valid model_adv350B4Span17_21 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_21) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_21_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_21_1_valid : leaf_adv350B4Span17_21_1.Valid model_adv350B4Span17_21 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_21) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_21_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_21_2_valid : leaf_adv350B4Span17_21_2.Valid model_adv350B4Span17_21 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_21) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_21_2 (by decide +kernel)

private theorem valid_adv350B4Span17_21 : tree_adv350B4Span17_21.Valid model_adv350B4Span17_21 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_21_0_valid,leaf_adv350B4Span17_21_1_valid⟩,leaf_adv350B4Span17_21_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_21 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_21.orders model_adv350B4Span17_21.signs := by
    simpa only [model_adv350B4Span17_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_21.orders model_adv350B4Span17_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_21.orders model_adv350B4Span17_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_21.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_17_4_valid
    · exact cap_adv350B4Span17_16_0_valid
    · exact cap_adv350B4Span17_16_8_valid
    · exact cap_adv350B4Span17_16_11_valid
  have hExtra : model_adv350B4Span17_21.extra.eval (chartPoint p X)≤model_adv350B4Span17_21.extra.bound := by
    simp only [model_adv350B4Span17_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_21.signs i (model_adv350B4Span17_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_21 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_21 valid_adv350B4Span17_21
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,true,false]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_16 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_17 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_18 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_19 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_20 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_21 p ha hb X h

#print axioms solution
