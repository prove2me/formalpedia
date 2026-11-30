-- Prove2me | solution 1 for Hlawka350.advB4Span17p8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:25:42.025619+00:00
-- url     : https://prove2.me/submissions/ba7e06e2-a526-4ebb-8d2d-444c39c8bce5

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
private def cap_adv350B4Span17_10_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127741/20000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_0_valid : cap_adv350B4Span17_10_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_1_valid : cap_adv350B4Span17_10_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_2_valid : cap_adv350B4Span17_10_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(7456141/100000000:ℚ),(635967/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_3_valid : cap_adv350B4Span17_10_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_3) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(4030653/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_4_valid : cap_adv350B4Span17_10_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_5_valid : cap_adv350B4Span17_10_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_5) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_6_valid : cap_adv350B4Span17_10_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_6) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_7_valid : cap_adv350B4Span17_10_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_7) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_8_valid : cap_adv350B4Span17_10_8.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_8) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_9_valid : cap_adv350B4Span17_10_9.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_9) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_10_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_10_10_valid : cap_adv350B4Span17_10_10.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_10_10) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_10 : ChartReplay 64 60 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 117072601870113647185891895483293768186924259766330121816069243219295269095606208863561162249336770456408969401005862376431218098449263270030031816438544637984155787002990379026375012724403128707736771088880192526684130204413959912465541362324535505607438038942504683479195142362566514109805539636848990563562947381633398363683622037088485056328189974629078953339406051089734296072987611878708770504544811891706664026045041403254855077028534563045630950099251198021483389203536040280644359453262828085368393725385138153797815050865704363343023569718286865544970534480880578194460364070675969771187314595517286924495117152726560879392783000935511638693494286820182752727105514235131398153954296151946834265840641208243008716099051222489960272189209896014309509993694017519856605079880163763353573595862400492134345136846017549534993045931603432926383078873734382163243368094648539563624844983799849950491252943254469362028078778400885945956956333804130512926476124280378842694592347851174713772959904803145179507243923353349933256517249556486177970686207728010011782270548544648544731631106421224881541466282482664194015469252987031300703914055013093132307846506984655486884522785562518469673074188625321365374102079861948323660505929859681821446951549714211877106037125227610463674263113720532594856017281968719833331454589261005521291542504087958778317008618927246656919749563468608859846788937147096866401370104649909251564014342793487325350818903950397979197252092230677018194282557501102940605223308554160153877267798250157453859197289202887251889557 j.val
  caps := ![cap_adv350B4Span17_10_0,cap_adv350B4Span17_10_1,cap_adv350B4Span17_10_2,cap_adv350B4Span17_10_3,cap_adv350B4Span17_10_4,cap_adv350B4Span17_10_5,cap_adv350B4Span17_10_6,cap_adv350B4Span17_10_7,cap_adv350B4Span17_10_8,cap_adv350B4Span17_10_9,cap_adv350B4Span17_10_10]
  extra := asRow 0 0

private def leaf_adv350B4Span17_10_0 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4420632214808472861079381514937215981488952619003984721214491841217049641013442017650209475084123297298466133750169559746574803831807867495448312780653404485444481818708159462172196170961252833580670013444324958434266017712146093541620760304582912 (-2545769527190866287/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_1 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4410316301589111026691094717886504901955178814641538189106180639492540984491685327804208455504261276352682772105947686144910777691908810308848435366948327933531776866394681751475396363916131552653063484828795545722485565921966086071193501107298432 (-2539828741681485753/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_2 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4258871550334671164547362654653570454428509904039263270955594644201397443285861137706787902271959088305967150150751166459888083632264047194974906703959065440162100052995995161700865675760873469733499495151105674404484951305322154505637790958649601 (-1226307138583307793/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_3 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4374094501124726972027995173434304781130184760408483581929452091106232692834160339432954676376887440617112299995943279853738726959471759035938886301561086361731012435582307499630172794207401073556528843963812070395542372516469705883129557531820162 (-629742316576695129/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_4 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4129497197538985296305534590465800163944048407180890749060698563428465343099854725377707405422418831947244939937230551140011910893276020206553450790998521779901425263786445536644507467237455484272156490880923044041309597118729180317282837306323074 (-594527424161174241/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_5 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4231662222549608991338633048208050797697621730152891445554686508258959408363422619033717604319501555084201994496307886691135141568947139853254468897412668975322710714483529444316297356178427603858882339696027855183082629143754522265060795834384514 (-2436944797871380467/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_6 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4409240172619211002793501891687167927600613400793811475944353144299237740015941334972739501096475407134124900437005066307472539263517670400815428151158932527800834319934685661505120889948011494857137925198318280278787568080050237948906222471307394 (-2539209060358010229/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_7 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4348686318644483446917846377548040277193086587154032256436243263435848445795931550285687550775601465029673254349746011697703519793717482881700757672989895993642114035054584406275979957030864266391009825151137659735358443611236588361467654953926914 (-2504337038874302433/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_8 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4187865531642542316547313207353677231206385178317560835760708568171070612212589879234897256081472409064489022165764269952546962184727035212063717867538628908887090345071467726705946269908150795791762484955399686270636819813162679765383162701414530 (-2526424476786520617/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_9 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4312739313306141712076181277771032756473150289775141744357623025063371796972939558874708589203543426427375704572696075824008225355961466014558507321628101456130908671731542075504373147667252647226987116210514487508008031523495431303238206172205186 (-2483635812094005417/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_10_10 : ReplayLeaf 60 11 := (decodeReplayLeaf 16 4424700901771372213918679361109072070637671286102214783196374559595124724825576245692888178181372552665910265088722175668272081438665053800620544981569729953807528669881774414754937221540515385361177844332946504457618333367971797752563440076927106 (-509622529616035094307/100000000000000000000:ℚ) true)

private def tree_adv350B4Span17_10 : ChartTree 60 11 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.leaf leaf_adv350B4Span17_10_0)
                    (.leaf leaf_adv350B4Span17_10_1))
                  (.leaf leaf_adv350B4Span17_10_2))
                (.leaf leaf_adv350B4Span17_10_3))
              (.leaf leaf_adv350B4Span17_10_4))
            (.leaf leaf_adv350B4Span17_10_5))
          (.leaf leaf_adv350B4Span17_10_6))
        (.split 0 false
          (.leaf leaf_adv350B4Span17_10_7)
          (.leaf leaf_adv350B4Span17_10_8)))
      (.leaf leaf_adv350B4Span17_10_9))
    (.leaf leaf_adv350B4Span17_10_10)

private theorem support_adv350B4Span17_10 : ∀ j, ((model_adv350B4Span17_10.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_10_0_valid : leaf_adv350B4Span17_10_0.Valid model_adv350B4Span17_10 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B4Span17_10_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_1_valid : leaf_adv350B4Span17_10_1.Valid model_adv350B4Span17_10 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B4Span17_10_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_2_valid : leaf_adv350B4Span17_10_2.Valid model_adv350B4Span17_10 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_10_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_3_valid : leaf_adv350B4Span17_10_3.Valid model_adv350B4Span17_10 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B4Span17_10_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_4_valid : leaf_adv350B4Span17_10_4.Valid model_adv350B4Span17_10 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv350B4Span17_10_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_5_valid : leaf_adv350B4Span17_10_5.Valid model_adv350B4Span17_10 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv350B4Span17_10_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_6_valid : leaf_adv350B4Span17_10_6.Valid model_adv350B4Span17_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_10_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_7_valid : leaf_adv350B4Span17_10_7.Valid model_adv350B4Span17_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv350B4Span17_10_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_8_valid : leaf_adv350B4Span17_10_8.Valid model_adv350B4Span17_10 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv350B4Span17_10_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_9_valid : leaf_adv350B4Span17_10_9.Valid model_adv350B4Span17_10 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_10_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_10_10_valid : leaf_adv350B4Span17_10_10.Valid model_adv350B4Span17_10 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_10) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B4Span17_10_10 (by decide +kernel)

private theorem valid_adv350B4Span17_10 : tree_adv350B4Span17_10.Valid model_adv350B4Span17_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_10_0_valid,leaf_adv350B4Span17_10_1_valid⟩,leaf_adv350B4Span17_10_2_valid⟩,leaf_adv350B4Span17_10_3_valid⟩,leaf_adv350B4Span17_10_4_valid⟩,leaf_adv350B4Span17_10_5_valid⟩,leaf_adv350B4Span17_10_6_valid⟩,⟨leaf_adv350B4Span17_10_7_valid,leaf_adv350B4Span17_10_8_valid⟩⟩,leaf_adv350B4Span17_10_9_valid⟩,leaf_adv350B4Span17_10_10_valid⟩

theorem middlePrimal_replay_adv350B4Span17_10 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_10.orders model_adv350B4Span17_10.signs := by
    simpa only [model_adv350B4Span17_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_10.orders model_adv350B4Span17_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_10.orders model_adv350B4Span17_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_10.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_10_0_valid
    · exact cap_adv350B4Span17_10_1_valid
    · exact cap_adv350B4Span17_10_2_valid
    · exact cap_adv350B4Span17_10_3_valid
    · exact cap_adv350B4Span17_10_4_valid
    · exact cap_adv350B4Span17_10_5_valid
    · exact cap_adv350B4Span17_10_6_valid
    · exact cap_adv350B4Span17_10_7_valid
    · exact cap_adv350B4Span17_10_8_valid
    · exact cap_adv350B4Span17_10_9_valid
    · exact cap_adv350B4Span17_10_10_valid
  have hExtra : model_adv350B4Span17_10.extra.eval (chartPoint p X)≤model_adv350B4Span17_10.extra.bound := by
    simp only [model_adv350B4Span17_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_10.signs i (model_adv350B4Span17_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_10 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_10 valid_adv350B4Span17_10
private def cap_adv350B4Span17_11_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_11_2_valid : cap_adv350B4Span17_11_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_11_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_11 : ChartReplay 64 59 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1204267366562233738234207063289853254143420071520979793622625738001801628889559571167444643643530363662876737369432517351396159915574092222999758054374042521437068400484717093431520589023611368112892545681822300604698403947347494594135706737311548247663750885671965211523990584372756719550070067420538927048129442422383832285891405618412969041877299334496319339880838558206103336472705197315556828812224041721182926453361881204440153522768263809136988766527272630111640347473220490616089985728529195484393894036029351741091451888961421900036023498246022117417375955906494195839006037487872408555677357550829787046470404555551958298705152209418835164610100232872561043660584286845546621119330395317347569512399736301803670990178137814025503359281538546141578835450664791677878016449053053523539181785668395771290113731764085270247695354342991123926159232417324431735938043568708562617323980598701928177967687391519072812248010549827842411213754688512566666836276488769656207642949826105766161496951328977144492328059354751090056693236336901014582094579470571321011075201137213204232709793496425551351330065000358539369974223922756006973067459196795912937542282021925317988251165174532455154416347380048038789207208852863252996813734325481349154153199814384167797030770724343890866307904613153804439485416273035114524660475761233046189022916347962119584106635954158074156368138390133086318811786240796721959874556337571226559044255782376122421127645331727349998618382719446894998379107737314772303701770165142239470860516078086101 j.val
  caps := ![cap_adv350B4Span17_10_0,cap_adv350B4Span17_10_1,cap_adv350B4Span17_11_2,cap_adv350B4Span17_10_3,cap_adv350B4Span17_10_4,cap_adv350B4Span17_10_2,cap_adv350B4Span17_10_6,cap_adv350B4Span17_10_7,cap_adv350B4Span17_10_8,cap_adv350B4Span17_10_9,cap_adv350B4Span17_10_10]
  extra := asRow 0 0

private def leaf_adv350B4Span17_11_0 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4419217553871446632821951841476919635403982864924061105228609125616131924955695442808655817707034974231115348288028663713444785957773098834935559882225876023655129819015932063569570771381343279061207533522470623077346967887814386570173189674139904 (-636238715945114073/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_1 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4408753694081855693688538085594720912054521633033659079647912224143534219325437118235346674857217048098358779714620195502830345978560240158395176758484403550032764877742816678406387502612537794626070723279882872759851742866261767423488756386664576 (-507785776265096642061/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_2 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4286857415284919412570432222993715279422948572841446226647261663540189822775454098237407604063395297960176641574527718544597677140680002404298762813687331815161648115161285379716185344321204961693458006942182782118485777750974821133002642108350721 (-24687308095269681/5000000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_3 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4378886797888251906719347253614963237607784764427473761463656934779211992329423528630049139340232832235009938054797522412900902588774231982810901969925921373263412146667309508827537666358004799288627776317782826585292977196208004167887146137632898 (-12608645054944527/2500000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_4 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 3985803908875041942253233509373523040077957559929378101599149549261202324514767716270981781689466363711501548008258476149799801971240794543910849211766517053963116452646513401580550442925592509111695894935894689039658829546446830629804190160027909 (-28691987938937190093/6250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_5 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4337985275497760528180500168429610153309250822924913421096830634555956124793147882263768700580746550592905995257330727085186605448919135961365420164881336740072068486107211928762233329058478445984940614783853490848086479823054236032336968735162629 (-156135906916680219/31250000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_6 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4377418350037929566744672266125860304864880603202744079364211947074891339874249059626404564459488424854187363800185198783205648819893909641257932042098606974628970522475707091355753824725296140605659565790508445460016008532033305845476466984427648 (-504176684598089547/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_7 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4076673708140337872422854838417637162097206465711632502963825707667448042806940476662960932079209344657028513622939167821764003136387337048063731269606876550624641717872060111109012995247098173932017980946974550992725681154570320651577043879887111 (-2513439357987387549/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_8 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4306006389920267610436188924169167823997494320751022997351647927862998364477407074928167135725570120892469640552591604880405358093126935348676498931183582800094447513406769955609043409158074341281516684689070710872665191089842972059888343452491906 (-1239879198543043509/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_11_9 : ReplayLeaf 59 11 := (decodeReplayLeaf 16 4193194968224952970869845399563714749438206108883275363988320707019934307512828341326269757873835724035843856057283377972138766019433782267759603825442551789432891921904189483844399432505850489157920580816637716469742062268758425608782949925335170 (-509502712558687493691/100000000000000000000:ℚ) true)

private def tree_adv350B4Span17_11 : ChartTree 59 11 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.split 1 true
                (.split 0 false
                  (.leaf leaf_adv350B4Span17_11_0)
                  (.leaf leaf_adv350B4Span17_11_1))
                (.leaf leaf_adv350B4Span17_11_2))
              (.leaf leaf_adv350B4Span17_11_3))
            (.leaf leaf_adv350B4Span17_11_4))
          (.leaf leaf_adv350B4Span17_11_5))
        (.split 1 false
          (.leaf leaf_adv350B4Span17_11_6)
          (.leaf leaf_adv350B4Span17_11_7)))
      (.leaf leaf_adv350B4Span17_11_8))
    (.leaf leaf_adv350B4Span17_11_9)

private theorem support_adv350B4Span17_11 : ∀ j, ((model_adv350B4Span17_11.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_11_0_valid : leaf_adv350B4Span17_11_0.Valid model_adv350B4Span17_11 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B4Span17_11_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_1_valid : leaf_adv350B4Span17_11_1.Valid model_adv350B4Span17_11 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B4Span17_11_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_2_valid : leaf_adv350B4Span17_11_2.Valid model_adv350B4Span17_11 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_11_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_3_valid : leaf_adv350B4Span17_11_3.Valid model_adv350B4Span17_11 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B4Span17_11_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_4_valid : leaf_adv350B4Span17_11_4.Valid model_adv350B4Span17_11 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B4Span17_11_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_5_valid : leaf_adv350B4Span17_11_5.Valid model_adv350B4Span17_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B4Span17_11_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_6_valid : leaf_adv350B4Span17_11_6.Valid model_adv350B4Span17_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350B4Span17_11_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_7_valid : leaf_adv350B4Span17_11_7.Valid model_adv350B4Span17_11 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv350B4Span17_11_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_8_valid : leaf_adv350B4Span17_11_8.Valid model_adv350B4Span17_11 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_11_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_11_9_valid : leaf_adv350B4Span17_11_9.Valid model_adv350B4Span17_11 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_11) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350B4Span17_11_9 (by decide +kernel)

private theorem valid_adv350B4Span17_11 : tree_adv350B4Span17_11.Valid model_adv350B4Span17_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_11_0_valid,leaf_adv350B4Span17_11_1_valid⟩,leaf_adv350B4Span17_11_2_valid⟩,leaf_adv350B4Span17_11_3_valid⟩,leaf_adv350B4Span17_11_4_valid⟩,leaf_adv350B4Span17_11_5_valid⟩,⟨leaf_adv350B4Span17_11_6_valid,leaf_adv350B4Span17_11_7_valid⟩⟩,leaf_adv350B4Span17_11_8_valid⟩,leaf_adv350B4Span17_11_9_valid⟩

theorem middlePrimal_replay_adv350B4Span17_11 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_11.orders model_adv350B4Span17_11.signs := by
    simpa only [model_adv350B4Span17_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_11.orders model_adv350B4Span17_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_11.orders model_adv350B4Span17_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_11.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_10_0_valid
    · exact cap_adv350B4Span17_10_1_valid
    · exact cap_adv350B4Span17_11_2_valid
    · exact cap_adv350B4Span17_10_3_valid
    · exact cap_adv350B4Span17_10_4_valid
    · exact cap_adv350B4Span17_10_2_valid
    · exact cap_adv350B4Span17_10_6_valid
    · exact cap_adv350B4Span17_10_7_valid
    · exact cap_adv350B4Span17_10_8_valid
    · exact cap_adv350B4Span17_10_9_valid
    · exact cap_adv350B4Span17_10_10_valid
  have hExtra : model_adv350B4Span17_11.extra.eval (chartPoint p X)≤model_adv350B4Span17_11.extra.bound := by
    simp only [model_adv350B4Span17_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_11.signs i (model_adv350B4Span17_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_11 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_11 valid_adv350B4Span17_11
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_10 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_11 p ha hb X h

#print axioms solution
