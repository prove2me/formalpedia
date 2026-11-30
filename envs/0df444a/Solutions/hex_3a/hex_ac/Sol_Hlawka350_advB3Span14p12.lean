-- Prove2me | solution 1 for Hlawka350.advB3Span14p12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:08:41.650066+00:00
-- url     : https://prove2.me/submissions/16060493-bee2-4199-910d-f56781801737

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB3Span14N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10214737912714, 10214737912717), (10430702935443, 10430702935446), (10647883327935, 10647883327938),
  (10866267636318, 10866267636321), (11085844681995, 11085844681998), (11306603551125, 11306603551128), (11528533584646, 11528533584649),
  (11751624368814, 11751624368817), (11975865726218, 11975865726221), (12201247707246, 12201247707249), (12427760581968, 12427760581971),
  (12655394832411, 12655394832414), (12884141145209, 12884141145212), (13113990404599, 13113990404602), (13344933685738, 13344933685741),
  (13576962248335, 13576962248338), (13810067530572, 13810067530575), (14044241143292, 14044241143295), (14279474864451, 14279474864454),
  (14515760633810, 14515760633813), (14753090547861, 14753090547864), (14991456854962, 14991456854965), (15230851950688, 15230851950691),
  (15471268373367, 15471268373370), (15712698799809, 15712698799812), (15955136041202, 15955136041205), (16198573039180, 16198573039183),
  (16443002862043, 16443002862046), (16688418701129, 16688418701132), (16934813867332, 16934813867335), (17182181787744, 17182181787747),
  (17430516002438, 17430516002441), (17679810161363, 17679810161366), (17930058021361, 17930058021364), (18181253443295, 18181253443298),
  (18433390389274, 18433390389277), (18686462919995, 18686462919998), (18940465192163, 18940465192166), (19195391456016, 19195391456019),
  (19451236052931, 19451236052934), (19707993413114, 19707993413117), (19965658053374, 19965658053377), (20224224574969, 20224224574972),
  (20483687661528, 20483687661531), (20744042077039, 20744042077042), (21005282663909, 21005282663912), (21267404341089, 21267404341092),
  (21530402102252, 21530402102255), (21794271014038, 21794271014041), (22059006214353, 22059006214356), (22324602910725, 22324602910728),
  (22591056378704, 22591056378707), (22858361960321, 22858361960324), (23126515062591, 23126515062594), (23395511156064, 23395511156067),
  (23665345773413, 23665345773416), (23936014508078, 23936014508081), (24207513012937, 24207513012940), (24479836999028, 24479836999031),
  (24752982234299, 24752982234302), (25026944542403, 25026944542406), (25301719801522, 25301719801525), (25577303943229, 25577303943232),
  (25853692951377, 25853692951380)
]

def supportGridAdverse375BLowerB3Span14N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB3Span14N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB3Span14N64 : supportGridAdverse375BLowerB3Span14N64.Valid (37/27:ℚ) (37/27:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (73/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2091327137817/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1420626673069/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12091327137817/10000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12091327137817/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(73/20:ℚ)) ⟨12091327137817, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6755976905443/5000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6755976905443/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(73/20:ℚ)) ⟨6755976905443, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (73/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(133029/100000:ℚ),(2002923/1000000:ℚ),(148017/200000:ℚ),(2091327137817/10000000000000:ℚ),(1420626673069/10000000000000:ℚ)⟩
private def cap_adv350B3Span14_16_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_0_valid : cap_adv350B3Span14_16_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(27753/4000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_1_valid : cap_adv350B3Span14_16_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_2_valid : cap_adv350B3Span14_16_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(21583/3125000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_3_valid : cap_adv350B3Span14_16_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(7794571/100000000:ℚ),(1056369/25000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_4_valid : cap_adv350B3Span14_16_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_4) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_5_valid : cap_adv350B3Span14_16_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_6_valid : cap_adv350B3Span14_16_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_7_valid : cap_adv350B3Span14_16_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_7) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_8_valid : cap_adv350B3Span14_16_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_8) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_9_valid : cap_adv350B3Span14_16_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_9) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_10_valid : cap_adv350B3Span14_16_10.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_10) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_16_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_16_11_valid : cap_adv350B3Span14_16_11.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_16_11) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_16 : ChartReplay 64 132 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 893837915791527866847637085951337882470809332841669612271223177562987575722162760740372470456480381499018878238770030565105812015527989982692053015520320840786896001235251451397888744837839216879783014195152528862766034314195791206962405030045743700909294425024386707797209853516885345198579213551048754664478292310423317304256081111384679492782518428111038938448026739137966951992652857589057213505384938159440770279039891136719124463871091075852319979372849377806146199178314899858976284218529273709959662678936350083388269968567392710864769228884253466032771816414322065773001398730170554251821691519560740271400886844359484185252533988341284640802011657602704871457342564513795849292301452932251134585919786198772350355809347583957950018670910797225541002129208316454581232864593745273274040935213367245064143423592191162456041175904423777138058239665294663604366959542263857857106333517810683395942739879201378959320911618678946998358833554943570426032624981873650470806814140344396067999511737544232090860779176982615496893657505148986093666257253624783767985464841669492676046633242105602439883654013941409716357912971742535191847310159636872600214305695394027363821056860093833608721475522437385027175963173379247821682169120191811541228500200145951840057981848333616547043365964212206292643738339123565928861859794906508926090798016925036588253647201004406398419985704485659883867392453841806021561030521953747518100307340936980258617723019577842070895193397628747669298980569219214426938503314124901740287900888433968779129424583148745447791088313981583293028745765784526765876961549002239646074329180985178547129037545697873625375801795452514726450816061843416079239081948438467921678754107672752403986587502186472568392045041320385229304478209964347049464501298070318620543127500233501055835394961390037802370051054657238351535066571190173808256088032116605234729394430388224814472822590395977960013279368002267709181782070553902809904009507503480885325512126437082279598074320612985376170521478812093744753178394703285066739944554739157142699747300879647254906367923031855941087337065640710980392506762640377658584753703579676825989919130213550590811308762967378134966836176528900668715983980907052929329856176300183054942471366728043200382904392703296753855630138283087216065469816593039556775815429443193460564052241039006868971526074887478956498620021150675487613362984290274193921585560611215754241071480770225069324201697816723298241734168370300240836869311648153094217680862847277787351363017852385908431858744450137423972906977651808991677410276263590300688009698318049175614194409630353109603258685895777005873645270837005116949629286904686379463451373672768581222184861551339941492739930387261195108295374597128216318770001771941936498018079888904913163553481883118721184419809789044655651304108345139688667274302153577578660855695959980288213608587472577971644137394351719081664852168382787584633631472187429166612545599582102236642522907291525602186293942341368098004582038577923921142155658659132696131698745589865919950155258933532308401687510757252399368721050044991202879613739578993816512175263287619779181518633852835253669697697211377756075809920753195078852289909577810327118778072881628752790224462912467917216073383691897471438941719559580528594113609335484776845988213188621113366314745471544846616417585606161276412360575475166816696140554322601496535759383668366766063217244360166 j.val
  caps := ![cap_adv350B3Span14_16_0,cap_adv350B3Span14_16_1,cap_adv350B3Span14_16_2,cap_adv350B3Span14_16_3,cap_adv350B3Span14_16_4,cap_adv350B3Span14_16_5,cap_adv350B3Span14_16_6,cap_adv350B3Span14_16_7,cap_adv350B3Span14_16_8,cap_adv350B3Span14_16_9,cap_adv350B3Span14_16_10,cap_adv350B3Span14_16_11]
  extra := asRow 0 0

private def leaf_adv350B3Span14_16_0 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4323477603564736483590086207608646918106528293949003630745228388351686422600378859968207880277346064096306905054933922156415042176254555175555589557316034938995628053963175250812702817218905199319067369710473069604162822655787293171579204036755712 (-2489819848624498359/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_1 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4266368169748561591833107376095935364094410789966955059582610360549866052088261751739060173553433586941429253024064371725487226566532728367477630627480008589427700430316834185401771418683432150518164315378938914907292322819409947150677301476753664 (-1228465711048172889/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_2 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4295731578758620957000795380479017291650576660500679720176234181000849068282321037117699435522762901084575456565139046160128755734074443365998975368811809171554466175151018266130714377642628432124839163185602315201863686536124062571278469828632706 (-12369206606114613/2500000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_3 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4308851756704047781274277504282257080878991445829787136865426275574569146946836713662460460776348545844394602638443257060779454552484617688432724984289022905723450282656974854393827084512063759447812029273860942397498010474484584916222079251546368 (-2481396999925200753/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_4 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4132860429412431742936234563240553720752607083249372943503693998060449946348672603505551150362159568025553592859668524141160200433156615016872613501228511923053458354224046299079581050925441865459213749419100771926931707364905846119824258083332226 (-2380046531057695929/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_5 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4183671402658123475602797655733052074746139764777366208357837918458722097673443126169789304041850611696257650073369089801441076522862885305991142080860686754209082350167033933656639171845648666645822833855182736630660814455035481652642877809660166 (-48186154237036569/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_6 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4278764972315746714381639190994741030874641325844115181560374927296040498860459763522209177488578544166567793280649985226822231550844012452186859447428834598439022928811929670139570359459212458523336825243677156123876012240168960331610156763218184 (-2464070531846672979/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_7 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4291324750532565651540384809104293896770366470825699285890174603948215475356653281179051178212182245920308446933921428512585160119339578644041081152795897185434619504949556812991994526441614818909239429654922400170542576805691222156709814702998025 (-617825885199793983/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_8 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4275490560478300190743632389343415909453656377023272565920313684449051626015191299639911275394917481395247342078601660043406819400067585340812271814317609440612852978795663253401201159254659797551226201028338516491458344711474091520501586931974277 (-1231092440011364841/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_9 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4171378345018619204106343238781546436176903836098464998166738681568025268227756297522352819445711334023865331365336825995556059125369025448539146691813294210910260304751009360969788248256714868481755443744323016795987589479633842107620069516804618 (-30077170369433127/6250000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_10 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 3611973843612586550537338494964007231603006766537463253558819271733096767805844548508615067327584618574091348281472137604004379237106092305193442052891639760941593056256992251308291017878382823351810490182708510157012199960145673024113044288471562 (-119585056116269943/25000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_11 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 4293406916180027452449968396388042782278353001238594491951705903780337687426562202960242857651817874333582415719177082334239909099015311135171063865768561008144798665495411579176535084023442973687082022074248692671630931561614531646343622611730694 (-2472502593234425853/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_12 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 3856780382198091756987918398516055516393812487582693085711217992405289444556604563236199404675194913356525112500945505411268120869586312436569294579791968779029739297586653328561415596335790397545525386808751867463514402544280854359144538346914054 (-4832142122406633/1000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_13 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 3999107795827480711684781892895337271300332721586403045892590876616030826244078416542995176437627577223678560465454529228641589220433786389158200027522905569594398425560538812597854420219721994287032996232800970161827718333791821068381236400693512 (-76230178110977875623/15625000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_14 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 3051020357244411079247952407566392296108189539936200506581574348731873573607840663442380864085535964975602978484674072018311341637414139477160564616572451837767486091082620999019799496900482212221506229303434895522588922784672368147476799822528776 (-23903756824535403/5000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_15 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 3595052454642585175173776182148410341328258572521425663881327827334245678147692851932573910104887445956174596909498923684611015485947871270066284622076798428617031869161966111524288540030399350475229287443798568264409031183859913830867429659017728 (-614726885336417286441/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_16 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 2969007296055724681944010841537940943075244813165104888473117108716512999547375843016626607840130265790247714213112287470538074543246126308726897720004773274313392234689394737378522331321216149811635338443822798070231152101831275803531777598423174 (-1213212883664970261/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_17 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 3834405521158455527779097977806866261697245730665728293571061697620152209443703475717937928265110657966739129763721192745262174489662827580081246363798294266919589356306273012607348513955595216913182735777503790323470093645826909471414230691905798 (-1216595561068896579/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_18 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 3160706642066009534081226921935761520851971100648426133285889127929237557093858139673483662272264281206214421272898855305260868871457275846052648070855764086166425851793745046090827321512854946010313785526995548339491457095624580792596122336526598 (-2426812650673583727/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_19 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 2905455075622300228183986535202477572699338694389250357008195140048122201896460997204016534355622575718962918134882438578495115402284537757914371021343721627960841942274996930039256862355813687086702965738427334862433483860264573455795791534424328 (-620204790130833918981/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_20 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 3313569752921730408189895604265751017925494388008492399614415952896793078896344621758042267481164142067174232267703978173036530026359973706880908322857911607205200512394173417569228626515252791150117057010741468871761526878103894738322326993535241 (-2417193303336197373/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_21 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 2675747265936658790584441227674083308227972966101292131874436682283094042753713778310178541598803870983013064814073482056122509841927837608453275495665544553541725117694445595669425432565456793767688107625104195035081893327267463408614863641182338 (-2429507774104981745631/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_16_22 : ReplayLeaf 132 12 := (decodeReplayLeaf 16 2321851907041513195231555797526463548193540971324009151729432013615983947495876205109771249335512517005337992576717674486260453540391519914941600824030437501583842410171185874913184507532168140680411286366828477368060220513807280525518871005266187 (-1240439625155699121/250000000000000000:ℚ) true)

private def tree_adv350B3Span14_16 : ChartTree 132 12 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.split 1 false
                  (.split 2 true
                    (.leaf leaf_adv350B3Span14_16_0)
                    (.leaf leaf_adv350B3Span14_16_1))
                  (.leaf leaf_adv350B3Span14_16_2))
                (.leaf leaf_adv350B3Span14_16_3))
              (.leaf leaf_adv350B3Span14_16_4))
            (.leaf leaf_adv350B3Span14_16_5))
          (.leaf leaf_adv350B3Span14_16_6))
        (.leaf leaf_adv350B3Span14_16_7))
      (.split 1 false
        (.leaf leaf_adv350B3Span14_16_8)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_16_9)
          (.leaf leaf_adv350B3Span14_16_10))))
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.leaf leaf_adv350B3Span14_16_11)
            (.leaf leaf_adv350B3Span14_16_12))
          (.split 1 true
            (.leaf leaf_adv350B3Span14_16_13)
            (.leaf leaf_adv350B3Span14_16_14)))
        (.split 1 true
          (.leaf leaf_adv350B3Span14_16_15)
          (.leaf leaf_adv350B3Span14_16_16)))
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.leaf leaf_adv350B3Span14_16_17)
            (.leaf leaf_adv350B3Span14_16_18))
          (.leaf leaf_adv350B3Span14_16_19))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv350B3Span14_16_20)
            (.leaf leaf_adv350B3Span14_16_21))
          (.leaf leaf_adv350B3Span14_16_22))))

private def supportIndex_adv350B3Span14_16 {n : ℕ} (start : ℕ) (h : start+n≤132)
    (j : Fin n) : Fin 132 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv350B3Span14_16_through64 : ∀ j : Fin 64, ((model_adv350B3Span14_16.support (supportIndex_adv350B3Span14_16 0 (by decide) j)).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem support_adv350B3Span14_16_through128 : ∀ j : Fin 64, ((model_adv350B3Span14_16.support (supportIndex_adv350B3Span14_16 64 (by decide) j)).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem support_adv350B3Span14_16_through132 : ∀ j : Fin 4, ((model_adv350B3Span14_16.support (supportIndex_adv350B3Span14_16 128 (by decide) j)).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem support_adv350B3Span14_16 : ∀ j, ((model_adv350B3Span14_16.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv350B3Span14_16 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv350B3Span14_16_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv350B3Span14_16 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv350B3Span14_16_through128 a
    rwa [hEq] at hValid
  by_cases ht132 : j.val<132
  · let a : Fin 4 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv350B3Span14_16 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv350B3Span14_16_through132 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv350B3Span14_16_0_valid : leaf_adv350B3Span14_16_0.Valid model_adv350B3Span14_16 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B3Span14_16_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_1_valid : leaf_adv350B3Span14_16_1.Valid model_adv350B3Span14_16 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B3Span14_16_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_2_valid : leaf_adv350B3Span14_16_2.Valid model_adv350B3Span14_16 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_16_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_3_valid : leaf_adv350B3Span14_16_3.Valid model_adv350B3Span14_16 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv350B3Span14_16_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_4_valid : leaf_adv350B3Span14_16_4.Valid model_adv350B3Span14_16 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B3Span14_16_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_5_valid : leaf_adv350B3Span14_16_5.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B3Span14_16_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_6_valid : leaf_adv350B3Span14_16_6.Valid model_adv350B3Span14_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv350B3Span14_16_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_7_valid : leaf_adv350B3Span14_16_7.Valid model_adv350B3Span14_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_16_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_8_valid : leaf_adv350B3Span14_16_8.Valid model_adv350B3Span14_16 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_adv350B3Span14_16_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_9_valid : leaf_adv350B3Span14_16_9.Valid model_adv350B3Span14_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_adv350B3Span14_16_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_10_valid : leaf_adv350B3Span14_16_10.Valid model_adv350B3Span14_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv350B3Span14_16_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_11_valid : leaf_adv350B3Span14_16_11.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_adv350B3Span14_16_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_12_valid : leaf_adv350B3Span14_16_12.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_16_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_13_valid : leaf_adv350B3Span14_16_13.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false) leaf_adv350B3Span14_16_13 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_14_valid : leaf_adv350B3Span14_16_14.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true) leaf_adv350B3Span14_16_14 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_15_valid : leaf_adv350B3Span14_16_15.Valid model_adv350B3Span14_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B3Span14_16_15 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_16_valid : leaf_adv350B3Span14_16_16.Valid model_adv350B3Span14_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B3Span14_16_16 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_17_valid : leaf_adv350B3Span14_16_17.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_adv350B3Span14_16_17 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_18_valid : leaf_adv350B3Span14_16_18.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_16_18 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_19_valid : leaf_adv350B3Span14_16_19.Valid model_adv350B3Span14_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv350B3Span14_16_19 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_20_valid : leaf_adv350B3Span14_16_20.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_adv350B3Span14_16_20 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_21_valid : leaf_adv350B3Span14_16_21.Valid model_adv350B3Span14_16 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_16_21 (by decide +kernel)
private theorem leaf_adv350B3Span14_16_22_valid : leaf_adv350B3Span14_16_22.Valid model_adv350B3Span14_16 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_16) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B3Span14_16_22 (by decide +kernel)

private theorem valid_adv350B3Span14_16 : tree_adv350B3Span14_16.Valid model_adv350B3Span14_16 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_16_0_valid,leaf_adv350B3Span14_16_1_valid⟩,leaf_adv350B3Span14_16_2_valid⟩,leaf_adv350B3Span14_16_3_valid⟩,leaf_adv350B3Span14_16_4_valid⟩,leaf_adv350B3Span14_16_5_valid⟩,leaf_adv350B3Span14_16_6_valid⟩,leaf_adv350B3Span14_16_7_valid⟩,⟨leaf_adv350B3Span14_16_8_valid,⟨leaf_adv350B3Span14_16_9_valid,leaf_adv350B3Span14_16_10_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B3Span14_16_11_valid,leaf_adv350B3Span14_16_12_valid⟩,⟨leaf_adv350B3Span14_16_13_valid,leaf_adv350B3Span14_16_14_valid⟩⟩,⟨leaf_adv350B3Span14_16_15_valid,leaf_adv350B3Span14_16_16_valid⟩⟩,⟨⟨⟨leaf_adv350B3Span14_16_17_valid,leaf_adv350B3Span14_16_18_valid⟩,leaf_adv350B3Span14_16_19_valid⟩,⟨⟨leaf_adv350B3Span14_16_20_valid,leaf_adv350B3Span14_16_21_valid⟩,leaf_adv350B3Span14_16_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_16 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_16.orders model_adv350B3Span14_16.signs := by
    simpa only [model_adv350B3Span14_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_16.orders model_adv350B3Span14_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_16.orders model_adv350B3Span14_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_16.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_16_0_valid
    · exact cap_adv350B3Span14_16_1_valid
    · exact cap_adv350B3Span14_16_2_valid
    · exact cap_adv350B3Span14_16_3_valid
    · exact cap_adv350B3Span14_16_4_valid
    · exact cap_adv350B3Span14_16_5_valid
    · exact cap_adv350B3Span14_16_6_valid
    · exact cap_adv350B3Span14_16_7_valid
    · exact cap_adv350B3Span14_16_8_valid
    · exact cap_adv350B3Span14_16_9_valid
    · exact cap_adv350B3Span14_16_10_valid
    · exact cap_adv350B3Span14_16_11_valid
  have hExtra : model_adv350B3Span14_16.extra.eval (chartPoint p X)≤model_adv350B3Span14_16.extra.bound := by
    simp only [model_adv350B3Span14_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_16.signs i (model_adv350B3Span14_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_16 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_16 valid_adv350B3Span14_16
private def model_adv350B3Span14_17 : ChartReplay 64 24 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 1139752324507062578692490935386217683665528868036697666097641423544942641262831862563370698785562477052205353683351975604960991504004938878595884218977084160185447073071770254290539881946685027465072699951136269170318138956554582088331025318832673164437353162489372331358855729345171857560729431109938770766771158453607531993588384983369805296682732644549551279950537771035934656845488281059496769470902296686582744766022987060309595008046257315660990808726921130063179263550786438553706295387247911128550911943834268350341940341229420870926706848297796286843262499606837245226166922577494808027406126823042639162376300371 j.val
  caps := ![cap_adv350B3Span14_16_6,cap_adv350B3Span14_16_0,cap_adv350B3Span14_16_8,cap_adv350B3Span14_16_7,cap_adv350B3Span14_16_11]
  extra := asRow 0 0

private def leaf_adv350B3Span14_17_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4314752871336352199827464170552901273795041373462299407341061637014894101864296440195964580364618533391980260861938431825786803971401978093153270203810042324261885453523976938133298504577275301988742599657199725292133928465579072129992079677358336 (-1242397707636420879/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_17_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4023059355764248085139681680647147632900976261124374328415527310399671792457053500165139765194763728476115407295901801568733614937609622414668545619949498986070331359990946827638407597246023137993947540379753233099958842273984222452196727670730880 (-144800867174549740311/31250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_17_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4141513767001907417596849747975362387921251044600637976802998501762782087089313353205467050999542113630913177523675435630528668449288618383703574850832813691144253036017325019872620148903585126606158232272897722188900553809023899929416446920327300 (-2385029809573510023/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_17_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4176855467701944892807455971909590616168177908178986502370012671327643412229241202548723750794419691524906109375591426205041184230265996750386351388151845267973002354099743871849673933038709734567360539043921869478405018006995910039023213743820934 (-2405382522458848071/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_17 : ChartTree 24 5 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv350B3Span14_17_0)
        (.leaf leaf_adv350B3Span14_17_1))
      (.leaf leaf_adv350B3Span14_17_2))
    (.leaf leaf_adv350B3Span14_17_3)

private theorem support_adv350B3Span14_17 : ∀ j, ((model_adv350B3Span14_17.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_17_0_valid : leaf_adv350B3Span14_17_0.Valid model_adv350B3Span14_17 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_17) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B3Span14_17_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_17_1_valid : leaf_adv350B3Span14_17_1.Valid model_adv350B3Span14_17 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_17) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B3Span14_17_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_17_2_valid : leaf_adv350B3Span14_17_2.Valid model_adv350B3Span14_17 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_17) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_17_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_17_3_valid : leaf_adv350B3Span14_17_3.Valid model_adv350B3Span14_17 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_17) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_17_3 (by decide +kernel)

private theorem valid_adv350B3Span14_17 : tree_adv350B3Span14_17.Valid model_adv350B3Span14_17 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B3Span14_17_0_valid,leaf_adv350B3Span14_17_1_valid⟩,leaf_adv350B3Span14_17_2_valid⟩,leaf_adv350B3Span14_17_3_valid⟩

theorem middlePrimal_replay_adv350B3Span14_17 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_17.orders model_adv350B3Span14_17.signs := by
    simpa only [model_adv350B3Span14_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_17.orders model_adv350B3Span14_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_17.orders model_adv350B3Span14_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_17.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_16_6_valid
    · exact cap_adv350B3Span14_16_0_valid
    · exact cap_adv350B3Span14_16_8_valid
    · exact cap_adv350B3Span14_16_7_valid
    · exact cap_adv350B3Span14_16_11_valid
  have hExtra : model_adv350B3Span14_17.extra.eval (chartPoint p X)≤model_adv350B3Span14_17.extra.bound := by
    simp only [model_adv350B3Span14_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_17.signs i (model_adv350B3Span14_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_17 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_17 valid_adv350B3Span14_17
private def cap_adv350B3Span14_18_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_18_4_valid : cap_adv350B3Span14_18_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_18_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_18 : ChartReplay 64 27 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 558292539170886506296229228115569829926732634104652926518589159389966656400289096461751959979476094998482174525156809025345534878770559118826504765206601243069429053613000342716107004086538534437062410675915611521932214690336857818937837646146677923133425117135956553778948723518966486755627450103762939878497982014231105351200053899568878581261802021595530894063989100049275057529360879057673889022668404268330726799506320960203379121518460441973779193546583187550913491991866875271874851942984891890188115132766521328482931865900019282958070694040314748160547292559410848829258632691174897854097032292236004474930396071570029390553450735089928357439150415133966273184744080949485730627155636346599 j.val
  caps := ![cap_adv350B3Span14_16_6,cap_adv350B3Span14_16_0,cap_adv350B3Span14_16_5,cap_adv350B3Span14_16_8,cap_adv350B3Span14_18_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_18_0 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4321569275137295498724316090178962257149044845278395106275182591947713154508801335454879887263510192331992141625442327485728587488882265383482800836214133941865958427730062483929522150679853288818610241910012853190476313868858137777462153421816064 (-622180201326228933/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_18_1 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3890015980120733519051018991543075774253837371286452429571010067306441734235997559256313810231019594633317990333188968492537604373018856643828194225150338855298133077316628887957828137578601642017659062085983433830969976948797974284780034909286530 (-875076705872991/195312500000000:ℚ) true)
private def leaf_adv350B3Span14_18_2 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4019452767410932548871130971772171435301293869723448863628683939634407252512210108677978328887605357765644382791880296730025441224847420441113948288293854553721547730213216449212036668228457157153162444074772060161261547407864613788091834876203136 (-578684225662258983/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_18_3 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4085646355061582369895833698997126218192857600091733113873511819395481288076928405316710308094142221086856264999758438967751319487895031005225313509218817172307012540995938098812356465413405349046187920745126412046862924714797161771841879898189952 (-2352856692535568829/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_18_4 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4119902028957796326835636966222930683211780232394380860603096814838909127833860830632122993296512760473373019784706026814489951079968213207618346635639384723835376047110197708259897592716271724098016943193861315656372403884586525177922036201922688 (-23725839516004641/5000000000000000:ℚ) true)
private def leaf_adv350B3Span14_18_5 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4249810578269122834617408042311780322562841555261665160524838168365961902622780780628311883087175616178290469176660974459303878588588080634076435884565828726620595943337874564757697616590123054217816003306232265356922967831833975573699185361281154 (-1223698079460471063/250000000000000000:ℚ) true)

private def tree_adv350B3Span14_18 : ChartTree 27 5 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.split 2 true
            (.leaf leaf_adv350B3Span14_18_0)
            (.leaf leaf_adv350B3Span14_18_1))
          (.leaf leaf_adv350B3Span14_18_2))
        (.leaf leaf_adv350B3Span14_18_3))
      (.leaf leaf_adv350B3Span14_18_4))
    (.leaf leaf_adv350B3Span14_18_5)

private theorem support_adv350B3Span14_18 : ∀ j, ((model_adv350B3Span14_18.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_18_0_valid : leaf_adv350B3Span14_18_0.Valid model_adv350B3Span14_18 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_18) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_adv350B3Span14_18_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_18_1_valid : leaf_adv350B3Span14_18_1.Valid model_adv350B3Span14_18 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_18) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv350B3Span14_18_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_18_2_valid : leaf_adv350B3Span14_18_2.Valid model_adv350B3Span14_18 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B3Span14_18_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_18_3_valid : leaf_adv350B3Span14_18_3.Valid model_adv350B3Span14_18 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_18) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B3Span14_18_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_18_4_valid : leaf_adv350B3Span14_18_4.Valid model_adv350B3Span14_18 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_18) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_18_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_18_5_valid : leaf_adv350B3Span14_18_5.Valid model_adv350B3Span14_18 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_18) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B3Span14_18_5 (by decide +kernel)

private theorem valid_adv350B3Span14_18 : tree_adv350B3Span14_18.Valid model_adv350B3Span14_18 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B3Span14_18_0_valid,leaf_adv350B3Span14_18_1_valid⟩,leaf_adv350B3Span14_18_2_valid⟩,leaf_adv350B3Span14_18_3_valid⟩,leaf_adv350B3Span14_18_4_valid⟩,leaf_adv350B3Span14_18_5_valid⟩

theorem middlePrimal_replay_adv350B3Span14_18 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_18.orders model_adv350B3Span14_18.signs := by
    simpa only [model_adv350B3Span14_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_18.orders model_adv350B3Span14_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_18.orders model_adv350B3Span14_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_18.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_16_6_valid
    · exact cap_adv350B3Span14_16_0_valid
    · exact cap_adv350B3Span14_16_5_valid
    · exact cap_adv350B3Span14_16_8_valid
    · exact cap_adv350B3Span14_18_4_valid
  have hExtra : model_adv350B3Span14_18.extra.eval (chartPoint p X)≤model_adv350B3Span14_18.extra.bound := by
    simp only [model_adv350B3Span14_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_18.signs i (model_adv350B3Span14_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_18 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_18 valid_adv350B3Span14_18
private def model_adv350B3Span14_19 : ChartReplay 64 30 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 69099523905666353359493459085804543111606912757275685430400634057696527434295611409625862669432575803654629231518838342471585337936222224590835114843142431248013579645605988851033019541993952324146261905630064231373863971605318025110180113940566567617251586901988429250052062552315481731258326728888059843251114612745560153333429296657524235858417734877889810133080357085089527201276387122876056334308103210435415988945405223288565125072362741040609131965355514090893129744756378494700992286844441807281669548740119331940470876095232026892836540862149749238802340388461807181009709077357768990697643909077198258259272087958183726730869453363678596550699061479841737933700603036460463221995761053048201201493604930570912007404487399507764587770623485557525143558582887199910172 j.val
  caps := ![cap_adv350B3Span14_16_0,cap_adv350B3Span14_16_7,cap_adv350B3Span14_16_9,cap_adv350B3Span14_16_11]
  extra := asRow 0 0

private def leaf_adv350B3Span14_19_0 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 4317997876188272191405203890207236841862716878780191642431186292385919436417657689920409001338178615616015890150390590586718556991639143098016981455314587206047701699293069112683340667038139722030989061605859652301164843497537106168021433604595842 (-31083301724495307/6250000000000000:ℚ) true)
private def leaf_adv350B3Span14_19_1 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 4141829403716350929372143424902051382517003759072975861831130974635151360606709579787146222210054974544474024368058481439120149273132803589547057934364405624382364296471162103638950182534755702764187869972833254518450914205080395845360533771821186 (-2385211594862801313/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_19_2 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 4236130625721442227694500496596934063296366524312200537594093899946930815814622799766331770555485445412344341116297616759137300608250920220286413088896242112146806087649093031655749394333182174796028495825688249932578350910115454279565917462110336 (-48790361891734233/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_19_3 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 4242162313620746659346727493731444209265799769695501471438715073356527359195691401455116502834613634041486906489523873028984230476565155392859624254513576654550896342653236656321124352658269332670856632993087132666393371253310215539552398956630144 (-2442991674339432147/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_19_4 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3990184038996434450821119548029348659564375087962042209461342038000782167247620350002692554859725239234931444094329337086944939318798900461738559606970386698911493416413060316320262486761129430257324679832173571127941037533241503180123145634463872 (-247984598153706509697/50000000000000000000:ℚ) true)

private def tree_adv350B3Span14_19 : ChartTree 30 4 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B3Span14_19_0)
          (.leaf leaf_adv350B3Span14_19_1))
        (.leaf leaf_adv350B3Span14_19_2))
      (.leaf leaf_adv350B3Span14_19_3))
    (.leaf leaf_adv350B3Span14_19_4)

private theorem support_adv350B3Span14_19 : ∀ j, ((model_adv350B3Span14_19.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_19_0_valid : leaf_adv350B3Span14_19_0.Valid model_adv350B3Span14_19 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_19_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_19_1_valid : leaf_adv350B3Span14_19_1.Valid model_adv350B3Span14_19 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_19_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_19_2_valid : leaf_adv350B3Span14_19_2.Valid model_adv350B3Span14_19 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_19) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B3Span14_19_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_19_3_valid : leaf_adv350B3Span14_19_3.Valid model_adv350B3Span14_19 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_19) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_19_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_19_4_valid : leaf_adv350B3Span14_19_4.Valid model_adv350B3Span14_19 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_19) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_19_4 (by decide +kernel)

private theorem valid_adv350B3Span14_19 : tree_adv350B3Span14_19.Valid model_adv350B3Span14_19 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_19_0_valid,leaf_adv350B3Span14_19_1_valid⟩,leaf_adv350B3Span14_19_2_valid⟩,leaf_adv350B3Span14_19_3_valid⟩,leaf_adv350B3Span14_19_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_19 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_19.orders model_adv350B3Span14_19.signs := by
    simpa only [model_adv350B3Span14_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_19.orders model_adv350B3Span14_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_19.orders model_adv350B3Span14_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_19.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_16_0_valid
    · exact cap_adv350B3Span14_16_7_valid
    · exact cap_adv350B3Span14_16_9_valid
    · exact cap_adv350B3Span14_16_11_valid
  have hExtra : model_adv350B3Span14_19.extra.eval (chartPoint p X)≤model_adv350B3Span14_19.extra.bound := by
    simp only [model_adv350B3Span14_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_19.signs i (model_adv350B3Span14_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_19 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_19 valid_adv350B3Span14_19
private def model_adv350B3Span14_20 : ChartReplay 64 32 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 815465881730931969053378227735058011477744993565075240185543301360033274047035842128598450058587173202060849180721036719952769794400142658787670457730775019867792176687849647198901032988227635468352481037777204987929554527331748639316487883366243047581716422340163593337303063038841978163359020380999434426835318960575696239472294913197908298253862358101647684032870981536053228371262405288348901579695862586981431746983021397036576031380806301768907429433282216873003182125890406806744886098740002591855940858677407217780928781548863749717078891303718084802182089944498923914840738533373314023776109985067064638032275437537633178242582368812886846625944853513835904687054754345128670503855136612255699292946142131054691118213586602871061065501709462607489085023517972089227336133765147664437373878144546301565931140961912952864 j.val
  caps := ![cap_adv350B3Span14_18_4,cap_adv350B3Span14_16_0,cap_adv350B3Span14_16_7,cap_adv350B3Span14_16_9,cap_adv350B3Span14_16_11]
  extra := asRow 0 0

private def leaf_adv350B3Span14_20_0 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4321174585986117514807550093669386493378961230762005487547315858421369079079959603672569115665304216634521262022246531209095351270853034110232016131749771643838005610783884326694568494367003174100425487797962241857061640961901948536632916631412992 (-49769870801771249733/10000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_20_1 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4212429585170672930525244050216169560096696664006358480574761248855330924606476551271353833764528557547674076353144238289861333321273430520908537736266711858475305601030023293238007204008677217799850563741008338094147925801540521777848614071316608 (-2425869057701605239/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_20_2 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4068783389358662642950674949581298950078818915088680572642346868855704550694702428264835525044878660426539198406027909182138793881430548647839612677896605258954916870928318529126681654359626146194864429483281193978278956923625789079259312193773698 (-48903362369555637/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_20_3 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4201905009984039433247791299983550429498552217634467549923728377685164453256942712198821030805971566970230142033708401408368500120325188990881648660551867428517447136188236125601317345526201831187189477958700311139481173851850574695504003616682114 (-1209904052802069687/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_20_4 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4273894039866390478057031707733308318161025856195927317984931926125272061141855266155300640852384293333775405049320125040135275483264562884452567155544390744724423142055022110665826671914425313464451355548616857466651193710335930170447853469212928 (-615316349853748461939/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_20 : ChartTree 32 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B3Span14_20_0)
          (.leaf leaf_adv350B3Span14_20_1))
        (.leaf leaf_adv350B3Span14_20_2))
      (.leaf leaf_adv350B3Span14_20_3))
    (.leaf leaf_adv350B3Span14_20_4)

private theorem support_adv350B3Span14_20 : ∀ j, ((model_adv350B3Span14_20.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_20_0_valid : leaf_adv350B3Span14_20_0.Valid model_adv350B3Span14_20 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_20_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_20_1_valid : leaf_adv350B3Span14_20_1.Valid model_adv350B3Span14_20 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_20) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_20_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_20_2_valid : leaf_adv350B3Span14_20_2.Valid model_adv350B3Span14_20 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_20) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_20_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_20_3_valid : leaf_adv350B3Span14_20_3.Valid model_adv350B3Span14_20 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_20) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_20_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_20_4_valid : leaf_adv350B3Span14_20_4.Valid model_adv350B3Span14_20 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_20) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B3Span14_20_4 (by decide +kernel)

private theorem valid_adv350B3Span14_20 : tree_adv350B3Span14_20.Valid model_adv350B3Span14_20 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_20_0_valid,leaf_adv350B3Span14_20_1_valid⟩,leaf_adv350B3Span14_20_2_valid⟩,leaf_adv350B3Span14_20_3_valid⟩,leaf_adv350B3Span14_20_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_20 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_20.orders model_adv350B3Span14_20.signs := by
    simpa only [model_adv350B3Span14_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_20.orders model_adv350B3Span14_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_20.orders model_adv350B3Span14_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_20.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_18_4_valid
    · exact cap_adv350B3Span14_16_0_valid
    · exact cap_adv350B3Span14_16_7_valid
    · exact cap_adv350B3Span14_16_9_valid
    · exact cap_adv350B3Span14_16_11_valid
  have hExtra : model_adv350B3Span14_20.extra.eval (chartPoint p X)≤model_adv350B3Span14_20.extra.bound := by
    simp only [model_adv350B3Span14_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_20.signs i (model_adv350B3Span14_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_20 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_20 valid_adv350B3Span14_20
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![true,false,false]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_16 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_17 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_18 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_19 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_20 p ha hb X h

#print axioms solution
