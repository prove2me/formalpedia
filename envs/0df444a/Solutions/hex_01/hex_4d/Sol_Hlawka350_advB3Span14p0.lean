-- Prove2me | solution 1 for Hlawka350.advB3Span14p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:08:13.239766+00:00
-- url     : https://prove2.me/submissions/9fbb1108-8e32-466e-ab89-d72900409eac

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
private def cap_adv350B3Span14_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_0_valid : cap_adv350B3Span14_0_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_1_valid : cap_adv350B3Span14_0_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_2_valid : cap_adv350B3Span14_0_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_3_valid : cap_adv350B3Span14_0_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_4_valid : cap_adv350B3Span14_0_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_5_valid : cap_adv350B3Span14_0_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_5) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_6_valid : cap_adv350B3Span14_0_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_6) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_7_valid : cap_adv350B3Span14_0_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_7) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_0_8_valid : cap_adv350B3Span14_0_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_0_8) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_0 : ChartReplay 64 55 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 16128312181903884098062823097008537449488103475244049245417670068095774906630462876578829488601733114836073880340196657733232811481133243763291138750213373879398519311128650821107931847155804128342351538280560199083550890344358043235419531501016446676992983975471295694237300766610383381821073885660826256423931578703641710575492532453805434028748737765408901379250601729744343213072988786196411482204774672789386576599497837017007021767510213979678719731697203459743193709535105345655146207331388316612180914748134558019238534851211719342811320150794868864691212080705197966348826304507299807942933985124073630764207983503202601723322629846741044578982515952153200644478672793237431892256331983130314661578894409596627051591859941578481730268541835350318268764685783526067977037664977455267843233827463137509729376713042490817984846031701944426527936713549407742000418879315106943606282433229813736496126844063738256146966436439504178084303892589250021747798189812140637142837267266790017980011772637886527810448201747120423899741778648819189143758037324438954704133862831217811015208643389324207880196342486066564286652276443558492895853582590155951866930496344011233017132129540637931655177340598907493518079084874859407514540086957025577509278802078304698016964704643550934339225843183544130155589181421903525989377708818612006622514549052733057710686258714302676843342241106068465169692229757101006321561083851415005166 j.val
  caps := ![cap_adv350B3Span14_0_0,cap_adv350B3Span14_0_1,cap_adv350B3Span14_0_2,cap_adv350B3Span14_0_3,cap_adv350B3Span14_0_4,cap_adv350B3Span14_0_5,cap_adv350B3Span14_0_6,cap_adv350B3Span14_0_7,cap_adv350B3Span14_0_8]
  extra := asRow 0 0

private def leaf_adv350B3Span14_0_0 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 433933698746886523181406681632756820739656304182367728328694702320098898387223207944666505031836921499858045813054763561429354092763586910417666322259363569519898008185345154732436038230766993124024972813431094939579664959046028326470523706482944 (-2448882111510139742601/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_1 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 694356622946470907852790082939348894342913005140299327893589034154916776605162589619466625687702074133862361293161072770082626121867763624962288687143053570116623734867787412187466366842286157496159418314940726579555890844006295675717353816277122 (-2411947244904186050997/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_2 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 1552892236991993951328634551793650730801027733218587310116461915787488732520785561451681111938782767152869065439778831163557942216186123790115470306002242429194109644092017233570846775044271933735095355798804109576120924409952078626988072056160516 (-310058288883375242979/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_3 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 695226121609745916516778019238106903865948910257840700433214350115598744273306504044475945818336565381240477127534347006564736302498163388469827859127662641936732997020186542094871244840154524578056310098049895463741006000007154084821309423333510 (-2477728245671127508779/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_4 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 538503819260201351964888054488642637755378537595929087834028346960694040234983364161826613636204447986031487261743233813416964669475659306593696576074843339764296272484098285786632141726603980898917408595976774482163142832026458373186464210468997 (-120844023409810667061/25000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_5 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 470357493164110373644230632021200151030828652832101798636938751391311686165048367139203912548759984743620029516447642207515968555257684532123034498198439545910409177238347044492223470777883187619623187145426159907579370337106671563136418196926977 (-492278672658981372057/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_6 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 518640038687034438889023271687952795627399612582309644720188045803035747176833806063916783506294405494068874171270048430214519948125186558102450217446269215037428381057859501740861161051566107311952218059136546521685110020109180003250685564272773 (-2418318342597128163/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_7 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 565387430168376373319400188662535554735890645208327416044636812571308929077905029890965799173907005662765685866730922887044527366166664942033712185313637605748681274782111308321229909719616636061149305930480245387813315792483410062833680335303173 (-2479898751065444808159/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_8 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 2284946140206063136145741875659340829210036665380182205473970035649667411551723366524603779828403592238226571737343829996526794124651596945976610332849985942820949828643233580170520246821003912749886345063646176350149427768980065288904856204779650 (-2435708442523188253557/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_9 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 1889805178956917630153691376630209742991013054107191650629912121772212373272655564430703975043401372471473648640246008827855308057616385906838289987305207346831587202858139080190966589079660178363897821590593007792160913775961597149803411807727879 (-481894950926464873629/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_10 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 570240077671904758392418875119916820477586153469761651469126575852894797454082084578573675907201654154175157415030200573500239619360035314621169272870410408949897524954674432172941404275499124030799433647011562403988246357332703921163295631323653 (-2490713363170084038807/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_11 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 670714135897440029317076512938784860562533638415373221830861798003719536505690964912711473653338612076278430150779878361349174512303022037260731381033563702638919533616621431745061375203469708851611946734871890946111919981679855287784777805574662 (-309010632387833566419/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_0_12 : ReplayLeaf 55 9 := (decodeReplayLeaf 16 693975686575061402038421056428938010322758588867341677771581958281481367108382655991754351211283115632442379610832661885218047953987011993944611696983886295089841464582557918893723313691674518292952605134974424734333472504332774852823726852432390 (-2459298638518808656437/500000000000000000000:ℚ) true)

private def tree_adv350B3Span14_0 : ChartTree 55 9 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B3Span14_0_0)
          (.leaf leaf_adv350B3Span14_0_1))
        (.leaf leaf_adv350B3Span14_0_2))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B3Span14_0_3)
          (.leaf leaf_adv350B3Span14_0_4))
        (.split 1 true
          (.leaf leaf_adv350B3Span14_0_5)
          (.leaf leaf_adv350B3Span14_0_6))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350B3Span14_0_7)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_0_8)
          (.leaf leaf_adv350B3Span14_0_9)))
      (.split 1 true
        (.leaf leaf_adv350B3Span14_0_10)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_0_11)
          (.leaf leaf_adv350B3Span14_0_12))))

private theorem support_adv350B3Span14_0 : ∀ j, ((model_adv350B3Span14_0.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_0_0_valid : leaf_adv350B3Span14_0_0.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B3Span14_0_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_1_valid : leaf_adv350B3Span14_0_1.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B3Span14_0_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_2_valid : leaf_adv350B3Span14_0_2.Valid model_adv350B3Span14_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B3Span14_0_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_3_valid : leaf_adv350B3Span14_0_3.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B3Span14_0_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_4_valid : leaf_adv350B3Span14_0_4.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_0_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_5_valid : leaf_adv350B3Span14_0_5.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B3Span14_0_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_6_valid : leaf_adv350B3Span14_0_6.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B3Span14_0_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_7_valid : leaf_adv350B3Span14_0_7.Valid model_adv350B3Span14_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350B3Span14_0_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_8_valid : leaf_adv350B3Span14_0_8.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350B3Span14_0_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_9_valid : leaf_adv350B3Span14_0_9.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350B3Span14_0_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_10_valid : leaf_adv350B3Span14_0_10.Valid model_adv350B3Span14_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv350B3Span14_0_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_11_valid : leaf_adv350B3Span14_0_11.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B3Span14_0_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_0_12_valid : leaf_adv350B3Span14_0_12.Valid model_adv350B3Span14_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B3Span14_0_12 (by decide +kernel)

private theorem valid_adv350B3Span14_0 : tree_adv350B3Span14_0.Valid model_adv350B3Span14_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_0_0_valid,leaf_adv350B3Span14_0_1_valid⟩,leaf_adv350B3Span14_0_2_valid⟩,⟨⟨leaf_adv350B3Span14_0_3_valid,leaf_adv350B3Span14_0_4_valid⟩,⟨leaf_adv350B3Span14_0_5_valid,leaf_adv350B3Span14_0_6_valid⟩⟩⟩,⟨⟨leaf_adv350B3Span14_0_7_valid,⟨leaf_adv350B3Span14_0_8_valid,leaf_adv350B3Span14_0_9_valid⟩⟩,⟨leaf_adv350B3Span14_0_10_valid,⟨leaf_adv350B3Span14_0_11_valid,leaf_adv350B3Span14_0_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_0 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_0.orders model_adv350B3Span14_0.signs := by
    simpa only [model_adv350B3Span14_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_0.orders model_adv350B3Span14_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_0.orders model_adv350B3Span14_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_0.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_0_0_valid
    · exact cap_adv350B3Span14_0_1_valid
    · exact cap_adv350B3Span14_0_2_valid
    · exact cap_adv350B3Span14_0_3_valid
    · exact cap_adv350B3Span14_0_4_valid
    · exact cap_adv350B3Span14_0_5_valid
    · exact cap_adv350B3Span14_0_6_valid
    · exact cap_adv350B3Span14_0_7_valid
    · exact cap_adv350B3Span14_0_8_valid
  have hExtra : model_adv350B3Span14_0.extra.eval (chartPoint p X)≤model_adv350B3Span14_0.extra.bound := by
    simp only [model_adv350B3Span14_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_0.signs i (model_adv350B3Span14_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_0 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_0 valid_adv350B3Span14_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_0 p ha hb X h

#print axioms solution
