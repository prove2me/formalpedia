-- Prove2me | solution 1 for Hlawka350.advB3Span14p22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:22:47.956825+00:00
-- url     : https://prove2.me/submissions/42da84a3-caac-4e82-8a55-842dff532500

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
private def cap_adv350B3Span14_68_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_68_0_valid : cap_adv350B3Span14_68_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_68_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_68_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_68_1_valid : cap_adv350B3Span14_68_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_68_1) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_68_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_68_2_valid : cap_adv350B3Span14_68_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_68_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_68_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_68_3_valid : cap_adv350B3Span14_68_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_68_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_68_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_68_4_valid : cap_adv350B3Span14_68_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_68_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_68_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_68_5_valid : cap_adv350B3Span14_68_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_68_5) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_68_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_68_6_valid : cap_adv350B3Span14_68_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_68_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_68 : ChartReplay 64 100 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 358924778011751227643785295078238050172154480031421629672038264158403279771774702749748133702760442969919935873841489967197382694732765525215227616039229885286750863279423139726007053310064174655724366963466338732329700408937862290523656594547651349172459896735587466692447620758848481772797293624845993556776935701691915466263288695207089049669828424018541331067427154185352172604002753351269035955603702013331622940448461844714042759717985933959173639831316718972415006314944577285039558260643408947491777134330804225484625779090120267868768018964241226987069873810871933370768633022679449498005016726395763277857061303624063164450064054812568733607776906971456987220440185018113522175182062436730896182541301997841809013805673509310242777981184848648019384166379810854622901946423846924490086823849628984826447737025722174062355846183260184126983948781644252904000857244499860135673367239135667442873112091632421712499922739176138191231528481200927622387494857570237497588018160159730025447705580267390865043530873149682217675162711774982822524651954238222363685497639939075771290567011059282540240025622299078493627382348781676491640922153732415063294614759678508290651241385893443649242444997154240814496613920424609662818066552037914406252088123885710398215090607083067534673587651450987899634722743030106607557607435151444231769509440582786699198179528112669066722897980867935877725358491834129785929424113662685217425964027537164216651535421316806669790392074737783298307692979783137789775904839086099569005808663995594304870650045409785472619038165078632473769712297624284367378344603341379052503843975804658366812732845531650624106534145291013290707632633657784264678641140018720481009492133991650749558671650610890532226816447459186609230050280672715434448259669324042780773087439618456842156556643539372326884742204449218416106766609446904314728086873773441068611634075190791650081145016878732011670291819985276688407690305211154712535125339142707358956372534261601703322729019473941769227685817598259156545704293841842063844410189623283473053442268732713052091634136882358641115570223723270744812532322419860929703450872279664832593102596987498715971077371866441276868451506957882092474704609400904579079105500353326542111724774484395342418462892459916406645367224092984543567135107955248338819419907880056016062539873058727500579172233449513540826566426667280423661022723394910202207750292411260201569730319374369033547418336086814915072513906651464365551570858416152781655600645140786934861116231128632348958571216201307263565656041515149952836446846748228346397887375695591 j.val
  caps := ![cap_adv350B3Span14_68_0,cap_adv350B3Span14_68_1,cap_adv350B3Span14_68_2,cap_adv350B3Span14_68_3,cap_adv350B3Span14_68_4,cap_adv350B3Span14_68_5,cap_adv350B3Span14_68_6]
  extra := asRow 0 0

private def leaf_adv350B3Span14_68_0 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 4324395575567306210313799317328158282447388176805275414953424819905903946630467447031346529691470034976447503350658633703872272573628543713215354484572243960977283905298503633348378336964853057682503219342399262306813158528772587805514752045121792 (-2490348418547195067/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_1 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 4169746322439239856944993909753505777983013290526398589898173722119344115217908121243310662224236902621392615331644023804105792776971365537120146546741995943315971655078721590355852712599178338366004782550390784580371053932686758634503377336697088 (-2401288547476535151/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_2 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 4258007000588358151513677929990057635616858689197345932210669936154383337425336534446872844054718077159805232119655486099433401752157117723353690855262232579110218696991843954650787283906193825029873080385071656066240031864561533147675162013368576 (-1226058179682721967883/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_3 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 4204346258627483436239970904338813007954804471464591191398267876486961104069896370779621724402243786206955076149001145436066785491330321526853682097539290033768368868175759284942886861912125197482131582769631426572688945287374178159207930370494592 (-37831468922917437/7812500000000000:ℚ) true)
private def leaf_adv350B3Span14_68_4 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 3229224892295252739879490898042418477697626059060804783562500867212086544999592618201887484856371759828078053607072595973328448090414216154516356283078387238009821206719206133887437135808374712018566315057664551333518233020676898897999639227547779 (-609863474311064374029/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_5 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 4283591286371651657669739991025792320020499948686426308306583571614477368596280806765413942562581190221304588485044703905493983480975421410161236833725285768165172143873630797793643139648528204285062764259998276832059058604664119263800418074415235 (-2466849922761391929/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_6 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 3376811077182223012079546198837652470517667031531123476246134587288690341388466634229262300311178831717958003621332728069612048592186865111579754757565513473839824510683961042507551585021571267638263267163471616747888166076606926613315336893132931 (-493500465577153513017/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_7 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 4200769207494351197203978018965779414929391706790220963790049927307109305858013035687761947892492446502006669205382540719934460155902422943858922163490643028268835207256100021860978575081457810948604097103551205334819649478621594728166184869462146 (-755985632655789/156250000000000:ℚ) true)
private def leaf_adv350B3Span14_68_8 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 3431387446921843933604867105683867297538676520565682041554819942279972974852699355566227999681289389003864634823156144448941114174401138038417120543468714816165249300585183144153770192300105644476451925776721566543942988346860635265445674761154689 (-2428819489441905921/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_9 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 4268749041605070304686046762535725691974228749801953680157072802843289604745038171984784187346484340031508082670846681636872847232690491086188826224517725787256182354764961054158236237318812519008156596712859065303425550466003428674407111627051137 (-491660511900770732883/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_10 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 2665703621290995926907248113449464043233164942622487146317074149319513163495691474962846026565961393559766529836173260032375449253228443182238618382920009576058699288769712473210608217431420423831251043422794901806334329443568393144868103078314245 (-24852879695673111/5000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_11 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 3078245625751476616051419546791607412090193912738085923452671305495665091168848517645905551419964903958903020490239770324685980860401172434563388677348641134326722599307486224726996245766523172759744360141591653578924944832797820035074095632105733 (-246299809581925174551/50000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_12 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 2709102888119090809227982104162189409320821857436742569953615163842599492135056122606339241869869088580857295420262769142161163812739385564901763281719222382682381710115640611946646375741651096112337770763411261598462126040816520340018205541683461 (-1228818402514331343177/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_13 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 2013459964232007409279069005875916398876760690043339214297237779608531549089216804990080517292307168747392025364475012546272151935472892942577944962858798181332590918274218964606782108161888191000234345995038558359313727767801699661567910180512005 (-1236397799512454073651/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_14 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 4120102355907027622247907311260934893036123611093679456159259378652375509764113198964828136692784570598287021072933122341630316254028283229527743999697815128062445298332166476859463354250080442362142206461056107873288436279063219106496045529022593 (-1186349676035949567/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_15 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 3809169040049859758344523271307273690686178093598727852612333918845542562609327045357210302061469712437322314443330040831789483138370957460797369550077033367226861742106996523505863920790357157197573898329690429275949237045480351429872323437527169 (-492338102899474371/100000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_16 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 3693551816859528075830733699343169176368468867860436425079871193221921139203882264497611776296880838498767068957900919558346558386711470772114258241239322301337531814816633465927106811991670926330627807260294640403909733313391727779678273342365827 (-2428837782649243529643/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_17 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 2854198465427655189065968553092408486976720939839770213825321267157786703807641283029761388013810877046555334905070220298212674573082017099147815651779083926020671563682958257606201104028868652700217106005325934243599860889514219369410877826040069 (-300948687519078220371/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_68_18 : ReplayLeaf 100 7 := (decodeReplayLeaf 16 2052637700703873192804061113215279436859492012446956365394403895568304166723224355798223116692889228439124219632705201564213632264024147317332788494659019446370007506649544545636680566413052136644215107419152225807128678659669496411682003598475525 (-609967439526390652929/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_68 : ChartTree 100 7 :=
  .split 2 true
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.leaf leaf_adv350B3Span14_68_0)
              (.leaf leaf_adv350B3Span14_68_1))
            (.leaf leaf_adv350B3Span14_68_2))
          (.split 2 false
            (.leaf leaf_adv350B3Span14_68_3)
            (.leaf leaf_adv350B3Span14_68_4)))
        (.split 2 false
          (.leaf leaf_adv350B3Span14_68_5)
          (.leaf leaf_adv350B3Span14_68_6)))
      (.split 0 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_adv350B3Span14_68_7)
            (.leaf leaf_adv350B3Span14_68_8))
          (.leaf leaf_adv350B3Span14_68_9))
        (.split 2 false
          (.leaf leaf_adv350B3Span14_68_10)
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv350B3Span14_68_11)
              (.leaf leaf_adv350B3Span14_68_12))
            (.leaf leaf_adv350B3Span14_68_13)))))
    (.split 0 false
      (.split 2 false
        (.leaf leaf_adv350B3Span14_68_14)
        (.leaf leaf_adv350B3Span14_68_15))
      (.split 0 true
        (.leaf leaf_adv350B3Span14_68_16)
        (.split 2 false
          (.leaf leaf_adv350B3Span14_68_17)
          (.leaf leaf_adv350B3Span14_68_18))))

private theorem support_adv350B3Span14_68 : ∀ j, ((model_adv350B3Span14_68.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_68_0_valid : leaf_adv350B3Span14_68_0.Valid model_adv350B3Span14_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_68_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_1_valid : leaf_adv350B3Span14_68_1.Valid model_adv350B3Span14_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_68_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_2_valid : leaf_adv350B3Span14_68_2.Valid model_adv350B3Span14_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B3Span14_68_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_3_valid : leaf_adv350B3Span14_68_3.Valid model_adv350B3Span14_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_adv350B3Span14_68_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_4_valid : leaf_adv350B3Span14_68_4.Valid model_adv350B3Span14_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_adv350B3Span14_68_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_5_valid : leaf_adv350B3Span14_68_5.Valid model_adv350B3Span14_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false false) leaf_adv350B3Span14_68_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_6_valid : leaf_adv350B3Span14_68_6.Valid model_adv350B3Span14_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_adv350B3Span14_68_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_7_valid : leaf_adv350B3Span14_68_7.Valid model_adv350B3Span14_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_adv350B3Span14_68_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_8_valid : leaf_adv350B3Span14_68_8.Valid model_adv350B3Span14_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_68_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_9_valid : leaf_adv350B3Span14_68_9.Valid model_adv350B3Span14_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_68_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_10_valid : leaf_adv350B3Span14_68_10.Valid model_adv350B3Span14_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_adv350B3Span14_68_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_11_valid : leaf_adv350B3Span14_68_11.Valid model_adv350B3Span14_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_68_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_12_valid : leaf_adv350B3Span14_68_12.Valid model_adv350B3Span14_68 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_68_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_13_valid : leaf_adv350B3Span14_68_13.Valid model_adv350B3Span14_68 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 1 true true) leaf_adv350B3Span14_68_13 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_14_valid : leaf_adv350B3Span14_68_14.Valid model_adv350B3Span14_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_adv350B3Span14_68_14 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_15_valid : leaf_adv350B3Span14_68_15.Valid model_adv350B3Span14_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true) leaf_adv350B3Span14_68_15 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_16_valid : leaf_adv350B3Span14_68_16.Valid model_adv350B3Span14_68 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B3Span14_68_16 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_17_valid : leaf_adv350B3Span14_68_17.Valid model_adv350B3Span14_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B3Span14_68_17 (by decide +kernel)
private theorem leaf_adv350B3Span14_68_18_valid : leaf_adv350B3Span14_68_18.Valid model_adv350B3Span14_68 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B3Span14_68_18 (by decide +kernel)

private theorem valid_adv350B3Span14_68 : tree_adv350B3Span14_68.Valid model_adv350B3Span14_68 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_68_0_valid,leaf_adv350B3Span14_68_1_valid⟩,leaf_adv350B3Span14_68_2_valid⟩,⟨leaf_adv350B3Span14_68_3_valid,leaf_adv350B3Span14_68_4_valid⟩⟩,⟨leaf_adv350B3Span14_68_5_valid,leaf_adv350B3Span14_68_6_valid⟩⟩,⟨⟨⟨leaf_adv350B3Span14_68_7_valid,leaf_adv350B3Span14_68_8_valid⟩,leaf_adv350B3Span14_68_9_valid⟩,⟨leaf_adv350B3Span14_68_10_valid,⟨⟨leaf_adv350B3Span14_68_11_valid,leaf_adv350B3Span14_68_12_valid⟩,leaf_adv350B3Span14_68_13_valid⟩⟩⟩⟩,⟨⟨leaf_adv350B3Span14_68_14_valid,leaf_adv350B3Span14_68_15_valid⟩,⟨leaf_adv350B3Span14_68_16_valid,⟨leaf_adv350B3Span14_68_17_valid,leaf_adv350B3Span14_68_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_68 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_68.orders model_adv350B3Span14_68.signs := by
    simpa only [model_adv350B3Span14_68,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_68.orders model_adv350B3Span14_68.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_68.orders model_adv350B3Span14_68.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_68.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_68_0_valid
    · exact cap_adv350B3Span14_68_1_valid
    · exact cap_adv350B3Span14_68_2_valid
    · exact cap_adv350B3Span14_68_3_valid
    · exact cap_adv350B3Span14_68_4_valid
    · exact cap_adv350B3Span14_68_5_valid
    · exact cap_adv350B3Span14_68_6_valid
  have hExtra : model_adv350B3Span14_68.extra.eval (chartPoint p X)≤model_adv350B3Span14_68.extra.bound := by
    simp only [model_adv350B3Span14_68,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_68.signs i (model_adv350B3Span14_68.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_68 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_68,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_68 valid_adv350B3Span14_68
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_68 p ha hb X h

#print axioms solution
