-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:00:31.33968+00:00
-- url     : https://prove2.me/submissions/6561d7f9-bc9b-4b96-bd52-dc69895f9a2c

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_Hlawka330_advB1Span2Cap64p38_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_0_0_valid : cap_Hlawka330_advB1Span2Cap64p38_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p38_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_0_1_valid : cap_Hlawka330_advB1Span2Cap64p38_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p38_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_0_2_valid : cap_Hlawka330_advB1Span2Cap64p38_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p38_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_0_3_valid : cap_Hlawka330_advB1Span2Cap64p38_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p38_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_0_4_valid : cap_Hlawka330_advB1Span2Cap64p38_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p38_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_0_5_valid : cap_Hlawka330_advB1Span2Cap64p38_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p38_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_0_6_valid : cap_Hlawka330_advB1Span2Cap64p38_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p38_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_0_7_valid : cap_Hlawka330_advB1Span2Cap64p38_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p38_0 : ChartReplay 128 94 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1791322368936523626235006318369618322017078165978303345217505547365417748855543202351093376636177816635334680196361329137144375862765676357727104160081853909023501705069464869547968930063962016045731069078524848997760158156831613973223411518592152530753810861030066728673006161661335413693010565667662211851481202343827066333054110745197287340706795254411705691951952727968101317337021265185104765040452007391005794656953252535404836604565525922668910338436464666753993830973698163714537384517748514418120610893150133500492147508460093935292933867542192446167764871654315616303082855204459325993079949816022218575555358420964797374133718089704649431190355642403895196636790803220231020634062647677250052163808160649885871032362981952805846621052591575437633928306819403142462444096324362332738942960760930101666884193021290907660367272804724937248541401446355742385508807732389034178543884991830689098097002952056464317769330333131957489415410962695281962377791124878216367119781640262756485996285068672393760824592080254847323411879151782310443774111978912574556673020975499735341380662698602649627462091543348288502232639900364567829726634419997430297686578365374461323724842693353204063593260852824166319386531418605302627504467462632237776010401135333617104832249887958797293132714779676033985751722217558852769298238151237617712172710207131448442294002779662140090830606023574824284100888919921863815666456761814712033375989260004389698234672012819520093984862067951145510713564155125402809496229088284156947142206577871412921249526949304710371018820914193278453677928473506139312238031787795010156329375862236269764988207970037466866295061628983151949072207965689618311388982671160063195798553816452494903115065497332560834363596493469661936889909685202470804743082647522280971486901059479018947095831794839157826969088704185199530516721729014756199082196316324376646433164253723280584584272639519235676535378726283117963944217223242666683151313124363034460315931843671996865902768308642147516314235060894567809684330273042473468176240559370890451012336884215294872755635790083970426908244018602859495291606233262885683594579960197518016636768462626468609308942082497775920936021983228059119079658003678778929520895616856113821760523386952540075799393041243105792484924431978189038566156463660023605799638662097722036161420541729543435810472734746217338510666689417008739805778632466630622447699193666987009564031309532165826191 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p38_0_0,cap_Hlawka330_advB1Span2Cap64p38_0_1,cap_Hlawka330_advB1Span2Cap64p38_0_2,cap_Hlawka330_advB1Span2Cap64p38_0_3,cap_Hlawka330_advB1Span2Cap64p38_0_4,cap_Hlawka330_advB1Span2Cap64p38_0_5,cap_Hlawka330_advB1Span2Cap64p38_0_6,cap_Hlawka330_advB1Span2Cap64p38_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p38_0_0 : ReplayLeaf 94 8 := (decodeReplayLeaf 11 796490668175419828861318032708947655422082706670994432809064021467900904188707980552010715855309132164782324358578746632433141825264758234508675928883594210565085987072 (-212748896106940148631/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_1 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1309935186815946506020266956717328906267019063491649905175228328999892524090061168243543870818687580444884607900209843717661139888097477917982540942351181530694692639520420955034281156611909085143302696785825920846212135248927107551924165960061057 (-2089119982129768663413/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_2 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1519299717968675364682415463481520725945392157460520768819102697495695102104999739329941590794861165956849100610460886963418678326289934460974108407935911039131550511425399632373671784489125530278882259693994936756146316440619676184595225610027264 (-1043799591964610070177/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_3 : ReplayLeaf 94 8 := (decodeReplayLeaf 13 695466297776250726040722810744913231753011998802931560037100529456962560154863032861451595653552036199883723810830530246524019781470203599116209438444506445691775532143682929163916434214813686550657 (-1016410741767983243547/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_4 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 291123843854506731947761811556595541083836925298601336901276087479519837844333966196165970278931533902885782557685177488356639776014270096920808988666637196907450333870901354642381127048611146413081044660692015576449205347416238543451975042814211 (-429657885144714895977/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_5 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 246699161431905800598784074422394508028544389387343934924134861301001525539288742179030816250565062443125286244077375968220077929490144186947877003183694121464930614030929858125432804789326337223524742156682572823336636606087783104980864376099075 (-421434060971713084251/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_6 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1980377470172009399924725453644042675470059645823203674477339328006401317516281157681311988827917012359811243340679469969305964336615463687571442309232477865745686946151556453897949654471362191268163443062111692197164736049585525469578061364592900 (-215227325056490066223/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_7 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1334057979279595095075753129226680768315318117363225097194929146550963719646176509048967198281252380710336250248298340407838264519560756088462390864410686621218185985819810095088963476320537899088655244879133986630285170831963312083155836826190084 (-213151206666706501857/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_8 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 3349076148368874378539734448622408311102397037086264626376385899214740734470882219842085544862353818987836871734427855919252960209799749531113206331024714617994718898975041314485132816935046855659928920201132837851414059087495448085288331076174080 (-1065182950337290719/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_9 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1115714029003464449840274030813995899129691054359008715470670782591623916282384785112639954103388322490932347881999345331776521561311686719963946380869317336831159083875334220140407275060139134493660886741256700291141015344099525688647262130450563 (-67171846441575751389/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_10 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 3247746813104596520621368180212471508820070619411258336822372965800588945695026866858145728311208725510115931995519971868226673772306737793922410206960319718379727383305184096920724556906773449982430829886516785587225876614266093052233797530550528 (-535749611718021987981/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_11 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1450786182234010847248451444401882410472988861486324815703970988550250802818111960417105415777930544421359102605562461548707472847297108235050837221483406296971890584662169144522832255866376789601123125848767101641971168940480988054827398519587075 (-2688541270697217471/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_12 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1837952901488579130231534807698784110440679557263710698146416102767012904982115713410657465473624160856101430726904774892876543078188137087215938330856722779622838437359128549534411975755693179343328998904979047060032066536219961263578335262388353 (-528185077868219531313/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_13 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1855023877985487172212743670292495049717991105284711172183736040760441924936506230826418401846830545705756895605441811384533895912143293812347343066213463763899205973216796895940404928040511251859850797168646279832201992000411234202952562900701313 (-33314859148666383/7812500000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_14 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 281021046627683677408567118074150713984367642409605452067701626376128742351962668588477111963744302800906847067124941542943042288264035243674302016864597888663372265223063591417553290239150409701077557788149276524828422095571050030584604596150533 (-537911093183679510483/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_15 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 386239006418242224185693549758324121152774908480037278492813822154521179005671380957285604057026178750483665805666841436773135307979775469139887857201160018070889566606220367147307945532010404223410294958136702196604853529978320308740375969210630 (-2147565538302013492107/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_16 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 1663548770007439335828365422346227958494759499135200973119259744691423991631471083348004573161553537635727373617822517136294267693877891905302828668036239253194103548351619045156839991134923394467284987953829006612177182125099290649639814529716353 (-1070017265960262034797/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_17 : ReplayLeaf 94 8 := (decodeReplayLeaf 16 287013143191293000399617941767131713357819385202800084912484967804611285983978582290577439859662606724337967657917264062659220150435827731715831015570844033201268302038369042025649583116647442493516863546773439419640520551064325124030901025005697 (-41534129857957191/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_18 : ReplayLeaf 94 8 := (decodeReplayLeaf 11 467513305241511611651984814678302503316446692638159488517232621130744384029264823611334523603568248664657771018828898033294373225335455866047938376821266464634187546884 (-2148202917154558531161/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_19 : ReplayLeaf 94 8 := (decodeReplayLeaf 11 1723869792723481623031835754476926055043195507453832520283424271868738814887475418145972280422452263139737280937400110482257923337718047262732297542363895296024952439044 (-26761276111398238839/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_0_20 : ReplayLeaf 94 8 := (decodeReplayLeaf 11 2655781474210620196865527960650197354675795305637665846571375788403601589670441349527104403523430758285782466026610049362816094299120340912943956026357124727805491806468 (-212873352206350539873/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p38_0 : ChartTree 94 8 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_1))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_3)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_4)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_5))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_7))))
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_8)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_9))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_10)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_11)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_12)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_13))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_14)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_15))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_16))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_17))
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_18)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_19))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p38_0_20)))))

private def supportIndex_Hlawka330_advB1Span2Cap64p38_0 {n : ℕ} (start : ℕ) (h : start+n≤94)
    (j : Fin n) : Fin 94 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB1Span2Cap64p38_0_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p38_0.support (supportIndex_Hlawka330_advB1Span2Cap64p38_0 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p38_0_through94 : ∀ j : Fin 30, ((model_Hlawka330_advB1Span2Cap64p38_0.support (supportIndex_Hlawka330_advB1Span2Cap64p38_0 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p38_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p38_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p38_0 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p38_0_through64 a
    rwa [hEq] at hValid
  by_cases ht94 : j.val<94
  · let a : Fin 30 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p38_0 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p38_0_through94 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_0.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p38_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_1.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p38_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_2.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p38_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_3.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p38_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_4.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p38_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_5.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p38_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_6.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p38_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_7.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p38_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_8.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p38_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_9.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p38_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_10_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_10.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p38_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_11_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_11.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p38_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_12_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_12.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p38_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_13_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_13.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p38_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_14_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_14.Valid model_Hlawka330_advB1Span2Cap64p38_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p38_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_15_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_15.Valid model_Hlawka330_advB1Span2Cap64p38_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p38_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_16_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_16.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p38_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_17_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_17.Valid model_Hlawka330_advB1Span2Cap64p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p38_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_18_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_18.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p38_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_19_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_19.Valid model_Hlawka330_advB1Span2Cap64p38_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p38_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_0_20_valid : leaf_Hlawka330_advB1Span2Cap64p38_0_20.Valid model_Hlawka330_advB1Span2Cap64p38_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p38_0_20 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p38_0 : tree_Hlawka330_advB1Span2Cap64p38_0.Valid model_Hlawka330_advB1Span2Cap64p38_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p38_0_2_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_0_4_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_5_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p38_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_7_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_0_8_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_9_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p38_0_10_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_11_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_0_12_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_13_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_0_14_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_15_valid⟩,leaf_Hlawka330_advB1Span2Cap64p38_0_16_valid⟩,leaf_Hlawka330_advB1Span2Cap64p38_0_17_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_0_18_valid,leaf_Hlawka330_advB1Span2Cap64p38_0_19_valid⟩,leaf_Hlawka330_advB1Span2Cap64p38_0_20_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p38_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p38_0.orders model_Hlawka330_advB1Span2Cap64p38_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p38_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p38_0.orders model_Hlawka330_advB1Span2Cap64p38_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p38_0.orders model_Hlawka330_advB1Span2Cap64p38_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p38_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_7_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p38_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p38_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p38_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p38_0.signs i (model_Hlawka330_advB1Span2Cap64p38_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p38_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p38_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p38_0 valid_Hlawka330_advB1Span2Cap64p38_0
private def cap_Hlawka330_advB1Span2Cap64p38_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_1_3_valid : cap_Hlawka330_advB1Span2Cap64p38_1_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_1_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p38_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p38_1_6_valid : cap_Hlawka330_advB1Span2Cap64p38_1_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p38_1_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p38_1 : ChartReplay 128 136 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 36636411144418773603018476304599032331751678275448308233855557742631767524447510922269627453331498647789920053034018696498992726586327340631621417888966531762022529953545615956423884476652198866555158349482214571552848739771397754666860627298484362253405932636508115136214513268937300962488751415476138115249486699178285165915828634183677598467291300420478878521362381713560266586211583651528291047819892980148549194444058210054150182623374176809784466207278519557340413458411821718150612955351079292789602201847321783909964988389741673335494677466814059405765617377826466675313008991197213719624406184882152371965205818440720159856345679371857009223980813497336188168622281172756660430712121693608619904984647852737089932734143974885063123303629130788443797072535099694092706361813755528793304787410850765722357598765811127297166401161933262104951294472948810505100997648419076883042326371941664471359004163420611838195019119752878264637011343618834618021418051575596663289409645831802495457110127796686230282275261988439277672890956646749250174695231716736267018007005481389250420520271350266320905374768706393798045237112378696631992084147230904547982343640978409970935701903783770433383494426755752852671535324377137879360740805056854369896845236635965675641349528621457587251677761577356968195123848728212965911343891462522455313375390523092216126519220484076113800101098242900782652013855776019088106833781352363289020333733581439346008176458385103960209019803211763398330666473406821337993562907480280187632689272113204637706462362157140653840620605069949989167201889279471966394434006723740268498011196514410959246594108579443939966053382310194398811014019857717651114501068486182127555635617241774325678183893101948074608668390646810852660488170196298055705602638699804844010417590040030200686658350549209820606135721498436127404878195896909785724383875505000342439300413388642886887510837081823751372561120918041219810509637449439867041751579915092826171510911620780022636260526172656127919546978031264435327586293637921007352027472183091247406621343129464305791827667982042067064523141385959346367933164100332655947382650294812916884997594618037048125096172392432814888860920615120265265690589439503880585464112747063370488174179576050303328562339984778255408807628318599077074958334450447648579861637969511630294052536916050314594924689711484683328624564431406281836214109499613528537889699160975849100900031653110973300231302568104996323064209680638299356537135097455885233761873381661348042279896568403575584525411564071497944713236137951895737312543917692127269744206446875648787208009193800214714056693100393576402818647823069823175799868856377989984116194137885332351378583523835007585393204820557955999135596237996135351373198444110722381879294833578700560796510952974650168650697055644452666542619780909400860147112239341765047977902006790860644375412284814451067435798243642633961797934636596579054983543298731038719702244804978863651016895021158745784320650881601310102337894210172145095170044383085944161185329279322371572848702100228676080968477178106995387464447396903688597661628753898065678087979178623492873373729245863730990952266898107398009606463695289330598547806737938363638927100704787418871539837812015693860995977816863499535321220886432065569120788035210535540013830443740904619429537776047073435465134995139152478945221632509571065326103184986211748038059469228995771591790763286569016401861305753748685174581007640799480519320773895903659986908010903122706460140308241229013276411542 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p38_0_0,cap_Hlawka330_advB1Span2Cap64p38_0_1,cap_Hlawka330_advB1Span2Cap64p38_0_3,cap_Hlawka330_advB1Span2Cap64p38_1_3,cap_Hlawka330_advB1Span2Cap64p38_0_7,cap_Hlawka330_advB1Span2Cap64p38_0_2,cap_Hlawka330_advB1Span2Cap64p38_1_6,cap_Hlawka330_advB1Span2Cap64p38_0_4,cap_Hlawka330_advB1Span2Cap64p38_0_5,cap_Hlawka330_advB1Span2Cap64p38_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p38_1_0 : ReplayLeaf 136 10 := (decodeReplayLeaf 13 6749387508970664310602512252189075349472823939334105093172821259239302405700346820193444548037658158300717641731843661449255864808009416891545941990939585302877601317442059911829064052335904933019904 (-2127366046420143519981/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_1 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 746013887039579491030896534116381650947341323286006884022648707432565600309197060890340828186427976263064574380696128863528428506455527581093829685479352485672957425862303743280624623485612053099116191811319930609570955581084379226984293276012802 (-538033788068192630853/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_2 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1650645042061767738368949122016673574585804703807080157714602929557865458814600084842615548714559585260613092115541838231142329855892261119889158492891492927654433502578056545828213314449217663328891495130386360913653034123349862425759298666103040 (-1073060231365319511/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_3 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1846961779691370491910150829626844863698595193098568442185290343862836191068244065440766644962183517390978677840478261384424045880234498090455613887638024657594273965942441667804041936088043778482321045548571361140112132336811873528064266541203712 (-212670282803397751689/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_4 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1578274476728584554987034234710084113058305138481859219082918830152016028141510676946275398361451719413062829523733026331623494074419254189852528307527638077340683182385365156276646978385998669814965016644865306385813624905965437779572818635083907 (-133759108119915053103/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_5 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 2297764199794431187593907444114895078994412178951023966660980268190410778335223035109646347860577297139188780917147307307735533202581876911896328650829320015059917570132272619553826110321702778224914725831249882802266044219177531040175956817535234 (-132476019437014538853/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_6 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 918746378558713671531424594986475552429654813341642436946008935123276772066794768349010942342437034509127294195530280802666405053422178141847629898461763733846003038827068601008276983935400351187949648804562074901404133099639335655690898458325250 (-134438231288568691743/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_7 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1358597861255407020815616661321531412113959673050573607647204070371096810480777717653952327857159944351751582283133115272433853235355755222421343414818444818844801020324645834373752397484463541321007125842473045376339135210996318869661148040921344 (-522572536376070490197/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_8 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 467515903185380273762632923489105301938787262596427662700736893060497699882832194601398907172540509372070940444011890446714857441337587228618515742035712379314209205571559339273259725148162531092547322084881350447847597323733906201787161084367106 (-529296335161227594999/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_9 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3215680175415289318524321958961552307085161870531624273521942373301578291171642616222254051772266888965841111057151154144094226372422709584419573579684113085041280121205899609318508589557653407989209168245676823662890536722708019982028254850056448 (-535994380512829569/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_10 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1514687197125524091566793465140437356993091286209321903598602011769889534364190153172176784124011085466784584845737274499133602636817078964660429007242320020719030766136556192226627910845238419754307964844278149780387192018968632825156482722431234 (-26894688279652896543/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_11 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 735952139776608714669774730486529636714776537122451397035396498212683753860103178043474153835259027275894839877060619872249354395336485688702203179619771764794083104093313862013291766500708690820262554695619062745960466181414915150478214900879489 (-1047095377808996664639/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_12 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 615239355400714320722634585623645399143727355884570208823841597056726922148679206344800333163555038005495086948432357955325497307437300826312198428337678415709963078314546477606218995555792046727778052291549103347131763532147488914384921492242561 (-264872688932551430649/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_13 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3233911099907272655308422270826103005529852766726273656298671560128578267263745401639988901641782265448477368579055058767124609091110560889454781294053514293680164977777433993870480156473063229186112220121085398517210118756590723896197077455601927 (-133824088191227294379/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_14 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1998281792191439022130184473260564427061411495543897770087095702348607354905650446201316666891782690819113036220321357957778061058633076350710069977291496700879557138078553491106357130920962711283044232814353805103155093778462953905162550534717703 (-266894127389609485251/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_15 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1631802874231125712330775199418393139012384185532802555673143146523784159099588885324697050129637423343966741224597577535669413902622531262210205474967874107412606861232316973768589872370396237512534724619401621437914145492001114956593543143489799 (-1056983416339618961937/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_16 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 751614315896051321801922258797310807650363651934074694912851340599897648539264921336753552644687048576601081417285399484457114292415764181415804186276675820689201537283021927442612414749129669169940352684918535780047355007941447774605430016581896 (-2152222198932795743967/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_17 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1185692626487370843348697290629157791775348795303373845388902647811320014032249246444795515081071883141364453504322044105753885513486842249976869731984148521715141123699267934998692682074475568366260422982673342845656079488366790280669255452504329 (-2149462391824041730587/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_18 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 799082139452389453560308430584715217426811821432014492616492020682506045628251015876221246501523021494036455467655281228050795793864383163144188209178883772458545389514034538510314328191573331980568732986020891635282037343256336635401925619495041 (-1062872596228268794701/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_19 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 897914433546210623982589406840564641201867544328617143249134901555792619639272814926543971494347444554856080003038778163384753199017624379782318029423627068341271464970173330304516241254739342651873790641736932460968688821578367596239134342365449 (-2141891469151723673391/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_20 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 984214637311267807838496669974343114854875431858877337387415014370284917732388752476231515183084520210925242545177583455185066233788177474355799704141363046945014800728817533094215128776908867193034365511553360775416999499857702131561589017542919 (-26693812492849957287/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_21 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 984214637311267807838525587877280286994338913533887762521988188460592152727897032056208450967695417507944056621245651984420615530252277520494429598259668561994679543827830191550211628160318477394589884572446681288797581361600097931285424828973319 (-1067752516205373760977/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_22 : ReplayLeaf 136 10 := (decodeReplayLeaf 13 36228760708811143892693339563472750876881620138184995592682438875720694986873597703110022249501109105605758058970362512714938136857105086273397592906683116653345608081680664412567684554604094667034753 (-508167843998900005221/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_23 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1417328351892849540735449966553423186559133243394936308888362450186930180960660330975571762577618198268773391683420437258885543446034680015174402491480294613510675450769129075492035656609132259072300683976809914001329683128275161659026886710161538 (-2135462360826402669357/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_24 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 1237705769803902715240694146672483338391453289766679616083494574602463460262711612473822648020186285729748630617362012682300099278925650712564516697123182512761030176678686610871016665557379698371730310725364394630749031144832794419790822892896519 (-26631622286501502417/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_25 : ReplayLeaf 136 10 := (decodeReplayLeaf 11 1041290880242399038410580173556815438629424384827913279216196964227494548912936887791704004232540484459004470899543641093201593824085631426698841399417833273612275548423 (-1073934131499386746863/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_26 : ReplayLeaf 136 10 := (decodeReplayLeaf 11 498691874602391461390679614605132472952432700814679757086549771349552329921848613894655162898923146426316332549653644922344456400343528120481584643298928790388148273415 (-66920881937616122091/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p38_1_27 : ReplayLeaf 136 10 := (decodeReplayLeaf 11 1135407777351957772836452315807195533352399670833235653720346199113499815701540218408211769333585965210020756926737430385101014437776198650347125826807275165526025306375 (-266302472356594112151/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p38_1 : ChartTree 136 10 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_1))
        (.split 0 false
          (.split 2 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_2)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_3))
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_4)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_5))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_6))))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_7)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_8))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_9)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_10))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_11)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_12))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_13)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_14))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_15))
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_16)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_17))
              (.split 0 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_18)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_19)))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_20)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_21)))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_22)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_23))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_24)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_25)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_26))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p38_1_27)))))

private def supportIndex_Hlawka330_advB1Span2Cap64p38_1 {n : ℕ} (start : ℕ) (h : start+n≤136)
    (j : Fin n) : Fin 136 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB1Span2Cap64p38_1_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p38_1.support (supportIndex_Hlawka330_advB1Span2Cap64p38_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p38_1_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p38_1.support (supportIndex_Hlawka330_advB1Span2Cap64p38_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p38_1_through136 : ∀ j : Fin 8, ((model_Hlawka330_advB1Span2Cap64p38_1.support (supportIndex_Hlawka330_advB1Span2Cap64p38_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p38_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p38_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p38_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p38_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p38_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p38_1_through128 a
    rwa [hEq] at hValid
  by_cases ht136 : j.val<136
  · let a : Fin 8 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p38_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p38_1_through136 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_0.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_1.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_2.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p38_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_3.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p38_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_4.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p38_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_5.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p38_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_6.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_7_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_7.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_8_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_8.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_9_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_9.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_10_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_10.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_11_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_11.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_12_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_12.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_13_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_13.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_14_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_14.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_15_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_15.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p38_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_16_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_16.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_17_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_17.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_18_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_18.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_19_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_19.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_20_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_20.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_21_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_21.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_22_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_22.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_23_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_23.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_24_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_24.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_25_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_25.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p38_1_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_26_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_26.Valid model_Hlawka330_advB1Span2Cap64p38_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p38_1_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p38_1_27_valid : leaf_Hlawka330_advB1Span2Cap64p38_1_27.Valid model_Hlawka330_advB1Span2Cap64p38_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p38_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p38_1_27 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p38_1 : tree_Hlawka330_advB1Span2Cap64p38_1.Valid model_Hlawka330_advB1Span2Cap64p38_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_1_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_2_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_3_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_4_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p38_1_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_7_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_8_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p38_1_9_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_10_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_11_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_12_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_13_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_14_valid⟩,leaf_Hlawka330_advB1Span2Cap64p38_1_15_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_16_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_17_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p38_1_18_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_19_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p38_1_20_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_21_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_22_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_23_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p38_1_24_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p38_1_25_valid,leaf_Hlawka330_advB1Span2Cap64p38_1_26_valid⟩,leaf_Hlawka330_advB1Span2Cap64p38_1_27_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p38_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p38_1.orders model_Hlawka330_advB1Span2Cap64p38_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p38_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p38_1.orders model_Hlawka330_advB1Span2Cap64p38_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p38_1.orders model_Hlawka330_advB1Span2Cap64p38_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p38_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_7_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_1_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p38_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p38_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p38_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p38_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p38_1.signs i (model_Hlawka330_advB1Span2Cap64p38_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p38_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p38_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p38_1 valid_Hlawka330_advB1Span2Cap64p38_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![true,false,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p38_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p38_1 p ha hb X h

#print axioms solution
