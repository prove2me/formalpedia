-- Prove2me | solution 1 for Hlawka350.advB3Span14p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:08:15.081181+00:00
-- url     : https://prove2.me/submissions/0e13aa3d-9716-4e7b-a518-8488cb0dbfc9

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
private def cap_adv350B3Span14_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_1_0_valid : cap_adv350B3Span14_1_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_1_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_1_1_valid : cap_adv350B3Span14_1_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_1_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_1_2_valid : cap_adv350B3Span14_1_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_1_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_1_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_1_3_valid : cap_adv350B3Span14_1_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_1_3) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_1_4_valid : cap_adv350B3Span14_1_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_1_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_1_5_valid : cap_adv350B3Span14_1_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_1_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_1_6_valid : cap_adv350B3Span14_1_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_1_6) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_1_7_valid : cap_adv350B3Span14_1_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_1_7) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_1 : ChartReplay 64 63 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 66178325443723680487212443162461793531808895736341392457356134997416771269757779153431554732452688512466055928809344718678247675351158105145719846882177501300384471013194183528608089770135375897535386018052482001441185874265846957669216649908120434886916956299939913593215919563329447820940001369881244403687444001699314724428855773129084180807367093449536401677510969863744551500744431383573874338363905888823430114860089666360683692594448805934180849367480838709638627885413675195326076445116524427910937943758570665709991366747420421374797742422065540422659461623999556688442760079946833451510958944177054329674975638314876317065538396250953179860441305986702368565861853506808062147204128058323077925216057627888208378310799366800034068585897578777117665743982711204455175685208673551535972369569048390870621736749353023389335664648115456132335084090700414632695535110779597324186953731600091952455100017031886757333695630023306015101027849867309665823398638570862187569186118686839605723951890656528964694394068996416811692480251398917923007588445653355888756736869704481054627355224547047640777854785792357145318682980748641069131906551693995971549222651959356839440732009893917584500078445884036591652978062210934774411789318231043516343708192456027713158785540194442122232758794416741497749938156186238979876848725522860366149920286439592448192484501132736805941875043185574011265622763941942017121475144571809235395599600258536856590422989853253267179518407864129316327763752943927211278465326840381514604962094249839876595312758010023138393876014597681797640830362263467480928076531901101881523811411880011175632033998279 j.val
  caps := ![cap_adv350B3Span14_1_0,cap_adv350B3Span14_1_1,cap_adv350B3Span14_1_2,cap_adv350B3Span14_1_3,cap_adv350B3Span14_1_4,cap_adv350B3Span14_1_5,cap_adv350B3Span14_1_6,cap_adv350B3Span14_1_7]
  extra := asRow 0 0

private def leaf_adv350B3Span14_1_0 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 417183854866943639349396357833074811509899048596380153630654724658415393962735229466604493676248483753648396244899885855104698895777887898031989651842022868365109639357795423172572652118431330264910493501450956800381056956276006200714287013093632 (-1223884770320374930431/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_1 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 1141382941266805891842970689366854811071853988227918929568531513022224495862919192224575876534847820229335783020394522167005045130522063197748576756319734034398217839360500920112085183336198662082141273281846427894955603413492670400449438666481920 (-494962704713322039147/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_2 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 369052850390779550453687418172996357248799607410934830123384805398646957282696393611745614571803906978746511510286464759583192331120175469311470696294548869312366556496335546535311239953706778042568386548595996892364582440675365468049575384088705 (-1223207451817432764441/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_3 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 192363569525946438105437540524187182358129847618888647581526500961247744796417639255479420059227751787482032201159493861240185270308358698062903690318475831199240276530997487319684503273764920590308413957804922041371464507321226360053312849834113 (-2452269758889558459381/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_4 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 1201774444718251572173928162789619907243722126718301799135865786379754568671112463244898157006259510440845674196796242673330140751526792165001135542240967276964837705841698410885870862992721572700634576074789382740675120589521677309974764814303488 (-151893693680462315619/31250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_5 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 1475064110220950078953608909750329240550882019143671369090245605924219852885189308681570025845534890861503006078900531064658161244873338007644201230094469174458823491748081668224254103258723910047663339776921061104032582235813241708657601901543553 (-301168779401396259/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_6 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 1341447597899383128819190925259897559893744954580170036887637248969519426067230814790821972245868513255941444858916805486935961675299474628420365486970574657006731744871031963651591654841409922661145795708564192196189351359199446367257057410187526 (-498134706616973351931/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_7 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 793817533682179312156608848808212405156039153197095450124580243952241326332694122014295894318313770745670932670508242050729114631389241059622257280945346521244406358352141131472488288789798029896832067534279727040365102277887074462285313026621702 (-19926148649453527389/4000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_8 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 967296217691443232572112038623178272367163172981475657009581892855762554465291138946365367899480066212135287799265421335978898411757225503674885285841535148611699641460890294045538476720122949832999779234922349576404896796239616226629616221843719 (-2479822268185104495693/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_9 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 783174965896401701602961572168633681359692286792249597511077057430527867091963554351358827239205215550677844000554174881548281603979795016439892143799630723637143087723319159069524151486372733761262260423076688638904591576985711578544118690251015 (-1227549852959096572119/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_10 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 531005637030427994385951979662277081473491950095702220416158157428272802693859092755396379939728958413847157503285951463332769216425883447493945569413302202336018277100914457724919171430863631489619950323696544986256094256544699975225296674644097 (-6225028163730343611/1250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_11 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 1241343015395450574162775228536579781626444265203022551143015607079616332928670738805267851537489110755607504012705883331036569773665013288924171868677569923258929675927587473772914342329145000319444042710964876324137717674597548891375724941136135 (-485639676680001943071/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_1_12 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 619813717489395034918747165457255602868158684724740421570167780352488733513911599653206463071972065611486586844788939561735230032386608495068086502073328805460982112610904134783634507034933833887031711171240439593259011955102472561767691575656711 (-607748849214279106719/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_1 : ChartTree 63 8 :=
  .split 0 false
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B3Span14_1_0)
          (.leaf leaf_adv350B3Span14_1_1))
        (.leaf leaf_adv350B3Span14_1_2))
      (.split 1 false
        (.leaf leaf_adv350B3Span14_1_3)
        (.split 0 true
          (.leaf leaf_adv350B3Span14_1_4)
          (.leaf leaf_adv350B3Span14_1_5))))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B3Span14_1_6)
          (.leaf leaf_adv350B3Span14_1_7))
        (.split 2 false
          (.leaf leaf_adv350B3Span14_1_8)
          (.leaf leaf_adv350B3Span14_1_9)))
      (.split 0 true
        (.leaf leaf_adv350B3Span14_1_10)
        (.split 2 false
          (.leaf leaf_adv350B3Span14_1_11)
          (.leaf leaf_adv350B3Span14_1_12))))

private theorem support_adv350B3Span14_1 : ∀ j, ((model_adv350B3Span14_1.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_1_0_valid : leaf_adv350B3Span14_1_0.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B3Span14_1_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_1_valid : leaf_adv350B3Span14_1_1.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B3Span14_1_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_2_valid : leaf_adv350B3Span14_1_2.Valid model_adv350B3Span14_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B3Span14_1_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_3_valid : leaf_adv350B3Span14_1_3.Valid model_adv350B3Span14_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_adv350B3Span14_1_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_4_valid : leaf_adv350B3Span14_1_4.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true false) leaf_adv350B3Span14_1_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_5_valid : leaf_adv350B3Span14_1_5.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 true true) leaf_adv350B3Span14_1_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_6_valid : leaf_adv350B3Span14_1_6.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B3Span14_1_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_7_valid : leaf_adv350B3Span14_1_7.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B3Span14_1_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_8_valid : leaf_adv350B3Span14_1_8.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_adv350B3Span14_1_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_9_valid : leaf_adv350B3Span14_1_9.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B3Span14_1_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_10_valid : leaf_adv350B3Span14_1_10.Valid model_adv350B3Span14_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B3Span14_1_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_11_valid : leaf_adv350B3Span14_1_11.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 2 false false) leaf_adv350B3Span14_1_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_1_12_valid : leaf_adv350B3Span14_1_12.Valid model_adv350B3Span14_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 2 false true) leaf_adv350B3Span14_1_12 (by decide +kernel)

private theorem valid_adv350B3Span14_1 : tree_adv350B3Span14_1.Valid model_adv350B3Span14_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_1_0_valid,leaf_adv350B3Span14_1_1_valid⟩,leaf_adv350B3Span14_1_2_valid⟩,⟨leaf_adv350B3Span14_1_3_valid,⟨leaf_adv350B3Span14_1_4_valid,leaf_adv350B3Span14_1_5_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B3Span14_1_6_valid,leaf_adv350B3Span14_1_7_valid⟩,⟨leaf_adv350B3Span14_1_8_valid,leaf_adv350B3Span14_1_9_valid⟩⟩,⟨leaf_adv350B3Span14_1_10_valid,⟨leaf_adv350B3Span14_1_11_valid,leaf_adv350B3Span14_1_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_1 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_1.orders model_adv350B3Span14_1.signs := by
    simpa only [model_adv350B3Span14_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_1.orders model_adv350B3Span14_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_1.orders model_adv350B3Span14_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_1.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_1_0_valid
    · exact cap_adv350B3Span14_1_1_valid
    · exact cap_adv350B3Span14_1_2_valid
    · exact cap_adv350B3Span14_1_3_valid
    · exact cap_adv350B3Span14_1_4_valid
    · exact cap_adv350B3Span14_1_5_valid
    · exact cap_adv350B3Span14_1_6_valid
    · exact cap_adv350B3Span14_1_7_valid
  have hExtra : model_adv350B3Span14_1.extra.eval (chartPoint p X)≤model_adv350B3Span14_1.extra.bound := by
    simp only [model_adv350B3Span14_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_1.signs i (model_adv350B3Span14_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_1 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_1 valid_adv350B3Span14_1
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_1 p ha hb X h

#print axioms solution
