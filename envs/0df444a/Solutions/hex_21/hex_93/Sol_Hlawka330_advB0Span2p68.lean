-- Prove2me | solution 1 for Hlawka330.advB0Span2p68
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:21:29.933673+00:00
-- url     : https://prove2.me/submissions/f2f62b38-ccf7-4c1a-a50c-f72a1756fbee

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p68_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p68_0_0_valid : cap_adv330B0Span2p68_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p68_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p68_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p68_0_1_valid : cap_adv330B0Span2p68_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p68_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p68_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p68_0_2_valid : cap_adv330B0Span2p68_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p68_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p68_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p68_0_3_valid : cap_adv330B0Span2p68_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p68_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p68_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p68_0_4_valid : cap_adv330B0Span2p68_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p68_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p68_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p68_0_5_valid : cap_adv330B0Span2p68_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p68_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p68_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p68_0_6_valid : cap_adv330B0Span2p68_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p68_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p68_0 : ChartReplay 64 46 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 279140574586565484563032901317707979089363770991912243320574647646533210329498701730942910033454893013942289937094669129294406733709763372062582790931134410825313668977479141575905967660692031173968335573153023210313201503214570434653095258471992214409932722550773327991796238795911365497080251326449871897907156838447875557219703095243104538726875621160653629922845447409827054798448823058972018704022545124396997724815716291586536685343410814900339296647940280539369776568502963705671707619864432958784214875746114717628852128342281401382607158041513939301482479386870285501663332836179247461681801151045729903195741643950495707612411126594427862846982826130882568784734416716323913265954437174237037165799901952727376818841490963737807699752881975971698954887929069369182950815420722272882098970113005953266671382900476255402716815311638923933379260032838697542097385056073922287210144752904904378173857020198873371736366531024888741311548864169061236450972530784379824490944804087893022437024727667759894186471783847148049457086695549034985478892320935278374116597917026218704165744408536507814166647469008008633339598417519590605948284194971804446353712688945807319930840684658503341545 j.val
  caps := ![cap_adv330B0Span2p68_0_0,cap_adv330B0Span2p68_0_1,cap_adv330B0Span2p68_0_2,cap_adv330B0Span2p68_0_3,cap_adv330B0Span2p68_0_4,cap_adv330B0Span2p68_0_5,cap_adv330B0Span2p68_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p68_0_0 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2911259998937024061289057544162140768038989440782657350013653681516431914354793430360368601296165507143111250605949057126764370971834654214891356707362224373824046321980986406170625398388628433384056750988947014753387945686806668711798728317632768 (-257477278845267438303/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_1 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 3170183896188847799480915203986541525530354207168252463628079384158045248672740581043641770785227347299428767975250924337680940991951645504596999306950119850327487313026446963656833343573916968796416597371905735536356888525610005969059773010837760 (-2040208101607487726193/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_2 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2988940752170328919072937384176704208943350906130395578029622818626493981034198593721671695995927603492759504477132687513317409134164938785656164965989285215260873645806616546449929777960956355566556657494775963494581962543617829889892830910496898 (-522778415546779938813/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_3 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2520793341852258732445942600879769327343174476133533526679615472169886167930840800088190484216860347707734858554009414888002715714591171817978400101705393062649458059527569379382176503910411584248585063731469049330930315425014750120538349015625856 (-407075470937806935093/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_4 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2937606261650861694504905163145423623138315599669758144729236718769013225268556521943958948004452263751885711862693879597208724803114850420492335219510485330884541966812824595624085087598244377228897836379955780610758445599616287800195260323365125 (-1005083240916728245011/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_5 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2951308041527037361652125185033213767751688913818004158748954218137873878499266444449015308748763816045268137781149249498428344737940376832586845179347310985747489137769139960328860374525768341446112470858316409990602949271763062900484992652382336 (-7846672585775492781/1953125000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_6 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2456361855156291997597961392550153306271817344880649781005602178513568693207702519552957109170061066381528071638813168511536616446632718068380081408581788580145807863604689846209093265477803135865173703423738694166588718443169233934365314887930117 (-410763390538806823077/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_7 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2733001989536062117524078411852504549851015690021254014898317284944750160764739674740848200759704815754774655982239651363743894376208357116992735655083636427112333884312052792280943188369209011065642556500230472976981379579119411670185478283493632 (-2083426806742747668687/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_8 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1945564027287257610588224918051480783241901170574658578465149042859379800372337044905361281295444168273525715944112081116055482772455306950268767891065328695204003112085160381609259775386285720052368980754495569068144657542542397558710900522352770 (-505358110504354469139/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_9 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 2022420369095503735197330026261597191598895214432477198985317013869800648355802784522995810869882164587667218158857551909207852561896914892578644065695455370526838415699662143214260212950573493492462599459028126999019698190108227390433229828948225 (-634960812364287/156250000000000:ℚ) true)
private def leaf_adv330B0Span2p68_0_10 : ReplayLeaf 46 7 := (decodeReplayLeaf 16 1853575512319257645460708975680458133777259904917076455271792136222441412736253270887371694710406047823428596134823570020565157741366909756804271056744609497637440940935669936422535429975212611706998312353024851936453626542909286516306301191094533 (-414264345413389221/100000000000000000:ℚ) true)

private def tree_adv330B0Span2p68_0 : ChartTree 46 7 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p68_0_0)
          (.leaf leaf_adv330B0Span2p68_0_1))
        (.leaf leaf_adv330B0Span2p68_0_2))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p68_0_3)
          (.leaf leaf_adv330B0Span2p68_0_4))
        (.split 0 true
          (.leaf leaf_adv330B0Span2p68_0_5)
          (.leaf leaf_adv330B0Span2p68_0_6))))
    (.split 0 false
      (.split 0 true
        (.leaf leaf_adv330B0Span2p68_0_7)
        (.leaf leaf_adv330B0Span2p68_0_8))
      (.split 0 true
        (.leaf leaf_adv330B0Span2p68_0_9)
        (.leaf leaf_adv330B0Span2p68_0_10)))

private theorem support_adv330B0Span2p68_0 : ∀ j, ((model_adv330B0Span2p68_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p68_0_0_valid : leaf_adv330B0Span2p68_0_0.Valid model_adv330B0Span2p68_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p68_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_1_valid : leaf_adv330B0Span2p68_0_1.Valid model_adv330B0Span2p68_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p68_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_2_valid : leaf_adv330B0Span2p68_0_2.Valid model_adv330B0Span2p68_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p68_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_3_valid : leaf_adv330B0Span2p68_0_3.Valid model_adv330B0Span2p68_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p68_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_4_valid : leaf_adv330B0Span2p68_0_4.Valid model_adv330B0Span2p68_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p68_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_5_valid : leaf_adv330B0Span2p68_0_5.Valid model_adv330B0Span2p68_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv330B0Span2p68_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_6_valid : leaf_adv330B0Span2p68_0_6.Valid model_adv330B0Span2p68_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv330B0Span2p68_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_7_valid : leaf_adv330B0Span2p68_0_7.Valid model_adv330B0Span2p68_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true false) leaf_adv330B0Span2p68_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_8_valid : leaf_adv330B0Span2p68_0_8.Valid model_adv330B0Span2p68_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p68_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_9_valid : leaf_adv330B0Span2p68_0_9.Valid model_adv330B0Span2p68_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p68_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_0_10_valid : leaf_adv330B0Span2p68_0_10.Valid model_adv330B0Span2p68_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p68_0_10 (by decide +kernel)

private theorem valid_adv330B0Span2p68_0 : tree_adv330B0Span2p68_0.Valid model_adv330B0Span2p68_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p68_0_0_valid,leaf_adv330B0Span2p68_0_1_valid⟩,leaf_adv330B0Span2p68_0_2_valid⟩,⟨⟨leaf_adv330B0Span2p68_0_3_valid,leaf_adv330B0Span2p68_0_4_valid⟩,⟨leaf_adv330B0Span2p68_0_5_valid,leaf_adv330B0Span2p68_0_6_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p68_0_7_valid,leaf_adv330B0Span2p68_0_8_valid⟩,⟨leaf_adv330B0Span2p68_0_9_valid,leaf_adv330B0Span2p68_0_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p68_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p68_0.orders model_adv330B0Span2p68_0.signs := by
    simpa only [model_adv330B0Span2p68_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p68_0.orders model_adv330B0Span2p68_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p68_0.orders model_adv330B0Span2p68_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p68_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p68_0_0_valid
    · exact cap_adv330B0Span2p68_0_1_valid
    · exact cap_adv330B0Span2p68_0_2_valid
    · exact cap_adv330B0Span2p68_0_3_valid
    · exact cap_adv330B0Span2p68_0_4_valid
    · exact cap_adv330B0Span2p68_0_5_valid
    · exact cap_adv330B0Span2p68_0_6_valid
  have hExtra : model_adv330B0Span2p68_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p68_0.extra.bound := by
    simp only [model_adv330B0Span2p68_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p68_0.signs i (model_adv330B0Span2p68_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p68_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p68_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p68_0 valid_adv330B0Span2p68_0
private def model_adv330B0Span2p68_1 : ChartReplay 64 47 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 22608200388185760417865239104263628602604465763514244140109107727402953530354186417118584197761263602478876363191078647308211174288769476267973518626516816094101594037862994412882584223422596928749803709510486029652114100168377104035379834153124418680607344957404508761060225082761994706122749518320384534901669451880034037491997999350578282732563456062283920162750800339824738988533232400972294500091234068310785467680147583317931948267904096513356014044027443218038258147485893901247322760910204211954394414199240050672396324770103985150476946563483356133930862876853574204018941821660493484514446089435078416233544121696962597261580443478483053862277330148704020140535999674601164610462712208213283941251579927689971218689121729219247714460540749035584107399850819454354168478019466900870728460158656281652700950361116294091565859286987776117354464184009047732679413337572480964217579766002162697651605727831681281824359508872779905224460896388622142062827315330108277004939877286552591909290635667282892555653132852214537885003801365716105536678997466223447907856744616235639463478434413148746650609965556297172878261929778624285719712189455578764069982861339174543998402723128430029632672861329854283119587988693 j.val
  caps := ![cap_adv330B0Span2p68_0_0,cap_adv330B0Span2p68_0_1,cap_adv330B0Span2p68_0_2,cap_adv330B0Span2p68_0_3,cap_adv330B0Span2p68_0_4,cap_adv330B0Span2p68_0_5,cap_adv330B0Span2p68_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p68_1_0 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 2911388540543376630323507466165811650127444198671802591096367764387262581568024299116119478555835095875319834329422203846892833793820592915460386095561324926923574813469933103546317926044655661069325468778184955277239078381193688360383664665821440 (-514951166754276538941/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_1 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 3169463516207714383948169957917004104019677843216203980263788499444959043814429212187555208746644539390740475155292125336248023520586380472195796776368451292580740033402877808384331680622804710633883351981611824130027229287663968584292582522257664 (-2040068437151883417/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_2 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 2987616291756666367636030664364535611480330590770891746357633426999495108965361295845067356018689451776924572239223122153599577326636404995439492226958952359297919163308667884689749463678268133653942032757475149904061631962044949570896106713448578 (-20911078363493084709/5000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_3 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 2648450654884546825589704286457325715647717267704341677712866094874072783174782114141836178790700748698093834937033368817641669076180493663335098312543487441549285030189710435418294847890665667875253205180934682976508198872111467773821314605559936 (-2049915218816940843483/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_4 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 2937606261650861653275708226219373476387423730345919506504912031549213009300349699581195958491851911362176888127515401408015626937615428579894056036028398206523670681250382309718719796868561946172643517200291577067161154687903592670732003615867141 (-401996340409401195153/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_5 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 2949222333496909122956577110194114676606809139030949576789894588694792385454995092403728051849069134129484861147547279649284920808896161276757946373880902439470188823939451294929611285685609706623072585650181039151812951553378201268427504385048707 (-80332373347197900657/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_6 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 2461709706919187222257367466566557698449328477491100477890427199210371908234462058312285993809862064098027511499652109677963342735090303798057486377376600503233421507506100216312362690977599890149214323684611874105450664592858728032483781498925317 (-16051265096059460901/3906250000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_7 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 2627512203969637126939487800130487021247974152400021830717949167466121359819055540265255262829825512577716644141250033832015853700752061853347571531997088977755141800122778005148406259402504653012054107147150169929724829000913264151394970742456576 (-2077658060040837259311/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_8 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 2039519788841477002582153327703924025749361453534073261784746740423459074129198293559394221948909135642638855149195802269466385907279834568255605821713923672666682617579555696764515954366789244140448607044912376764811359587007967124595221924577537 (-1016179960908469750029/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_9 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 1915065701383177040977222837581678279554087568671866989889501637909860142540129615631083630806930874799516449651060420160876660928950875534214843174564770150531740608797669812966608271210811869159279655736784107823716190877214502788100313694523522 (-126378762349413194547/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p68_1_10 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 1903267014501235172527263210149724100831943627707669388731583979660978475275454707903617799163697902313341480409985084075197334733119570734152554565810740271094450897067729785026135391983785341193672078237810980716060128648337060297452826837889285 (-2071159039539588599259/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p68_1 : ChartTree 47 7 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p68_1_0)
          (.leaf leaf_adv330B0Span2p68_1_1))
        (.leaf leaf_adv330B0Span2p68_1_2))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p68_1_3)
          (.leaf leaf_adv330B0Span2p68_1_4))
        (.split 0 true
          (.leaf leaf_adv330B0Span2p68_1_5)
          (.leaf leaf_adv330B0Span2p68_1_6))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B0Span2p68_1_7)
        (.leaf leaf_adv330B0Span2p68_1_8))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p68_1_9)
        (.leaf leaf_adv330B0Span2p68_1_10)))

private theorem support_adv330B0Span2p68_1 : ∀ j, ((model_adv330B0Span2p68_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p68_1_0_valid : leaf_adv330B0Span2p68_1_0.Valid model_adv330B0Span2p68_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p68_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_1_valid : leaf_adv330B0Span2p68_1_1.Valid model_adv330B0Span2p68_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p68_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_2_valid : leaf_adv330B0Span2p68_1_2.Valid model_adv330B0Span2p68_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p68_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_3_valid : leaf_adv330B0Span2p68_1_3.Valid model_adv330B0Span2p68_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p68_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_4_valid : leaf_adv330B0Span2p68_1_4.Valid model_adv330B0Span2p68_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p68_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_5_valid : leaf_adv330B0Span2p68_1_5.Valid model_adv330B0Span2p68_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv330B0Span2p68_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_6_valid : leaf_adv330B0Span2p68_1_6.Valid model_adv330B0Span2p68_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv330B0Span2p68_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_7_valid : leaf_adv330B0Span2p68_1_7.Valid model_adv330B0Span2p68_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p68_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_8_valid : leaf_adv330B0Span2p68_1_8.Valid model_adv330B0Span2p68_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p68_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_9_valid : leaf_adv330B0Span2p68_1_9.Valid model_adv330B0Span2p68_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv330B0Span2p68_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p68_1_10_valid : leaf_adv330B0Span2p68_1_10.Valid model_adv330B0Span2p68_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p68_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_adv330B0Span2p68_1_10 (by decide +kernel)

private theorem valid_adv330B0Span2p68_1 : tree_adv330B0Span2p68_1.Valid model_adv330B0Span2p68_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p68_1_0_valid,leaf_adv330B0Span2p68_1_1_valid⟩,leaf_adv330B0Span2p68_1_2_valid⟩,⟨⟨leaf_adv330B0Span2p68_1_3_valid,leaf_adv330B0Span2p68_1_4_valid⟩,⟨leaf_adv330B0Span2p68_1_5_valid,leaf_adv330B0Span2p68_1_6_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p68_1_7_valid,leaf_adv330B0Span2p68_1_8_valid⟩,⟨leaf_adv330B0Span2p68_1_9_valid,leaf_adv330B0Span2p68_1_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p68_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p68_1.orders model_adv330B0Span2p68_1.signs := by
    simpa only [model_adv330B0Span2p68_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p68_1.orders model_adv330B0Span2p68_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p68_1.orders model_adv330B0Span2p68_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p68_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p68_0_0_valid
    · exact cap_adv330B0Span2p68_0_1_valid
    · exact cap_adv330B0Span2p68_0_2_valid
    · exact cap_adv330B0Span2p68_0_3_valid
    · exact cap_adv330B0Span2p68_0_4_valid
    · exact cap_adv330B0Span2p68_0_5_valid
    · exact cap_adv330B0Span2p68_0_6_valid
  have hExtra : model_adv330B0Span2p68_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p68_1.extra.bound := by
    simp only [model_adv330B0Span2p68_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p68_1.signs i (model_adv330B0Span2p68_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p68_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p68_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p68_1 valid_adv330B0Span2p68_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p68_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p68_1 p ha hb X h

#print axioms solution
