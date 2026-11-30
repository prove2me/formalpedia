-- Prove2me | solution 1 for Hlawka350.advCommonp50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:40:52.793165+00:00
-- url     : https://prove2.me/submissions/4b2f70f3-6fd8-41c1-b77b-6943ae0d376d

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
private def cap_adv350Common_226_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_226_0_valid : cap_adv350Common_226_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_226_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_226_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_226_1_valid : cap_adv350Common_226_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_226_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_226_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_226_2_valid : cap_adv350Common_226_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_226_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_226_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_226_3_valid : cap_adv350Common_226_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_226_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_226_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_226_4_valid : cap_adv350Common_226_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_226_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_226_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_226_5_valid : cap_adv350Common_226_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_226_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_226_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_226_6_valid : cap_adv350Common_226_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_226_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_226_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_226_7_valid : cap_adv350Common_226_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_226_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_226 : ChartReplay 64 73 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 226510028179015879658494140155107044902963276189117223957454506331351141125674608615032204147499078744988888034063301803708451275146273990036010320492937409788244070751623987805306995882027012376452053846081476140637865514141461461980431112985624027892948941689115632972934286919819943459340702483647228925111154968377528030997984809003126954111111827677624054991878968329193259152666351000740845478727133616698119373603396070292384628690714443810028703714961171397441412742733154399905448683775031460847422916065210871373748961348066824956199931782021511278997878700245502827459744500621484822068002712640087221050031140001596942586992370321802543554928426717011200521508566331968453753954340988333749842173011194872570912147187821133528257321472123685741367197960430015489791009778009443517108289254104028863206752378680119834551860847552558256213590944354005912433215347684347594322691190792563273632275788559379355914672563647759294864923332673353542575897394998914621018668862076851757078137776890806053522968503102251965029767776669851782881331163186814119666714406483570014680413265947859311505526494037022761192013494023545317854247153929608750759612120360336046761404689147848912852197782996885084234747773275706410761500258336141303164702866420846977705211347731489608789585855962568387213940029334058621894762038358654101350747715644086131433593305334681165825191423307854816978088923453366585795815636819431773872397181240072968082711987532715133025431286100648227804197351566126354366325162036194501603286664641958357914933279627163225660634539720463567116634460636117442119310950845456846375364332835813710825716858022418889653964368148079214658047252214625598476137826957514891126124368944338596130701684899822040963900844731268126514816211767924144643224131021258785837622644968896888024098867190466233949057798841019017385867890410976294432628591103879559359582378543868954 j.val
  caps := ![cap_adv350Common_226_0,cap_adv350Common_226_1,cap_adv350Common_226_2,cap_adv350Common_226_3,cap_adv350Common_226_4,cap_adv350Common_226_5,cap_adv350Common_226_6,cap_adv350Common_226_7]
  extra := asRow 0 0

private def leaf_adv350Common_226_0 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 173215037688431311807391225497502185305276828433936734413383372887874664020329782585505116144129131982791400055569270952196597504512369547782783301814794408442718628378009751037627538180193300221270801947503641404325990121773638842507017993474304 (-1130959291385051062809/250000000000000000000:ℚ) true)
private def leaf_adv350Common_226_1 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 335895289074549010070935773116433647885456208544102131164636794176904210202148466259953460858390882914776774301446115806459308514214826223392401863978263479567859461948317429478995349571127988394181036580725502371510094119723264527095423952883968 (-280744432675774803/62500000000000000:ℚ) true)
private def leaf_adv350Common_226_2 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1898660823062410084196015720612996613185545802699312314387441708514346733251598893179058330420353432887530841472549607900782531306442268382952679346213399809558868626376838975635386010290047781947869805139479029618539292472420982978541648513958146 (-1146208331042621935467/250000000000000000000:ℚ) true)
private def leaf_adv350Common_226_3 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1614812955784667427194783671489030116587384358968534066947336202446440286267834705257219968000019468270289214662689093150472158295719518821634468623200009056873983606681564189355279970974340988032928228439626428102082134603678307908722840747213058 (-1118024088766486747221/250000000000000000000:ℚ) true)
private def leaf_adv350Common_226_4 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 758690042945797558219545360683175262181161013534568661478357568621935369740029783097297266612246741380397127169685552101683113212971765943115367629620457259656489429361067382647706499897748561001865425194795582521513183764426843774130028676133120 (-573906978803386088643/125000000000000000000:ℚ) true)
private def leaf_adv350Common_226_5 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1558432679765501164068936204796045127094701892047992398083559688261163268319339564983669541290853627062794770530221952890838633676669116133285943268372422778417344576721646112017996377218675444239263139767124318006737711291590175171409910401122434 (-224443119429274241481/50000000000000000000:ℚ) true)
private def leaf_adv350Common_226_6 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1360730167245771741287235268631236274831174535478765434721223241328125904802374248533605049912821695827820286585494127887801837989645839732089194725566434497821003745196264339276602223071382424183079773537935109071090657414887395419833728486027523 (-17907619888742675061/3906250000000000000:ℚ) true)
private def leaf_adv350Common_226_7 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1631723118527245337761083878244123835126021249125122919135570393486665132567559092446508497466801183499728254721795433360109499775032102331779067757756269320337043868657076115041449537178333894313493935939014598078432045187732322759108604471709826 (-2300342746726918796889/500000000000000000000:ℚ) true)
private def leaf_adv350Common_226_8 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1394398977731097973826481070297013283175524524258879266380192170105703636786604973733740422600434483912488405461042540321636930581258736632525520391254566282544850903900137249392542487334804019726122548495219313030561899245586170228998859900940544 (-575555459079957978027/125000000000000000000:ℚ) true)
private def leaf_adv350Common_226_9 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 871019257800503712690589162435427658095977064211292086816207133480212764518861222747487360375344157463437642815230783184972031519713203711337744657060161362747010572663838264624619939402807915178750435914437380327345123808123270019085836659687554 (-1159591798452119208057/250000000000000000000:ℚ) true)
private def leaf_adv350Common_226_10 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1155423253110107224020889323462291409189817522542530314987352963356556854297453920235794451652995426218655033013758540737848344519690698334696789883777690708958503999767101539422830600726380329661094435912458645073281357805175423377834451098747010 (-1159523003339772914847/250000000000000000000:ℚ) true)
private def leaf_adv350Common_226_11 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 3055418876499356219658666388567801397366554624918622899191071883764690867081566463237218704760047979887456337685269793498468000523198523482648514997215491698446067333400735128512491283286087966344281805706320253818390480217336658421534530739531904 (-219498516953204714373/50000000000000000000:ℚ) true)
private def leaf_adv350Common_226_12 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 2775667253837912696219457669652973309067775676159439345755527384730324291301383362879008958734429395675345576789174254853746380062850750275139536667872004554476691259182831301491311285130862403618611439413597398111037672098339214171702404574208130 (-36051582106567295451/7812500000000000000:ℚ) true)
private def leaf_adv350Common_226_13 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 3109834745047823710405178201610430272116901536798906449489633933481548903730539124909549888509009551833856483613659758111546068639776822933824867572528070625759373244057291181321503521146463832067752786812467338062108592765251520574465499499671682 (-1157682900460256630529/250000000000000000000:ℚ) true)
private def leaf_adv350Common_226_14 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 2594663585306486725146626446787148331913620174424314250371019510550599123824851127687752845019891765212039162450421907306040562004207827009491141873269563678773739464470292872839732636053266635341767896653097469366602298769110804294220678529630338 (-1157283866984571242571/250000000000000000000:ℚ) true)
private def leaf_adv350Common_226_15 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 3028968269778416367555656461169084702587932762440781374869706597630235513771491586162270441162988581914675908342821505636842045594474309551936441267843075517385709245305363444737752101862156125896592784035899685130767204944475541670475946373673090 (-562323891147393113847/125000000000000000000:ℚ) true)
private def leaf_adv350Common_226_16 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 3756305568611546115574296602777310352788984083727633467233570870802580332343924791719944182910812238675510005079195129743060104032925523451218509300542214752272116549214680041508074863232690452392527758499895697438966832975183703376789815736406146 (-1151846274299924570283/250000000000000000000:ℚ) true)
private def leaf_adv350Common_226_17 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 3754647030256024348946414770433082022549658202611930261202249404870984523395791503742757531868405792229557767230739991830344745312832508739809833062352744208629222150550363157146949020019341638065080336773114724145460899927400495567149548810674306 (-2198127512809259163/500000000000000000:ℚ) true)

private def tree_adv350Common_226 : ChartTree 73 8 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_226_0)
          (.leaf leaf_adv350Common_226_1))
        (.split 1 true
          (.leaf leaf_adv350Common_226_2)
          (.leaf leaf_adv350Common_226_3)))
      (.split 1 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_226_4)
            (.leaf leaf_adv350Common_226_5))
          (.leaf leaf_adv350Common_226_6))
        (.split 2 true
          (.split 0 false
            (.split 2 false
              (.leaf leaf_adv350Common_226_7)
              (.leaf leaf_adv350Common_226_8))
            (.leaf leaf_adv350Common_226_9))
          (.split 0 false
            (.leaf leaf_adv350Common_226_10)
            (.leaf leaf_adv350Common_226_11)))))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv350Common_226_12)
          (.leaf leaf_adv350Common_226_13))
        (.split 2 false
          (.leaf leaf_adv350Common_226_14)
          (.split 1 true
            (.leaf leaf_adv350Common_226_15)
            (.leaf leaf_adv350Common_226_16))))
      (.leaf leaf_adv350Common_226_17))

private theorem support_adv350Common_226 : ∀ j, ((model_adv350Common_226.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_226_0_valid : leaf_adv350Common_226_0.Valid model_adv350Common_226 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_226_0 (by decide +kernel)
private theorem leaf_adv350Common_226_1_valid : leaf_adv350Common_226_1.Valid model_adv350Common_226 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_226_1 (by decide +kernel)
private theorem leaf_adv350Common_226_2_valid : leaf_adv350Common_226_2.Valid model_adv350Common_226 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_226_2 (by decide +kernel)
private theorem leaf_adv350Common_226_3_valid : leaf_adv350Common_226_3.Valid model_adv350Common_226 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_226_3 (by decide +kernel)
private theorem leaf_adv350Common_226_4_valid : leaf_adv350Common_226_4.Valid model_adv350Common_226 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_226_4 (by decide +kernel)
private theorem leaf_adv350Common_226_5_valid : leaf_adv350Common_226_5.Valid model_adv350Common_226 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv350Common_226_5 (by decide +kernel)
private theorem leaf_adv350Common_226_6_valid : leaf_adv350Common_226_6.Valid model_adv350Common_226 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_226_6 (by decide +kernel)
private theorem leaf_adv350Common_226_7_valid : leaf_adv350Common_226_7.Valid model_adv350Common_226 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv350Common_226_7 (by decide +kernel)
private theorem leaf_adv350Common_226_8_valid : leaf_adv350Common_226_8.Valid model_adv350Common_226 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv350Common_226_8 (by decide +kernel)
private theorem leaf_adv350Common_226_9_valid : leaf_adv350Common_226_9.Valid model_adv350Common_226 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_adv350Common_226_9 (by decide +kernel)
private theorem leaf_adv350Common_226_10_valid : leaf_adv350Common_226_10.Valid model_adv350Common_226 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_adv350Common_226_10 (by decide +kernel)
private theorem leaf_adv350Common_226_11_valid : leaf_adv350Common_226_11.Valid model_adv350Common_226 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true) leaf_adv350Common_226_11 (by decide +kernel)
private theorem leaf_adv350Common_226_12_valid : leaf_adv350Common_226_12.Valid model_adv350Common_226 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350Common_226_12 (by decide +kernel)
private theorem leaf_adv350Common_226_13_valid : leaf_adv350Common_226_13.Valid model_adv350Common_226 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350Common_226_13 (by decide +kernel)
private theorem leaf_adv350Common_226_14_valid : leaf_adv350Common_226_14.Valid model_adv350Common_226 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv350Common_226_14 (by decide +kernel)
private theorem leaf_adv350Common_226_15_valid : leaf_adv350Common_226_15.Valid model_adv350Common_226 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv350Common_226_15 (by decide +kernel)
private theorem leaf_adv350Common_226_16_valid : leaf_adv350Common_226_16.Valid model_adv350Common_226 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_adv350Common_226_16 (by decide +kernel)
private theorem leaf_adv350Common_226_17_valid : leaf_adv350Common_226_17.Valid model_adv350Common_226 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_226) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_adv350Common_226_17 (by decide +kernel)

private theorem valid_adv350Common_226 : tree_adv350Common_226.Valid model_adv350Common_226 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_226_0_valid,leaf_adv350Common_226_1_valid⟩,⟨leaf_adv350Common_226_2_valid,leaf_adv350Common_226_3_valid⟩⟩,⟨⟨⟨leaf_adv350Common_226_4_valid,leaf_adv350Common_226_5_valid⟩,leaf_adv350Common_226_6_valid⟩,⟨⟨⟨leaf_adv350Common_226_7_valid,leaf_adv350Common_226_8_valid⟩,leaf_adv350Common_226_9_valid⟩,⟨leaf_adv350Common_226_10_valid,leaf_adv350Common_226_11_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350Common_226_12_valid,leaf_adv350Common_226_13_valid⟩,⟨leaf_adv350Common_226_14_valid,⟨leaf_adv350Common_226_15_valid,leaf_adv350Common_226_16_valid⟩⟩⟩,leaf_adv350Common_226_17_valid⟩⟩

theorem middlePrimal_replay_adv350Common_226 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_226.orders model_adv350Common_226.signs := by
    simpa only [model_adv350Common_226,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_226.orders model_adv350Common_226.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_226.orders model_adv350Common_226.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_226.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_226_0_valid
    · exact cap_adv350Common_226_1_valid
    · exact cap_adv350Common_226_2_valid
    · exact cap_adv350Common_226_3_valid
    · exact cap_adv350Common_226_4_valid
    · exact cap_adv350Common_226_5_valid
    · exact cap_adv350Common_226_6_valid
    · exact cap_adv350Common_226_7_valid
  have hExtra : model_adv350Common_226.extra.eval (chartPoint p X)≤model_adv350Common_226.extra.bound := by
    simp only [model_adv350Common_226,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_226.signs i (model_adv350Common_226.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_226 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_226,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_226 valid_adv350Common_226
private def cap_adv350Common_227_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_227_3_valid : cap_adv350Common_227_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_227_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_227 : ChartReplay 64 12 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 13950442951638282255855518098692552501704836756747362261139431189069062739015922974163212229071019482260128316133767623823004542944602485073009598759154947637475472252621438294502871581715710030579930766431309896404184790564995762296034478337038279639710028610464889028432328275215338223275758657919255598831928 j.val
  caps := ![cap_adv350Common_226_3,cap_adv350Common_226_0,cap_adv350Common_226_1,cap_adv350Common_227_3,cap_adv350Common_226_7,cap_adv350Common_226_2,cap_adv350Common_226_4]
  extra := asRow 0 0

private def leaf_adv350Common_227_0 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3334606817518839274155543750318464887639291205956811864502302396171905656206231617208798592874977641916197266249400035200753324444806809158183557712803978256500861150632382304881151927397524967676014245146627855100964601362820834730038804041429248 (-463077036358777826253/100000000000000000000:ℚ) true)
private def leaf_adv350Common_227_1 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3700262548259868793874315745143647790351020824179740057874028052027499673690580595878115300968309061532557766760152731589253153680547872274782405627366246448495736844520779194631175254233440922823705226366427852172697041960138183196159297855942786 (-450599442466211532411/100000000000000000000:ℚ) true)
private def leaf_adv350Common_227_2 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 1670595767291875258987499817882425931129689888754749661710066198537886276496761065211797835822625905587067073905972903448336592564794922299706409791034731071875151232309782653812647643113088066228665607232490367664607584349581921119219453076914306 (-283763823117547899/62500000000000000:ℚ) true)
private def leaf_adv350Common_227_3 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3158933288836971803203069173554476126439878596551522599317303172139165478931112327239498034059715280801644586375578770450030546523061767282829185048236175250941359501060367040257103004585408679484731511759718366410575044831504962572663631722061954 (-71098928313670711773/15625000000000000000:ℚ) true)
private def leaf_adv350Common_227_4 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3210180626324045845056480131038701289718705714890727166432384956068892057217905961094589853738143788181251823504779942553271288366200006186781308673508054472910939187732157845805103055999384828477375279933467973713608825013640071964314666078560518 (-576738791471633425203/125000000000000000000:ℚ) true)

private def tree_adv350Common_227 : ChartTree 12 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv350Common_227_0)
        (.leaf leaf_adv350Common_227_1))
      (.split 0 false
        (.leaf leaf_adv350Common_227_2)
        (.leaf leaf_adv350Common_227_3)))
    (.leaf leaf_adv350Common_227_4)

private theorem support_adv350Common_227 : ∀ j, ((model_adv350Common_227.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_227_0_valid : leaf_adv350Common_227_0.Valid model_adv350Common_227 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_227) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350Common_227_0 (by decide +kernel)
private theorem leaf_adv350Common_227_1_valid : leaf_adv350Common_227_1.Valid model_adv350Common_227 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_227) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_227_1 (by decide +kernel)
private theorem leaf_adv350Common_227_2_valid : leaf_adv350Common_227_2.Valid model_adv350Common_227 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_227) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_227_2 (by decide +kernel)
private theorem leaf_adv350Common_227_3_valid : leaf_adv350Common_227_3.Valid model_adv350Common_227 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_227) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_227_3 (by decide +kernel)
private theorem leaf_adv350Common_227_4_valid : leaf_adv350Common_227_4.Valid model_adv350Common_227 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_227) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_227_4 (by decide +kernel)

private theorem valid_adv350Common_227 : tree_adv350Common_227.Valid model_adv350Common_227 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_227_0_valid,leaf_adv350Common_227_1_valid⟩,⟨leaf_adv350Common_227_2_valid,leaf_adv350Common_227_3_valid⟩⟩,leaf_adv350Common_227_4_valid⟩

theorem middlePrimal_replay_adv350Common_227 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_227.orders model_adv350Common_227.signs := by
    simpa only [model_adv350Common_227,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_227.orders model_adv350Common_227.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_227.orders model_adv350Common_227.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_227.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_226_3_valid
    · exact cap_adv350Common_226_0_valid
    · exact cap_adv350Common_226_1_valid
    · exact cap_adv350Common_227_3_valid
    · exact cap_adv350Common_226_7_valid
    · exact cap_adv350Common_226_2_valid
    · exact cap_adv350Common_226_4_valid
  have hExtra : model_adv350Common_227.extra.eval (chartPoint p X)≤model_adv350Common_227.extra.bound := by
    simp only [model_adv350Common_227,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_227.signs i (model_adv350Common_227.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_227 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_227,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_227 valid_adv350Common_227
private def model_adv350Common_228 : ChartReplay 64 12 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 13950442951638281617186619063611633495008254965927063707811830456557485161653190883949731073444854276383440375045183254562589556996213319986941988139011834863758143942297391596556969454543110119547651807627739200786072206881155360622294804301772510143744270740820513760068537962287805949584525692021806692458030 j.val
  caps := ![cap_adv350Common_226_3,cap_adv350Common_226_0,cap_adv350Common_226_1,cap_adv350Common_226_7,cap_adv350Common_226_2,cap_adv350Common_226_4,cap_adv350Common_227_3]
  extra := asRow 0 0

private def leaf_adv350Common_228_0 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3333225027809213107463904695669019807471309392422740595239233680460471926603638625295179332702747213692265850077642607688844561138603827422501026906491101108415644520105817796757307397386441046715891932067768496379357554249446844494454801501212928 (-1157702703461994252741/250000000000000000000:ℚ) true)
private def leaf_adv350Common_228_1 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3700502310263207305869768708316977418023467033295766321699574021744063721129195592297187719923505772877837930986949862713781398225260471265701767074932504861627283924502379943828108468439115065273864814679717201954760320778890654440457892066533506 (-2252997167508827613/500000000000000000:ℚ) true)
private def leaf_adv350Common_228_2 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 1673329288552316695465557403816097265178433802133672240076284670322797830504177919594566252298547326707187285181997780946365100083468252355127155717702264692548788316867041599405850007182022686636047841348068154013771450097347501354505136163397762 (-2270036434092507265491/500000000000000000000:ℚ) true)
private def leaf_adv350Common_228_3 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3151081232997490915016322267071406820686254234650856321101391932273313356131863428929207972311203970609100365756447223624498063494193252930693567878267953249187396098146957222484325122805307971102783940887840928082612135348399834617249384289214594 (-568763624745791647719/125000000000000000000:ℚ) true)
private def leaf_adv350Common_228_4 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3212367917386550085413417369999502821000690429067867502349344294737491483016638474540995251463052598480396215847475325110537106743786214689008423717836294423106402233037695044022431386217488018791618141802974439478012896508206727585304361841791237 (-1153565690123143673793/250000000000000000000:ℚ) true)

private def tree_adv350Common_228 : ChartTree 12 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv350Common_228_0)
        (.leaf leaf_adv350Common_228_1))
      (.split 0 false
        (.leaf leaf_adv350Common_228_2)
        (.leaf leaf_adv350Common_228_3)))
    (.leaf leaf_adv350Common_228_4)

private theorem support_adv350Common_228 : ∀ j, ((model_adv350Common_228.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_228_0_valid : leaf_adv350Common_228_0.Valid model_adv350Common_228 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_228) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350Common_228_0 (by decide +kernel)
private theorem leaf_adv350Common_228_1_valid : leaf_adv350Common_228_1.Valid model_adv350Common_228 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_228) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_228_1 (by decide +kernel)
private theorem leaf_adv350Common_228_2_valid : leaf_adv350Common_228_2.Valid model_adv350Common_228 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_228) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_228_2 (by decide +kernel)
private theorem leaf_adv350Common_228_3_valid : leaf_adv350Common_228_3.Valid model_adv350Common_228 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_228) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_228_3 (by decide +kernel)
private theorem leaf_adv350Common_228_4_valid : leaf_adv350Common_228_4.Valid model_adv350Common_228 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_228) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_228_4 (by decide +kernel)

private theorem valid_adv350Common_228 : tree_adv350Common_228.Valid model_adv350Common_228 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_228_0_valid,leaf_adv350Common_228_1_valid⟩,⟨leaf_adv350Common_228_2_valid,leaf_adv350Common_228_3_valid⟩⟩,leaf_adv350Common_228_4_valid⟩

theorem middlePrimal_replay_adv350Common_228 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_228.orders model_adv350Common_228.signs := by
    simpa only [model_adv350Common_228,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_228.orders model_adv350Common_228.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_228.orders model_adv350Common_228.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_228.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_226_3_valid
    · exact cap_adv350Common_226_0_valid
    · exact cap_adv350Common_226_1_valid
    · exact cap_adv350Common_226_7_valid
    · exact cap_adv350Common_226_2_valid
    · exact cap_adv350Common_226_4_valid
    · exact cap_adv350Common_227_3_valid
  have hExtra : model_adv350Common_228.extra.eval (chartPoint p X)≤model_adv350Common_228.extra.bound := by
    simp only [model_adv350Common_228,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_228.signs i (model_adv350Common_228.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_228 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_228,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_228 valid_adv350Common_228
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_226 p ha hb X h
  · exact middlePrimal_replay_adv350Common_227 p ha hb X h
  · exact middlePrimal_replay_adv350Common_228 p ha hb X h

#print axioms solution
