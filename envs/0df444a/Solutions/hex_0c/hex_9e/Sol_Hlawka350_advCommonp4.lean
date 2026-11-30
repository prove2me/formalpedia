-- Prove2me | solution 1 for Hlawka350.advCommonp4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:26:57.960388+00:00
-- url     : https://prove2.me/submissions/cbf518a4-5b45-4703-9c92-51902b0e029b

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
private def cap_adv350Common_18_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_0_valid : cap_adv350Common_18_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_18_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_1_valid : cap_adv350Common_18_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_18_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_2_valid : cap_adv350Common_18_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_18_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_3_valid : cap_adv350Common_18_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_18_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_4_valid : cap_adv350Common_18_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_18_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_5_valid : cap_adv350Common_18_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_18_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_6_valid : cap_adv350Common_18_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_18_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_7_valid : cap_adv350Common_18_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_7) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_18_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_18_8_valid : cap_adv350Common_18_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_18_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_18 : ChartReplay 64 78 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1004057953466566926718882962988215115968561303985200998212291680289696293064664061065564916445220753067193931232208768401051812622938490873338818815721996657377756999371462650275933525947169983390629372288468129073491626085273459838671347773534810215876373846796449841454810765156276660291146783130517944205992950102122477551662148524057965557310577051443970633475409626718740767113246089545864073235745165858530874837713308513898937622033597837496877516246958977928769558483265060387567068655123966869579488724471003256079752392009672752232138184095781873174909518928302474852857923311102900368705531913037327048486277963261595327630221183074355238637213517786443709272875782089051971445983838644450574361659694635957831645665351823383375016059081331116951890131702967512507594297852226197581065742383115247812439213632714064752880161360642962277860439620825805128047901509304222684335519167249721684200359892825999339934863086558051801116095859944517343943087927686161442274190968938740742784702909790100538749008995092271305845977628384881977087713806499135689809880891637176883854047852686640471196771904570263095150748196172370178554376093056563437864926620255739365910588579494389739425822765878301676002085376901896377026039322169102715620498360822856327927835757807986355047529358564526211522196276497153682021398096471959127062716350682432908197010756633481492631056809663124475940628282454539259118489378497768726487494048945873947937712681590354177982022759947444200886289696215928651945995711090551298342536139323408973694598743859458924715783100750824654889942357841304716852523830638134774263277894913548331305484226749459098311003687365441727756243708026810567940621468864743195748748339713868423778258120489740045031707229425675253086054554978353612169696821613242119005657517615902154405709612231061521017829447437228802818672170837794045464931768985683070434266591122658705610153598072581960796170378980900022859632580777436932443912330553387414165992927084858399445604049671316004970152241848683317295 j.val
  caps := ![cap_adv350Common_18_0,cap_adv350Common_18_1,cap_adv350Common_18_2,cap_adv350Common_18_3,cap_adv350Common_18_4,cap_adv350Common_18_5,cap_adv350Common_18_6,cap_adv350Common_18_7,cap_adv350Common_18_8]
  extra := asRow 0 0

private def leaf_adv350Common_18_0 : ReplayLeaf 78 9 := (decodeReplayLeaf 12 8384562549385347238679333039098463499067332945120472669638548693332412040372240872904373624621089962917793123444010208432633413929377343476154124280706817177100385285571301065161277696 (-139911847200305176479/31250000000000000000:ℚ) true)
private def leaf_adv350Common_18_1 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 194776322826462518418180869842846775599622989760230514799494269121965421683147065594997212109961861750444639511998358033196931193381331766968947877064758024617961291341267743454228107057152573298932732422985633748897877301543527490027935777263872 (-1116038990108050867917/250000000000000000000:ℚ) true)
private def leaf_adv350Common_18_2 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 68385984630284358751211669386040210945108653879489518265259047362440328000711802150822115091875964729139800786719916791153707674591276054540574319914258599900230987062201369778310537656970303521917588076145426787314340064550597442895953621098625 (-2300658304754040419493/500000000000000000000:ℚ) true)
private def leaf_adv350Common_18_3 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 361589675236778118969141127648203928050282390019344867407870281853044149017034650859675379432572788075377679744576395767077743782717235594058318695056898222345569532339000374189868145968808937600206175226099364709457942377718675075463362220757248 (-1150211051270248272981/250000000000000000000:ℚ) true)
private def leaf_adv350Common_18_4 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 385316710625063127070644182785961425606510539371685676839754709237286505525955577993025468587816215632170363681602048438988737742507250734442167686160659386285517741179208244544887496957123907101049110628537771509034322636768627956906872326365313 (-2222025402366173563851/500000000000000000000:ℚ) true)
private def leaf_adv350Common_18_5 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2839770575245442136896662703985040372256821958648045333938963332663410746882697775528553554254374781102624694436053231947393846248928184716220687144679732677460749285382551242189858355307734074000236261927096169083538421998030292735427774920577280 (-1157857407816110866023/250000000000000000000:ℚ) true)
private def leaf_adv350Common_18_6 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 553857469477466052788067080439030234016806635348801196203036653996529662200209785180592026855283717535349819148783542823529065343527138119865443235072093650101440969722659545345793043971199391790298883204247773147287249520318969919938751801229568 (-22952277774676599/5000000000000000:ℚ) true)
private def leaf_adv350Common_18_7 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 509174583824110291163999159643365958872919342671589386508416120434316951704626259385852509303817765257624151520126519608493657747576446954106367746357541919596925343784057884799658176751708733732527088158748734659212208005657858357078050352726272 (-1148506657946962805589/250000000000000000000:ℚ) true)
private def leaf_adv350Common_18_8 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 463687030319680842871905798572610520131033037035905755590591547464860810451129131231962045391613371182035850258584884570258618482683950781646313039405810018493662055205246134908981704698317685984596568173016193329214879638624673626508022067056896 (-2311498286566991072349/500000000000000000000:ℚ) true)
private def leaf_adv350Common_18_9 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 40531474354978437071158770549769410936185403086017503711395600568502662719021840742972393299601652165608056132827867481273079411895924019986278689813655421944401164084609315249225525224506753281032612119757112213688282866830106431908928399405186 (-28336621367703385329/6250000000000000000:ℚ) true)
private def leaf_adv350Common_18_10 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 359621569101823660011124616221181880117760030533938471988693263442048900842971284068570815663287233969052153778755734392015411094022802796731377961766310103747582489033367013536972355697373848931897841935749723287637638222632343161897152062673156 (-1150043070463988482371/250000000000000000000:ℚ) true)
private def leaf_adv350Common_18_11 : ReplayLeaf 78 9 := (decodeReplayLeaf 11 1611327762750639930462559846581535024818368131483211345665505034521693218788897393144885973190445179157506130629206505298014367093503818700486661512293711217453387841796 (-2243985635159747391717/500000000000000000000:ℚ) true)
private def leaf_adv350Common_18_12 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2816420491048065923862634799164913065487430107345476127764952651367393910309241359267217686542938604988389968463782052259412227521360305449139909641926054347344127984151456157776847399528848176580261145808681265436970125764310479065017555837092101 (-72415361394446236893/15625000000000000000:ℚ) true)
private def leaf_adv350Common_18_13 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 566967124462615760467300619337251489198210362043346307400958961565455434196533500553946228587492179998465106451686436287878064924688223042640419772373498745865943755547777662985947295400498359801576390667114438444886765666333930385093772087820550 (-45921146515578801/10000000000000000:ℚ) true)
private def leaf_adv350Common_18_14 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 512410680625499031147818885817326224476990657046614077599490552487087175541111951562383242936727596197825264845908872582115325636568808532774637191916476998967943058191105851424389340708712617787167521168648735327631010793544810614811670576812295 (-4486255868270627061/976562500000000000:ℚ) true)
private def leaf_adv350Common_18_15 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 365098118752659450208471326604147721476052828211428027005430233569638170259871908511584948616375523232898053036356240850517805672590939493527270253566415366096280264177514251726799146165867018695434740534534186074891229009863232170921942074941701 (-289214919408210514107/62500000000000000000:ℚ) true)
private def leaf_adv350Common_18_16 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1552448214952785767410471887266629757450209743685113354339519161893055055646359113110029640004823033503769526546588144167172483398311921242553955421208472525579248980911155875544385910824823225549662089602898196014678373111269736425410897892122885 (-578648614191372113901/125000000000000000000:ℚ) true)
private def leaf_adv350Common_18_17 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 769024423439506795399370404289073859524061229558209020873045614403488403457922665064826790916200829320773828596344954652911566020979425385110340412610995616978024812050076283980163488727729149196234743352328291463731181828008489920585146567852292 (-1111228674026850825537/250000000000000000000:ℚ) true)
private def leaf_adv350Common_18_18 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1162770831982650036393932633937372325704794432460681041359127236277036870683257018888023682490892346137507385599719511933833865243130210602443462615905546317528520455958769841786605832475825041583271254878110178871714213003713119938211576234799232 (-2307692223609388351653/500000000000000000000:ℚ) true)
private def leaf_adv350Common_18_19 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 37690040657836131040563640433660013965888232833156753881736004048916278114406281599988320069149642617664776931657212167910302799187768348181681943405410806739407269618730949975023138973128593907336501720446209704558152000989226436670012443771141 (-2266912472055729877401/500000000000000000000:ℚ) true)
private def leaf_adv350Common_18_20 : ReplayLeaf 78 9 := (decodeReplayLeaf 12 5049674209520364445500244937849066372005030811247789201435169798651347674897404936489615277063218178041840234416077390440244637262901072875605066238837512621168887033936868535126032645 (-2271845006994775903221/500000000000000000000:ℚ) true)

private def tree_adv350Common_18 : ChartTree 78 9 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_18_0)
          (.leaf leaf_adv350Common_18_1))
        (.leaf leaf_adv350Common_18_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_18_3)
          (.leaf leaf_adv350Common_18_4))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_18_5)
              (.split 1 false
                (.leaf leaf_adv350Common_18_6)
                (.leaf leaf_adv350Common_18_7)))
            (.leaf leaf_adv350Common_18_8))
          (.leaf leaf_adv350Common_18_9))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_18_10)
          (.leaf leaf_adv350Common_18_11))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_18_12)
              (.split 0 false
                (.leaf leaf_adv350Common_18_13)
                (.leaf leaf_adv350Common_18_14)))
            (.leaf leaf_adv350Common_18_15))
          (.leaf leaf_adv350Common_18_16)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_18_17)
          (.leaf leaf_adv350Common_18_18))
        (.split 1 false
          (.leaf leaf_adv350Common_18_19)
          (.leaf leaf_adv350Common_18_20))))

private theorem support_adv350Common_18 : ∀ j, ((model_adv350Common_18.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_18_0_valid : leaf_adv350Common_18_0.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_18_0 (by decide +kernel)
private theorem leaf_adv350Common_18_1_valid : leaf_adv350Common_18_1.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_18_1 (by decide +kernel)
private theorem leaf_adv350Common_18_2_valid : leaf_adv350Common_18_2.Valid model_adv350Common_18 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_18_2 (by decide +kernel)
private theorem leaf_adv350Common_18_3_valid : leaf_adv350Common_18_3.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_adv350Common_18_3 (by decide +kernel)
private theorem leaf_adv350Common_18_4_valid : leaf_adv350Common_18_4.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_adv350Common_18_4 (by decide +kernel)
private theorem leaf_adv350Common_18_5_valid : leaf_adv350Common_18_5.Valid model_adv350Common_18 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_18_5 (by decide +kernel)
private theorem leaf_adv350Common_18_6_valid : leaf_adv350Common_18_6.Valid model_adv350Common_18 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_18_6 (by decide +kernel)
private theorem leaf_adv350Common_18_7_valid : leaf_adv350Common_18_7.Valid model_adv350Common_18 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_18_7 (by decide +kernel)
private theorem leaf_adv350Common_18_8_valid : leaf_adv350Common_18_8.Valid model_adv350Common_18 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_adv350Common_18_8 (by decide +kernel)
private theorem leaf_adv350Common_18_9_valid : leaf_adv350Common_18_9.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv350Common_18_9 (by decide +kernel)
private theorem leaf_adv350Common_18_10_valid : leaf_adv350Common_18_10.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_18_10 (by decide +kernel)
private theorem leaf_adv350Common_18_11_valid : leaf_adv350Common_18_11.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_18_11 (by decide +kernel)
private theorem leaf_adv350Common_18_12_valid : leaf_adv350Common_18_12.Valid model_adv350Common_18 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_18_12 (by decide +kernel)
private theorem leaf_adv350Common_18_13_valid : leaf_adv350Common_18_13.Valid model_adv350Common_18 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_adv350Common_18_13 (by decide +kernel)
private theorem leaf_adv350Common_18_14_valid : leaf_adv350Common_18_14.Valid model_adv350Common_18 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_adv350Common_18_14 (by decide +kernel)
private theorem leaf_adv350Common_18_15_valid : leaf_adv350Common_18_15.Valid model_adv350Common_18 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_adv350Common_18_15 (by decide +kernel)
private theorem leaf_adv350Common_18_16_valid : leaf_adv350Common_18_16.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_adv350Common_18_16 (by decide +kernel)
private theorem leaf_adv350Common_18_17_valid : leaf_adv350Common_18_17.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_18_17 (by decide +kernel)
private theorem leaf_adv350Common_18_18_valid : leaf_adv350Common_18_18.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_adv350Common_18_18 (by decide +kernel)
private theorem leaf_adv350Common_18_19_valid : leaf_adv350Common_18_19.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_adv350Common_18_19 (by decide +kernel)
private theorem leaf_adv350Common_18_20_valid : leaf_adv350Common_18_20.Valid model_adv350Common_18 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_18) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_adv350Common_18_20 (by decide +kernel)

private theorem valid_adv350Common_18 : tree_adv350Common_18.Valid model_adv350Common_18 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_18_0_valid,leaf_adv350Common_18_1_valid⟩,leaf_adv350Common_18_2_valid⟩,⟨⟨leaf_adv350Common_18_3_valid,leaf_adv350Common_18_4_valid⟩,⟨⟨⟨leaf_adv350Common_18_5_valid,⟨leaf_adv350Common_18_6_valid,leaf_adv350Common_18_7_valid⟩⟩,leaf_adv350Common_18_8_valid⟩,leaf_adv350Common_18_9_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_18_10_valid,leaf_adv350Common_18_11_valid⟩,⟨⟨⟨leaf_adv350Common_18_12_valid,⟨leaf_adv350Common_18_13_valid,leaf_adv350Common_18_14_valid⟩⟩,leaf_adv350Common_18_15_valid⟩,leaf_adv350Common_18_16_valid⟩⟩,⟨⟨leaf_adv350Common_18_17_valid,leaf_adv350Common_18_18_valid⟩,⟨leaf_adv350Common_18_19_valid,leaf_adv350Common_18_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_18 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_18.orders model_adv350Common_18.signs := by
    simpa only [model_adv350Common_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_18.orders model_adv350Common_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_18.orders model_adv350Common_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_18.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_18_0_valid
    · exact cap_adv350Common_18_1_valid
    · exact cap_adv350Common_18_2_valid
    · exact cap_adv350Common_18_3_valid
    · exact cap_adv350Common_18_4_valid
    · exact cap_adv350Common_18_5_valid
    · exact cap_adv350Common_18_6_valid
    · exact cap_adv350Common_18_7_valid
    · exact cap_adv350Common_18_8_valid
  have hExtra : model_adv350Common_18.extra.eval (chartPoint p X)≤model_adv350Common_18.extra.bound := by
    simp only [model_adv350Common_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_18.signs i (model_adv350Common_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_18 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_18 valid_adv350Common_18
private def cap_adv350Common_19_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_19_6_valid : cap_adv350Common_19_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_19_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_19 : ChartReplay 64 54 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 395376691971184207737885355974577671073063254963267345506294090466586910769873917251614829334583393743327158289951160081309617087238944591197046307999809660173224248026884353048690576143467228852621471236807727576164145430322774608933685393930689985661669024136670612696192618578541406668684499368022411725515007678254643418488459628413393111681920224233922860143945735769378555602132477600493631682710432062930808875112613316305410006647927073042096881956958908999366022636050427183321518921967510682198980784459706576984273241535873916784046906124787266908782349456056068403222956785769117389953995034698723081832934681337935693593190842469364695577842187013055355769666759127838044465047328927985622356334688547486499486711687313091823566909866655895982670935935997639745259475474664062318288828458916737404871171912968254950520251058496895509380739310020716412483215105573807632407885352108690994972506465912969871599522536172899260587511297513715957131027006793538749761323065728481187905824672467395142871090003109177502560422436690650631189210954053597293040659785012087879808757088905291758868101952665947775840402197286272589806948523883979948565781441566592701334821250806450964541701324306514255975961151504363313352479338746263466588239456089732660484757912779843508990680299265149524752473373691915000229987459119662723575483879813093848459337105290473239961814640178046840619736292207 j.val
  caps := ![cap_adv350Common_18_0,cap_adv350Common_18_1,cap_adv350Common_18_2,cap_adv350Common_18_3,cap_adv350Common_18_4,cap_adv350Common_18_5,cap_adv350Common_19_6]
  extra := asRow 0 0

private def leaf_adv350Common_19_0 : ReplayLeaf 54 7 := (decodeReplayLeaf 12 5305976000305415095042728735557393918573099402089053556527476964675237912504096942915203345979258417078011066513493246616721137492796667391659272134180237258308489614568676291318481152 (-1122843808076467055157/250000000000000000000:ℚ) true)
private def leaf_adv350Common_19_1 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 839408884208152702010267184034992337661190098004471418770835131977386075907311447463216968400228631371049467748738310139784848571273614151049446307215369605591593783744597757504157114013819313934714082190597481176926325664875010434978573911687424 (-554809393518122101917/125000000000000000000:ℚ) true)
private def leaf_adv350Common_19_2 : ReplayLeaf 54 7 := (decodeReplayLeaf 15 578738908986552857370315233315361153846755470709621291832427171699504065615267387439682325985837746759156609467199333632860995564354124402713751826548775252281276426905886245487733680157767617208111864925184110481745067779172618369 (-2295232597674644968551/500000000000000000000:ℚ) true)
private def leaf_adv350Common_19_3 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 373231559591821473583346437279023992243203999092624464559721695476438567295615342538385277287763413888194706238212578966194390751920328996473096684971015103945799468080593845524731376804935090444317716024463613280932696659057896736266793371042052 (-1142477996924388085131/250000000000000000000:ℚ) true)
private def leaf_adv350Common_19_4 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 117824961812548066112092418834469518334131636422899308511178969616037301461100300786298744171636706073943519371612800459067409162453268727644929608382082218873053825956028699861355651193636617585471034653862984771614149656895846817020899216163076 (-2211995286826425100689/500000000000000000000:ℚ) true)
private def leaf_adv350Common_19_5 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 3053048501556192388248030744690864189155467991865590249392362385903726529466787178103591629441397770759123679569870349786811550189826748583910368217481491062421851457588230265597293356708484078987666148597208112578721650478001477897614126102970629 (-569631830272727481/125000000000000000:ℚ) true)
private def leaf_adv350Common_19_6 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 783151653892817450953134721082751666992857690709878732285654601367626628221141378438780813344804661305448243979343032804035528988803956426861601415689500832366557008425931935498011866425526342680555172188470014765553539150702094874794126393065733 (-563028898472097009051/125000000000000000000:ℚ) true)
private def leaf_adv350Common_19_7 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 373225907407713081861259428005177975014418150489085161175704507994574178781125800410489749574258012207998798171198248445875476403570891847935309919620204337442554439863063114479446473683603426089677982738007603091587136316804447122213689298014464 (-571393040565328136349/125000000000000000000:ℚ) true)
private def leaf_adv350Common_19_8 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 128388893912494867648492419221715971106403039546104358537467389740183323133930444747385976193485916602218223566634959346951216316485476358086705311347343865548426681041710782753859570325588557778056228158748430122640023040894212018296285554299010 (-1105793534062966945239/250000000000000000000:ℚ) true)
private def leaf_adv350Common_19_9 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 3028321185862181687913757715818220081200422385042643811020599098979353953506712177365082799036267806089544650908468764820354383285892348415838740239506899254916008208317174047741228712547206346787575070207891733799594493951079172284458617009176832 (-569704915196063973/125000000000000000:ℚ) true)
private def leaf_adv350Common_19_10 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 803535279122434979693386444577392251907116585482193204988896582930045058621570270901291622299284994455986761119051310710170947446286558106259819596444897209621933370043678033185908816690029822411956759202336995450713456772662102812259261739896962 (-563030533868242530453/125000000000000000000:ℚ) true)
private def leaf_adv350Common_19_11 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 466886635370208566320234148373745852883839376438812355412137674163759606962085514854390686421051852073324416797819996145899895873149778304358700947812495890413754820509444781126650535993054738655039876152845206807180874250899391941847835141570822 (-2318564096273675912589/500000000000000000000:ℚ) true)
private def leaf_adv350Common_19_12 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1076200417351472827775232624805241012468028155802078570447171713179110753491392315431645547370571835621257949184690462431898289749439198791719192948666581933059808627783018290483053698926747660783333858631634797749504163632206896186540199459504258 (-45810395729917140267/10000000000000000000:ℚ) true)
private def leaf_adv350Common_19_13 : ReplayLeaf 54 7 := (decodeReplayLeaf 12 5236230948999346090843892391983682125824807423174383054198113520176214767645187353062890971842760730667322360928411802223805984864392491631033051032674064193147373015148535099807596805 (-455106489569127781623/100000000000000000000:ℚ) true)

private def tree_adv350Common_19 : ChartTree 54 7 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_19_0)
          (.leaf leaf_adv350Common_19_1))
        (.leaf leaf_adv350Common_19_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_19_3)
          (.leaf leaf_adv350Common_19_4))
        (.split 1 true
          (.leaf leaf_adv350Common_19_5)
          (.leaf leaf_adv350Common_19_6))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_19_7)
          (.leaf leaf_adv350Common_19_8))
        (.split 0 true
          (.leaf leaf_adv350Common_19_9)
          (.leaf leaf_adv350Common_19_10)))
      (.split 1 true
        (.leaf leaf_adv350Common_19_11)
        (.split 0 true
          (.leaf leaf_adv350Common_19_12)
          (.leaf leaf_adv350Common_19_13))))

private theorem support_adv350Common_19 : ∀ j, ((model_adv350Common_19.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_19_0_valid : leaf_adv350Common_19_0.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_19_0 (by decide +kernel)
private theorem leaf_adv350Common_19_1_valid : leaf_adv350Common_19_1.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_19_1 (by decide +kernel)
private theorem leaf_adv350Common_19_2_valid : leaf_adv350Common_19_2.Valid model_adv350Common_19 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350Common_19_2 (by decide +kernel)
private theorem leaf_adv350Common_19_3_valid : leaf_adv350Common_19_3.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv350Common_19_3 (by decide +kernel)
private theorem leaf_adv350Common_19_4_valid : leaf_adv350Common_19_4.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350Common_19_4 (by decide +kernel)
private theorem leaf_adv350Common_19_5_valid : leaf_adv350Common_19_5.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_19_5 (by decide +kernel)
private theorem leaf_adv350Common_19_6_valid : leaf_adv350Common_19_6.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_19_6 (by decide +kernel)
private theorem leaf_adv350Common_19_7_valid : leaf_adv350Common_19_7.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv350Common_19_7 (by decide +kernel)
private theorem leaf_adv350Common_19_8_valid : leaf_adv350Common_19_8.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350Common_19_8 (by decide +kernel)
private theorem leaf_adv350Common_19_9_valid : leaf_adv350Common_19_9.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv350Common_19_9 (by decide +kernel)
private theorem leaf_adv350Common_19_10_valid : leaf_adv350Common_19_10.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv350Common_19_10 (by decide +kernel)
private theorem leaf_adv350Common_19_11_valid : leaf_adv350Common_19_11.Valid model_adv350Common_19 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv350Common_19_11 (by decide +kernel)
private theorem leaf_adv350Common_19_12_valid : leaf_adv350Common_19_12.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true false) leaf_adv350Common_19_12 (by decide +kernel)
private theorem leaf_adv350Common_19_13_valid : leaf_adv350Common_19_13.Valid model_adv350Common_19 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_19) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_adv350Common_19_13 (by decide +kernel)

private theorem valid_adv350Common_19 : tree_adv350Common_19.Valid model_adv350Common_19 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_19_0_valid,leaf_adv350Common_19_1_valid⟩,leaf_adv350Common_19_2_valid⟩,⟨⟨leaf_adv350Common_19_3_valid,leaf_adv350Common_19_4_valid⟩,⟨leaf_adv350Common_19_5_valid,leaf_adv350Common_19_6_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_19_7_valid,leaf_adv350Common_19_8_valid⟩,⟨leaf_adv350Common_19_9_valid,leaf_adv350Common_19_10_valid⟩⟩,⟨leaf_adv350Common_19_11_valid,⟨leaf_adv350Common_19_12_valid,leaf_adv350Common_19_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_19 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_19.orders model_adv350Common_19.signs := by
    simpa only [model_adv350Common_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_19.orders model_adv350Common_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_19.orders model_adv350Common_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_19.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_18_0_valid
    · exact cap_adv350Common_18_1_valid
    · exact cap_adv350Common_18_2_valid
    · exact cap_adv350Common_18_3_valid
    · exact cap_adv350Common_18_4_valid
    · exact cap_adv350Common_18_5_valid
    · exact cap_adv350Common_19_6_valid
  have hExtra : model_adv350Common_19.extra.eval (chartPoint p X)≤model_adv350Common_19.extra.bound := by
    simp only [model_adv350Common_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_19.signs i (model_adv350Common_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_19 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_19 valid_adv350Common_19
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_18 p ha hb X h
  · exact middlePrimal_replay_adv350Common_19 p ha hb X h

#print axioms solution
