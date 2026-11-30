-- Prove2me | solution 1 for Hlawka350.advCommonp43
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:36:23.650575+00:00
-- url     : https://prove2.me/submissions/63b34ff7-00c0-4f0a-a1e7-b17cdce5e6db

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
private def cap_adv350Common_203_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_0_valid : cap_adv350Common_203_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_203_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_1_valid : cap_adv350Common_203_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_203_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_2_valid : cap_adv350Common_203_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_203_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_3_valid : cap_adv350Common_203_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_203_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_4_valid : cap_adv350Common_203_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_203_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_5_valid : cap_adv350Common_203_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_5) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_203_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_6_valid : cap_adv350Common_203_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_203_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_7_valid : cap_adv350Common_203_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_203_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_203_8_valid : cap_adv350Common_203_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_203_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_203 : ChartReplay 64 99 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 4793977811026165884269900914683789674352332539483414096635933879907331303324418682247615912914662430445114334482929242326382936131231999036072461848739744154767875979191437462191773109819473366567270010868228996907900494803861743715552200015909418091565704144579462521283440394935319542849100763093714507869994964248751422237716687968367282567937751467806102075591489799493622201206549898363223460806802192967234375350296090023014149796068695061516003081399247013040548404614946062889904968346302204466273084912871828094408948664882434831756652181185983617665111592715461696311501832268536654580835727749990358144597743847095195691545820358474025674804869633958310658054707826758169154136185970925998780295310670280044491974565445991019562666739231224291171915861141840279793724790442860929225073362441785933337216047683942861358606115989137750878781640134993761189935516995391760260421979075726050311366022786864592275312248629139696389070381699822000114734553789375753691324108320933404295003630937272291392803511021580203046489939099095634770262231889532673859995573452511041265369591252711736343900969644215248164596801819018580144729680931836345735686326347967355349609959749805694649663187647633871855977193993617116636747676545828768168651275284492543823049798323312508281255858107336364950778656554020726871470610898675417210887320569329871522560918082934020016700939905082465161525158100515011695888206540794222065233942304702536177396687679579139969127181793062518926223413780293048610725573105053860825421848914991193934663206573641518010405891582058332595820959369678201087806950726135433746011916328365268434633634275093727463271996961884751208549302562625778150425816477271910774673000703027701339018289243432520028170376939124158238607019072031033729130932106760114335429266046438613389114450074757612735308559255602994460440345944543167867995655479487976557415601497470572457766505358398698571314258763560375028401650564179757941301654761884565120228797781081265568600832135827011594053941053621961395743488624864778234199444158859926245868261906677054458925724714863489810572804917334690090823305641331589450777207522907154943572961286485948336674185204362997837660970870604014442426815181249616397615473569266405011059259147431944622652193802613292860623230342900611798072632143419253459543833386569752546200254648081891709014193538006616376358171552304483800905891144706928815546953437856749299952753214009082926925090544574271911423729697304950368929406239759528661563895878293233811685753798679562367472946711171282601216194839501043761912300 j.val
  caps := ![cap_adv350Common_203_0,cap_adv350Common_203_1,cap_adv350Common_203_2,cap_adv350Common_203_3,cap_adv350Common_203_4,cap_adv350Common_203_5,cap_adv350Common_203_6,cap_adv350Common_203_7,cap_adv350Common_203_8]
  extra := asRow 0 0

private def leaf_adv350Common_203_0 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 61639803356338203195319019457933757973223538189771306582413259392713469116494167443359726990449532867913421494356376141469071112520054115077134665725849577475418677302648851684238416664674922122161655561563322661374858377546716814823041774223616 (-565439671608195326991/125000000000000000000:ℚ) true)
private def leaf_adv350Common_203_1 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 514349952807417566274138853004762665364797926788418845154637025026170889100779978762402520739262352746086881679466592258200221653056096525196595648324254440493490814213433401825492087169640794961779261225906573643459806869739700915215521483919618 (-287684792857237654047/62500000000000000000:ℚ) true)
private def leaf_adv350Common_203_2 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 2976686504458578005038261758011926999737247153416697455645070799964896449871396732150639043813034041821937384297386703542186347609402889951752542654150220325167863972897771604273505571130674822105388577463859789475764674847782061759863917481394432 (-1143445800069097407129/250000000000000000000:ℚ) true)
private def leaf_adv350Common_203_3 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 2755218485232917597456326399493419824612395516285119580548449338532153368906184253204688465901525193427243062874055836329603548832227504367929616467459072314696481366836901182880265223911483076609558593805086692747624424670138563649538774463303811 (-284233329080035009233/62500000000000000000:ℚ) true)
private def leaf_adv350Common_203_4 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 391262339463093523462565934199448732254810521399031684826993286654003807478715674357401125979255880599164811609775965647810270583210965146977269753182695355992821164508484497761001743860337006639834188136010057564100211142015442564661001416552577 (-1121729023989687766443/250000000000000000000:ℚ) true)
private def leaf_adv350Common_203_5 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 2559456755617125771481589314801380013806377839205712879666076264912908501942708527430591239983362802786493501801617074714663795228157896515731281236294563576712024874743445401876788270710591723596033429564836035000113493897585267548500189534974081 (-2252339550604958376477/500000000000000000000:ℚ) true)
private def leaf_adv350Common_203_6 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 2141239281090872051081772304107650056113427679435313219365646580282544130392224433859748164178580075496688314552042687152092538090538599523557758350672886893450775837889657431190872877886824226219625486779648376548037460729206049385006041465323780 (-22918038413986719207/5000000000000000000:ℚ) true)
private def leaf_adv350Common_203_7 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 1415475008537548173770547309048419589428475430117486039823638855916007333139897296180252842401491032224146979027864819277896931234782432598936712373572270156992006026535278238623614141743599064835760870994040333429078924755074979479447137292804357 (-229568922704103485271/50000000000000000000:ℚ) true)
private def leaf_adv350Common_203_8 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 551627383306706916799456813494616725509405290990307553626294334823331363191352726449331409935314980272721855504714536518334623329931990977460882503188685863972347380738152671131957242150865301415504782211559596615333010104544553828311650028818561 (-1146743483450932602747/250000000000000000000:ℚ) true)
private def leaf_adv350Common_203_9 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 638435554327506245070557452835698481234245175756972141889967301296530847181816585255453026277120166077199217017161793029507949680392123362938376029414496275099594935404538548230555193785481192023011219805736411489389499944082567541204284618313989 (-1148423799620820745041/250000000000000000000:ℚ) true)
private def leaf_adv350Common_203_10 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 400525696185452325731695320649834390476898431769883266141855037310951997803540783418344191846946847850597945358743251304647714375327004429692594550140164236015893278444485995614445732966786253040383982778124945042319639978215388298939869217841414 (-578312988027540067017/125000000000000000000:ℚ) true)
private def leaf_adv350Common_203_11 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 699749848463827618263320345536258356829447089028964446775961932633725973017809046486836303923335988344871515155908106273888159282717449610286736048672676354181443732961052299143664026963966672268866589629588405073084718818375336468515812500103428 (-1153212960766754600559/250000000000000000000:ℚ) true)
private def leaf_adv350Common_203_12 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 368025976168115739858572616511340703696234072170335148586355993907288791209712031664117902717456822321664869065945685873850198218019529215650662157250778014167696392292499374220786899384662952340607514677719515627171136467002538063245946988839173 (-576189883599503838519/125000000000000000000:ℚ) true)
private def leaf_adv350Common_203_13 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 2167132379292589030714090653511078249577188496970544706886589244046415178520140927858288001295713778874385778621285273308877360146582753076121902678271242298958105421011521796897906434344292713321661974243980567007242654517292529622845304172445958 (-285855546689860615257/62500000000000000000:ℚ) true)
private def leaf_adv350Common_203_14 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 1034183851875602492860577034245073011718868433595013963973279730664625511896896220034226791377965088376630054215669438645918105548349593010680119322612679746191588613612190117046769748121312095614956026728724750142173714883032548402548646878220550 (-11533475404223121339/2500000000000000000:ℚ) true)
private def leaf_adv350Common_203_15 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 1091436283345044502946444778360393711034688737049042595424491451352045286171187062545836438848320298078815856452156590562174029422107877118654072232873277675672575232535077569944909807327658954048075501278438106051908443210564338165323948731744518 (-573130613938103902737/125000000000000000000:ℚ) true)
private def leaf_adv350Common_203_16 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 875251206929283641243351472190355572815788010206050435084358159340350807848905875382194691417612633851431758863876025882048021936081277202960311297217873476195869582411026431620309538848175686673063635826501314411453863061815245742171412937933064 (-2318345820306726413403/500000000000000000000:ℚ) true)
private def leaf_adv350Common_203_17 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3210066384483020159773687306559069610589502063833872031470553705053245554707118444137814058756577019758431102585209864272277218671772264937075379522332946080914449155030727651386264424349600422953757802341438238750715656714666919225700599194947840 (-578914282487204877/125000000000000000:ℚ) true)
private def leaf_adv350Common_203_18 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 791921238937035328902313605941677691080242771475052372630091050596922496390179488443601220994842483303743919093065870693905382002584653158283844432114601954016419012159667575289790764570021646990653946716239559047261202111987447996328586218160384 (-1147767714983398881627/250000000000000000000:ℚ) true)
private def leaf_adv350Common_203_19 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 1463267012201822203578001814377060805447154012519103819065590171869874557645872502893890047512624173167916170487981515313011548021722025903758035167792820000440791634792448353625817441641861823938326344460905194939329138771147501564257516372783360 (-114812336278669415811/25000000000000000000:ℚ) true)
private def leaf_adv350Common_203_20 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 661632925366211864389544641611378969451965994591095822300536098347391451624451177375522261552523588264091207329397020924701494292589906329283609540228147177547555679416742320073999458108735706794313035145902115008741765298624614275487101705208064 (-2311006161488796376851/500000000000000000000:ℚ) true)
private def leaf_adv350Common_203_21 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 1275932246294896695039591196413769027841863331730515852218874553741757258394290310957045517254771552880369349860275048790301068942208293400194381578472696790418959757120870285108334057443753885910097761902573974575280120593062638201061951797297410 (-72191062366695316191/15625000000000000000:ℚ) true)
private def leaf_adv350Common_203_22 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 160172427504650237339543449426000074837957635071826428008636593008091360492112452459932959037055780508001672815736456356992759400419353574949420485627192245079373210353654397653682501794637292879952658191943435538664105868921907911809705103679751 (-577642186872836441541/125000000000000000000:ℚ) true)
private def leaf_adv350Common_203_23 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 102385330674803591287179957128969400138791341704842541791165422978413750692175376508116825275333670159456334790513502834032666695613768261768085175385499792305248488074167018963960084608763573499872963942029392682109067290959088903106529290391682 (-2273150894388929786259/500000000000000000000:ℚ) true)
private def leaf_adv350Common_203_24 : ReplayLeaf 99 9 := (decodeReplayLeaf 11 709779770938102335293020605588834153342041461802263258960227334660392296190277665604047086920907081977657626441486579761914610389463750494908093096641742984339327648006 (-455490327335680365501/100000000000000000000:ℚ) true)

private def tree_adv350Common_203 : ChartTree 99 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_203_0)
          (.leaf leaf_adv350Common_203_1))
        (.split 0 false
          (.leaf leaf_adv350Common_203_2)
          (.leaf leaf_adv350Common_203_3)))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_203_4)
          (.leaf leaf_adv350Common_203_5))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_203_6)
                (.leaf leaf_adv350Common_203_7))
              (.split 0 false
                (.leaf leaf_adv350Common_203_8)
                (.leaf leaf_adv350Common_203_9)))
            (.leaf leaf_adv350Common_203_10))
          (.split 2 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv350Common_203_11)
                (.leaf leaf_adv350Common_203_12))
              (.leaf leaf_adv350Common_203_13))
            (.split 2 true
              (.leaf leaf_adv350Common_203_14)
              (.leaf leaf_adv350Common_203_15))))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_203_16)
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_203_17)
              (.split 1 false
                (.leaf leaf_adv350Common_203_18)
                (.leaf leaf_adv350Common_203_19)))
            (.leaf leaf_adv350Common_203_20))
          (.leaf leaf_adv350Common_203_21)))
      (.split 1 false
        (.leaf leaf_adv350Common_203_22)
        (.split 0 false
          (.leaf leaf_adv350Common_203_23)
          (.leaf leaf_adv350Common_203_24))))

private theorem support_adv350Common_203 : ∀ j, ((model_adv350Common_203.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_203_0_valid : leaf_adv350Common_203_0.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_203_0 (by decide +kernel)
private theorem leaf_adv350Common_203_1_valid : leaf_adv350Common_203_1.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_203_1 (by decide +kernel)
private theorem leaf_adv350Common_203_2_valid : leaf_adv350Common_203_2.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_203_2 (by decide +kernel)
private theorem leaf_adv350Common_203_3_valid : leaf_adv350Common_203_3.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_203_3 (by decide +kernel)
private theorem leaf_adv350Common_203_4_valid : leaf_adv350Common_203_4.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_203_4 (by decide +kernel)
private theorem leaf_adv350Common_203_5_valid : leaf_adv350Common_203_5.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true) leaf_adv350Common_203_5 (by decide +kernel)
private theorem leaf_adv350Common_203_6_valid : leaf_adv350Common_203_6.Valid model_adv350Common_203 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_203_6 (by decide +kernel)
private theorem leaf_adv350Common_203_7_valid : leaf_adv350Common_203_7.Valid model_adv350Common_203 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_203_7 (by decide +kernel)
private theorem leaf_adv350Common_203_8_valid : leaf_adv350Common_203_8.Valid model_adv350Common_203 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_adv350Common_203_8 (by decide +kernel)
private theorem leaf_adv350Common_203_9_valid : leaf_adv350Common_203_9.Valid model_adv350Common_203 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_adv350Common_203_9 (by decide +kernel)
private theorem leaf_adv350Common_203_10_valid : leaf_adv350Common_203_10.Valid model_adv350Common_203 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_adv350Common_203_10 (by decide +kernel)
private theorem leaf_adv350Common_203_11_valid : leaf_adv350Common_203_11.Valid model_adv350Common_203 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_203_11 (by decide +kernel)
private theorem leaf_adv350Common_203_12_valid : leaf_adv350Common_203_12.Valid model_adv350Common_203 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_adv350Common_203_12 (by decide +kernel)
private theorem leaf_adv350Common_203_13_valid : leaf_adv350Common_203_13.Valid model_adv350Common_203 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_203_13 (by decide +kernel)
private theorem leaf_adv350Common_203_14_valid : leaf_adv350Common_203_14.Valid model_adv350Common_203 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv350Common_203_14 (by decide +kernel)
private theorem leaf_adv350Common_203_15_valid : leaf_adv350Common_203_15.Valid model_adv350Common_203 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_203_15 (by decide +kernel)
private theorem leaf_adv350Common_203_16_valid : leaf_adv350Common_203_16.Valid model_adv350Common_203 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_203_16 (by decide +kernel)
private theorem leaf_adv350Common_203_17_valid : leaf_adv350Common_203_17.Valid model_adv350Common_203 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_203_17 (by decide +kernel)
private theorem leaf_adv350Common_203_18_valid : leaf_adv350Common_203_18.Valid model_adv350Common_203 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_203_18 (by decide +kernel)
private theorem leaf_adv350Common_203_19_valid : leaf_adv350Common_203_19.Valid model_adv350Common_203 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_203_19 (by decide +kernel)
private theorem leaf_adv350Common_203_20_valid : leaf_adv350Common_203_20.Valid model_adv350Common_203 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_adv350Common_203_20 (by decide +kernel)
private theorem leaf_adv350Common_203_21_valid : leaf_adv350Common_203_21.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_203_21 (by decide +kernel)
private theorem leaf_adv350Common_203_22_valid : leaf_adv350Common_203_22.Valid model_adv350Common_203 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_adv350Common_203_22 (by decide +kernel)
private theorem leaf_adv350Common_203_23_valid : leaf_adv350Common_203_23.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv350Common_203_23 (by decide +kernel)
private theorem leaf_adv350Common_203_24_valid : leaf_adv350Common_203_24.Valid model_adv350Common_203 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_203) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_adv350Common_203_24 (by decide +kernel)

private theorem valid_adv350Common_203 : tree_adv350Common_203.Valid model_adv350Common_203 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_203_0_valid,leaf_adv350Common_203_1_valid⟩,⟨leaf_adv350Common_203_2_valid,leaf_adv350Common_203_3_valid⟩⟩,⟨⟨leaf_adv350Common_203_4_valid,leaf_adv350Common_203_5_valid⟩,⟨⟨⟨⟨leaf_adv350Common_203_6_valid,leaf_adv350Common_203_7_valid⟩,⟨leaf_adv350Common_203_8_valid,leaf_adv350Common_203_9_valid⟩⟩,leaf_adv350Common_203_10_valid⟩,⟨⟨⟨leaf_adv350Common_203_11_valid,leaf_adv350Common_203_12_valid⟩,leaf_adv350Common_203_13_valid⟩,⟨leaf_adv350Common_203_14_valid,leaf_adv350Common_203_15_valid⟩⟩⟩⟩⟩,⟨⟨leaf_adv350Common_203_16_valid,⟨⟨⟨leaf_adv350Common_203_17_valid,⟨leaf_adv350Common_203_18_valid,leaf_adv350Common_203_19_valid⟩⟩,leaf_adv350Common_203_20_valid⟩,leaf_adv350Common_203_21_valid⟩⟩,⟨leaf_adv350Common_203_22_valid,⟨leaf_adv350Common_203_23_valid,leaf_adv350Common_203_24_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_203 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_203.orders model_adv350Common_203.signs := by
    simpa only [model_adv350Common_203,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_203.orders model_adv350Common_203.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_203.orders model_adv350Common_203.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_203.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_203_0_valid
    · exact cap_adv350Common_203_1_valid
    · exact cap_adv350Common_203_2_valid
    · exact cap_adv350Common_203_3_valid
    · exact cap_adv350Common_203_4_valid
    · exact cap_adv350Common_203_5_valid
    · exact cap_adv350Common_203_6_valid
    · exact cap_adv350Common_203_7_valid
    · exact cap_adv350Common_203_8_valid
  have hExtra : model_adv350Common_203.extra.eval (chartPoint p X)≤model_adv350Common_203.extra.bound := by
    simp only [model_adv350Common_203,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_203.signs i (model_adv350Common_203.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_203 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_203,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_203 valid_adv350Common_203
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_203 p ha hb X h

#print axioms solution
