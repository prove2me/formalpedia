-- Prove2me | solution 1 for Hlawka350.advCommonp52
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:40:59.090986+00:00
-- url     : https://prove2.me/submissions/09776638-3a55-4b37-83c8-d10da11bb268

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
private def cap_adv350Common_230_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_0_valid : cap_adv350Common_230_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_230_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_1_valid : cap_adv350Common_230_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_230_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_2_valid : cap_adv350Common_230_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_230_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_3_valid : cap_adv350Common_230_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_230_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_4_valid : cap_adv350Common_230_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_230_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_5_valid : cap_adv350Common_230_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_230_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_6_valid : cap_adv350Common_230_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_230_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_7_valid : cap_adv350Common_230_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_230_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_230_8_valid : cap_adv350Common_230_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_230_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_230 : ChartReplay 64 106 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 4717685781393915014487894015697903997332697587302965203315691600495110160618794855742079674891937930462202631051833300385077149728557742104377829257196883353561553591634367301580193212077975231264539570192615982616237741041904448998719594542760585569136679045409800687081554408548768149806345397229900834716740775131361014860331137033545077191864327624040689671105570423385694377650401980841727483099896936695792846065489382164811865979893334131861276734868480509914463995148921871823462428444024290966730085606860305767008828118990268239730654407381537362713228476167275116841293230545504658229848865893405878660173893885186991041711959194453943232858912246366498816145493656738152969098847858168751811676938716222564385697746577260942724969014665223986168884832690125839653605204762116321257262837429765974023788969045413474311005942817675472220441112829194877787062426318405326564560956410469137385401062056749296011434227663404148882610051546531018800752313955861603670445042157659032643146347979613143219729222139770169857333200980876179732168019015584708458356563829734278336515231559879581595737406248315823655247324856993554477838977050660365651904938744335081895749711077764422604614048979974425187185740443906157170605699776594318452128254410538205571265386838031775130476389173240900881548816198813703610392440790819634523167852973837064004960068688898693986964435719426763389410563414334950653957587438709571411058501430407057154113940476868034217190727486291981861937268148952395448229992652167149487793727892953988882495425483981268105715092496343094239155131412483361048954976533637043848988371408616559391235479719040983273600801246842346715301133899568264508551390460166544318936049955083800708238222739079314561682428532635958539393057536345946093999223096116838198745839669206165958677839905216556230305984747857835962341554605319315377520199394716442742465167354262570035234162376615888735775482216987099069836382088362898943327605321897886995545246300709918779885184328833612998559222451259365500452521219580437462944704794357144306666337323299392498899425382745744765485604639074408640135350099144602617132227531925673422150712087759070171067399453830388652062715454967776758058866290535768342955932740018132164831064908918817679381887813348442568066426745902412338909980276930010449401067085976245469041832186332616692416165841586160305632195088673416911671243787770759497873991561233203967089526855267178346999842930279081709933008723912838507563991831657754379370226761004004968926717193277294997815368471186995599608133420028266283206905948972401895395991596443581021476619537182815391982406781003644417681331321096939694329333209231418916807762026586848564859536913934476676981147922330512520907107285904078767687338 j.val
  caps := ![cap_adv350Common_230_0,cap_adv350Common_230_1,cap_adv350Common_230_2,cap_adv350Common_230_3,cap_adv350Common_230_4,cap_adv350Common_230_5,cap_adv350Common_230_6,cap_adv350Common_230_7,cap_adv350Common_230_8]
  extra := asRow 0 0

private def leaf_adv350Common_230_0 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 150177386432939371102481707298750384434645721502448680260448067481486827788753481017045387328989524576918068116155796727036326376373388301699064304109297377973548021236454745993640599926336892434844058829429245991988447226686653485009150602260736 (-565305002368430617971/125000000000000000000:ℚ) true)
private def leaf_adv350Common_230_1 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 383493295193915731220188750877367382422430164495546338808501185670993906103964015739374022587843250991699101918627547323659368051522304250174921310288658670770750799333465511880450417371737514751009444897572723997708874805166224597236532447998081 (-280840189769597217621/62500000000000000000:ℚ) true)
private def leaf_adv350Common_230_2 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 469663186161286901178198737501851325154000394740144929736274976361493115684272830489550721352949962494079977467306522800379866748125858078723377616391377475830352197132197606225093432493505390579561802890675245098131349052840012622337671041581315 (-229347154748352653997/50000000000000000000:ℚ) true)
private def leaf_adv350Common_230_3 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 414599686711025870803830671816314899152612454681194026744721236136939813793116469489346757531971852674638924492827024864229958746883698060109415994121746554153934927826673158551369040213222025074269037398204504436599898027526485646535638375469185 (-229169700223166782461/50000000000000000000:ℚ) true)
private def leaf_adv350Common_230_4 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 2708786548137499508866916394313571724672516928699844321150607797704541830989026115235119626704788462644844848427366548485386994626771032339074825693992944931975886365519359189866107546350718942727280498755378883284899353806573318637975544433574148 (-575437233611558817/125000000000000000:ℚ) true)
private def leaf_adv350Common_230_5 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 2853539842720819236519384867680635423145200979165857394349836111593614177433605646184452506963704873412652239874944732018477234241605639140194410257475762654989095134411055803011339716193401230330701436192104284829271659100733957364938467911500036 (-571597334031823167/125000000000000000:ℚ) true)
private def leaf_adv350Common_230_6 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 2433914271084247168112578083521198636440028527645898805020008068845958477837609756090186980889287509627524549807362545206866248049526189407659293557291035886087207999151501310050680725867441892300815697176463028499543801152143881612757127274397957 (-286837220719840930689/62500000000000000000:ℚ) true)
private def leaf_adv350Common_230_7 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 1472971343472418260503476990300128981849650258175937738695348641473710057113934714077581834353834834283097709145240232899154266946542907537074817117009769462586992067441180814654882512209240017186595372987535533152027840558289255933016762605596933 (-2306845319638892478027/500000000000000000000:ℚ) true)
private def leaf_adv350Common_230_8 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 1635802458685078975033242443859827804194847047228979935638667226310980830180593134017535219029295773145905904841041872174648691486093589855561323580017418200545091694645471173638096990830503096710511102508677247031994887351233353009119313328701702 (-144842108036154974073/31250000000000000000:ℚ) true)
private def leaf_adv350Common_230_9 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 1139812493633205666056281807621434646565041047205034478594839308191166177580005025754694847912853170558837355508038735631887420579805170712526450863107963806553848418537017786898556037674454270249202553509658327312943685356092865367129492274626820 (-1147347999507056935401/250000000000000000000:ℚ) true)
private def leaf_adv350Common_230_10 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 1159406766607399252921743409376448366118890216669394247614521417951020038896330079616631883239221644754675922554516242722026048443221368766056578465656960671594015909465459946182878646841637885099535851705627297895885945981889484129910808329785605 (-230479807266219841347/50000000000000000000:ℚ) true)
private def leaf_adv350Common_230_11 : ReplayLeaf 106 9 := (decodeReplayLeaf 15 65046422827889101317721374476390009783144234679925540550503012241924104105593489633167676673968101867598661727143796331862788479613758842001241897545757220605962375893465274760684971461707157463785688868043803607467081733041422465 (-1149389957061029502009/250000000000000000000:ℚ) true)
private def leaf_adv350Common_230_12 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 918165401754317715424748648067597046220080760472811351834706453266248697301409446138655923144235396657834930149614525031097780720546144307938195400711462485962260428709473190581708338551675496455706470310820402494268402088058503905897768132800641 (-287527739650987452981/62500000000000000000:ℚ) true)
private def leaf_adv350Common_230_13 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 658963245134577955887099169959639997208789042907434073324946630956253155533084489046361280273346895238910989130484290030000676630495996249746282346467575486922143315848868631743901396750130692393129940902666754027520376474501672900806550694785153 (-9057561486955455093/1953125000000000000:ℚ) true)
private def leaf_adv350Common_230_14 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 2960243701805724275272353610372083729862480329653452414655857439923744271998410223801189885099771266110498322767551733252542859876962317787048804723035430414546272680100940025961986703851217933895070484397219344872667260457364595861991861934960901 (-2283636269580493010823/500000000000000000000:ℚ) true)
private def leaf_adv350Common_230_15 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 1171051854735002563650278858131308006384243572345465422513248960526820305573251899430437394737816636029029727255377923737265875284812752386959148479984567690983061551051540518378614279711671817158888156971945398587088364777218140041475702610931973 (-230023802425601822061/50000000000000000000:ℚ) true)
private def leaf_adv350Common_230_16 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 2071503362866618683392250255712596593618267800116422670706526603983197493836421850651772887830159018798698918479457386197607428359308848411367418280576232524022807485366657330895441031177618759322054979334760014898939108068933407583730203322384646 (-143224421424118868937/31250000000000000000:ℚ) true)
private def leaf_adv350Common_230_17 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 567174588271045075771835416815499673879275185834620120133732987389310711862925455041464020230266065886436450428646616494062157879409576181206928874689077939488609535656432077699380210916485461569913366532814069481839419638406163983813556408905990 (-22974487341693987/5000000000000000:ℚ) true)
private def leaf_adv350Common_230_18 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 236467249566239451688413880584763151468978895162740917197813062557951985704230341284674644979886743486712367713741324351561470135302283555211640304395749405614881789619038799003055333520520445110227546680167586461413425865560679557259527701704834 (-1155101158649363277861/250000000000000000000:ℚ) true)
private def leaf_adv350Common_230_19 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 1892104732293663126556349834657407292528798968043663528342333041624832167932793281677346070173822516740125195292059101434908914017750500207490435523831623143251995011359712665079951252787697579061731334051859578421003731692541343215833151639023746 (-2288132209594280289/500000000000000000:ℚ) true)
private def leaf_adv350Common_230_20 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 641753464540354574194795086591734226175513700132438385134791484850939099808072400988478066229623153294591347415638229547569122995907030629262297416552889991341362065958949025303824946528670690261642361494774911000270316202956258356307056905535618 (-115170359158738431213/25000000000000000000:ℚ) true)
private def leaf_adv350Common_230_21 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 865681225730737837364513725537892629159728192801666107268976272954007421303429535940131825090701672861512453556408863194557169270129801273464549075475945552282793646420394492616786451780173647138338474343000296517780779566180259259312538448916740 (-2278194981226075006551/500000000000000000000:ℚ) true)
private def leaf_adv350Common_230_22 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 1188350637693746651945701134039160620118444538304834504739863709735890900689502741520854680509309624399029943545760442710675424618897688540873117956082685646550757916539142603100856615958837376280227547660327407259837364985819368662749214241652866 (-1128395059169844700341/250000000000000000000:ℚ) true)
private def leaf_adv350Common_230_23 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 830497812232686956939813384559792857670575416520663842197558372441519330663134663435968822985630962538144821228072483010827254256084536953097849394193830194115812308329788823652372871106752264198057535525914606465193469570632322011519826137624706 (-1123852662698655231237/250000000000000000000:ℚ) true)
private def leaf_adv350Common_230_24 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 994550632714721787586869673723613807804610883275723593489231118677718264237287064785503548191889324153639998680973782962019962821748456761724014374417058663904429206225598641235533713623254076218002622308459856956095378123794518982981427718537346 (-56367362028465324507/12500000000000000000:ℚ) true)
private def leaf_adv350Common_230_25 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 792088199767170955303914224486041057190433677878749243857418589168471644177001152480062187998671393583420598780887351780861819570480719871933110797472531061086832877798133688535464069767251814191506989113798709326212127717061890291877239268098311 (-281610527475059911629/62500000000000000000:ℚ) true)
private def leaf_adv350Common_230_26 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 1060317910239500625647316150807615490239221792177012621054480272658858340878518382357125985555730447703971711602029201795769140618591589338639461323619644262189560643748621302440217749445812186487260660883068422215629142299836914956624669260984583 (-90629327582675367561/20000000000000000000:ℚ) true)
private def leaf_adv350Common_230_27 : ReplayLeaf 106 9 := (decodeReplayLeaf 16 3717501918168137797059817293465176017533778418211663972522577645126443339869105093124987521690437474401368698870211566309529910818895088610901747535155732210055169803124440043283502522330566129695386922417202010365561549171017392561971682345566337 (-54616937062541046093/12500000000000000000:ℚ) true)

private def tree_adv350Common_230 : ChartTree 106 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv350Common_230_0)
            (.leaf leaf_adv350Common_230_1))
          (.split 2 false
            (.leaf leaf_adv350Common_230_2)
            (.leaf leaf_adv350Common_230_3)))
        (.split 1 false
          (.split 0 true
            (.split 2 false
              (.leaf leaf_adv350Common_230_4)
              (.leaf leaf_adv350Common_230_5))
            (.split 2 false
              (.leaf leaf_adv350Common_230_6)
              (.leaf leaf_adv350Common_230_7)))
          (.split 2 false
            (.leaf leaf_adv350Common_230_8)
            (.split 0 true
              (.leaf leaf_adv350Common_230_9)
              (.leaf leaf_adv350Common_230_10)))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_230_11)
          (.leaf leaf_adv350Common_230_12))
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv350Common_230_13)
            (.split 2 false
              (.leaf leaf_adv350Common_230_14)
              (.leaf leaf_adv350Common_230_15)))
          (.split 2 false
            (.leaf leaf_adv350Common_230_16)
            (.leaf leaf_adv350Common_230_17)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_230_18)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_230_19)
            (.split 2 false
              (.leaf leaf_adv350Common_230_20)
              (.leaf leaf_adv350Common_230_21)))
          (.leaf leaf_adv350Common_230_22)))
      (.split 2 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv350Common_230_23)
            (.leaf leaf_adv350Common_230_24))
          (.split 1 false
            (.leaf leaf_adv350Common_230_25)
            (.leaf leaf_adv350Common_230_26)))
        (.leaf leaf_adv350Common_230_27)))

private theorem support_adv350Common_230 : ∀ j, ((model_adv350Common_230.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_230_0_valid : leaf_adv350Common_230_0.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350Common_230_0 (by decide +kernel)
private theorem leaf_adv350Common_230_1_valid : leaf_adv350Common_230_1.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_230_1 (by decide +kernel)
private theorem leaf_adv350Common_230_2_valid : leaf_adv350Common_230_2.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_adv350Common_230_2 (by decide +kernel)
private theorem leaf_adv350Common_230_3_valid : leaf_adv350Common_230_3.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv350Common_230_3 (by decide +kernel)
private theorem leaf_adv350Common_230_4_valid : leaf_adv350Common_230_4.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_adv350Common_230_4 (by decide +kernel)
private theorem leaf_adv350Common_230_5_valid : leaf_adv350Common_230_5.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv350Common_230_5 (by decide +kernel)
private theorem leaf_adv350Common_230_6_valid : leaf_adv350Common_230_6.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_adv350Common_230_6 (by decide +kernel)
private theorem leaf_adv350Common_230_7_valid : leaf_adv350Common_230_7.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_adv350Common_230_7 (by decide +kernel)
private theorem leaf_adv350Common_230_8_valid : leaf_adv350Common_230_8.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_adv350Common_230_8 (by decide +kernel)
private theorem leaf_adv350Common_230_9_valid : leaf_adv350Common_230_9.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_adv350Common_230_9 (by decide +kernel)
private theorem leaf_adv350Common_230_10_valid : leaf_adv350Common_230_10.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_adv350Common_230_10 (by decide +kernel)
private theorem leaf_adv350Common_230_11_valid : leaf_adv350Common_230_11.Valid model_adv350Common_230 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) leaf_adv350Common_230_11 (by decide +kernel)
private theorem leaf_adv350Common_230_12_valid : leaf_adv350Common_230_12.Valid model_adv350Common_230 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true) leaf_adv350Common_230_12 (by decide +kernel)
private theorem leaf_adv350Common_230_13_valid : leaf_adv350Common_230_13.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350Common_230_13 (by decide +kernel)
private theorem leaf_adv350Common_230_14_valid : leaf_adv350Common_230_14.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_adv350Common_230_14 (by decide +kernel)
private theorem leaf_adv350Common_230_15_valid : leaf_adv350Common_230_15.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_adv350Common_230_15 (by decide +kernel)
private theorem leaf_adv350Common_230_16_valid : leaf_adv350Common_230_16.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_adv350Common_230_16 (by decide +kernel)
private theorem leaf_adv350Common_230_17_valid : leaf_adv350Common_230_17.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_adv350Common_230_17 (by decide +kernel)
private theorem leaf_adv350Common_230_18_valid : leaf_adv350Common_230_18.Valid model_adv350Common_230 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_230_18 (by decide +kernel)
private theorem leaf_adv350Common_230_19_valid : leaf_adv350Common_230_19.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_230_19 (by decide +kernel)
private theorem leaf_adv350Common_230_20_valid : leaf_adv350Common_230_20.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_adv350Common_230_20 (by decide +kernel)
private theorem leaf_adv350Common_230_21_valid : leaf_adv350Common_230_21.Valid model_adv350Common_230 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_adv350Common_230_21 (by decide +kernel)
private theorem leaf_adv350Common_230_22_valid : leaf_adv350Common_230_22.Valid model_adv350Common_230 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_adv350Common_230_22 (by decide +kernel)
private theorem leaf_adv350Common_230_23_valid : leaf_adv350Common_230_23.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_230_23 (by decide +kernel)
private theorem leaf_adv350Common_230_24_valid : leaf_adv350Common_230_24.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_230_24 (by decide +kernel)
private theorem leaf_adv350Common_230_25_valid : leaf_adv350Common_230_25.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_230_25 (by decide +kernel)
private theorem leaf_adv350Common_230_26_valid : leaf_adv350Common_230_26.Valid model_adv350Common_230 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_230_26 (by decide +kernel)
private theorem leaf_adv350Common_230_27_valid : leaf_adv350Common_230_27.Valid model_adv350Common_230 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_230) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true true) leaf_adv350Common_230_27 (by decide +kernel)

private theorem valid_adv350Common_230 : tree_adv350Common_230.Valid model_adv350Common_230 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350Common_230_0_valid,leaf_adv350Common_230_1_valid⟩,⟨leaf_adv350Common_230_2_valid,leaf_adv350Common_230_3_valid⟩⟩,⟨⟨⟨leaf_adv350Common_230_4_valid,leaf_adv350Common_230_5_valid⟩,⟨leaf_adv350Common_230_6_valid,leaf_adv350Common_230_7_valid⟩⟩,⟨leaf_adv350Common_230_8_valid,⟨leaf_adv350Common_230_9_valid,leaf_adv350Common_230_10_valid⟩⟩⟩⟩,⟨⟨leaf_adv350Common_230_11_valid,leaf_adv350Common_230_12_valid⟩,⟨⟨leaf_adv350Common_230_13_valid,⟨leaf_adv350Common_230_14_valid,leaf_adv350Common_230_15_valid⟩⟩,⟨leaf_adv350Common_230_16_valid,leaf_adv350Common_230_17_valid⟩⟩⟩⟩,⟨⟨leaf_adv350Common_230_18_valid,⟨⟨leaf_adv350Common_230_19_valid,⟨leaf_adv350Common_230_20_valid,leaf_adv350Common_230_21_valid⟩⟩,leaf_adv350Common_230_22_valid⟩⟩,⟨⟨⟨leaf_adv350Common_230_23_valid,leaf_adv350Common_230_24_valid⟩,⟨leaf_adv350Common_230_25_valid,leaf_adv350Common_230_26_valid⟩⟩,leaf_adv350Common_230_27_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_230 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_230.orders model_adv350Common_230.signs := by
    simpa only [model_adv350Common_230,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_230.orders model_adv350Common_230.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_230.orders model_adv350Common_230.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_230.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_230_0_valid
    · exact cap_adv350Common_230_1_valid
    · exact cap_adv350Common_230_2_valid
    · exact cap_adv350Common_230_3_valid
    · exact cap_adv350Common_230_4_valid
    · exact cap_adv350Common_230_5_valid
    · exact cap_adv350Common_230_6_valid
    · exact cap_adv350Common_230_7_valid
    · exact cap_adv350Common_230_8_valid
  have hExtra : model_adv350Common_230.extra.eval (chartPoint p X)≤model_adv350Common_230.extra.bound := by
    simp only [model_adv350Common_230,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_230.signs i (model_adv350Common_230.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_230 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_230,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_230 valid_adv350Common_230
private def model_adv350Common_231 : ChartReplay 64 19 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 56699531048407143695862736771012684911804398165412035520642666957089672293590303287340246667446961794805935910781968582199297536180447139122952810381749013869229247310611323315358302374669756263727660286947543903687483045847710281609828064881385885823017992445881022195515922279346901970149638412411839967095736649280007226240324717598128959402613968936303164837303740612094225266665051994209076852072566791218402320500146326497663262886263801977762831628669880058642086332261660056102143 j.val
  caps := ![cap_adv350Common_230_0,cap_adv350Common_230_8,cap_adv350Common_230_4,cap_adv350Common_230_2,cap_adv350Common_230_6,cap_adv350Common_230_7]
  extra := asRow 0 0

private def leaf_adv350Common_231_0 : ReplayLeaf 19 6 := (decodeReplayLeaf 15 34391165667744874396003116925494709959719304001768935914912563391203615463698823234308391467708846170071038354371141810878673234138651771658805807426043220706751066438922339103173509211276322490785019264863496033439923802513535232 (-563125783198435996251/125000000000000000000:ℚ) true)
private def leaf_adv350Common_231_1 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3849011337928914431076424682926712272657977730580077184817478262487455155255622809305740389744188613822238327329348977008282138810208109534574058224049193125329975549109197118828194388236029909495529278539728455924559678357228362347869050854387842 (-554145610495181376267/125000000000000000000:ℚ) true)
private def leaf_adv350Common_231_2 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 636685044257287440939981520885796034753995093836222413081339509996778267629956014788945237562491213254299755569810892050509823193617053441259395466872799023214608988668328957401482309921144950039851413981698185649448350030575221258915804690514050 (-2278763225173003203753/500000000000000000000:ℚ) true)
private def leaf_adv350Common_231_3 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 898091682914241099143958205008730462531603452773577212550000112144264578858184030642902273222577418732328909055926260540258444714557176636563038800650666257733146093831241782586569572698843212891146144452934686351593695826513504654823601571442818 (-2302126032642909004929/500000000000000000000:ℚ) true)
private def leaf_adv350Common_231_4 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 2522025908692018128088694580155812441776934837388550288008004978680122471117168487504894360280547623405615132312135939471055843973029480896790738709005450455645719478494257695411684373934087519008739503206818779081858778354534958065094818935718018 (-1156989448302593888937/250000000000000000000:ℚ) true)
private def leaf_adv350Common_231_5 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3646483657418260940340708779864611080191005957990949365329938809677332122132179983760075489174610016857884431843554429718084578766824929635676352545335489567126232437329681049107469186381419906668243733507344528558331996379189566361533379778932997 (-92637217795808160843/20000000000000000000:ℚ) true)

private def tree_adv350Common_231 : ChartTree 19 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_231_0)
          (.leaf leaf_adv350Common_231_1))
        (.leaf leaf_adv350Common_231_2))
      (.split 0 false
        (.leaf leaf_adv350Common_231_3)
        (.leaf leaf_adv350Common_231_4)))
    (.leaf leaf_adv350Common_231_5)

private theorem support_adv350Common_231 : ∀ j, ((model_adv350Common_231.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_231_0_valid : leaf_adv350Common_231_0.Valid model_adv350Common_231 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_231) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv350Common_231_0 (by decide +kernel)
private theorem leaf_adv350Common_231_1_valid : leaf_adv350Common_231_1.Valid model_adv350Common_231 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_231) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv350Common_231_1 (by decide +kernel)
private theorem leaf_adv350Common_231_2_valid : leaf_adv350Common_231_2.Valid model_adv350Common_231 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_231) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_231_2 (by decide +kernel)
private theorem leaf_adv350Common_231_3_valid : leaf_adv350Common_231_3.Valid model_adv350Common_231 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_231) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_231_3 (by decide +kernel)
private theorem leaf_adv350Common_231_4_valid : leaf_adv350Common_231_4.Valid model_adv350Common_231 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_231) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_231_4 (by decide +kernel)
private theorem leaf_adv350Common_231_5_valid : leaf_adv350Common_231_5.Valid model_adv350Common_231 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_231) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_231_5 (by decide +kernel)

private theorem valid_adv350Common_231 : tree_adv350Common_231.Valid model_adv350Common_231 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_231_0_valid,leaf_adv350Common_231_1_valid⟩,leaf_adv350Common_231_2_valid⟩,⟨leaf_adv350Common_231_3_valid,leaf_adv350Common_231_4_valid⟩⟩,leaf_adv350Common_231_5_valid⟩

theorem middlePrimal_replay_adv350Common_231 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_231.orders model_adv350Common_231.signs := by
    simpa only [model_adv350Common_231,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_231.orders model_adv350Common_231.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_231.orders model_adv350Common_231.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_231.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_230_0_valid
    · exact cap_adv350Common_230_8_valid
    · exact cap_adv350Common_230_4_valid
    · exact cap_adv350Common_230_2_valid
    · exact cap_adv350Common_230_6_valid
    · exact cap_adv350Common_230_7_valid
  have hExtra : model_adv350Common_231.extra.eval (chartPoint p X)≤model_adv350Common_231.extra.bound := by
    simp only [model_adv350Common_231,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_231.signs i (model_adv350Common_231.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_231 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_231,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_231 valid_adv350Common_231
private def model_adv350Common_232 : ChartReplay 64 21 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 662686864809146591150620183314246647196205518602785458239819496932271980182152885716713516900646928269252463985798205205870753489351873196868572935021746750697762497830025161451626849621996098989100756314964625941907871292189909332573424128249697981000178340314403329634566425097226863631494275885692692840548552052121452373108397370481023178932262000332801218055323170539776525711069438321943230913818960346397322796741082235157720429465409083990263232936031060666405522331455732461220125445206650879096621341827635316819125074364488853426 j.val
  caps := ![cap_adv350Common_230_0,cap_adv350Common_230_4,cap_adv350Common_230_2,cap_adv350Common_230_6,cap_adv350Common_230_7]
  extra := asRow 0 0

private def leaf_adv350Common_232_0 : ReplayLeaf 21 5 := (decodeReplayLeaf 15 34391165667744577099133361839979899550430675943477493594766186139387209752092029182031463219473492224923204510497119067755716862655350496047094709354309468276910854135099774336707368942730609206019074117496751048236749291015827712 (-2254903692372174169347/500000000000000000000:ℚ) true)
private def leaf_adv350Common_232_1 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 3854099788302211748604398821991975199083932139968312861478131130506084420740497429956391200318223750414539889891067937465260785666498762571417544163499617996522979398828625984647956060255847901547109548306655707930704399495250835936926003447406722 (-1109756405661997779/250000000000000000:ℚ) true)
private def leaf_adv350Common_232_2 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 708280270584128424114799229347101742527123987610946398069829978142400401326982294483661194612665882814936125634020965771022221926146177350334709945913658880359607215902985829692207845177991375588868345210343339172991802921583189079382397655720066 (-1139299856801901908517/250000000000000000000:ℚ) true)
private def leaf_adv350Common_232_3 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 906130260829322944266600165253836288209863212167003193947234321500045010274692038234603301082304984621561133590982259710267156474873306882560270198773865618424144385307109156999404877032185580695408907403255959876267588003034685264197731368972418 (-287522046804782467689/62500000000000000000:ℚ) true)
private def leaf_adv350Common_232_4 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 1752647924924560857915210380384703581626154682239848541062459081624328189248357064241852426638397184450727325438897345078795480821166238919244925160224259299116390169302741793436841830892218701069999079464618110197041725028620658810086672288366722 (-231502784957473091229/50000000000000000000:ℚ) true)
private def leaf_adv350Common_232_5 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 3649415630248873995017994294491156621745823302293290639086844797151030566414565518560438000612017535197766081766281948705699485635902335375150090986877782863051998915902090672405725488044838540146036815879927487034605795855972481960071487651700996 (-289798655107123468557/62500000000000000000:ℚ) true)

private def tree_adv350Common_232 : ChartTree 21 5 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_232_0)
          (.leaf leaf_adv350Common_232_1))
        (.leaf leaf_adv350Common_232_2))
      (.split 0 false
        (.leaf leaf_adv350Common_232_3)
        (.leaf leaf_adv350Common_232_4)))
    (.leaf leaf_adv350Common_232_5)

private theorem support_adv350Common_232 : ∀ j, ((model_adv350Common_232.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_232_0_valid : leaf_adv350Common_232_0.Valid model_adv350Common_232 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_232) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv350Common_232_0 (by decide +kernel)
private theorem leaf_adv350Common_232_1_valid : leaf_adv350Common_232_1.Valid model_adv350Common_232 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_232) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv350Common_232_1 (by decide +kernel)
private theorem leaf_adv350Common_232_2_valid : leaf_adv350Common_232_2.Valid model_adv350Common_232 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_232) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_232_2 (by decide +kernel)
private theorem leaf_adv350Common_232_3_valid : leaf_adv350Common_232_3.Valid model_adv350Common_232 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_232) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_232_3 (by decide +kernel)
private theorem leaf_adv350Common_232_4_valid : leaf_adv350Common_232_4.Valid model_adv350Common_232 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_232) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_232_4 (by decide +kernel)
private theorem leaf_adv350Common_232_5_valid : leaf_adv350Common_232_5.Valid model_adv350Common_232 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_232) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_232_5 (by decide +kernel)

private theorem valid_adv350Common_232 : tree_adv350Common_232.Valid model_adv350Common_232 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_232_0_valid,leaf_adv350Common_232_1_valid⟩,leaf_adv350Common_232_2_valid⟩,⟨leaf_adv350Common_232_3_valid,leaf_adv350Common_232_4_valid⟩⟩,leaf_adv350Common_232_5_valid⟩

theorem middlePrimal_replay_adv350Common_232 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_232.orders model_adv350Common_232.signs := by
    simpa only [model_adv350Common_232,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_232.orders model_adv350Common_232.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_232.orders model_adv350Common_232.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_232.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_230_0_valid
    · exact cap_adv350Common_230_4_valid
    · exact cap_adv350Common_230_2_valid
    · exact cap_adv350Common_230_6_valid
    · exact cap_adv350Common_230_7_valid
  have hExtra : model_adv350Common_232.extra.eval (chartPoint p X)≤model_adv350Common_232.extra.bound := by
    simp only [model_adv350Common_232,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_232.signs i (model_adv350Common_232.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_232 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_232,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_232 valid_adv350Common_232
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
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_230 p ha hb X h
  · exact middlePrimal_replay_adv350Common_231 p ha hb X h
  · exact middlePrimal_replay_adv350Common_232 p ha hb X h

#print axioms solution
