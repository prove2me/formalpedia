-- Prove2me | solution 1 for Hlawka350.advCommonp25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:32:49.379206+00:00
-- url     : https://prove2.me/submissions/a3954b0f-94a7-4d53-8535-41c79ef8bf87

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
private def cap_adv350Common_68_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_68_0_valid : cap_adv350Common_68_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_68_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_68_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_68_1_valid : cap_adv350Common_68_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_68_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_68_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_68_2_valid : cap_adv350Common_68_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_68_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_68_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_68_3_valid : cap_adv350Common_68_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_68_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_68_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_68_4_valid : cap_adv350Common_68_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_68_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_68_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_68_5_valid : cap_adv350Common_68_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_68_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_68_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_68_6_valid : cap_adv350Common_68_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_68_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_68_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_68_7_valid : cap_adv350Common_68_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_68_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_68 : ChartReplay 64 55 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 25577706707786946507518947000710873645096436872958087935561001408731521780795354585290003574833247612320423103482317366829595392283704702627831019983382640487515317701157782201134355044245314475351898484171921778471903450120121690543061802129719505763376556218078422940558894482046010234794438450292426549903014331667200080650729160830027988128764616541027342199210081393212275754640282284645561464301846765170523130182740288482105202151596436518043650152475430353695943085663384308336225292299472662816880133275097011519654312333919593492551556985454773513448730583933534156137280370319032813540839406517692913032705859745990942448470767268868833388649169667447731811753072462681424514883156738816803172537545068383536723471620902601207537065698989954163786262003660960719461201422493398928639798354809695221315394847462985441177612395233145860034329953987021553225388396324260559503883684757994408687690248493571405426433287127939609818201848212888587612595256913549290325421527682186914132643805042683573840791309153735131552262085296775359368435032148789065564555000181299540541637879228264332850373657182840037943737930334352468577011958201197293167516898029848810963444903209380022497504431585939872353783368291285317214708455433954048935768439784469153186662910763696620399652290746367643023400917308375764370856510764450548984718447238256416132857541681876109106682754577800418334658559241064715723596614089587139342 j.val
  caps := ![cap_adv350Common_68_0,cap_adv350Common_68_1,cap_adv350Common_68_2,cap_adv350Common_68_3,cap_adv350Common_68_4,cap_adv350Common_68_5,cap_adv350Common_68_6,cap_adv350Common_68_7]
  extra := asRow 0 0

private def leaf_adv350Common_68_0 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 160307038046013419096625534651502473069731217295587368213219455491864859571907215691074946667746312787935878882682034734157144915612428699530487573576198731558033454811052740494619821342360504653557739987512242969693328327687556549401326271750400 (-70710265417846682949/15625000000000000000:ℚ) true)
private def leaf_adv350Common_68_1 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 508026200666566433208924939038965419319338104126682006767359604691135927578117328890932379231355764533196471039039278440180496794041342706239531060256874987391296934662843475363675765517420042950918408367116527738147794284711909127506872862355585 (-561555205321007463381/125000000000000000000:ℚ) true)
private def leaf_adv350Common_68_2 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 573036762740938716942835051851470919140837528928518550750051009861422542079735420339963430877086181177100114645574848899545891717463392714523424680242906894080032023604613648261277215336339777768764870020846517363165993393932846579411225302397057 (-115180885000557223911/25000000000000000000:ℚ) true)
private def leaf_adv350Common_68_3 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1613108783205370565290976416692615937406425612936971288425114978118320349727496601519137743290903412774975258103536092397501627288527402831577384571942056338039342271919415593204800994940115390914352297745745753679847010545826604228445238966124804 (-57235136411649535821/12500000000000000000:ℚ) true)
private def leaf_adv350Common_68_4 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1315230501918250642502468459948025745674188995456390661949589373153751777731156517291420204755363463103740486628952604568075204893120817253728809607150194862200724481613277017340162927368423989252137215963868178140409962379291228437873831719780612 (-575518769995023542793/125000000000000000000:ℚ) true)
private def leaf_adv350Common_68_5 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 922646854438771953021141760442664932983113576475194757684036395620794794607705591762565748319721891721968575680046934846832458667433777758157825153995057127068324499236184018395404635284772236462249649908974934152915895053883084164873842183168134 (-229206976243242407907/50000000000000000000:ℚ) true)
private def leaf_adv350Common_68_6 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 248621841718536565736736991654992743636117984053418008059474534496931129164234294935094825666253737143584910852674225094158823464253970091025413065890121743223902659589370063552233516196224089886147624302859981280245200713935248504226066523340929 (-575702299485124517367/125000000000000000000:ℚ) true)
private def leaf_adv350Common_68_7 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 3611248384479835113950596733806352022400023160989911691381746335125418375308423499576677825343339395214311767178638002031460396767072784244771849143583727326375459168111927764421337632949088064777203571114010841455022364038223972650092214332014726 (-1057067553257899608279/250000000000000000000:ℚ) true)
private def leaf_adv350Common_68_8 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1075089724103633667017689150281841715144142961931093893801764197804285405822075372453124462233196380663958177866931441459510117954412305413984766632036004093837616091197441297805900170985721223197576163522386160458716542603375354843492999540060419 (-1147957869083237547891/250000000000000000000:ℚ) true)
private def leaf_adv350Common_68_9 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1787429095661334909408712541689556995912736000079312983592209713213415725801840992284858303067401374573796204431803002830532020277179544842057400641781427358413984932633902595107836085610359284138705152571450317450007229490179275942991639952347396 (-1148248792005234777843/250000000000000000000:ℚ) true)
private def leaf_adv350Common_68_10 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1040976370640471178898877276787685994927528903782194263659148333245248844773639832799100389194633620348667429871446620969313854452865152723997570982045066263666446350241878403890845922025792746193200374109259244964314164268141015095508314680733956 (-461823431560828216251/100000000000000000000:ℚ) true)
private def leaf_adv350Common_68_11 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 523292463429056734288775311800962415882702063231818777599905265831198706504687717433587862975089923743098818170113310225222382970104406632415511482707787105249167598393910815934885663481933587114580659389639063512668941716306011300230428412178947 (-2312975740999912074633/500000000000000000000:ℚ) true)
private def leaf_adv350Common_68_12 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 500236527227737119658957279767314404920581631203057616415602470056661768459053935568125885082991599630857092873983192699806483301858671226071553480761097296832960524208468638469500819006690956103801184285479010249198575721517702080617370918101507 (-1156240817243153000877/250000000000000000000:ℚ) true)
private def leaf_adv350Common_68_13 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1732309204604639738010709762544048518387492927832880023842690800703809452325313211770259470136955345984129242973213670064332955329808848314481617153063111247069788701638598455235956851183080126890970525302118348054155276110867346485486138734772740 (-289719577061152572597/62500000000000000000:ℚ) true)
private def leaf_adv350Common_68_14 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1560065119095782377999665883517269951503007237078016446772293394168568639903567381413660120302046010009524966697833335402200702718612021851129319370843913519349442245392514300001133931604594110651845493358282272907444880078360860861924530809155718 (-2314060945780178913273/500000000000000000000:ℚ) true)

private def tree_adv350Common_68 : ChartTree 55 8 :=
  .split 1 false
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 0 true
            (.leaf leaf_adv350Common_68_0)
            (.leaf leaf_adv350Common_68_1))
          (.split 0 true
            (.leaf leaf_adv350Common_68_2)
            (.split 2 false
              (.leaf leaf_adv350Common_68_3)
              (.leaf leaf_adv350Common_68_4))))
        (.leaf leaf_adv350Common_68_5))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_68_6)
          (.leaf leaf_adv350Common_68_7))
        (.split 0 true
          (.leaf leaf_adv350Common_68_8)
          (.split 2 false
            (.leaf leaf_adv350Common_68_9)
            (.leaf leaf_adv350Common_68_10)))))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_adv350Common_68_11)
          (.leaf leaf_adv350Common_68_12))
        (.leaf leaf_adv350Common_68_13))
      (.leaf leaf_adv350Common_68_14))

private theorem support_adv350Common_68 : ∀ j, ((model_adv350Common_68.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_68_0_valid : leaf_adv350Common_68_0.Valid model_adv350Common_68 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_adv350Common_68_0 (by decide +kernel)
private theorem leaf_adv350Common_68_1_valid : leaf_adv350Common_68_1.Valid model_adv350Common_68 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350Common_68_1 (by decide +kernel)
private theorem leaf_adv350Common_68_2_valid : leaf_adv350Common_68_2.Valid model_adv350Common_68 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_68_2 (by decide +kernel)
private theorem leaf_adv350Common_68_3_valid : leaf_adv350Common_68_3.Valid model_adv350Common_68 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350Common_68_3 (by decide +kernel)
private theorem leaf_adv350Common_68_4_valid : leaf_adv350Common_68_4.Valid model_adv350Common_68 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350Common_68_4 (by decide +kernel)
private theorem leaf_adv350Common_68_5_valid : leaf_adv350Common_68_5.Valid model_adv350Common_68 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350Common_68_5 (by decide +kernel)
private theorem leaf_adv350Common_68_6_valid : leaf_adv350Common_68_6.Valid model_adv350Common_68 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false false).bisect 1 true false) leaf_adv350Common_68_6 (by decide +kernel)
private theorem leaf_adv350Common_68_7_valid : leaf_adv350Common_68_7.Valid model_adv350Common_68 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false false).bisect 1 true true) leaf_adv350Common_68_7 (by decide +kernel)
private theorem leaf_adv350Common_68_8_valid : leaf_adv350Common_68_8.Valid model_adv350Common_68 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350Common_68_8 (by decide +kernel)
private theorem leaf_adv350Common_68_9_valid : leaf_adv350Common_68_9.Valid model_adv350Common_68 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350Common_68_9 (by decide +kernel)
private theorem leaf_adv350Common_68_10_valid : leaf_adv350Common_68_10.Valid model_adv350Common_68 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350Common_68_10 (by decide +kernel)
private theorem leaf_adv350Common_68_11_valid : leaf_adv350Common_68_11.Valid model_adv350Common_68 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv350Common_68_11 (by decide +kernel)
private theorem leaf_adv350Common_68_12_valid : leaf_adv350Common_68_12.Valid model_adv350Common_68 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350Common_68_12 (by decide +kernel)
private theorem leaf_adv350Common_68_13_valid : leaf_adv350Common_68_13.Valid model_adv350Common_68 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv350Common_68_13 (by decide +kernel)
private theorem leaf_adv350Common_68_14_valid : leaf_adv350Common_68_14.Valid model_adv350Common_68 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_68) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv350Common_68_14 (by decide +kernel)

private theorem valid_adv350Common_68 : tree_adv350Common_68.Valid model_adv350Common_68 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350Common_68_0_valid,leaf_adv350Common_68_1_valid⟩,⟨leaf_adv350Common_68_2_valid,⟨leaf_adv350Common_68_3_valid,leaf_adv350Common_68_4_valid⟩⟩⟩,leaf_adv350Common_68_5_valid⟩,⟨⟨leaf_adv350Common_68_6_valid,leaf_adv350Common_68_7_valid⟩,⟨leaf_adv350Common_68_8_valid,⟨leaf_adv350Common_68_9_valid,leaf_adv350Common_68_10_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350Common_68_11_valid,leaf_adv350Common_68_12_valid⟩,leaf_adv350Common_68_13_valid⟩,leaf_adv350Common_68_14_valid⟩⟩

theorem middlePrimal_replay_adv350Common_68 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_68.orders model_adv350Common_68.signs := by
    simpa only [model_adv350Common_68,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_68.orders model_adv350Common_68.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_68.orders model_adv350Common_68.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_68.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_68_0_valid
    · exact cap_adv350Common_68_1_valid
    · exact cap_adv350Common_68_2_valid
    · exact cap_adv350Common_68_3_valid
    · exact cap_adv350Common_68_4_valid
    · exact cap_adv350Common_68_5_valid
    · exact cap_adv350Common_68_6_valid
    · exact cap_adv350Common_68_7_valid
  have hExtra : model_adv350Common_68.extra.eval (chartPoint p X)≤model_adv350Common_68.extra.bound := by
    simp only [model_adv350Common_68,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_68.signs i (model_adv350Common_68.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_68 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_68,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_68 valid_adv350Common_68
private def model_adv350Common_69 : ChartReplay 64 12 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 12384987155647303535478093284134249438945780028830841977529399825572166323768870450345611114549632257491737776245218612449134641795657825946538198389023004352397873209062577152947886123859699133082301760727030795921985925044779890181940455210908382792414641659350213523274773146700116592188880840260155150294689 j.val
  caps := ![cap_adv350Common_68_5,cap_adv350Common_68_1,cap_adv350Common_68_7,cap_adv350Common_68_6]
  extra := asRow 0 0

private def leaf_adv350Common_69_0 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3277312632818398276085100231688950512548191645688117139932887466270444962467327593265098171063428323187714869316884833086506147745027359166728241788961285009704273685638837740080552573485515818278603608343041513600404194259933287121999152002351360 (-28947780560583684819/6250000000000000000:ℚ) true)
private def leaf_adv350Common_69_1 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3363244819490009244269042590668390674473781326132669868600342251163237504195748874804834713122002326772470737052412001617393871506837216735569587574203773230049019927361960848060936606670198994509934157755819219379220113034319439972424582891327746 (-282683809692962498757/62500000000000000000:ℚ) true)
private def leaf_adv350Common_69_2 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 2108490864972733961206503812825506361300068359696344992108764710833100977770477235453029110511272929581201880459430300487199938043966196538838728661954782177537792574742825464729571685280821052204056224580068963657903990348359156352053440390939139 (-57453356542814441031/12500000000000000000:ℚ) true)

private def tree_adv350Common_69 : ChartTree 12 4 :=
  .split 1 true
    (.split 0 false
      (.leaf leaf_adv350Common_69_0)
      (.leaf leaf_adv350Common_69_1))
    (.leaf leaf_adv350Common_69_2)

private theorem support_adv350Common_69 : ∀ j, ((model_adv350Common_69.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_69_0_valid : leaf_adv350Common_69_0.Valid model_adv350Common_69 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_69) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false) leaf_adv350Common_69_0 (by decide +kernel)
private theorem leaf_adv350Common_69_1_valid : leaf_adv350Common_69_1.Valid model_adv350Common_69 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_69) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv350Common_69_1 (by decide +kernel)
private theorem leaf_adv350Common_69_2_valid : leaf_adv350Common_69_2.Valid model_adv350Common_69 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_69) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350Common_69_2 (by decide +kernel)

private theorem valid_adv350Common_69 : tree_adv350Common_69.Valid model_adv350Common_69 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_69_0_valid,leaf_adv350Common_69_1_valid⟩,leaf_adv350Common_69_2_valid⟩

theorem middlePrimal_replay_adv350Common_69 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_69.orders model_adv350Common_69.signs := by
    simpa only [model_adv350Common_69,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_69.orders model_adv350Common_69.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_69.orders model_adv350Common_69.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_69.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_68_5_valid
    · exact cap_adv350Common_68_1_valid
    · exact cap_adv350Common_68_7_valid
    · exact cap_adv350Common_68_6_valid
  have hExtra : model_adv350Common_69.extra.eval (chartPoint p X)≤model_adv350Common_69.extra.bound := by
    simp only [model_adv350Common_69,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_69.signs i (model_adv350Common_69.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_69 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_69,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_69 valid_adv350Common_69
private def model_adv350Common_70 : ChartReplay 64 12 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 17157200347832143007715149394284320535577802937747143898670847913294125056790227236379349873976116705289026473292081876414722767024858685865803450789556362180082309846761355180438571467643363567425448404935728570242926602557078098207807067507040698614932805886467861652924628049683514795532661247976425241566881 j.val
  caps := ![cap_adv350Common_68_5,cap_adv350Common_68_1,cap_adv350Common_68_7,cap_adv350Common_68_6]
  extra := asRow 0 0

private def leaf_adv350Common_70_0 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3277581020399321690344511017767511504807457908020743245089765580301420315336741273707894552856256245395201003596089853936434039961252491568632083579729234345200569564578317627851034912823647694422902398419510194920882252596589770656307778155667712 (-1157917322605338185817/250000000000000000000:ℚ) true)
private def leaf_adv350Common_70_1 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3363244819490009244269042590668390674471212900399491952704217352376149044865992615732154763331566045450159119180399729811675855330051467294164202347673684956500386173575675571300648232372104051418832663314868400934708169075322326336667794464329986 (-45229409148108201369/10000000000000000000:ℚ) true)
private def leaf_adv350Common_70_2 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 2829791995834363353078242397655737934393467758456579987468615112481331636515855037924701994550402422138528459012582446307775665458967551886073251633996275645991106853985419866592546947875854228622230432526829582849687672540888520814202593549906054 (-2293369969766748101913/500000000000000000000:ℚ) true)

private def tree_adv350Common_70 : ChartTree 12 4 :=
  .split 1 true
    (.split 0 false
      (.leaf leaf_adv350Common_70_0)
      (.leaf leaf_adv350Common_70_1))
    (.leaf leaf_adv350Common_70_2)

private theorem support_adv350Common_70 : ∀ j, ((model_adv350Common_70.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_70_0_valid : leaf_adv350Common_70_0.Valid model_adv350Common_70 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_70) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false) leaf_adv350Common_70_0 (by decide +kernel)
private theorem leaf_adv350Common_70_1_valid : leaf_adv350Common_70_1.Valid model_adv350Common_70 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_70) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv350Common_70_1 (by decide +kernel)
private theorem leaf_adv350Common_70_2_valid : leaf_adv350Common_70_2.Valid model_adv350Common_70 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_70) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350Common_70_2 (by decide +kernel)

private theorem valid_adv350Common_70 : tree_adv350Common_70.Valid model_adv350Common_70 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_70_0_valid,leaf_adv350Common_70_1_valid⟩,leaf_adv350Common_70_2_valid⟩

theorem middlePrimal_replay_adv350Common_70 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_70.orders model_adv350Common_70.signs := by
    simpa only [model_adv350Common_70,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_70.orders model_adv350Common_70.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_70.orders model_adv350Common_70.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_70.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_68_5_valid
    · exact cap_adv350Common_68_1_valid
    · exact cap_adv350Common_68_7_valid
    · exact cap_adv350Common_68_6_valid
  have hExtra : model_adv350Common_70.extra.eval (chartPoint p X)≤model_adv350Common_70.extra.bound := by
    simp only [model_adv350Common_70,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_70.signs i (model_adv350Common_70.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_70 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_70,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_70 valid_adv350Common_70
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_68 p ha hb X h
  · exact middlePrimal_replay_adv350Common_69 p ha hb X h
  · exact middlePrimal_replay_adv350Common_70 p ha hb X h

#print axioms solution
