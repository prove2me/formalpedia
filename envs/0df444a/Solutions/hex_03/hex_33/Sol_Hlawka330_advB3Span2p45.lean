-- Prove2me | solution 1 for Hlawka330.advB3Span2p45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:22:07.756753+00:00
-- url     : https://prove2.me/submissions/5e55c008-62d2-436f-9c2a-e04a9566432a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_adv330B3Span2p45_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p45_0_0_valid : cap_adv330B3Span2p45_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p45_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p45_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p45_0_1_valid : cap_adv330B3Span2p45_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p45_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p45_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p45_0_2_valid : cap_adv330B3Span2p45_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p45_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p45_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p45_0_3_valid : cap_adv330B3Span2p45_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p45_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p45_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p45_0_4_valid : cap_adv330B3Span2p45_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p45_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p45_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p45_0_5_valid : cap_adv330B3Span2p45_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p45_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p45_0 : ChartReplay 64 109 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 27568629223807529198675881840895546935626211866791267299780575157027834869481554332617658742993249491216022581674401252228868750150876541239684570077500333926444190391784187002833139812006847912632778238625174100660050398349770821872174867639522401089355779069246091073344116059201122821406732801087512994733739758638291055518853746087684120164083517542189368304964207398540241136337121465347447993103128109012076221158807909522282518471593979744401775721416076455508633087775806744888403061519408186752059000901309631167507189490010829294458784298556783914980851780169553131030087148100754954986568568770947972664014832919068739879184988471548836866724655122769709876611089315079719598004831304140642808849807475512501980572386482827691980205346559872399219913497255958559738890754305108786172796580767653743072892006001895711417501010187882391803948413187357217117152026862448983383317015517639351722056850933066415646545286934316369208404199561098059033680236519297266412452450636071799627791488121204508905942210065440077532413752097269060345086534090885416227616180464208515689257768671964060351583643350671722095719311269523952077374267276094552969249590136668032620838166027447925548837533968501521716620350770327246037297695282135028532916874157519861253769781090032761362067845066993472971614526873272393157980078566009177791864053945397580180222071581752724654718537396633322310222437380620081221245311657602945397936596857286332248006632417442347400130438385591674001761572318618906918040569313616597984495155872083107822204225459166104331146631588807345951172865149326469338457714406592530743833865115640117160621212293978756580522179158518999347375077857267035020077375130202814623848641502637181959762088634063477693365754873222705172938236237943426418049186684836955404997231491594697349695553770830743318885065134538880855780828614023726723050288778125126688585140464554499027525471254697112714781444860005311738583702697740503170686941243908988941253228033210937471633274516486688026326511616028610208222001249536528218577465969855993803334525689352418920374280162111520667275505861685044627250768252976474075650236931860765503192188719744292650108122431811870580413206495495090044990207243730477971865270976960097208035456748490031289512555655100079879105363441721772696345303184176630103323705073786009943027370895980525063584119033564103417616498231425762380023059110084789967984567791001290763879762914491711940997471772809377483924026181216977446534184308976469124667287472883551016008028100644911096747665861728113508010644416992611952734313394508768339069183396349111120619557061175032779333168433748792594327602425352271527904216652093547838654146986596491002783891575861477380106123207620395124135723413892378682274558423639365132907005130276925743329304595624317332004493232182615346584107234842 j.val
  caps := ![cap_adv330B3Span2p45_0_0,cap_adv330B3Span2p45_0_1,cap_adv330B3Span2p45_0_2,cap_adv330B3Span2p45_0_3,cap_adv330B3Span2p45_0_4,cap_adv330B3Span2p45_0_5]
  extra := asRow 0 0

private def leaf_adv330B3Span2p45_0_0 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 154950200091792683903290005803730331543995346935137430309573305748778459740560048403637943001332871340873594603596892189994190480893556550841948695793858205412867485092749715855245890401174543472905811689746577621279564302194955787919025551114496 (-69245985831735526797/15625000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_1 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1524078261952431326668332525450312927099157984584203797769452742076032268345822556342248468677658598074008268908834097857438251980558571931804633645655869474970578133274284624393221933814264491586323683085354480947014863346837295659162948934271233 (-226352994495311259219/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_2 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 362978758087190132789182087315908800237473192750637239815002096414242328233076873768479984569211450593627422545621288099569950101119941724920795213836175866102751637549887771119827037685402328667313088102409550050403916322543847343744521360601344 (-88581322640731271349/20000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_3 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1319737845252495104911497623247578207996217402984358418775322735726040095740175374073764680388616679681583368565971672651048964282943643033047139525608666498200527649876107940109343529991942987620534648791694998528203554739873304585710692956733697 (-2233722317439167389161/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_4 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 586697727075644975930513527704228857559574633701646404510111849508385935875253754737059999700179350539310775568810973984149502866999134776755013577745573286944829657569119260548111315626333363534901813993507396703749230307082275532873016704897282 (-2246256578309722939131/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_5 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 435919594935972576441004796242105644800585079022706729626381423964609583218032182886135094386598247363490299255647916363647435176822419868690218778688058626421130712464874417129987765973214356458196309915779206932414421171614798382939017731567745 (-1098642748279842241317/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_6 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 2046989840385361091399296852721027578110261124787693094394167038668388174398106228344778617018857735674533931512828922734190646068434512600824524448190715962471889185621555336031894817210166321959448747240696376720264858764702648922343579745431812 (-138989018958037773363/31250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_7 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1588347267890459687381928178744406544570502103867882044866416869496434507479734560696746763982265067264932963107825369838956917965478969365698138633697686826827350294345111366474919715860210599310400746153002202925957057729529048590674325289529604 (-448713394844376712827/100000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_8 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1680395456378247580871674871786906564844730371259704657960823703040178192783440482867875230078489998981021663623905505856978937424469737921784450243023440614739484864052233840715660835989128132460345609706153228232026938000865175614076003992367234 (-1114819617765677206641/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_9 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 820427755998606699275800243099611302230755084501490166266653959894198369678369796187600540232813161418841886117334664156973895591453079324380950212707489136636051632948867136735530855317318974302183411591681746536319501796824816707968588671574277 (-140465158967447344659/31250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_10 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 131424976327827771485986219756805635156724088648653030425677774666134726804942571341441406277260053311374882174783982860895356028519832520111199836162294923111492282441680861279645739682572936702243868404434751591016391388179122858033198924951808 (-2181808120308486606459/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_11 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1194486930069467053518984639813371748705765604788753882315233733676348988362854007512701914379200439753847414227046353901106502810187213614020423820668473617044529609940445987139688634246420208582465776221251279438877535391296946367647047352287489 (-1128020845761904717743/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_12 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1268129288921064994537612516644363525696995764288095907074920858031523173795560882605773873021025277529077699011175735922217535624113596274839359123086301809474037764053383160213892996179284214762930421363861879398988873587158973514787932972761344 (-553022673057350354223/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_13 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 874417106045752175331608250538016279281225830616789489543614185697640767494722728634109969833939552213925702155846504591307488843750721611730732812919673139602984915766661507757985463092701858819162979143914035573978499117587431652975109919215873 (-281231491755336217563/62500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_14 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 153936114912436610921572606932480100856470156244678883889572907661859495273073783714922252082153213457178370397997498201500181379105476123940025464068812383710936050779811644963040527394393937761620241447102690517723337222474114114465366910742657 (-1090135858655446085949/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_15 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1287392010505742470630261002758138553473986794245385961757326741124692121424164539773432468737519436279746381918247748041373131422361859879525241861238564226798130689695271057530202631481294518160953606537073274462483858547859649001395834854002948 (-2258380083932584614507/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_16 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1108626945491636640463725725677785710623211025062049666248683622900434306642546719439542572877347294598306132364039215083666980983462284883562180168665332631298782217314948681794715528152900098407935560626924910466492261783739186739143926958010629 (-1123995236493306783303/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_17 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 218149562745834132625172252545515849443120303467564924091495229327613721259336385261360977580867490233453383038915371108221454298313768689673989605438698148253415851765433158701095102969606835205250936936780691008065547313236208834015014109499650 (-224777659320201943191/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_18 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 2117928736135328148885180187796692847007649139780022411727113040470757052285930702476159434636674469190140524674068932252529004422602013600128645704125498065239244161763674122107591819982039700117014204803510190292984650907185043705009761416183938 (-2222570975722435587/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_19 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 864282792031961377571834165260521300848270732126180852599283135131182674666032384879668314585531177524816005200510358495238438337829559512345914774207377971173361622495406731643460349230239199730159268628324583499281451044893006163051409585807490 (-2256523211980637807331/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_20 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1315761911412233773051572991359170605209538503515209454542662525923172607248093279300353516587999773112256912734686100988279927820108080738320407850570888929040263957053451815183814574903517345802487050116940259537773308990635262220881576873377922 (-1097478441901914141603/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_21 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1477429015308523638028944244509564278404400807998070724418475194327636480266818758978604073957669373084848003905844080849419405067564495975800684616934728920067437289592886397512803328268317081012769168525302588462823936905961275964885924733907074 (-2263278947387837961717/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_22 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 776574256734203600304587883102489340167931393477905398016526188940500175769727005217350631647933243030943627170986190788036044924923012713335379967956672700285998543044442147849151415525222718524987583665694271974487573040399177862241016818868485 (-273249152701412992977/62500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_23 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 1129195399746315269174744510837992502269285530702790161046131140934453772926462960180860151718567986924175907765540415298846818252555989515721765894550972569951949215107834097111471887009114000816418679016155990272805512602783260358481941333909765 (-2197218943540157594247/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_0_24 : ReplayLeaf 109 6 := (decodeReplayLeaf 16 3552449338319004130543799896976752894934642939353188707934224632729516469498735621223929706131946729020601010210850686889810474860740369249918042534927753438002337871596597873372993963917636249427043827976488029410792192097196515508539389193248897 (-1060531155170546709/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p45_0 : ChartTree 109 6 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B3Span2p45_0_0)
            (.leaf leaf_adv330B3Span2p45_0_1))
          (.split 2 false
            (.split 0 false
              (.leaf leaf_adv330B3Span2p45_0_2)
              (.leaf leaf_adv330B3Span2p45_0_3))
            (.leaf leaf_adv330B3Span2p45_0_4)))
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B3Span2p45_0_5)
            (.split 2 false
              (.leaf leaf_adv330B3Span2p45_0_6)
              (.leaf leaf_adv330B3Span2p45_0_7)))
          (.split 2 false
            (.leaf leaf_adv330B3Span2p45_0_8)
            (.leaf leaf_adv330B3Span2p45_0_9))))
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B3Span2p45_0_10)
            (.leaf leaf_adv330B3Span2p45_0_11))
          (.split 0 false
            (.leaf leaf_adv330B3Span2p45_0_12)
            (.leaf leaf_adv330B3Span2p45_0_13)))
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B3Span2p45_0_14)
            (.leaf leaf_adv330B3Span2p45_0_15))
          (.leaf leaf_adv330B3Span2p45_0_16))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B3Span2p45_0_17)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv330B3Span2p45_0_18)
            (.leaf leaf_adv330B3Span2p45_0_19))
          (.leaf leaf_adv330B3Span2p45_0_20)))
      (.split 2 true
        (.split 2 false
          (.leaf leaf_adv330B3Span2p45_0_21)
          (.split 1 false
            (.leaf leaf_adv330B3Span2p45_0_22)
            (.leaf leaf_adv330B3Span2p45_0_23)))
        (.leaf leaf_adv330B3Span2p45_0_24)))

private theorem support_adv330B3Span2p45_0 : ∀ j, ((model_adv330B3Span2p45_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p45_0_0_valid : leaf_adv330B3Span2p45_0_0.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B3Span2p45_0_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_1_valid : leaf_adv330B3Span2p45_0_1.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B3Span2p45_0_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_2_valid : leaf_adv330B3Span2p45_0_2.Valid model_adv330B3Span2p45_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_adv330B3Span2p45_0_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_3_valid : leaf_adv330B3Span2p45_0_3.Valid model_adv330B3Span2p45_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_adv330B3Span2p45_0_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_4_valid : leaf_adv330B3Span2p45_0_4.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B3Span2p45_0_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_5_valid : leaf_adv330B3Span2p45_0_5.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_adv330B3Span2p45_0_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_6_valid : leaf_adv330B3Span2p45_0_6.Valid model_adv330B3Span2p45_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_adv330B3Span2p45_0_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_7_valid : leaf_adv330B3Span2p45_0_7.Valid model_adv330B3Span2p45_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_adv330B3Span2p45_0_7 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_8_valid : leaf_adv330B3Span2p45_0_8.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_adv330B3Span2p45_0_8 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_9_valid : leaf_adv330B3Span2p45_0_9.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_adv330B3Span2p45_0_9 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_10_valid : leaf_adv330B3Span2p45_0_10.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B3Span2p45_0_10 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_11_valid : leaf_adv330B3Span2p45_0_11.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B3Span2p45_0_11 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_12_valid : leaf_adv330B3Span2p45_0_12.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B3Span2p45_0_12 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_13_valid : leaf_adv330B3Span2p45_0_13.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B3Span2p45_0_13 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_14_valid : leaf_adv330B3Span2p45_0_14.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_adv330B3Span2p45_0_14 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_15_valid : leaf_adv330B3Span2p45_0_15.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_adv330B3Span2p45_0_15 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_16_valid : leaf_adv330B3Span2p45_0_16.Valid model_adv330B3Span2p45_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) leaf_adv330B3Span2p45_0_16 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_17_valid : leaf_adv330B3Span2p45_0_17.Valid model_adv330B3Span2p45_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv330B3Span2p45_0_17 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_18_valid : leaf_adv330B3Span2p45_0_18.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv330B3Span2p45_0_18 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_19_valid : leaf_adv330B3Span2p45_0_19.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv330B3Span2p45_0_19 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_20_valid : leaf_adv330B3Span2p45_0_20.Valid model_adv330B3Span2p45_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_adv330B3Span2p45_0_20 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_21_valid : leaf_adv330B3Span2p45_0_21.Valid model_adv330B3Span2p45_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false) leaf_adv330B3Span2p45_0_21 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_22_valid : leaf_adv330B3Span2p45_0_22.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv330B3Span2p45_0_22 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_23_valid : leaf_adv330B3Span2p45_0_23.Valid model_adv330B3Span2p45_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv330B3Span2p45_0_23 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_0_24_valid : leaf_adv330B3Span2p45_0_24.Valid model_adv330B3Span2p45_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 2 true true) leaf_adv330B3Span2p45_0_24 (by decide +kernel)

private theorem valid_adv330B3Span2p45_0 : tree_adv330B3Span2p45_0.Valid model_adv330B3Span2p45_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B3Span2p45_0_0_valid,leaf_adv330B3Span2p45_0_1_valid⟩,⟨⟨leaf_adv330B3Span2p45_0_2_valid,leaf_adv330B3Span2p45_0_3_valid⟩,leaf_adv330B3Span2p45_0_4_valid⟩⟩,⟨⟨leaf_adv330B3Span2p45_0_5_valid,⟨leaf_adv330B3Span2p45_0_6_valid,leaf_adv330B3Span2p45_0_7_valid⟩⟩,⟨leaf_adv330B3Span2p45_0_8_valid,leaf_adv330B3Span2p45_0_9_valid⟩⟩⟩,⟨⟨⟨leaf_adv330B3Span2p45_0_10_valid,leaf_adv330B3Span2p45_0_11_valid⟩,⟨leaf_adv330B3Span2p45_0_12_valid,leaf_adv330B3Span2p45_0_13_valid⟩⟩,⟨⟨leaf_adv330B3Span2p45_0_14_valid,leaf_adv330B3Span2p45_0_15_valid⟩,leaf_adv330B3Span2p45_0_16_valid⟩⟩⟩,⟨⟨leaf_adv330B3Span2p45_0_17_valid,⟨⟨leaf_adv330B3Span2p45_0_18_valid,leaf_adv330B3Span2p45_0_19_valid⟩,leaf_adv330B3Span2p45_0_20_valid⟩⟩,⟨⟨leaf_adv330B3Span2p45_0_21_valid,⟨leaf_adv330B3Span2p45_0_22_valid,leaf_adv330B3Span2p45_0_23_valid⟩⟩,leaf_adv330B3Span2p45_0_24_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B3Span2p45_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p45_0.orders model_adv330B3Span2p45_0.signs := by
    simpa only [model_adv330B3Span2p45_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p45_0.orders model_adv330B3Span2p45_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p45_0.orders model_adv330B3Span2p45_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p45_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p45_0_0_valid
    · exact cap_adv330B3Span2p45_0_1_valid
    · exact cap_adv330B3Span2p45_0_2_valid
    · exact cap_adv330B3Span2p45_0_3_valid
    · exact cap_adv330B3Span2p45_0_4_valid
    · exact cap_adv330B3Span2p45_0_5_valid
  have hExtra : model_adv330B3Span2p45_0.extra.eval (chartPoint p X)≤model_adv330B3Span2p45_0.extra.bound := by
    simp only [model_adv330B3Span2p45_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p45_0.signs i (model_adv330B3Span2p45_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p45_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p45_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p45_0 valid_adv330B3Span2p45_0
private def cap_adv330B3Span2p45_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p45_1_2_valid : cap_adv330B3Span2p45_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p45_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p45_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p45_1_5_valid : cap_adv330B3Span2p45_1_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p45_1_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p45_1 : ChartReplay 64 21 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2270366189766728838353660589974754533838668182090641512185454399835938958806327222021296193033493694020619360490048038335342224549549471074855057739593162296163343705469423248983269994476236814449441724592346009320080064349301352770554433184697486889290542200103424119621481864138243379505257026271854225659981041206858272698542016242538696003406942101955982560759679321189659005751520642161770357370962193270684566628996907523519374373503096267487709229059567060524494344555442592231514483515446893631599771897362408071631566340100057115726159 j.val
  caps := ![cap_adv330B3Span2p45_0_0,cap_adv330B3Span2p45_0_1,cap_adv330B3Span2p45_1_2,cap_adv330B3Span2p45_0_2,cap_adv330B3Span2p45_0_3,cap_adv330B3Span2p45_1_5,cap_adv330B3Span2p45_0_5]
  extra := asRow 0 0

private def leaf_adv330B3Span2p45_1_0 : ReplayLeaf 21 7 := (decodeReplayLeaf 15 35475471356277057183837591498686689207264215811441925059428375314605260720032126675324075513536351696067778841153839567544320262470501679612396871170773239603130317685035920078000540847822758045830753563790798228324163659278020864 (-1103590470924528547179/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_1_1 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3744788058353834997556809617326375065310832604187592747376952691448194996661166715970391993197287449035399927567053017448060957637737965525372534714989916222375581664439426921755921556806310406869625064152240392619085805277789700633236034876182657 (-215656198881253023/50000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_1_2 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 550903278614386586108959137778764446360312675675604022966679000257150367862426446784022551056978654444940736297235719077724719433438704987303339083274261099700506119626045203407452352053506773266154759222638417287042001518544411063159682988253314 (-554549827215810515781/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_1_3 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 884392768200516831260210827450273383331266261982285344023999464993449224549726136551923289718810770122865056737485176185991427592414789282873318029256435231899455256060004204663697865495104176213828506765663764701789104979883978759419660789284994 (-2245877167831394494383/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_1_4 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2757161977017719742940299656726936500446771556919313446066045170664840668904255726494426458373968648673211778920949277048739552961195197208318807521388157632871221943105537756103180036635299048920947523621889732832867654040016642641634699004977282 (-1130253158197027576887/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_1_5 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3172331778244176855479834460859657950687678120738632786336345779077577441655186533354866827099622153172156117879551448412338387962574391419202495306786239835268136277894371494049716905269389029313187817074823147811781264384077000298618950347309186 (-1113092282760039052893/250000000000000000000:ℚ) true)

private def tree_adv330B3Span2p45_1 : ChartTree 21 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B3Span2p45_1_0)
          (.leaf leaf_adv330B3Span2p45_1_1))
        (.leaf leaf_adv330B3Span2p45_1_2))
      (.split 0 false
        (.leaf leaf_adv330B3Span2p45_1_3)
        (.leaf leaf_adv330B3Span2p45_1_4)))
    (.leaf leaf_adv330B3Span2p45_1_5)

private theorem support_adv330B3Span2p45_1 : ∀ j, ((model_adv330B3Span2p45_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p45_1_0_valid : leaf_adv330B3Span2p45_1_0.Valid model_adv330B3Span2p45_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B3Span2p45_1_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_1_1_valid : leaf_adv330B3Span2p45_1_1.Valid model_adv330B3Span2p45_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B3Span2p45_1_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_1_2_valid : leaf_adv330B3Span2p45_1_2.Valid model_adv330B3Span2p45_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B3Span2p45_1_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_1_3_valid : leaf_adv330B3Span2p45_1_3.Valid model_adv330B3Span2p45_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B3Span2p45_1_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_1_4_valid : leaf_adv330B3Span2p45_1_4.Valid model_adv330B3Span2p45_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B3Span2p45_1_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_1_5_valid : leaf_adv330B3Span2p45_1_5.Valid model_adv330B3Span2p45_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B3Span2p45_1_5 (by decide +kernel)

private theorem valid_adv330B3Span2p45_1 : tree_adv330B3Span2p45_1.Valid model_adv330B3Span2p45_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B3Span2p45_1_0_valid,leaf_adv330B3Span2p45_1_1_valid⟩,leaf_adv330B3Span2p45_1_2_valid⟩,⟨leaf_adv330B3Span2p45_1_3_valid,leaf_adv330B3Span2p45_1_4_valid⟩⟩,leaf_adv330B3Span2p45_1_5_valid⟩

theorem middlePrimal_replay_adv330B3Span2p45_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p45_1.orders model_adv330B3Span2p45_1.signs := by
    simpa only [model_adv330B3Span2p45_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p45_1.orders model_adv330B3Span2p45_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p45_1.orders model_adv330B3Span2p45_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p45_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p45_0_0_valid
    · exact cap_adv330B3Span2p45_0_1_valid
    · exact cap_adv330B3Span2p45_1_2_valid
    · exact cap_adv330B3Span2p45_0_2_valid
    · exact cap_adv330B3Span2p45_0_3_valid
    · exact cap_adv330B3Span2p45_1_5_valid
    · exact cap_adv330B3Span2p45_0_5_valid
  have hExtra : model_adv330B3Span2p45_1.extra.eval (chartPoint p X)≤model_adv330B3Span2p45_1.extra.bound := by
    simp only [model_adv330B3Span2p45_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p45_1.signs i (model_adv330B3Span2p45_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p45_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p45_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p45_1 valid_adv330B3Span2p45_1
private def model_adv330B3Span2p45_2 : ChartReplay 64 16 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 794812790879868919460308235093834956703152701591953631228611385730240522801224128852721781689771264774913994420704939197073284968681528918037640740302539176409967640643384770700903559931400606279411643058226810568611423448366301944248527337100511748931679316499122127675607256439916563233400767040948387651981926073257774220304185366037445193263734088946492656168140286342271251656507131297348631712206272999914763 j.val
  caps := ![cap_adv330B3Span2p45_0_0,cap_adv330B3Span2p45_0_1,cap_adv330B3Span2p45_0_2,cap_adv330B3Span2p45_0_3,cap_adv330B3Span2p45_1_5,cap_adv330B3Span2p45_0_5]
  extra := asRow 0 0

private def leaf_adv330B3Span2p45_2_0 : ReplayLeaf 16 6 := (decodeReplayLeaf 15 724199903860619075107991743623369880377469004837120568323153816077321911951103763850804785417012156234438862976999014690624094015172719458359540607019496608663924521779757847950308748674017999446036461832218210621402700985968324864 (-220827607979256157671/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_2_1 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3772286559171061198471835083165423532204971701456195119650546615601104672104447069483814203345878802027645762115546874811973329180830865252179882625153858312258404933299451856251011356080459469829607074272995434955317227931188320780092434125295745 (-2172397918370986251/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_2_2 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 552242377403483549661248388164257994320206218211191317947701499684956546014789270190868582369150271435698025988355628487048102486734785069353053150906301228152931359066077905532763768509924781310129154386787985409976455438304233373896239620538498 (-221800337532281279979/50000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_2_3 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 879955543205543432738282932647810137318980516857137435675561903290951077190505311798248277884951741165383063402136469065999007046584725173000138906455425228161204124801206855774513463115267133024469105259495836044624661436207714414115204740624514 (-1121321576852074397037/250000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_2_4 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 1772535121689036578261959241654696318182188463252131530929233220902230106379385688151635170282474938323871317167411296778998654098203647377903094459989168111915439616852367707644682250337069627718521393341536838784758971850833193412252176138162306 (-2260600980176467692267/500000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p45_2_5 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3203208513967323247842981005056733474767138161040835849640560373551644937915584678148669844165423577907940228431170553290372060581388790407074885466221542226270299245374400007542850059017104812372784878920720949447620633767253325463878286485422210 (-111113830340262819957/25000000000000000000:ℚ) true)

private def tree_adv330B3Span2p45_2 : ChartTree 16 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B3Span2p45_2_0)
          (.leaf leaf_adv330B3Span2p45_2_1))
        (.leaf leaf_adv330B3Span2p45_2_2))
      (.split 0 false
        (.leaf leaf_adv330B3Span2p45_2_3)
        (.leaf leaf_adv330B3Span2p45_2_4)))
    (.leaf leaf_adv330B3Span2p45_2_5)

private theorem support_adv330B3Span2p45_2 : ∀ j, ((model_adv330B3Span2p45_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p45_2_0_valid : leaf_adv330B3Span2p45_2_0.Valid model_adv330B3Span2p45_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B3Span2p45_2_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_2_1_valid : leaf_adv330B3Span2p45_2_1.Valid model_adv330B3Span2p45_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B3Span2p45_2_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_2_2_valid : leaf_adv330B3Span2p45_2_2.Valid model_adv330B3Span2p45_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B3Span2p45_2_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_2_3_valid : leaf_adv330B3Span2p45_2_3.Valid model_adv330B3Span2p45_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B3Span2p45_2_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_2_4_valid : leaf_adv330B3Span2p45_2_4.Valid model_adv330B3Span2p45_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B3Span2p45_2_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p45_2_5_valid : leaf_adv330B3Span2p45_2_5.Valid model_adv330B3Span2p45_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p45_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B3Span2p45_2_5 (by decide +kernel)

private theorem valid_adv330B3Span2p45_2 : tree_adv330B3Span2p45_2.Valid model_adv330B3Span2p45_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B3Span2p45_2_0_valid,leaf_adv330B3Span2p45_2_1_valid⟩,leaf_adv330B3Span2p45_2_2_valid⟩,⟨leaf_adv330B3Span2p45_2_3_valid,leaf_adv330B3Span2p45_2_4_valid⟩⟩,leaf_adv330B3Span2p45_2_5_valid⟩

theorem middlePrimal_replay_adv330B3Span2p45_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p45_2.orders model_adv330B3Span2p45_2.signs := by
    simpa only [model_adv330B3Span2p45_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p45_2.orders model_adv330B3Span2p45_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p45_2.orders model_adv330B3Span2p45_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p45_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p45_0_0_valid
    · exact cap_adv330B3Span2p45_0_1_valid
    · exact cap_adv330B3Span2p45_0_2_valid
    · exact cap_adv330B3Span2p45_0_3_valid
    · exact cap_adv330B3Span2p45_1_5_valid
    · exact cap_adv330B3Span2p45_0_5_valid
  have hExtra : model_adv330B3Span2p45_2.extra.eval (chartPoint p X)≤model_adv330B3Span2p45_2.extra.bound := by
    simp only [model_adv330B3Span2p45_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p45_2.signs i (model_adv330B3Span2p45_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p45_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p45_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p45_2 valid_adv330B3Span2p45_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B3Span2p45_0 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p45_1 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p45_2 p ha hb X h

#print axioms solution
