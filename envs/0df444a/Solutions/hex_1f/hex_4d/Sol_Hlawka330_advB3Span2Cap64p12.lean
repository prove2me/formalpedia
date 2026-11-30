-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:18:56.749166+00:00
-- url     : https://prove2.me/submissions/730d7ef9-0b54-4799-ba31-4a77275e1279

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
private def cap_Hlawka330_advB3Span2Cap64p12_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_0_0_valid : cap_Hlawka330_advB3Span2Cap64p12_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p12_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_0_1_valid : cap_Hlawka330_advB3Span2Cap64p12_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p12_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_0_2_valid : cap_Hlawka330_advB3Span2Cap64p12_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p12_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_0_3_valid : cap_Hlawka330_advB3Span2Cap64p12_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p12_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_0_4_valid : cap_Hlawka330_advB3Span2Cap64p12_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p12_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_0_5_valid : cap_Hlawka330_advB3Span2Cap64p12_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p12_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_0_6_valid : cap_Hlawka330_advB3Span2Cap64p12_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p12_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_0_7_valid : cap_Hlawka330_advB3Span2Cap64p12_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p12_0 : ChartReplay 64 55 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 23250250208294340083821436912558410710468973108699644334169300663199725213703274040028170672209853562226827181490437621303203945007052244013272389610845467197271472516919753882887864905241821532828215487963704306525606869441875511670828101531212707384360615793209226738817933372719278149831718300388299022655165651579385757951989859913441420732595615139178614337865019412297488415867373589312045857452593188456621913004660048747440706643293494669215543511525105928604315442519927158159164584180698479634743531114515415792419948173837735943615038043528155959718068903724705840834882207820238634328717746261758323396844388712207801799701168249813587532058818661514344140482758909785361399987592943114933071223976996201124197011239948150404900244005113207398012868508209141040433424563776116953672280478728691522108916096697695526764293285277138996336472153434849570197599464762896981928229613354824906383376364161983264602523559509666513623948579256255859574374322664547852432220639462481880917502136034744170140609938729625220562303720913919976562191269080116211999163384744035410495904488810249089401222252552926548207297283238087670770223821235182675256110112686747533918608621425278843003645418367222615744424846115034887456217165961434387908012592661978933580579440166231314544473320614615762017665686653838445511867055841443327939151966044606787021016863794318482898823280907310414223496594111608050491784743644463899608 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p12_0_0,cap_Hlawka330_advB3Span2Cap64p12_0_1,cap_Hlawka330_advB3Span2Cap64p12_0_2,cap_Hlawka330_advB3Span2Cap64p12_0_3,cap_Hlawka330_advB3Span2Cap64p12_0_4,cap_Hlawka330_advB3Span2Cap64p12_0_5,cap_Hlawka330_advB3Span2Cap64p12_0_6,cap_Hlawka330_advB3Span2Cap64p12_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p12_0_0 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 148894184358581115013900511029834375361043484744674781614667008797454526879446889960446667775634680302991734092745770297554460331380569091077587290150237825182141646235070522145249985356048645320562248026335779887307463816330798127289379815223552 (-553591785430671897909/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_1 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1330937296431144356453760318427086239649307965305045585253390157494106677878324589174035151542869489186579354846466688489663452309080011248775519871048946285458776748464188662320557898172060095538723645714598085919719722977901887729775333482660097 (-28215365125169418741/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_2 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1182692983729035683697060959054134659813796339571679935206424906956968715838274290888176114363772871283269159601932687230645650282804367788765408698864279892187122446036793686948272292164628842657955578431075015356117953311129387029778463886115073 (-17598052676882118801/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_3 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 2722847541244315516098415121033215187089145162659357384849581665343792279175722334712935167183501748991181887653871297879532704251378362439549188115503181560132242217434912920219288519506603007488620202738633642765123288999672702269146236044542082 (-1115410027976728660899/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_4 : ReplayLeaf 55 8 := (decodeReplayLeaf 15 33516792387375120107400096335849175088637828831982448582332349369511168624058865968029321347973881710915534297857116066118989524928876814561623983249870461106351744842261589852586229579228197545849751616247140108786327497677066497 (-140767032616219324197/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_5 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1105550959177431725519176337684869225005338237409786881084277696508201777152345945642113700861986775163934327679569808034421348703116585052260700277272547590825523878186017364023776172610923807856667048048260145454532370860426167369663108254208129 (-70341478164241402509/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_6 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1276402132936964085471926974781245367630960970385202562287569572470614304093216830484978425986987797638040859503584754391020428801332276067288204743690784041899980828586115502968968568153758819406725057333858483460659180890284233496823429764907270 (-2263325099426836307823/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_7 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1035323952108968104628908560539429249724170723364836996973310144710517932548868839784077638989763580560519348398272426230654693647957657404836892554921227706266081418747883834770014339532705538494003443703898096685795324452725183793940136133247106 (-1113488061465209213901/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_8 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1732215279370089013932168733657691984497968895833513221273556651170039708094151974397808120400620878053039760712084749327381600213265990714672828427224738480891115110972477974432288358445816421537922948859089774207031652463573777425118053061648513 (-1124841416267606646453/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_9 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 673312421490165278185353674855959619338843869937506826695465862072124854313105784322023080149027985742090204786454279369465572609503943361796650832322522511494379551383197683145625799905725072864158926736742430937823275188590488514470820451418369 (-137671216188788968197/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_10 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 919654661102811762398848356834643274228988679915071751136048094056568187501628575763626813936854743808482393760214760732677247607708454471675870315283065097135898263807991318698729154672869463559859725182114125453920806314648930092549186309886082 (-69957731228676066663/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_0_11 : ReplayLeaf 55 8 := (decodeReplayLeaf 16 1048686965595636104669919101465250392696949366433022165570225840031775806478182941541120209390624574197098466436718979701633217479295095262881201177216045631631074323411777087385504291105449927388668221095385207961309959321221228756760513142333703 (-44792308197505860477/10000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p12_0 : ChartTree 55 8 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_0)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_1)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_2)))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_4)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_5)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_7))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_8)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_10)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p12_0_11))

private theorem support_Hlawka330_advB3Span2Cap64p12_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p12_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_0.Valid model_Hlawka330_advB3Span2Cap64p12_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_1.Valid model_Hlawka330_advB3Span2Cap64p12_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p12_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_2.Valid model_Hlawka330_advB3Span2Cap64p12_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p12_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_3.Valid model_Hlawka330_advB3Span2Cap64p12_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_4.Valid model_Hlawka330_advB3Span2Cap64p12_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p12_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_5.Valid model_Hlawka330_advB3Span2Cap64p12_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_6.Valid model_Hlawka330_advB3Span2Cap64p12_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p12_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_7.Valid model_Hlawka330_advB3Span2Cap64p12_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p12_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_8.Valid model_Hlawka330_advB3Span2Cap64p12_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_9.Valid model_Hlawka330_advB3Span2Cap64p12_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p12_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_10.Valid model_Hlawka330_advB3Span2Cap64p12_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p12_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p12_0_11.Valid model_Hlawka330_advB3Span2Cap64p12_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_0_11 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p12_0 : tree_Hlawka330_advB3Span2Cap64p12_0.Valid model_Hlawka330_advB3Span2Cap64p12_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_0_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p12_0_1_valid,leaf_Hlawka330_advB3Span2Cap64p12_0_2_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p12_0_4_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_0_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p12_0_6_valid,leaf_Hlawka330_advB3Span2Cap64p12_0_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_0_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p12_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p12_0_10_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p12_0_11_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p12_0.orders model_Hlawka330_advB3Span2Cap64p12_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p12_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p12_0.orders model_Hlawka330_advB3Span2Cap64p12_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p12_0.orders model_Hlawka330_advB3Span2Cap64p12_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p12_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p12_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p12_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p12_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p12_0.signs i (model_Hlawka330_advB3Span2Cap64p12_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p12_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p12_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p12_0 valid_Hlawka330_advB3Span2Cap64p12_0
private def cap_Hlawka330_advB3Span2Cap64p12_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p12_1_1_valid : cap_Hlawka330_advB3Span2Cap64p12_1_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p12_1_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p12_1 : ChartReplay 64 35 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 279810282553640767581241908137495639982164715252740048044305435434820484551094845519053239609315084645114702967652675835758533095692324504794129540355991145453081647981417934215113381154256465092456909492263321737377826825758187326421471083102662547546060975492479282373061660202953142491328669359167941332496708077706086825582366350726818052693534569071175763035881814519212422286214762526125205245746899476765501313164496919965864235296447581960302414942805936152068498270771859474969227030618467339206679710765915786427840129590422599498332023470329831786088069268532030579232738907454794932540585176365885021743254258886392557102171659657336935184168776392543996594626587730489038146936896295146209161817347565367862110150755340739371462117324846574212453280735012999341371855175836715500040933584194399999233002483292772456155554576461906677439709758656900171093035721585800548702604298086244310014031 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p12_0_0,cap_Hlawka330_advB3Span2Cap64p12_1_1,cap_Hlawka330_advB3Span2Cap64p12_0_1,cap_Hlawka330_advB3Span2Cap64p12_0_4,cap_Hlawka330_advB3Span2Cap64p12_0_5,cap_Hlawka330_advB3Span2Cap64p12_0_6,cap_Hlawka330_advB3Span2Cap64p12_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p12_1_0 : ReplayLeaf 35 7 := (decodeReplayLeaf 15 140903974384719875597814549741691748904480124795705015405265819311714878454462298073047113340986056525311755655856741658970333033492638857955097472473167551289616616670460737313631294948218821206094351412760712601530388627573141760 (-44156108964601041/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_1_1 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 2615085317196710485876356093080803059186325825893712652093408276638345065811181954828081782301414216598330761179313223077808583206710960593102961187120109331197921637741889877545082248533973894742908706782287173530180946449924425371046695184519298 (-556438973660563023/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_1_2 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 3516351338919461252921278074633412963146270144560250504746375889496824974716288736104974577587109744866509327692731616895085561722814796442130704726909695805164440658673486505588120105227958689865272502580673664922005583880919835602065702824419458 (-44181950661078867921/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_1_3 : ReplayLeaf 35 7 := (decodeReplayLeaf 15 34172800799085529622726519717069721434438323519658702846999406750165046433431904609318408595704658244667345837027353519037358609518459262005828400393342185995786019913320558102749015010935535408534693049057469609050561667809730690 (-140812196752218068997/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_1_4 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 2346551821363714441240998446494176033160051107275551406898514183060728580186635527773277216445862810975559228676557908069648457594119949388366163476342598064142500517430517912564748002161684681857105803276403244647975695461460344625549173313097858 (-218925158690761628001/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_1_5 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 2422992402053298120606091855016853163350454381648671753317259661934862612332879918471174731197984614133306121416201175773637184509277190977007156024087563016890105092788052491087173126101738732606454053181566200961249502693859181406877024065233026 (-44511946326257241/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_1_6 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 515530712300665159544312038385857625219410289111409216490652216896489745619341395340143467312436117211867707681492815926328343865495826723008970211102188897081180555246827714480044552152031048372286788028442396785606519191009580594444788135313538 (-2223685069016366166027/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_1_7 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 2034290789226461150956158140020231322956130229667447715707497715576390239419346012980968860659454477086123511537368167382313284683130530176332569178956128501722608906695400976473011183111173858305970781183340703352764482822929614876157588060328066 (-1131724538147123488341/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_1_8 : ReplayLeaf 35 7 := (decodeReplayLeaf 16 856633511553261197564356616113875062370204244297955646914437696539560125464777541841647826710021717594769742910828104221821352041024526802026653821032736908910841942189634970179087353680564329726677197959742872637185014152940311919316450753831174 (-44290483168106013/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p12_1 : ChartTree 35 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_6)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_7))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p12_1_8))

private theorem support_Hlawka330_advB3Span2Cap64p12_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p12_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_0.Valid model_Hlawka330_advB3Span2Cap64p12_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_1.Valid model_Hlawka330_advB3Span2Cap64p12_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p12_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_2.Valid model_Hlawka330_advB3Span2Cap64p12_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_3.Valid model_Hlawka330_advB3Span2Cap64p12_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p12_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_4.Valid model_Hlawka330_advB3Span2Cap64p12_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_5.Valid model_Hlawka330_advB3Span2Cap64p12_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p12_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_6.Valid model_Hlawka330_advB3Span2Cap64p12_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p12_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_7.Valid model_Hlawka330_advB3Span2Cap64p12_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p12_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p12_1_8.Valid model_Hlawka330_advB3Span2Cap64p12_1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p12_1 : tree_Hlawka330_advB3Span2Cap64p12_1.Valid model_Hlawka330_advB3Span2Cap64p12_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p12_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p12_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_1_4_valid,leaf_Hlawka330_advB3Span2Cap64p12_1_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_1_6_valid,leaf_Hlawka330_advB3Span2Cap64p12_1_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p12_1_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p12_1.orders model_Hlawka330_advB3Span2Cap64p12_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p12_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p12_1.orders model_Hlawka330_advB3Span2Cap64p12_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p12_1.orders model_Hlawka330_advB3Span2Cap64p12_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p12_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_1_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p12_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p12_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p12_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p12_1.signs i (model_Hlawka330_advB3Span2Cap64p12_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p12_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p12_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p12_1 valid_Hlawka330_advB3Span2Cap64p12_1

private def model_Hlawka330_advB3Span2Cap64p12_2 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2599285865617679017038411244033916552530882706463652 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p12_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 11 3085855377088991827063836045571080632363992559590222143431125388451814327315967683218227999238442982862549006317125125861169832080940684559771529344753103004302989393920 (-556449358139449702587/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p12_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p12_2_0

private theorem support_Hlawka330_advB3Span2Cap64p12_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p12_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p12_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p12_2_0.Valid model_Hlawka330_advB3Span2Cap64p12_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p12_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p12_2 : tree_Hlawka330_advB3Span2Cap64p12_2.Valid model_Hlawka330_advB3Span2Cap64p12_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p12_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p12_2.orders model_Hlawka330_advB3Span2Cap64p12_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p12_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p12_2.orders model_Hlawka330_advB3Span2Cap64p12_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p12_2.orders model_Hlawka330_advB3Span2Cap64p12_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p12_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p12_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p12_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p12_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p12_2.signs i (model_Hlawka330_advB3Span2Cap64p12_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p12_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p12_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p12_2 valid_Hlawka330_advB3Span2Cap64p12_2

private def model_Hlawka330_advB3Span2Cap64p12_3 : ChartReplay 64 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 7350982640479607165662010299778599782141594460434771634823302484173046998438398356612089343349375558196952074810063108951292179862544423252011739409631739911281591071217925655858043 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p12_3_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 196932644087557332205123830685128355354121510616607669884518754320471756848266219444901353442748022576180567022842355796100981685875111763909557566113176866936029409781022142288183477041562528258676032422481680094195114889828950914421522558656512 (-221129685660652413399/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p12_3 : ChartTree 7 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p12_3_0

private theorem support_Hlawka330_advB3Span2Cap64p12_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p12_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p12_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p12_3_0.Valid model_Hlawka330_advB3Span2Cap64p12_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p12_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p12_3 : tree_Hlawka330_advB3Span2Cap64p12_3.Valid model_Hlawka330_advB3Span2Cap64p12_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p12_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p12_3.orders model_Hlawka330_advB3Span2Cap64p12_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p12_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p12_3.orders model_Hlawka330_advB3Span2Cap64p12_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p12_3.orders model_Hlawka330_advB3Span2Cap64p12_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p12_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p12_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p12_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p12_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p12_3.signs i (model_Hlawka330_advB3Span2Cap64p12_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p12_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p12_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p12_3 valid_Hlawka330_advB3Span2Cap64p12_3

private def model_Hlawka330_advB3Span2Cap64p12_4 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 24069515887118965676391563348263353191139037064405581188832839932748851563576835054430200486685047798795 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p12_4_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 1176472116967129624665133696495618435302343037085955862451778645312895232359366310754024650272099648501857461226796052177913790852953427037000109007693157095774592832166880552614796833352378946423484989869038762729262807675326066816813784017956864 (-1087198632618838668957/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p12_4 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p12_4_0

private theorem support_Hlawka330_advB3Span2Cap64p12_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p12_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p12_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p12_4_0.Valid model_Hlawka330_advB3Span2Cap64p12_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p12_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p12_4 : tree_Hlawka330_advB3Span2Cap64p12_4.Valid model_Hlawka330_advB3Span2Cap64p12_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p12_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p12_4.orders model_Hlawka330_advB3Span2Cap64p12_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p12_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p12_4.orders model_Hlawka330_advB3Span2Cap64p12_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p12_4.orders model_Hlawka330_advB3Span2Cap64p12_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p12_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p12_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p12_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p12_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p12_4.signs i (model_Hlawka330_advB3Span2Cap64p12_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p12_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p12_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p12_4 valid_Hlawka330_advB3Span2Cap64p12_4

private def model_Hlawka330_advB3Span2Cap64p12_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p12_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2067657116697690380428638380705785828439548198179584280836079370322384902548466696596631984408587349763675641637651454973336499650187609705742013262637405893515375635683942789147340837561388211166687874529159636830145759533543387986890080463679488 (-194777925128265350667/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p12_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p12_5_0

private theorem support_Hlawka330_advB3Span2Cap64p12_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p12_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p12_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p12_5_0.Valid model_Hlawka330_advB3Span2Cap64p12_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p12_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p12_5 : tree_Hlawka330_advB3Span2Cap64p12_5.Valid model_Hlawka330_advB3Span2Cap64p12_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p12_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p12_5.orders model_Hlawka330_advB3Span2Cap64p12_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p12_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p12_5.orders model_Hlawka330_advB3Span2Cap64p12_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p12_5.orders model_Hlawka330_advB3Span2Cap64p12_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p12_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p12_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p12_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p12_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p12_5.signs i (model_Hlawka330_advB3Span2Cap64p12_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p12_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p12_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p12_5 valid_Hlawka330_advB3Span2Cap64p12_5

private def model_Hlawka330_advB3Span2Cap64p12_6 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p12_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1764362297889630512211787046386264607571161947755091210082738603798236192409390032416828451024731253759213906669530775329338147464120688993426545477585299465683961672101063008151034551160163711316756187977467303706596617714575730079385417795444736 (-96631601859923474421/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p12_6 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p12_6_0

private theorem support_Hlawka330_advB3Span2Cap64p12_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p12_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p12_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p12_6_0.Valid model_Hlawka330_advB3Span2Cap64p12_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p12_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p12_6 : tree_Hlawka330_advB3Span2Cap64p12_6.Valid model_Hlawka330_advB3Span2Cap64p12_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p12_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p12_6.orders model_Hlawka330_advB3Span2Cap64p12_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p12_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p12_6.orders model_Hlawka330_advB3Span2Cap64p12_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p12_6.orders model_Hlawka330_advB3Span2Cap64p12_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p12_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p12_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p12_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p12_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p12_6.signs i (model_Hlawka330_advB3Span2Cap64p12_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p12_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p12_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p12_6 valid_Hlawka330_advB3Span2Cap64p12_6
private def model_Hlawka330_advB3Span2Cap64p12_7 : ChartReplay 64 116 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 473613965272719250882767481853909576884868937021216254383880930202958361082010405143675230091535443085389111566568974120754421121641906621799249603380173126490504751483290713751082417907705422234194043484953556709452554354174986442942859939939791404981720615676715080664955269293423926158750475652242748926042567204813433757643686022694198760822416618773861195104073856218389423951821976223400553289530930438452541537600874739449919093903669519192119824902483411985375842336760203726023091773755381982076663452590302284651087593540629943190663886732604079740887294038986886856066798796863038472418542527527582986633174060068557891841081845441495365342557878632168652549916016403845681593290323909783571779420434373833628629055195304321833567837225176123562129332131503351701739171796415981739456560566995466089574103464390499843708085890715988978971924401255105500718070496581715074342273388830783534093821325279704762937868948492687814773229528554713330092218016509923062868195033119414161008534369107788170700168716861781502729129689398657663687930728015928154882119514883701124355716817129900689347391808905365544441515005277408222252970349896501370603314687995925398503083934831546549238228136158386428491140147434005514721570400317687826126255310489941278403200913841481995771290460762060436584548606714815239646989293867810911396965828773261415262332522432891212984291139174169086814565034331040806270061377900659581015755112357504808245257209436047859503727273995317032475184991097056294299294688256778799631308902208975288332074827300363352290680879688974636490233007114561821756475639388780361288125138252131260915006622989337788586533174274146552943209529316437244210911652091369673825285646157953685699214737450536829597236626961397549043768900185858765948088071382418012009268287763738310978424816136764019989976892042730645766612646842197715985607029649176909606521836791983099229805718653418328553897734647276847458364653013763304264495265301444413769004750711770192010970104213128318839829271040256368925865090433847850200427544800645021412908316080352383323773703071067492947705560576544188338387718659297156840045739436716737272941807753663939353606614266953337855004305049186300214764546892914741978789896920434021133500126085876349242851166007381170990450876593994696612715194292815892865674127046163184375278965983756900567465834635545195910825154934141225245852364575763709255171662470632897541456894442811600524186712723827243830735646485344617821278981135938313365376643467569248294543387785759348473601465328863942741186999186709683444629775646790691961515905277297394782560287008423012592511236385844982297982994711095106116592472305098815772044529075990340635104404878860734654391286975892704988960453623393297294645912542257558515507915091768382333421110239510166482743515334150484785631847846223942188945738658264768557530208046763773183165565073433440593052572258592980170655340421157100131121866774244805729859084114380745431836422429183024104416643171206333137612797333593 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p12_0_0,cap_Hlawka330_advB3Span2Cap64p12_0_5,cap_Hlawka330_advB3Span2Cap64p12_0_4,cap_Hlawka330_advB3Span2Cap64p12_0_1,cap_Hlawka330_advB3Span2Cap64p12_0_6,cap_Hlawka330_advB3Span2Cap64p12_0_7,cap_Hlawka330_advB3Span2Cap64p12_0_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p12_7_0 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 182847844085462082062735927892049019822688871081573793751342883084641834665631420777857710657592953497123746274183091581788759778128478366928667187504472622755996953405655595253131066334802657880508163095729751478201841293175660954801513193136384 (-2214307702270184363391/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_1 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 494112086205793948918385117143607215026718760453441374315836462865037005738572058024092778116314801079311930908711486515423621345414796001435713032808358607191154036403702750752896633379377229929544449469987460188350398873736895552163992962875521 (-2194475568989667891849/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_2 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 946969140349848614261952970866382604973366593205794571238700757586445588925787606412587752171893784415608615209234638986441309850400501714100137595690971174482066322846600575234682331720737171953238935282458845361349253068118187908386220703449347 (-27999284487229489899/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_3 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1523050450040238489744063614297415272519700102182425683123157577233035608767318544962363045967930220851497848609464100388375830625791496028483709583782565102875320413354672519559301922005473245335538270360126710090934829427925634149303174314983684 (-141308314928472732429/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_4 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 525842405917142789484437234313581955014060873787064327969491475495087582640883946711967419303213117332258277573852293525304408469481607535414311645640141156144742399853487636574585340447652885179304040826052922206194099144088815798010175993160195 (-564544718556121559373/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_5 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 493636547379618092272872896455931342542705340865719528507941170136704761836403990465391063237714757002552498880102182916268949739071270246782994136010407569035227526590528501965336793837333070958104636483527473990996734746138426855432790753272323 (-2258089605938970539661/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_6 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 167471949788799701397543352721135314007124228156699914191799184674515754302971539244929083667682872354855787986940883512820241156441432902590397460529084658204150488496351430519023621758211202299683496019267740614334580928270084777064527952646400 (-2190284006944981060131/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_7 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1121365275423055104510309843055038879095422305903229012144946867602711735990910846610734145288441563732181299282461298900552153977759482544506726733083747455239597524114314865757638372929845815902578417906082412004073604976396927010490464724418690 (-69709663789463051223/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_8 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 666916805865640873429878766584480929751739117118586699457545058124566075237993084982792651481025835969972378997113689054549898501349457552771688577104623603632582529248645677203155387340841184016224882008072569219462986690033837967007489470201986 (-27834121967445430749/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_9 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 835569358147519427787166794929203157464694293823521462145535505271400931606654002037196280253928941906702148726004593234478967565830117292478955756050376385873556744957837127981900348050181749099267416826015809281698973462515965761523628681818242 (-2232093986645960485173/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_10 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1682980952927665471588335353613955009229874241758769771030851205493711268151519467689683386684177356275716001703471990570442126483802881785648644777409779870162983924608207686841392566783808882418974711359382273606569474469801414421037428994179333 (-1101661132041929995449/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_11 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 2213528085106457972091958690796822867743382012038894627692971654642910787620912537104616275415716563183963476335776356048645278869895528984047935616918598198750210703363878696087351664475514504734740738737114498015546491178054209179409806341992578 (-1110618154397998108011/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_12 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 394726998087327659726601076605917376698437794083108892501003313987475842280187904887271997583089817410308812462299947826901673528762526825804000347097217973160175777405699829151249958527499442822405901233377721416470452092808117941595267171717377 (-224404957063858713651/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_13 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 692525992515331435190947165907011893716769477064612189077463920665552361182991706462347443115470831310993069277185853112420492152962992262999531996247298449448870251518060375536782967625027029385657067598806988963273426474638562255618143988646149 (-281584733887618964499/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_14 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 344283286574072107051418895371735162718755096910946802609341973278849253589581254644981713934581044874902219407245331475854442932189487909025761710235186955649742233990026198328286615923760942658433325293519688274693013236952763280463750880829573 (-563178405353422819617/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_15 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1519025626109779866299958750228601856012732263358778568453440640474348619565636930428457882953118224871679411545078625468035529737712560113232906405877979681582722921789777872239182773726763801117850730565877954653856260330077932019109149111525632 (-562019997969210726387/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_16 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1991570565899402320436243047433317066422082852618284364385638792920315458931907636716133166845273914840454767203383406551022874947447115595411917734550118750982495430681384080524143494357724483406496948977494152542262233012267184714068504486334594 (-1114578546955616350701/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_17 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 2727132209362205356143738143686110633768129645755950509643396067080163263575263019821696575450619078825031867229463027696756184471355114158786984092508640626638320708005077435779225426149502241343623489113415578428351891676337460721548108095258883 (-2236822956426565579347/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_18 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 971970287433441404165313283991497870946973112619471631822688860027900599808267137194814430476326151977495268257812526620975807750481075613580181565638011442411967461803416776678405762676211104271720036881406479957405302805902609481250458315772164 (-56065449308590713351/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_19 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1206679212131467534529828799872525450790514913685772306272427704459102551944662421240799178895910726905242666443692317254784571276704440099066460627821315115462514645125507373657568152933766995016065751227689924463811123031565823109454946922922500 (-1129921028238167513559/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_20 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 913655583961592357624292641918069087868814478947093403686615058437805244562845562761057026940357377690757212827163720504372499812269813878311257511015933935058955737708096328798729797336989350986241117661431179513544113928340668737835970661482758 (-28255005086600994399/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_21 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1309705452881188244754287344056210158906684209857894674116636789642624326820932801933491955848747503436856887766549081505060311298971416799605886545812655495361966073917511356343872221180268386046673887502666802378999707253919027122881416372277507 (-1122566122224657524439/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_22 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1018383731207580191928414347965366431127507878049243737126437730514397271801849725207477894527615998430636332314416709977700296189494147036824480342409390413383026346315402354209875968176851871437067818292028955479328671228507930292218239297016068 (-1126853689345620221961/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_23 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 1988839076299608290449576810834910211092425540641273198048769597259990697034066893041648759962550746448105407632051691859356582218625412152356788982630556380663589152527790476869145138768554378775046776277342554435662671310454824714401154789671042 (-8668155203889411/1953125000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_24 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 419119324196881222705767529481005649411050838379506059024139034393605922868726661949250464845556323509218047207280072377494366509158058153481340346345518514384221933257531129610009834564080670048989233205908259752663307710455747762336248439382146 (-90202285538209785711/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p12_7_25 : ReplayLeaf 116 7 := (decodeReplayLeaf 16 722389268185475088559011846028613031251568176723701838803410956797103310014424695740661980043070973463592246697282604551484032017475208388546647037991374188221464580894203217281234778160065043112304404390676004639760204418478297979385813933605125 (-280404752485368015909/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p12_7 : ChartTree 116 7 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_1))
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_3)))
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_5)))
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_6)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_7))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_8)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_9)))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_10)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_11))))
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_12)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_13))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_14))
      (.split 2 false
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_15)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_16))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_17)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_18)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_19))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_20)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_21)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_22)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_23)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_24))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p12_7_25)))))

private theorem support_Hlawka330_advB3Span2Cap64p12_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p12_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_0.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p12_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_1_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_1.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_2_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_2.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p12_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_3_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_3.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_4_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_4.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p12_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_5_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_5.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p12_7_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_6_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_6.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_7_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_7_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_7.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p12_7_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_8_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_8.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p12_7_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_9_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_9.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p12_7_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_10_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_10.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p12_7_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_11_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_11.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p12_7_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_12_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_12.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p12_7_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_13_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_13.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_14_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_14.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_15_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_15.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p12_7_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_16_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_16.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_17_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_17.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p12_7_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_18_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_18.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_19_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_19.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_20_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_20.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_7_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_21_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_21.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p12_7_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_22_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_22.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_23_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_23.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p12_7_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_24_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_24.Valid model_Hlawka330_advB3Span2Cap64p12_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p12_7_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p12_7_25_valid : leaf_Hlawka330_advB3Span2Cap64p12_7_25.Valid model_Hlawka330_advB3Span2Cap64p12_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p12_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p12_7_25 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p12_7 : tree_Hlawka330_advB3Span2Cap64p12_7.Valid model_Hlawka330_advB3Span2Cap64p12_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_7_0_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_7_2_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_7_4_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_5_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_7_6_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_7_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_7_8_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_9_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_7_10_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_11_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_7_12_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p12_7_14_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_7_15_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_16_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p12_7_17_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_18_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p12_7_19_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_7_20_valid,⟨leaf_Hlawka330_advB3Span2Cap64p12_7_21_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_22_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p12_7_23_valid,leaf_Hlawka330_advB3Span2Cap64p12_7_24_valid⟩,leaf_Hlawka330_advB3Span2Cap64p12_7_25_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p12_7.orders model_Hlawka330_advB3Span2Cap64p12_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p12_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p12_7.orders model_Hlawka330_advB3Span2Cap64p12_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p12_7.orders model_Hlawka330_advB3Span2Cap64p12_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p12_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p12_0_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p12_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p12_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p12_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p12_7.signs i (model_Hlawka330_advB3Span2Cap64p12_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p12_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p12_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p12_7 valid_Hlawka330_advB3Span2Cap64p12_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p12_7 p ha hb X h

#print axioms solution
